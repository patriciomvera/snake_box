import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012556
namespace Cert012556
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012556
namespace Q7.Orbit012556
open Cert012556
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26973 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1062946280693858444) (lf 1144037459983581280) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832803989) (lf 8707908115977032499214) (lf 14832803989) (lf 14832803989)) (lf 140753462198448)) (node (node (lf 401441) (lf 1035935127282958366) (lf 401441) (lf 401441)) (node (lf 104465954029718) (lf 9298167918430513791028) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839366271999406669900) (lf 9445723866517553774662) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 16846119099)) (node (node (lf 87971266199692) (lf 864786795295408174) (lf 87971266199692) (lf 87971266199692)) (node (lf 1581121) (lf 120956211920916) (lf 1581121) (lf 1581121)) (lf 59930162520133) (lf 9482770506747171569856)) (node (node (lf 125905424130211) (lf 963875882702389312) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695883) (lf 127558113624156) (lf 1695883) (lf 1695883)) (lf 15638257893) (lf 3162439))) (node (node (node (lf 1335443) (lf 783709907374686232) (lf 1335443) (lf 1335443)) (node (lf 1071961176731410574) (lf 1135043454868357240) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038103) (lf 6493992592248802672672) (lf 14967038103) (lf 14967038103)) (lf 8121131109)) (node (node (lf 117110136283269) (lf 900812293779554344) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526441) (lf 9371954905720602493000) (lf 12953526441) (lf 12953526441)) (lf 69825364451415) (lf 1153060609606975708)) (node (node (lf 122606352326799) (lf 1135014320159031342) (lf 122606352326799) (lf 122606352326799)) (node (lf 581699) (lf 140747824168986) (lf 581699) (lf 581699)) (lf 130307497681061) (lf 3227925)) (node (node (lf 3154452519) (lf 963880280748900424) (lf 3154452519) (lf 3154452519)) (node (lf 6241755149) (lf 8117206980551277395980) (lf 6241755149) (lf 6241755149)) (lf 15906726115) (lf 3408215))) (node (node (node (lf 13221798021) (lf 1026927927625547800) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783081) (lf 9371846801737359360040) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711852233) (lf 8707908125872637149216) (lf 16711852233) (lf 16711852233)) (lf 16443547861)) (node (node (lf 18143619768341) (lf 1144006673658003496) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362559533) (lf 90169349013516) (lf 4362559533) (lf 4362559533)) (lf 9371954918370892693662) (lf 1153061709118423230)) (node (node (lf 6509830175) (lf 1026927929504596020) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768226848834) (lf 127554355527716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9003074083391570215076) (lf 3195173)) (node (node (lf 10920940896786848227366) (lf 1008922874092453972) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14966972615) (lf 8707655913298387664908) (lf 14966972615) (lf 14966972615)) (lf 16980484301) (lf 3514795))) (node (node (node (lf 1171471) (lf 878300893987373086) (lf 1171471) (lf 1171471)) (node (lf 134152768102564) (lf 9298023798844391161900) (lf 134152768102564) (lf 134152768102564)) (node (lf 6241869851) (lf 129755526299716) (lf 6241869851) (lf 6241869851)) (lf 16712016057)) (node (node (lf 10404369013426299748362) (lf 1008900883859898412) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228341807) (lf 96766553096206) (lf 4228341807) (lf 4228341807)) (lf 141302345490593) (lf 141304359002361)) (node (node (lf 1008911880453079192) (lf 963877535123947578) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15638012103) (lf 129754184122416) (lf 15638012103) (lf 15638012103)) (lf 1071984270166999206) (lf 3473719)) (node (node (lf 3288702989) (lf 1035945571368353878) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 107761669537806) (lf 14698569875) (lf 14698569875)) (lf 131407411994799) (lf 3260783)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 1117018061242564708) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007206597) (lf 7231916391796985692180) (lf 134705007206597) (lf 134705007206597)) (lf 958547)) (node (node (lf 945840594210685075) (lf 1135014319085289502) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3825639449) (lf 9371846811632964010042) (lf 3825639449) (lf 3825639449)) (lf 15101305051) (lf 70926889492573)) (node (node (lf 120956615032972) (lf 954858787842981934) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691323553) (lf 130851816718356) (lf 106115691323553) (lf 106115691323553)) (lf 57731139018789) (lf 3449251)) (node (node (lf 125905692598437) (lf 1026926277485690944) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 127558247841886) (lf 1794187) (lf 1794187)) (lf 15638257833) (lf 3293515))) (node (node (node (lf 1089541) (lf 837753102903230488) (lf 1089541) (lf 1089541)) (node (lf 26941189365801) (lf 1144052853146370172) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150857) (lf 96767761055776) (lf 14430150857) (lf 14430150857)) (lf 8389566549)) (node (node (lf 5838675991) (lf 963862688562855976) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 9150620998433449492552) (lf 16711622825) (lf 16711622825)) (lf 105785658228184424664121374) (lf 2089087)) (node (node (lf 122608365592719) (lf 878304193998700596) (lf 122608365592719) (lf 122608365592719)) (node (lf 1859779) (lf 107762877497376) (lf 1859779) (lf 1859779)) (lf 130307766132901) (lf 3408153)) (node (node (lf 11745435815) (lf 1026930675532202056) (lf 11745435815) (lf 11745435815)) (node (lf 13758931085) (lf 7231844329804901122060) (lf 13758931085) (lf 13758931085)) (lf 1941613) (lf 3539287))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 11879686313) (lf 9298167911833444024360) (lf 11879686313) (lf 11879686313)) (node (lf 15101141145) (lf 7305703376888051138596) (lf 15101141145) (lf 15101141145)) (lf 2039929)) (node (node (lf 10330428900450345598996) (lf 810742500255236140) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389091373) (lf 108861046964236) (lf 8389091373) (lf 8389091373)) (lf 70925010329693) (lf 70927023841401)) (node (node (lf 53330676293657) (lf 1116999922052169780) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093634) (lf 1622086) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 61029942616135) (lf 3457321)) (node (node (lf 128104984289445) (lf 1035944471856726100) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966972559) (lf 9445624755439914237964) (lf 14966972559) (lf 14966972559)) (lf 139104127393965) (lf 3539301))) (node (node (node (lf 927837190347636870) (lf 878307491057238046) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 466983) (lf 9150485875051465343020) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 140753058660456) (lf 16846135515) (lf 16846135515)) (lf 8389615707)) (node (node (lf 120409073901723) (lf 1035922481624170540) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 122055320911886) (lf 8523341871) (lf 8523341871)) (lf 17248821409) (lf 17249067257)) (node (node (lf 15235063971) (lf 1035930178205564986) (lf 15235063971) (lf 15235063971)) (node (lf 876621) (lf 120959433146436) (lf 876621) (lf 876621)) (lf 1908841) (lf 3309885)) (node (node (lf 7315234853) (lf 1135024763170685014) (lf 7315234853) (lf 7315234853)) (node (lf 51132995510293) (lf 8191147080333092323342) (lf 51132995510293) (lf 51132995510293)) (lf 17248936173) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 107213658325003) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 1144039659006836836) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641470535) (lf 8707745989688981749780) (lf 52232641470535) (lf 52232641470535)) (lf 2007267)) (node (node (lf 10182981044251920580612) (lf 783718703467708456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120705081) (lf 9371846814931498893376) (lf 8120705081) (lf 8120705081)) (lf 15101305045) (lf 141304224768237)) (node (node (lf 52228882915343) (lf 1008901983371526190) (lf 52228882915343) (lf 52228882915343)) (node (lf 869299194036617376) (lf 1261594) (lf 869299194036617376) (lf 869299194036617376)) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 125906229502117) (lf 1116998270033264704) (lf 125906229502117) (lf 125906229502117)) (node (lf 630853) (lf 129757942218856) (lf 630853) (lf 630853)) (lf 136904835899561) (lf 3260753))) (node (node (node (lf 2483200005) (lf 900803497686532120) (lf 2483200005) (lf 2483200005)) (node (lf 3288719401) (lf 9298023787849274884120) (lf 3288719401) (lf 3288719401)) (node (lf 16711950551) (lf 8117360113933724549152) (lf 16711950551) (lf 16711950551)) (lf 7852433461)) (node (node (lf 10268893319) (lf 1026913083346157608) (lf 10268893319) (lf 10268893319)) (node (lf 4228341787) (lf 9298276029010826690656) (lf 4228341787) (lf 4228341787)) (lf 140202833862815) (lf 14093889002893577404478)) (node (node (lf 8191210140627843104910) (lf 900827139937992756) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 129753110380576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 134706081079493) (lf 3522841)) (node (node (lf 15503581351) (lf 1117002668079775816) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 8560027917512914272268) (lf 1695823) (lf 1695823)) (lf 13429720636300764741676) (lf 3293533))) (node (node (node (lf 106507) (lf 1144021517937393688) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 9150620980841263448104) (lf 1482805) (lf 1482805)) (node (lf 1008923978503880856) (lf 8191237164420267802660) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1693423836756607032)) (node (node (lf 10268893333) (lf 864785695783780396) (lf 10268893333) (lf 10268893333)) (node (lf 8389042221) (lf 129751768203276) (lf 8389042221) (lf 8389042221)) (lf 8657838173) (lf 70927023808577)) (node (node (lf 15100813471) (lf 1144021519816441908) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1933420) (lf 1646665) (lf 1646665)) (lf 13208364209916567142438) (lf 3375413)) (node (node (lf 8560118009301034123428) (lf 1135023663659057236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1513262256589733960) (lf 87970459942926) (lf 1513262256589733960) (lf 1513262256589733960)) (lf 13503584176538450182222) (lf 3539303))) (node (node (node (lf 3288457229) (lf 954870333990141982) (lf 3288457229) (lf 3288457229)) (node (lf 319511) (lf 9372080991117006307372) (lf 319511) (lf 319511)) (node (lf 14967070875) (lf 8707755012281399296048) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 14832378011) (lf 1135001673426501676) (lf 14832378011) (lf 14832378011)) (node (lf 12953575583) (lf 140747018862606) (lf 12953575583) (lf 12953575583)) (lf 7181492323) (lf 141304358772929)) (node (node (lf 55528357437477) (lf 1135009370007896122) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 140750642741316) (lf 876635) (lf 876635)) (lf 66527500755017) (lf 3522881)) (node (node (lf 130304007577765) (lf 1026943869671735392) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509879316) (lf 8117450176030667472910) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17248936113) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 756688309610414104) (lf 1597575) (lf 1597575)) (node (lf 131404458745999) (lf 1135033559263707238) (lf 131404458745999) (lf 131404458745999)) (node (lf 1540282755446259734) (lf 8707908119275567382548) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1859795)) (node (node (lf 12147957909) (lf 837761898996252712) (lf 12147957909) (lf 12147957909)) (node (lf 12953526453) (lf 9371900862525073948744) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 141304224719069)) (node (node (lf 122606352326811) (lf 1035935128356700206) (lf 122606352326811) (lf 122606352326811)) (node (lf 9445602264933327044768) (lf 122056126218266) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 107598678076773038304034852) (lf 3260685)) (node (node (lf 8412526037914533249156) (lf 1144019867797536832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6241755205) (lf 140753461313646) (lf 6241755205) (lf 6241755205)) (lf 9150634525732254580904) (lf 3473749))) (node (node (node (lf 11074117765) (lf 963877532842246168) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 7379472340983537303592) (lf 4362477613) (lf 4362477613)) (node (lf 16711868569) (lf 8560172043696106668064) (lf 16711868569) (lf 16711868569)) (lf 16712114357)) (node (node (lf 10671546503) (lf 1116985075893731368) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688218) (lf 78074720927756) (lf 137451705688218) (lf 137451705688218)) (lf 9371954918371161194702) (lf 140204578824415)) (node (node (lf 2214846489) (lf 963877534721294388) (lf 2214846489) (lf 2214846489)) (node (lf 8412670170696942895236) (lf 107763145932836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003074085041039229124) (lf 3277083)) (node (node (lf 10920724719606218145828) (lf 1144024265844047944) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647183) (lf 108861046964236) (lf 647183) (lf 647183)) (lf 16980484331) (lf 3318163))) (node (node (node (lf 1171595) (lf 878296495940796446) (lf 1171595) (lf 1171595)) (node (lf 101716973625493) (lf 7084387488397454164012) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867118911640) (lf 108863462883376) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16712114409)) (node (node (lf 12416458905) (lf 954857688331354156) (lf 12416458905) (lf 12416458905)) (node (lf 4362592315) (lf 84671925010446) (lf 4362592315) (lf 4362592315)) (lf 12987084341976450695200) (lf 70926889394241)) (node (node (lf 12953329817) (lf 900827140340645946) (lf 12953329817) (lf 12953329817)) (node (lf 7047028805) (lf 108863462883376) (lf 7047028805) (lf 7047028805)) (lf 131407143526599) (lf 3522869)) (node (node (lf 1044936280432255140) (lf 1008923973604081750) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14430150867) (lf 7231862345302922264590) (lf 14430150867) (lf 14430150867)) (lf 17114718439) (lf 3244397))) (node (node (node (lf 401423) (lf 1008913529518686238) (lf 401423) (lf 401423)) (node (lf 1515671) (lf 9297996781644673400884) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 8707908145663846449220) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 10805747853) (lf 810743599766863918) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 1212436) (lf 17114325179) (lf 17114325179)) (lf 15772442787) (lf 17249050817)) (node (node (lf 88253503491431971867082756) (lf 900825487919087680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679499) (lf 129755660517446) (lf 1679499) (lf 1679499)) (lf 66527500738601) (lf 3227973)) (node (node (lf 129754184655012) (lf 1117015862219309152) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916741) (lf 8117459183229922230286) (lf 14295916741) (lf 14295916741)) (lf 17248886961) (lf 3473785))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1144037463741677664) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 7231862348601457147924) (lf 16443416773) (lf 16443416773)) (lf 140753462165680)) (node (node (lf 1812111379) (lf 1116979578335592478) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 9371954894725486215220) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861196) (lf 8707863110767084290118) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 9372081034554964132026)) (node (node (lf 990879889287708812) (lf 878307492130979886) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8657575985) (lf 122055723565076) (lf 8657575985) (lf 8657575985)) (lf 55531981545509) (lf 3285391)) (node (node (lf 99517413499043) (lf 963877535526600768) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794243) (lf 129757136912476) (lf 1794243) (lf 1794243)) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 1597587) (lf 878297595049787416) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 1135043458626453624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 7231862355198526914592) (lf 14430036119) (lf 14430036119)) (lf 8121131093)) (node (node (lf 7822230218758660702340) (lf 900827139132686376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 8486529204579442917448) (lf 12953526425) (lf 12953526425)) (lf 69825364418591) (lf 1153060609606910172)) (node (node (lf 122608365609119) (lf 1144009972192886830) (lf 122608365609119) (lf 122608365609119)) (node (lf 1614019) (lf 90170691190816) (lf 1614019) (lf 1614019)) (lf 125909316706469) (lf 3277077)) (node (node (lf 6912548903) (lf 963880284506996808) (lf 6912548903) (lf 6912548903)) (node (lf 7315496973) (lf 8707502790911056789516) (lf 7315496973) (lf 7315496973)) (lf 16846266603) (lf 3424599))) (node (node (node (lf 1105927) (lf 1035911486507892760) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 8412724196293774934056) (lf 11879702697) (lf 11879702697)) (node (lf 14295834777) (lf 96768029491236) (lf 14295834777) (lf 14295834777)) (lf 16443547829)) (node (node (lf 31338296188949) (lf 1144021519011135528) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389140539) (lf 1146892) (lf 8389140539) (lf 8389140539)) (lf 9371950412022486253726) (lf 1153061708313116862)) (node (node (lf 53330676293663) (lf 1035926879670681652) (lf 53330676293663) (lf 53330676293663)) (node (lf 98530627489893313900199942) (lf 130852890460196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9003074085041038983332) (lf 3309861)) (node (node (lf 10920940896786848227364) (lf 1008922877850550356) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 16040714439) (lf 7305793435686459179020) (lf 16040714439) (lf 16040714439)) (lf 16980484269) (lf 3375461))) (node (node (node (lf 3154370575) (lf 837756401438113822) (lf 3154370575) (lf 3154370575)) (node (lf 134152768102548) (lf 9371810775139363586092) (lf 134152768102548) (lf 134152768102548)) (node (lf 6376087579) (lf 130855037943876) (lf 6376087579) (lf 6376087579)) (lf 1153058410180968632)) (node (node (lf 10671579283) (lf 1008913530458210348) (lf 10671579283) (lf 10671579283)) (node (lf 4228341791) (lf 107761669537806) (lf 4228341791) (lf 4228341791)) (lf 17248821469) (lf 17249067261)) (node (node (lf 2617548835) (lf 1008908580441292858) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 130853695766576) (lf 15638012101) (lf 15638012101)) (lf 1044962122311188646) (lf 3506487)) (node (node (lf 7315267629) (lf 1035945575126450262) (lf 7315267629) (lf 7315267629)) (node (lf 8043744303020015894674) (lf 122055320911886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140203773452463) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122137102) (lf 1117018065000661092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 7305793440084505690132) (lf 121510330671253) (lf 121510330671253)) (lf 811091)) (node (node (lf 1220629) (lf 1144001176099864606) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9298167921729048674362) (lf 8120639541) (lf 8120639541)) (lf 14832853205) (lf 8658067565)) (node (node (lf 120957017686156) (lf 954870335063883822) (lf 120957017686156) (lf 120957017686156)) (node (lf 141300197744801) (lf 140747421515796) (lf 141300197744801) (lf 141300197744801)) (lf 64328745918533) (lf 3482023)) (node (node (lf 125906229469349) (lf 1026927930309902400) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 129757271130206) (lf 1925259) (lf 1925259)) (lf 16712016101) (lf 3178833))) (node (node (node (lf 1409392645) (lf 878304192119652376) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622125) (lf 1144052856904466556) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868629) (lf 122056528871456) (lf 16711868629) (lf 16711868629)) (lf 8389566517)) (node (node (lf 5838725143) (lf 963877533915988008) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 9371981927318366765128) (lf 16711622809) (lf 16711622809)) (lf 105785658228184424395685918) (lf 70927023726687)) (node (node (lf 7010483411371519295630) (lf 864790093830291508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 108862389141536) (lf 1613893) (lf 1613893)) (lf 134705812644037) (lf 3424537)) (node (node (lf 11342766215) (lf 1026930679290298440) (lf 11342766215) (lf 11342766215)) (node (lf 15906611405) (lf 7305631306099873546252) (lf 15906611405) (lf 15906611405)) (lf 68726792429613) (lf 3178845))) (node (node (node (lf 13355835527) (lf 1134990678310223896) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 9371954888128416448552) (lf 12953460909) (lf 12953460909)) (node (lf 16711950489) (lf 8560081973902582349860) (lf 16711950489) (lf 16711950489)) (lf 70926621024313)) (node (node (lf 1261038683667218452) (lf 878300894926897196) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362510381) (lf 120955675049996) (lf 4362510381) (lf 4362510381)) (lf 53332690051105) (lf 70927023841377)) (node (node (lf 6510092321) (lf 1135006071473012788) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 1802332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13208364209916567371846) (lf 3506473)) (node (node (lf 128105521160357) (lf 1035944475614822484) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714383) (lf 8560280119092047478796) (lf 16040714383) (lf 16040714383)) (lf 9298226494919463764140) (lf 3359079))) (node (node (node (lf 927837191354310794) (lf 900806796221415454) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 466967) (lf 9371846803936382615596) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 7305793455477668479024) (lf 14832853147) (lf 14832853147)) (lf 8389615675)) (node (node (lf 8043618172539877081226) (lf 1035935128222482476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 127552879132686) (lf 8523341855) (lf 8523341855)) (lf 1153045214564941984) (lf 141304358969537)) (node (node (lf 124255955353763) (lf 1035935129162006586) (lf 124255955353763) (lf 124255955353763)) (node (lf 647235) (lf 122058944790596) (lf 647235) (lf 647235)) (lf 66527500755045) (lf 3350935)) (node (node (lf 59926403915789) (lf 1135024766928781398) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 8560081961807954444302) (lf 64327135043605) (lf 64327135043605)) (lf 16040960177) (lf 3391859)))) (node (node (node (node (lf 1138823) (lf 138551552344075) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 1144039662764933220) (lf 105015240155279) (lf 105015240155279)) (node (lf 1540282755446358086) (lf 8191345242015231868948) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 2007251)) (node (node (lf 10182981059645083369476) (lf 878297596123529256) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825541145) (lf 9150593972437638709312) (lf 3825541145) (lf 3825541145)) (lf 16980386013) (lf 141304224768221)) (node (node (lf 86440483642843358226989070) (lf 1008913530592428078) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1153027620231119024) (lf 96767358402586) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 107598382910851810972958756) (lf 3178765)) (node (node (lf 6641602578041397330052) (lf 1116999922857476160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 761933) (lf 130857453863016) (lf 761933) (lf 761933)) (lf 16712016073) (lf 3293521))) (node (node (node (lf 4630683653) (lf 900827138058944536) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 9371846792941266337816) (lf 4362477615) (lf 4362477615)) (node (lf 15101255833) (lf 8560081971703559094304) (lf 15101255833) (lf 15101255833)) (lf 16980582645)) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 8254873627) (lf 9372063005305799114848) (lf 8254873627) (lf 8254873627)) (lf 122610245099679) (lf 14093889002893577273406)) (node (node (lf 8191210140627843072142) (lf 954862086377865268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 130852622024736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 134706081079461) (lf 3162395)) (node (node (lf 8486285992611741450374) (lf 1117002671837872200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647239) (lf 8707601870102859120652) (lf 647239) (lf 647239)) (lf 13429788191944845393964) (lf 3342685))) (node (node (node (lf 122891) (lf 756691608145297438) (lf 122891) (lf 122891)) (node (lf 3825639445) (lf 6862999537914772619308) (lf 3825639445) (lf 3825639445)) (node (lf 1117015867253227672) (lf 8560172045895129923620) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1693419988130267192)) (node (node (lf 10805780631) (lf 878307491996762156) (lf 10805780631) (lf 10805780631)) (node (lf 1423172670513905708) (lf 130851279847436) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 6510321697) (lf 70927023611969)) (node (node (lf 106113677910169) (lf 864793392365174842) (lf 106113677910169) (lf 106113677910169)) (node (lf 4899528773) (lf 1949806) (lf 4899528773) (lf 4899528773)) (lf 128108608643271) (lf 3391797)) (node (node (lf 1044931881915957412) (lf 1135023667417153620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1728595) (lf 8191075022739054264334) (lf 1728595) (lf 1728595)) (lf 13503516619794991923246) (lf 3309929))) (node (node (node (lf 122893) (lf 963857191004717086) (lf 122893) (lf 122893)) (node (lf 1396149973103722518) (lf 9371846805035894243374) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14698569883) (lf 8560181070686570725444) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 10403094669) (lf 1135014320024813612) (lf 10403094669) (lf 10403094669)) (node (lf 17114341567) (lf 84672327663636) (lf 17114341567) (lf 17114341567)) (lf 15504023779) (lf 17249050873)) (node (node (lf 29139809902597) (lf 1135014320964337722) (lf 29139809902597) (lf 29139809902597)) (node (lf 99740291233317385855844362) (lf 120959567364166) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 66527500754985) (lf 3547567)) (node (node (lf 130304007577741) (lf 1026943873429831776) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308434414017740820) (lf 8560172033800502018062) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17248919785) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 878294296514854936) (lf 1204363) (lf 1204363)) (node (lf 855780697969049742) (lf 1135033563021803622) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 8781695095570539806740) (lf 14967038163) (lf 14967038163)) (lf 137455329886418)) (node (node (lf 14295441557) (lf 878304193193394216) (lf 14295441557) (lf 14295441557)) (node (lf 12416622761) (lf 9371909869724328706120) (lf 12416622761) (lf 12416622761)) (lf 69825498701911) (lf 139104664527069)) (node (node (lf 88521357582479) (lf 1116988374428614702) (lf 88521357582479) (lf 88521357582479)) (node (lf 1153027619828400288) (lf 127553684439066) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 130307766132963) (lf 3293453)) (node (node (lf 8412526040113556504708) (lf 1144021520621748288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7315497029) (lf 78074720927756) (lf 7315497029) (lf 7315497029)) (lf 1925227) (lf 3490133))) (node (node (node (lf 13221601413) (lf 1008889888743620632) (lf 13221601413) (lf 13221601413)) (node (lf 4362477609) (lf 8412616109902717845544) (lf 4362477609) (lf 4362477609)) (node (lf 15101239497) (lf 8707745996286051516448) (lf 15101239497) (lf 15101239497)) (lf 16980549861)) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 16778748058) (lf 81373255860236) (lf 16778748058) (lf 16778748058)) (lf 8265145767599913156766) (lf 140203773386943)) (node (node (lf 35736342749209) (lf 1008905281906409524) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172895966150788) (lf 108862657576996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9003074085041039229092) (lf 3326235)) (node (node (lf 89464347826477860678582308) (lf 1144024269602144328) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989319) (lf 129751768203276) (lf 6375989319) (lf 6375989319)) (lf 16980484325) (lf 3342687))) (node (node (node (lf 1269899) (lf 783713205909569566) (lf 1269899) (lf 1269899)) (node (lf 134702591025317) (lf 9297996777246626889772) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 129754184122416) (lf 1794139) (lf 1794139)) (lf 16712114361)) (node (node (lf 828750302635278484) (lf 954870334929666092) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592303) (lf 87970459942926) (lf 4362592303) (lf 4362592303)) (lf 15101321437) (lf 70926620958785)) (node (node (lf 15100813465) (lf 954865384912748602) (lf 15100813465) (lf 15100813465)) (node (lf 1477237857281687620) (lf 120958090969136) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 131407143526567) (lf 3359031)) (node (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8560027918612425900046) (lf 14698586323) (lf 14698586323)) (lf 16040911023) (lf 3260781))) (node (node (node (lf 3288604685) (lf 1026907585788018718) (lf 3288604685) (lf 3288604685)) (node (lf 1564839) (lf 8265006135112823734324) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 8191345269503022563398) (lf 68725718605909) (lf 68725718605909)) (lf 17114816731)) (node (node (lf 14832378005) (lf 878300895061114926) (lf 14832378005) (lf 14832378005)) (node (lf 12819226783) (lf 96766955749396) (lf 12819226783) (lf 12819226783)) (lf 8634112179769926238370) (lf 17249018081)) (node (node (lf 88255274414894044026257412) (lf 900827140743299136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695939) (lf 130855172161606) (lf 1695939) (lf 1695939)) (lf 57731139051561) (lf 3260741)) (node (node (lf 1062946280693858444) (lf 1117015865977405536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785989) (lf 8707754993589701623822) (lf 121510330785989) (lf 121510330785989)) (lf 140753462198504) (lf 3506553))))) (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 61026184060967) (lf 1035953267949748324) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295802005) (lf 8117306064141126238228) (lf 14295802005) (lf 14295802005)) (lf 140753327947952)) (node (node (lf 10134659219) (lf 1116999920575774750) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 8265006138411358617658) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043788) (lf 8781713137456840015942) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 2072701)) (node (node (lf 120957017735316) (lf 900815592314437678) (lf 120957017735316) (lf 120957017735316)) (node (lf 8657575969) (lf 127553281785876) (lf 8657575969) (lf 8657575969)) (lf 59930430971973) (lf 3318163)) (node (node (lf 99517413531813) (lf 1008911878976176192) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 130856648556636) (lf 1925315) (lf 1925315)) (lf 16712016103) (lf 3457353))) (node (node (node (lf 1597603) (lf 810731505138958360) (lf 1597603) (lf 1597603)) (node (lf 1071961176664227982) (lf 1144050654123114616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 8560027928508030550048) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121131061)) (node (node (lf 1237015) (lf 954855489308098600) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (lf 105785658228184424664186958) (lf 1139548161054703836)) (node (node (lf 122606218076303) (lf 1144021519413788718) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 1310752) (lf 1630403) (lf 1630403)) (lf 134706081112293) (lf 3326229)) (node (node (lf 6912598055) (lf 1008916277022687304) (lf 6912598055) (lf 6912598055)) (node (lf 14832738501) (lf 87970325725196) (lf 14832738501) (lf 14832738501)) (lf 16040943843) (lf 3473751))) (node (node (node (lf 4764917767) (lf 1035935126880305176) (lf 4764917767) (lf 4764917767)) (node (lf 12953460911) (lf 8486511172588747358248) (lf 12953460911) (lf 12953460911)) (node (lf 16711852185) (lf 107763145932836) (lf 16711852185) (lf 16711852185)) (lf 16443416757)) (node (node (lf 10330428900450345598996) (lf 783720902490964012) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857197) (lf 96766418878476) (lf 3959857197) (lf 3959857197)) (lf 1843297) (lf 1148555359906676926)) (node (node (lf 4362346521) (lf 1035935128759353396) (lf 4362346521) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 1441840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892455) (lf 3375401)) (node (node (lf 128104447402149) (lf 1026937272601968724) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165199) (lf 8117450174931155845132) (lf 13893165199) (lf 13893165199)) (lf 15906480301) (lf 3391845))) (node (node (node (lf 783713206178758790) (lf 878304192522305566) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098979476296204436) (lf 8412616112101741101100) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967087323) (lf 127556637229126) (lf 14967087323) (lf 14967087323)) (lf 2056315)) (node (node (lf 12550660251) (lf 1026915282369413164) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 108861181181966) (lf 8523341883) (lf 8523341883)) (lf 15101304993) (lf 141304359002337)) (node (node (lf 6644080675) (lf 1008913531397734458) (lf 6644080675) (lf 6644080675)) (node (lf 127556839325892) (lf 140749300564016) (lf 127556839325892) (lf 127556839325892)) (lf 1071984270166769830) (lf 3522871)) (node (node (lf 59926672416781) (lf 1117010364661170262) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 7231916388498450808846) (lf 1744981) (lf 1744981)) (lf 9372022478413690945710) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 3277185) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 1135032459752079460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9003002017000365523092) (lf 8117450179329202356244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1666398940121808978)) (node (node (lf 46732801155093) (lf 774711504212951080) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543145) (lf 8265042170506912530496) (lf 4362543145) (lf 4362543145)) (lf 16980353243) (lf 8658067549)) (node (node (lf 1302559) (lf 963865987097739310) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 87971265249306) (lf 106115288670369) (lf 106115288670369)) (lf 59930162274341) (lf 3514795)) (node (node (lf 125905424130181) (lf 1035933476740448320) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478226382986) (lf 130856782774366) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 15638241481) (lf 3211601))) (node (node (node (lf 2483134469) (lf 864774700667502616) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 9297870665461944008728) (lf 3288719405) (lf 3288719405)) (node (lf 14430150809) (lf 130852622024736) (lf 14430150809) (lf 14430150809)) (lf 7852564565)) (node (node (lf 10268893331) (lf 1008898684836642856) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405299277976) (lf 9372062992111659581512) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140202833862871) (lf 70927023726655)) (node (node (lf 8191075032088930599054) (lf 878307492533633076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55531042054213) (lf 122056528871456) (lf 55531042054213) (lf 55531042054213)) (lf 134705812644005) (lf 3473689)) (node (node (lf 15503532199) (lf 1035937874786959432) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 6493992581253686394892) (lf 14832738445) (lf 14832738445)) (lf 13429788191944845590604) (lf 3195229))) (node (node (node (lf 13355901063) (lf 1135014318682636312) (lf 13355901063) (lf 13355901063)) (node (lf 12953460905) (lf 8486529186987256873000) (lf 12953460905) (lf 12953460905)) (node (lf 16711753881) (lf 8707655926492527198244) (lf 16711753881) (lf 16711753881)) (lf 1693423836756607080)) (node (node (lf 1261038684137005078) (lf 837764098019508268) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389140533) (lf 122055186694156) (lf 8389140533) (lf 8389140533)) (lf 8657838175) (lf 70927023841345)) (node (node (lf 10805829785) (lf 1135014320561684532) (lf 10805829785) (lf 10805829785)) (node (lf 8486430125394151096454) (lf 1818718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13208364209916567371814) (lf 3522857)) (node (node (lf 128105521225897) (lf 1117009265149542484) (lf 128105521225897) (lf 128105521225897)) (node (lf 794703) (lf 8707908114877520871436) (lf 794703) (lf 794703)) (lf 1957999) (lf 3408231))) (node (node (node (lf 7600842271574514024582) (lf 900827138461597726) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 516135) (lf 9298276000423524368428) (lf 516135) (lf 516135)) (node (lf 14967070931) (lf 8781532981377116962864) (lf 14967070931) (lf 14967070931)) (lf 8523833435)) (node (node (lf 10805797013) (lf 1116987274916986924) (lf 10805797013) (lf 10805797013)) (node (lf 12953575611) (lf 129751902421006) (lf 12953575611) (lf 12953575611)) (lf 1859683) (lf 17249067233)) (node (node (lf 1351717) (lf 1116994971498381370) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 127556503011396) (lf 745551) (lf 745551)) (lf 57731273498697) (lf 3375425)) (node (node (lf 7315234829) (lf 1144031962425442390) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879364) (lf 8707655914397899292686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17248936169) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 711652313336627224) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 1117019160754192486) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540282755446358038) (lf 8560280123490093989908) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 2056419)) (node (node (lf 14295408787) (lf 810740301231980584) (lf 14295408787) (lf 14295408787)) (node (lf 8120639529) (lf 9298167925027583557696) (lf 8120639529) (lf 8120639529)) (lf 16980353237) (lf 139105067180253)) (node (node (lf 86441664369572614550765582) (lf 1026927929101942830) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1153027620231119008) (lf 107762474844186) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 107598678058756990325784612) (lf 3195149)) (node (node (lf 8412526040113757855906) (lf 1135012668542779456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 893005) (lf 130857722298476) (lf 893005) (lf 893005)) (lf 16712016041) (lf 3375445))) (node (node (node (lf 4630814725) (lf 954870333587488792) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605737) (lf 9298023791147809767454) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868617) (lf 8707655924293503942688) (lf 16711868617) (lf 16711868617)) (lf 16712114405)) (node (node (lf 10671546515) (lf 1035920282600914984) (lf 10671546515) (lf 10671546515)) (node (lf 12752216218) (lf 9372081019704308629600) (lf 12752216218) (lf 12752216218)) (lf 140202699612319) (lf 14093889002892771967038)) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 1343524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307497435301) (lf 3195163)) (node (node (lf 1384489) (lf 1135017066589290568) (lf 1384489) (lf 1384489)) (node (lf 778319) (lf 96766418878476) (lf 778319) (lf 778319)) (lf 110016824868412175078228012) (lf 3162463))) (node (node (node (lf 221195) (lf 878294296917508126) (lf 221195) (lf 221195)) (node (lf 3557072917) (lf 7084360466799689891884) (lf 3557072917) (lf 3557072917)) (node (lf 1117010369560772760) (lf 8560280132286187012132) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 1693423836756508728)) (node (node (lf 10805780629) (lf 900814492802809900) (lf 10805780629) (lf 10805780629)) (node (lf 1423205656265392172) (lf 140746884644876) (lf 1423205656265392172) (lf 1423205656265392172)) (lf 70925010313249) (lf 70926889590881)) (node (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 2097280) (lf 57729259987013) (lf 57729259987013)) (lf 131407277777095) (lf 3473717)) (node (node (lf 1044936279962468516) (lf 1144030862913814612) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839167571) (lf 8560009904213916385294) (lf 5839167571) (lf 5839167571)) (lf 13503584176538449985582) (lf 3178861))) (node (node (node (lf 3288604687) (lf 963877533244899358) (lf 3288604687) (lf 3288604687)) (node (lf 1564857) (lf 7084387492795500675124) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 8560280149878373056580) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 14832328853) (lf 1144008872681259052) (lf 14832328853) (lf 14832328853)) (node (lf 12819325103) (lf 87970862596116) (lf 12819325103) (lf 12819325103)) (lf 15772475619) (lf 141304224751809)) (node (node (lf 55528894308389) (lf 1144016569262653498) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679555) (lf 122059079008326) (lf 1679555) (lf 1679555)) (lf 57731273269289) (lf 3178821)) (node (node (lf 130303739076749) (lf 1035951068926492768) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509764628) (lf 8707745986390446866446) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 15906709681) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 774702708119928856) (lf 1335435) (lf 1335435)) (node (lf 1071961176731410598) (lf 1144040758518464614) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134471) (lf 8560172040397571784730) (lf 14430134471) (lf 14430134471)) (lf 2007157)) (node (node (lf 117110136316053) (lf 864783496760524840) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 9150593976835685220424) (lf 12416622745) (lf 12416622745)) (lf 53332690001951) (lf 9445872513900345131228)) (node (node (lf 122606352326807) (lf 1116999921649516590) (lf 122606352326807) (lf 122606352326807)) (node (lf 1597507) (lf 129752707727386) (lf 1597507) (lf 1597507)) (lf 128108474425541) (lf 3326221)) (node (node (lf 8412526040113757855876) (lf 954873081494143048) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5167947789) (lf 7231763265011608305676) (lf 5167947789) (lf 5167947789)) (lf 7449976939) (lf 3539285))) (node (node (node (lf 11074183301) (lf 1008913529116033048) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 8486403086197690269736) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950549) (lf 8117459193125526880288) (lf 16711950549) (lf 16711950549)) (lf 16980549845)) (node (node (lf 7895918115861830975622) (lf 1134999474403246120) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 137451705688218) (lf 84671790792716) (lf 137451705688218) (lf 137451705688218)) (lf 9371954918371161194654) (lf 1153061709118554334)) (node (node (lf 53328528793625) (lf 1008913530995081268) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 120957285662756) (lf 1630279) (lf 1630279)) (lf 8707908163813707907236) (lf 3359007)) (node (node (lf 10920940892388331929636) (lf 963886877818667092) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 7231916387398939181068) (lf 7449731143) (lf 7449731143)) (lf 15906676941) (lf 3375457))) (node (node (node (lf 9887797121270128132100) (lf 878297595452440606) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025301) (lf 7379562415175108132908) (lf 134702591025301) (lf 134702591025301)) (node (lf 6376104027) (lf 108864805060676) (lf 6376104027) (lf 6376104027)) (lf 17249018089)) (node (node (lf 1269787) (lf 963864887586111532) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 90169483231246) (lf 4362592287) (lf 4362592287)) (lf 17248821471) (lf 14167680482238421467232)) (node (node (lf 15101075617) (lf 954870335869190202) (lf 15101075617) (lf 15101075617)) (node (lf 13490512069) (lf 122057602613296) (lf 13490512069) (lf 13490512069)) (lf 131407143297191) (lf 3408183)) (node (node (lf 3288703013) (lf 1026938372113596502) (lf 3288703013) (lf 3288703013)) (node (lf 14295916691) (lf 8707601871202370748430) (lf 14295916691) (lf 14295916691)) (lf 17114718415) (lf 3309933))) (node (node (node (lf 270349) (lf 1026927928028200990) (lf 270349) (lf 270349)) (node (lf 1564823) (lf 9298023803242437673012) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 8707854103567829532742) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699)) (node (node (lf 14832377997) (lf 837765197531136046) (lf 14832377997) (lf 14832377997)) (node (lf 17114325167) (lf 107762072190996) (lf 17114325167) (lf 17114325167)) (lf 1876069) (lf 17249018049)) (node (node (lf 88255274414894044227608580) (lf 954868683447631936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1794255) (lf 140750776959046) (lf 1794255) (lf 1794255)) (lf 66527500509225) (lf 3293509)) (node (node (lf 129754184654988) (lf 1135030260728823904) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832804037) (lf 9445624756539425865742) (lf 14832804037) (lf 14832804037)) (lf 1153052362330144944) (lf 3539321))))) (node (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 61026184060943) (lf 1035953271707844708) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416725) (lf 8560027921910960783380) (lf 16443416725) (lf 16443416725)) (lf 958563)) (node (node (lf 10403094675) (lf 1134993976845107230) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 9298023806540972556346) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441812044) (lf 9445795924111591833670) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 70926889607261)) (node (node (lf 120957017735308) (lf 900827139535339566) (lf 120957017735308) (lf 120957017735308)) (node (lf 96718788228421268019740704) (lf 129752305074196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 59930430971941) (lf 3416479)) (node (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 140752253354076) (lf 1925339) (lf 1925339)) (lf 15638257865) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 878300893584719896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1144050657881211000) (lf 1450033) (lf 1450033)) (node (lf 15101255893) (lf 8707601881097975398432) (lf 15101255893) (lf 15101255893)) (lf 8389566565)) (node (node (lf 2080579607) (lf 954870334661230632) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 9371972920119112007752) (lf 12416524441) (lf 12416524441)) (lf 105784551419033653416149022) (lf 1153060609204256988)) (node (node (lf 122606218043535) (lf 837768496066019380) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 96767761055776) (lf 1728707) (lf 1728707)) (lf 130307766132933) (lf 3375385)) (node (node (lf 11342766243) (lf 1008916280780783688) (lf 11342766243) (lf 11342766243)) (node (lf 15906480325) (lf 6493974566855176880140) (lf 15906480325) (lf 15906480325)) (lf 16846282987) (lf 3490135))) (node (node (node (lf 10134610055) (lf 1116976279800709144) (lf 10134610055) (lf 10134610055)) (node (lf 106114751766697) (lf 9150593959243499175976) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950537) (lf 7231916400593078714404) (lf 16711950537) (lf 16711950537)) (lf 9298276040562678857908)) (node (node (lf 1261025489527685140) (lf 878297596391964716) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8389091381) (lf 107761535320076) (lf 8389091381) (lf 8389091381)) (lf 6510338141) (lf 2105473)) (node (node (lf 6509830169) (lf 1116991672963498036) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 1605700) (lf 127008023060679) (lf 127008023060679)) (lf 57731273482311) (lf 3424553)) (node (node (lf 101716705222821) (lf 1026937276360065108) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040845519) (lf 8560172032700990390284) (lf 16040845519) (lf 16040845519)) (lf 139104127590573) (lf 3457381))) (node (node (node (lf 927828394254614662) (lf 864777999202385950) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152566636692) (lf 8486403088396713525292) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832853203) (lf 129755660517446) (lf 14832853203) (lf 14832853203)) (lf 8523849851)) (node (node (lf 14698143899) (lf 1026927928967725100) (lf 14698143899) (lf 14698143899)) (node (lf 4228243487) (lf 120955809267726) (lf 4228243487) (lf 4228243487)) (lf 141302345474209) (lf 141304359002305)) (node (node (lf 11208532131) (lf 1026927929907249210) (lf 11208532131) (lf 11208532131)) (node (lf 647245) (lf 108864805060676) (lf 647245) (lf 647245)) (lf 1071983720075411622) (lf 3277117)) (node (node (lf 3020201997) (lf 1117010368419266646) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 7305703364793423233038) (lf 46734814781461) (lf 46734814781461)) (lf 16040960233) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3309953) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 1135032463510175844) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 8560172037099036901396) (lf 1761367) (lf 1761367)) (lf 2056437)) (node (node (lf 10182836929063844724740) (lf 878296496611885096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543129) (lf 9298059838636526469184) (lf 4362543129) (lf 4362543129)) (lf 139103322218709) (lf 8389501021)) (node (node (lf 52229017165851) (lf 963877534318641198) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197695649) (lf 90170288537626) (lf 141300197695649) (lf 141300197695649)) (lf 107598678076773038304280644) (lf 3547567)) (node (node (lf 99517413499013) (lf 1035935129564659776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 140752387571806) (lf 1679437) (lf 1679437)) (lf 15638241449) (lf 3244369))) (node (node (node (lf 4630618117) (lf 878307490654584856) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 9150395792063801491480) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255881) (lf 7231916398394055458848) (lf 15101255881) (lf 15101255881)) (lf 7852564533)) (node (node (lf 10671562903) (lf 1008913530189774888) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 9372081006510169096264) (lf 1531963) (lf 1531963)) (lf 123710025162911) (lf 70927023595583)) (node (node (lf 8191210140627843104918) (lf 900818890849321012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 127554087092256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108474179749) (lf 3490073)) (node (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 7231862344203410636812) (lf 15906480269) (lf 15906480269)) (lf 13429788191944845590572) (lf 3277149))) (node (node (node (lf 13356032135) (lf 1143997877564981272) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912544936) (lf 9150611973642008690728) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253227720) (lf 8117450188125295378468) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 13872528070710125199416)) (node (node (lf 1261038684137005076) (lf 878304193461829676) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8389140525) (lf 127552744914956) (lf 8389140525) (lf 8389140525)) (lf 6510338081) (lf 70927023808609)) (node (node (lf 12953329823) (lf 1144013270727770164) (lf 12953329823) (lf 12953329823)) (node (lf 8486466157489704943750) (lf 1900648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13208337187768711561254) (lf 3440943)) (node (node (lf 828759099802173604) (lf 1117009268907638868) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 794697) (lf 8781695091172493295628) (lf 794697) (lf 794697)) (lf 69826438291503) (lf 3457383))) (node (node (node (lf 2214715405) (lf 954849991749959710) (lf 2214715405) (lf 2214715405)) (node (lf 516119) (lf 9372062976718496792620) (lf 516119) (lf 516119)) (node (lf 16846151899) (lf 8560181059691454447664) (lf 16846151899) (lf 16846151899)) (lf 8523833403)) (node (node (lf 10805797005) (lf 1116999921515298860) (lf 10805797005) (lf 10805797005)) (node (lf 12953575599) (lf 130851414065166) (lf 12953575599) (lf 12953575599)) (lf 6913040483) (lf 17249067201)) (node (node (lf 29140078370853) (lf 1116999922454822970) (lf 29140078370853) (lf 29140078370853)) (node (lf 876623) (lf 129755526299716) (lf 876623) (lf 876623)) (lf 57731273498665) (lf 3440961)) (node (node (lf 97318390243469) (lf 1144031966183538774) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544200348022960848916) (lf 7305793436785970806798) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16040927409) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 878288798956634136) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 1117019164512288870) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540278906820018198) (lf 8560289130689348747284) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2056403)) (node (node (lf 117110136283283) (lf 878300894658461736) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639513) (lf 9371954901322555981888) (lf 8120639513) (lf 8120639513)) (lf 9298167940976811344076) (lf 141304224719085)) (node (node (lf 88521357615247) (lf 1035923581135798318) (lf 88521357615247) (lf 88521357615247)) (node (lf 1153027620231053472) (lf 108861986488346) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 107598678076771388835266596) (lf 3244301)) (node (node (lf 8412490009117514285188) (lf 1135014321366990912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 630797) (lf 140753327095916) (lf 630797) (lf 630797)) (lf 15638012073) (lf 3391829))) (node (node (node (lf 10000375941) (lf 963853892469833752) (lf 10000375941) (lf 10000375941)) (node (lf 3288703017) (lf 9371846796239801221150) (lf 3288703017) (lf 3288703017)) (node (lf 14430052505) (lf 7305793446681575456800) (lf 14430052505) (lf 14430052505)) (lf 16712114389)) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 16778772667) (lf 9150621013826612281444) (lf 16778772667) (lf 16778772667)) (lf 140202699579551) (lf 141304358887647)) (node (node (lf 1318945) (lf 963869285632622644) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 96768029491236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 134705543946405) (lf 3244315)) (node (node (lf 57727649128485) (lf 1135017070347386952) (lf 57727649128485) (lf 57727649128485)) (node (lf 909391) (lf 107761535320076) (lf 909391) (lf 909391)) (lf 13429788191944442740780) (lf 3277151))) (node (node (node (lf 1155211) (lf 774706006654812190) (lf 1155211) (lf 1155211)) (node (lf 11363716797751741415444) (lf 9297969755648862617644) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1117015867253129368) (lf 107763951239216) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17249018101)) (node (node (lf 12416393365) (lf 900827139401121836) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 81373390077966) (lf 1564735) (lf 1564735)) (lf 8657838113) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 900822189384204346) (lf 123708011454623) (lf 123708011454623)) (node (lf 7047028807) (lf 107763951239216) (lf 7047028807) (lf 7047028807)) (lf 128108608413863) (lf 3506485)) (node (node (lf 1044936280432255142) (lf 1144030866671910996) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6107603027) (lf 6493992582353198022670) (lf 6107603027) (lf 6107603027)) (lf 13503584176538181550126) (lf 3195245))) (node (node (node (lf 270351) (lf 1008893187278503966) (lf 270351) (lf 270351)) (node (lf 1515687) (lf 8264979113515059462196) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 8560289157077627813956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 14832328845) (lf 1144021519279570988) (lf 14832328845) (lf 14832328845)) (node (lf 12819325087) (lf 90169885884436) (lf 12819325087) (lf 12819325087)) (lf 15504007331) (lf 17249050849)) (node (node (lf 55528894341157) (lf 1144021520219095098) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794253) (lf 127556637229126) (lf 1794253) (lf 1794253)) (lf 66527500738633) (lf 3195205)) (node (node (lf 96768634421388) (lf 1035951072684589152) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832804051) (lf 8781532962685419290638) (lf 14832804051) (lf 14832804051)) (lf 17248919729) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 1071953480082833550) (lf 1144040762276560998) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967038151) (lf 90170691190816) (lf 14967038151) (lf 14967038151)) (lf 8389599349)) (node (node (lf 14295670933) (lf 878307491728326696) (lf 14295670933) (lf 14295670933)) (node (lf 16711622837) (lf 9298167929425630068808) (lf 16711622837) (lf 16711622837)) (lf 69825498701855) (lf 1153060609606975724)) (node (node (lf 105014166282383) (lf 1135002772938129454) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 130852219371546) (lf 565315) (lf 565315)) (lf 130307497681093) (lf 3195157)) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 7315628109) (lf 7305550241306580729868) (lf 7315628109) (lf 7315628109)) (lf 16040960235) (lf 3359063))) (node (node (node (lf 13221666949) (lf 1026904287253135384) (lf 13221666949) (lf 13221666949)) (node (lf 11879702701) (lf 9150485872852442087464) (lf 11879702701) (lf 11879702701)) (node (lf 15101239449) (lf 8707755003485306273824) (lf 15101239449) (lf 15101239449)) (lf 16980549813)) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 4362559541) (lf 87970325725196) (lf 4362559541) (lf 4362559541)) (lf 9371954918371161129118) (lf 1153061709118554302)) (node (node (lf 4362346527) (lf 1026919680415924276) (lf 4362346527) (lf 4362346527)) (node (lf 56630687899719) (lf 122056797306916) (lf 56630687899719) (lf 56630687899719)) (lf 9003056068993060733092) (lf 3440927)) (node (node (lf 10920940896786378440740) (lf 963886881576763476) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449862223) (lf 7305703363693911605260) (lf 7449862223) (lf 7449862223)) (lf 15906676909) (lf 3490145))) (node (node (node (lf 918828891447050372) (lf 810734803673841694) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101167217803412) (lf 9150449846254446313516) (lf 101167217803412) (lf 101167217803412)) (node (lf 6241869907) (lf 127556503011396) (lf 6241869907) (lf 6241869907)) (lf 17249018041)) (node (node (lf 10404368998033136959498) (lf 963877534184423468) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8523358271) (lf 1163278) (lf 8523358271) (lf 8523358271)) (lf 15101321377) (lf 14167680482238152835136)) (node (node (lf 123708011454617) (lf 963872584167505978) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595147973) (lf 127555160834096) (lf 128106595147973) (lf 128106595147973)) (lf 1071984270166999238) (lf 3424567)) (node (node (lf 59926672416805) (lf 1026938375871692886) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 96766553096206) (lf 14430134419) (lf 14430134419)) (lf 17114718383) (lf 3342701))) (node (node (node (lf 401421) (lf 1035914785042776094) (lf 401421) (lf 401421)) (node (lf 1368215) (lf 9371846808334429126708) (lf 1368215) (lf 1368215)) (node (lf 105181121531399715726983244) (lf 8781641079862801956934) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16846250171)) (node (node (lf 14832279693) (lf 878304193596047406) (lf 14832279693) (lf 14832279693)) (node (lf 17114325151) (lf 108861583835156) (lf 17114325151) (lf 17114325151)) (lf 57731139264581) (lf 17248821441)) (node (node (lf 95119098552483) (lf 954870336271843392) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925327) (lf 122060555403356) (lf 1925327) (lf 1925327)) (lf 13282196222757368004680) (lf 3342661)) (node (node (lf 129753983254668) (lf 1135030264486920288) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443482325) (lf 8560289127390813863950) (lf 16443482325) (lf 16443482325)) (lf 130857723297968) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26973 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3444456805b003a004c15286630c1e187431a86330c6e22c445e88a50d96230417986c10d7e0af424c85df0bb2226445a81b30cd613bc14080a5084222a41ea8ca11931344621883810026007c223834b114210f40058379066a2032687c1b10bb61592686c72b0fee1dba685c6330cc5342665d86c096672ccc03e8ad29a0f232459a4d05852607040668d038e921f9c396411d8036004c210811d017934064ec89f5067e269265dc3890702016c02c801f003a004c00584bb1976054c0954cff80e62b6a586c05b00b2211c4418139165a2b6c0888b0c99fb016c02c8ad716060444579421185fa1b0c108828099f70de4005801f066e27044f8893b134a0cb40ba8b3899bb2d641a98b5691cb19c435046df83660a020fdc22103f623942f786de921b1c34397490586a62ce2472c38106f2007c009800b1236162c2c28593066e0d3448b890500b2015c6698cd9067e243421883cf12211b7e11085690dbe23944d8858d0b0e337450a4cf5944233444b64cdd941222e40d0822700b6016466e824b13220a3467a8847028a07043a287490e221c2c3e5872d191203342e780a5014e02a4512888313ca0bfc67cc4b7026933d621b844919b5337650488b9003a002c0cb8cdd11d9336e4fc83890702264465f86d919e923961c0801306a223941958cdb0b020d344064cdb91ca0cac504832d19b6273267aca210ce21af435f82ff0975336e1a88381003e004c40683cf0696109c4fc48e586a20e041bc801f0026002c66d834d0b02239266dc35106f2007c0058cdb0b0228545a38cf5066933de33e861a99eb0f3c5a489f9067e109c4f24cdb86a20de400f800b11cb0cdc5a346df87020de400f80130016162c2c28593066e0d3436f88a1101b2d1c381c35316911b7e00983810442164c2c2834d06f2002c00f858b066e089c2b481a119b62d1c5a4839107660d4c4d689a910620a4c0e087450e921c4438587cb0e5a32242e786df134a239426b842b019a02a44d046df898a10c41e889a10f2202a438180cd101a051436f48e58016004c2c98cdb06f2007c2c58337168e0e042c2834d16920d4c32c8451134a2394266841b1699336e2c98585003e162c32c8389003610e4222844b07c6336c4724ce38ce21a7a66dc01307020d341bc800b003e0cdc66d48e5803e0e2c00e85850b1613ec2c989a511ca25e41258ce291cb1b6436989b5137219c430d48c9919205c40b7893e919323940ba88c899e726240b888d099e322f444e86d9115933be41d884b0db220b2674cb570a1a2d82672cc5b03d62ed2110c05900ae339403f822099cb016402b8ae119ab01cc56241fb99aa173467485e70bb6177c1c4838100b2015c6728a2519de07ec21b844913ca12e467889f899df22e44238293142a068c2b4805900ae07ec2c68a0919121f2c388874519ea0704110c079157107ee50a88b907020de402b801f0026002c4d8834d0b320f3c67789f9066a14bc21381fb13ca23b419f823704422efa672c38106f2007c009800b0b16164c19b834d19e633bc6724cf580fe0702672c0570b26162c2b48ce3135222844d6883103f613bc0d1829302da153467281be99e7004c1c0834d06f2002c00f83370712016402b8439089612e467789b913422694678c49b159a01cc5744cef80b2015c6698cd900e601fc676c35317c933ae19f8b6699d317bc66a4ce7838233963e588070e89335602c821f19ce335400e800b047e16142c088b919ca23b2673c059043e0074005823f19c622e44d888ed0b1a3396504819719b9338e00e800b0b16164c4d481971142235466ec1711669335602c821f0702004c1a8834d19ba3352670c8070f3d337e33886be99bb015c11f85f50b1623b466d852f04422b0a66dc05900ae334c66c805900e60d4c5f04cd980e62b9266ac01307020d441a682270ad20de400f801d0016166419b823f048a17d40cb8cd519ae23a266ac00b003a065c1a88379003e0cdc66a888d19af015c1108cd299ab0de41a8800b003e0cdc02b81a319a6088447288d109de0a340e087450e221f2c2a7833f11ba10c41e788e08443088459a4cd3958e0d4c564422183d62d4210fc21f04f60882391c7e30e451a9e353860f0d45334633b82ba999f18f4352454385b60c1c1398c9d0ed914f60d784f70ac10c6e29e86110a850c5e18d8275062d333613a827b03a9332e32085388de31bc417986c08fa7107c1a547058e0a1f4a664c05703ea0ebc01c805e998f1f643bcc7ef0ef1331615081d7198709ec1894c9180763242105c20b04e61d3c3fb875e869b0c941a64cc180ae00ec1d4805e997f28944fc86d3132132f615082a702c107660f7805e83a7074c13b81d8997702bc05684bb0712009a65cc05900d132de2b8857d116932d60d88cb389e61582658c8a10ae626b2657c4830e331c64656c7e30f5d32ae18f839b0a1a00d41984ca98b3e0e32653c035063e0cc40bd8ca58efa1d0e3dc8742994711c41c64ca18c1a1e8464fc8030fd51e063ff8780993b201c3ad46e585fe19c437247338ffe1cca38dc7dd0f721c6a64dc5070b611efe3e087be99330f5420a46e589621b943604c97835a0a0264ac2f9192719f415c418d879601b20c0c181031a009a648c3a9066d323e16e8143060d32362f18c8b8362159a644c4ef0a9928be142828f145d) (q (ReplayFast.packedGroup 6 0xf54318808d0152032c39387290e221c1c3cf8797193213241f8487b8256110422382ab0cb60a9413b88b104a222e40fd895710f53446650872892af00740058d2109e60d7468c487b881e006c0058251014609e413a801d033221ec68e89570bb209dc13a86bf0c2a15824abc3890702016c02c84b9026a255c36989c11a2221da4abc9d51a22222a43dc01b00160944051897d105a2624437c08d02ea2bda095c2ab054a09dc13a82511172103c45881fb0702007c00e801300160d2c095843d10de02a44ab886b10f6263469081991a46262243dc3810026007c1a5827904ee09d41c4805b00b2345425c813510f634844fa86d314393486279856290f7094400e800b033221ec2bd8a110da627c243dc05b00b22bac58d8b89168204440ba887a9a2b09dc13a828700b633644fa81490db2033450c87270ce21c4415e86bf0eb625a42ef82d919e2245a66cc5d90ac9255e02d8979134a1b6436989b5137219c415e82bf12ad21be20783810026007c1a5882d19de20ec41886d3109e19c435f85d9108621ae2ba833f16ed04ae45c840f0702004c00f834b00160aac15288b104a207ec1bc801b0146114419a886b105a20c4095886f10293286401875290df016c02b886f09ca0422437c05900ae334c09f8cd906ae2cba095c27904ea016c02c812b09be04d2435c00b06f2007c19a840f0702004c1a58275050e02a4435897d1212276406687270e221d6c13982df05b20b744ea895b10de12c457ec67d0d81276613c827500b6016409b813b025621ba484c1a303422724687890890d7103c1c08013003e0d2c143808d1a2e21aa4dec7110eb609ca435c0a904f209d402d805901962b5c57987270e221e7c64c8499022204d443548b983f60e041bc801f0036004c00589d90cc60aac14f88b9087a10c422380a3066a26f449b883706962684493c08d1a2d22e60fd89d90cc60a7c15288b9086a2bf245cc1fb13b2198c493829f054a22c445c842b15fb328449b47478ede1fdc3a348b98cc60a7c155827904ea0de402d8059003e006c00580a308a20cd445c893b138220ec4d2808d014e2c1457e8d1510ed22e633182ab08a20a7c152827904ea016c02c8d21117224ac41286d3014e253c67c885e9173002c1bc801f066a006c331829f0556028c152827904ea016c02c88b912fa20b44bc808d014e349c4334d159a2a04d245cc00b06f2007c19a801b0cc60a7c15580a304f209d402d80590da634ac05388b910de33e44ea4d2b8da60aac13a805b109e19c415e82bf105134a640387ca9173016c02c80a7011a22e44dc888b1a4f04d45828afd1a2b107c68a48b98ce21afc36084b710d622e42ec887e9a43006c00580a307120de402d805919de125c0538cfb1a3e02346908995110e1b4c09a84b71451347e4e886d912f933ee4a586d91255276645881fb07120de431a86330c6e18e44ec8933126e24fc4a58435086224bc49d84970af611f45c049d9803a18e40058635033218dc31988b103f60e241bc801b13b210d42188439092e028c67d8d1f1a4b27144ce8d2382ea15ec5a04d1f9a3e05d441f8a0d011a348623e8b009a3f26b441f884b106211f42bd8c549a37213c365884a8dbf007400986bf0d82177c2ec84210dbd276600e8639001618d40cc86370c66183c45881fb07120de44de89dd13d205d468d89d9092e1b64365847d130227b462a82f30ade1afc2ec89e09a3718d44ee81750c6e26f400e86390016066400d844b014620dc4d6c08d15ed249e45882a5124e26b42158ca0935b22c449382a504ea016c4d689bd12fa10c44e086d90da627444ea8671057a0afc4ad4927853e0aac152828304ea016c412892b126e10c449d86d90da605244a5894f019a19c439382bd0d7e1c4449385df0eb60b6447c8cf1834209ca4d6c2a5135a32864c082bf1a3526b60fd88b1135a328468f808d0036002c14f82ab0146196c1528379003e007421a833519e225e4582857b131213cc68cc53f0a7216fc0c94cf18016004c1558435086207ec45889ad1942347c046801b053e028c13c827704ea0e0402d8059003e33c430a85630ac21f4c09a8d210bb23462690ccfd10ed346636c86d31a4219dc51449ad9942006c005829f0556028c13c827500b601644d681351a3133c613a805b057a10c46788d21057e258a690c6d3057e25d2678c27519e1347e15582a504ea20b442188370862347641d8cef0da6213c3388cf18bb21afa650c01b00160a7c15580a3054a09d402d8ca1057e33c468dc27500b6257c15e867d0cee27b436689e89a33210c43f8d11811a33f24d6c01b00160a7c15580a306f2007c688884313c2023421a841f066a26b468bcb0515fa34561aa8afe9a23006c005829f0556028c152827500b6328415f8d1119e310c4678882919de19dc15e4cf1811a33c2688c27904ea0e241c0805b00b2257c15e867d0972130c26f812a99e309d402d8435086222e44d289570da60af433e89b899430aac1528981105a10d40468979117315d458248b183f6016c45c8d11115a22c444e8cf10da618cc46086630ce209d414182ab053e1b0435f82bd1032225424c85df0bb222640a48891116a0b640d28ca1115210ac25b88a510a6023405380c91a2709cc64e8726994302a413987630e1a1e9c64c8419114a0cfc22088a09163) (ReplayFast.packedGroup 6 0x33d611b8b3699df27e402d80570036002c08480a308520f3c4d84cbb8b860b1447649b5829e32fc45cc2ff13691e964a3805b02ba264415f82cd19e90af602d8057057a042415e811d0f4a0e241bc801d001630ac27284970c7e098c1338299197e19c445c869e9857016c02b8100857b047415e89b10f4a2734458808b0132211c1498cbb08f203ec615842f0926279451083d5015218a41f8879719b31c1c39480ca98570e241bc805b092e18fc668896d1856264465f86710d3e170c16088ec985727e41c4838105320c5417982f1144a12fc441849f027a30aa65dc8b1023a0af44d887a503f62c3465d8cd9029e33ba67cc63f0d4133be6778a210d1a2d2a677c88313f20e241c0863f0d4219c451284bf093e2d3266cc9f9132232fc36c8a210c7e239265dc1370132211c149808b139a0de402d801f001610bc0a8815d13ca220c4c883d50152033c39387110f3e326420b84a3067a28941b28c95067625b432182c311ca2882586c05b00ae041a3b8c70f0ee10af608e81fb11621e945868847053a002c1bc801f06a20cd44e682bd1412190c62ac09904c52c365a780bf06a2115422c800b06f2007c19a89cd057a28243218575142a13cc29f8539032216ec4768b0d1441301e02d805702111cae3fb872a961b02fc02d805900ae301c08384db161a02ec0964c0782ba0b3c4c847a58c8a1e94602c29913a3027c131487b85da0ad23d2c11d03f622c43d2842713ca10ec4d883810026007c1a5843f108e21ac50a80a90c8a264443d8a250d9a0b7c5108d0f091e246c0d0822f0d420a4c30a856304ee09cc3ad87110e4e1d1406581b9124f022c0b6826490f704740fd88b1084e279421d89b10702004c00f834b10d6285443d85d90d7e18542af487b84f633623d2c645023a22c44fc87a513ca10a421683d91362211c43d8991197e1b640a48a210ce2186c49382fd05fe246c44181a1045e029c68285750af628542798a08924f26d435f88830bb2177c0538a151236068c2ba822f1a0921ee458811d0f4a27942168847052627e4322829910f628843658a2505e61b7c33e896d136a220c053813d019a1c9c388875b13a21b0c2ef89271235274633e896d136a220c17184210502067c13949b580b6016405d8cf890f70a64322801d001626d23d2c11d13f2191445881fb003a002c3d2829910f628943658a21136b098413184010d4e22e62dd85c3032d21ee207864500b20bcc43d8847015222e435f867d12da249c48d8245043d249e149829903420b84139875b0e221c9c18a8263026e242604580c89173115c1c0801f002617641a782990c8a098c202836490f70a6432288b88f4b103c3228991197e336c2ec85df142a246c0d182db10f61e9442388b9813a098a3d2c5df12360b6c2ec8a1503460a343d289f890f70a344fc829d108e1e9605481490ea309cc3ad87110acb1c9c066411d916207ec1c0801f002622e4207811d02561d442208637087a0d2c4978663127609dc152886b1256250c36985650bb2253a3a8c1fb0256047445c88b10ea224ec3d286350cc60a944958cfb0da620c64a785bb19c51e96095893b1266103c00f801b07120f8c1c5801d127e20c4226882501521e943318275054a24ac67d86d3129e19c430d86bf0bb213ea3d2c60f0c6633ec4a586cb129e0bcc35f86c10b9a176424c89431932068c2b78c890f4a20fe3f387ce906304ac49f801f06f2002c19d893b12660e24228892f055615ec19686630c66252c24b847d18e91d460958933081e0e041bc801f0026002c223834b066a24bc43589430d0e0af449f46878c6a348413b8662857b15ec1968b6c825718e414f8662823b22e420788b103f60e041bc801f003a006c009800b04a204ac33186350c6e0cec0cc811d0896111c051834b1a4a0af441f892713510af60ba8c53135a20c208ec01d04a2002c0fd812b0cc618d40cc86370c66187430788b11172016c4848687023a274436589d505e60af4163895a823b07ec45888b90256198c30e86350c6618dc00e825100160664343890906f20e2424b801f0676183c143840f0036004c43d8a0d0d96284417986bf0d8217642ef8cbb0366028c41f82810ea2047446489a584960c6243dc3790712125c207817518a621ec22689b50d9626e41798d0890f705d414382510036002c05187511096346c23e82f30d7e31542b785d910851d46054808d04ae30143a884c90e2221ea343c3790712125c00f800b06760a1c128801b138227c44fe83d502ea314c4d2844d014620ec0468257180a301c60187510d0e13fc3f44909921233bc16689fc99df242400f837900160cec14386d91a3e28340ba8d1519de11344da8c538af60cb46294d15815202340a482571a2203224abc8030e5124261bc8389092e007c005833b04a2006c4be8985131226540ba847d189e0cb44bc844d014633bc0468c048fd31c443f4860c90f71e7c64c412b9172103c00f801b071204ac22083e3088e0aac32d82a511620a1c0fd838b07020074009887b069e255c4848cef10761b4c42786710c3613ec4ecc5bb0d3d242613a828700b602a468a89c11212276468f86d3019a275439386710e220af43ad895b05b209ca68ac0a900b60f54318808d01961c9c39487110e0e1e7c3cb8c9907e20afc26482b512c5255e4be8985105a))) (q (ReplayFast.packedGroup 6 0x170c35341038d460bcc08e86d5027a016c14a86df1096213c48f81a113d2040c39387110eb609cc1708d1a8207016c02b80cd019604dc045810293d302a405389e91172221a36fc671027a047432486df08a626b631e86a08dbf1a8c17986710d7e04f436f89ad140318f44fec69d136b17ac11046df85e60a6436f49ad80b6015c00d800b01460422351c11d0db61b3c20d813d03f623444cc85e38b8619c4351441b823a178c68a841b1297266436d8a00883704742f181fb027a19c420d8985059633e449d48e98ede1fd63fb87f4883704740fd81db00b61b6c44e841b12560b146688952919315a42b98579131a2624462c5d909e6158413d86be88370a543388389070218fc34e85a90b7633cc4c485790c42194c3f987070f8a144427684ef0c3626342ec86bf0d7a0bfc20d84ba8bc704f42f1811c90ef215c50086c913f9215e36a86cf1451213e02c8245142920ee00e80130bb2177c0d9481d8ca6181c2a645e380b6015c40e86d50d9e178c45e88c1107604222f1c81d0daa1b3c43d85e312e225d4179884e8bc7207436a86cf0bc5213e0ed8057003a002c35386710b761a8435f81970c7e17642f585e71192213c2b985791409213e62581e11761178e14a805b00ae041c0a781370bc6213c4458a29046e029c35380cd0b761cb4508870b0af205c43a481c28bc7015c02d8107026e053c084805905e620ec4258887014e0b8c06687270e221d6c139819f0346068450c891f0bc6089241dc01b001619c4350863d0c7e028a40ec87b00b222b441d8963052a2c3409b814f10ee029c17180cd0e4e1c443ad8273033e068448882ef048a086a09ec11d0c920e241bc80590036002c4a5849708a6207407d80a30c7e215c4628299062a0bcc17882ef027a20ec43b8911027223360318ada827b1b3c427888b027a2c92462c1db003a002c68a88c50db6227441689990ce222e434f88670b7604f40cb8cf3183d231668a81db003a002c456883b130a280433888b90d3e21dc2dd813b032e27c40b88c1e90af0de41c484970c7e215c68a895b11c226d45004857862e0a6418a82f3104a092c47048258d9e092c47a481d823a19244a5845306f20e2424b805b00ae20940808cd1135a053c67a86cf18de223440e88cd11ea215c14a867105e61afc05382e30b9a17642ef88e9118a068c1188063041531be02b8c6e99eb0de41c4849700ae2384637cc6f04961a6c0fe49ad9a2a256c50088b902c1256e02b801d00161b6c09888d10c7e18ec34d819903fd209608e894b00b6015c08083790712125c1c088250d521b3c68a89c11076053c43b84bf19fa023449d88318c7e27e2412c05b06f20e2424b8cd11062258c41282c1130920961bc8389092e28043388301104922c648687fa9063016c66886db104a183c338899912ea27e4162894e904b016c66881db003a002c683869b104a16ec0cb82671a31209602d8cd103b6007400589f90326209468e89f900b63344418895b116233d24adc2c5135a256a683c05b19a21a7c31f863b1a0d209641282c51051341e0ed801d0016064c6838d1d91320b1444a4d0783b6341a68cc953058a24aa4a5c11d08020ffc4a54d158d9e1b444c24a158bbe087a4a5ca151a2a27e443d8d190daa1b3c24a894a90f7016c43d494b80b6252c51482c505e6346e15a89709063076c0b78831119134664b182c51275285650a88e118de345624a81fa98df015c00e800b13f2092c6374d09838233ee3298cef8e921f9c3fc4a158daa04c44fc8a1499b3015c66d88f4942b285466c49f98532098a098c9f90261336624a8cd899b7170c0fe4cd980ae007400588f118df07dc0fe8a218b7e066250ac495049623c24fcc6cf0db6266446889b58ce2170c34f48b1929e17ac17986be857b32843f941fb826227f436b898482631b5436d8994823b016c02b88b1023a0af44a381fb026226d44fc8401020127e602d80570036002c0518100936b22c408e82bd128e07ec098838907020de402d805900ae007c00989b513f204042008497089210cc4d8834b19a601f467f49f987120de400f800b07fa125c2248334936b04740fd88b1057a251c098805b19a225b415f82c5132223b4423c24b062d04c602d84e513f204c40ac89910db2288466882bf12d904c627289f900b6211c098808d139a12544da413189ca27e402d8131136b288436586d9144a264417982b5058e25b2098c84709ca04dc143805b00ae125466889cd08a625b431889b51106029c06487290e0e1d4c12b82c502da05d44768a090b8e07fa096c12d04fa04c23d2ccd90ea5113e5978aeb00de2b3a0fdcb0d057a047445881fb06f2007c00587a513f233bc227842d086e27344d88335142a314c51086d902b22642629c63b0b7614e430a869c942b251c00e800b141206640ba8c52889f33bc08e81fb11620af43d289f907020de400f8013001627940ac8991197e336c36c8a210bb2177c3388a15069e246c1178c6f089e342434e863b19f534261bc801f001616ec67dc33b06c931be221863d13621a7419f85750bd631ba677c11d11620af43d289f9026e0e241c0884719de114c4f28cfb029e220c25d849d09a22dfa67dc9e5015227e44c88cbf19b61b642ec85df1442285448d86710c7a068c117869d1a0a16ec2b78a0899df047415e87a519dd) (q (ReplayFast.packedGroup 6 0x24ec2dd842d08860a7404e875b0d3a05b41fb81bb0c361d14279871113ea34043e5854e842307ec087811d0e1a1cbc10888ad130a1d643af481584e632743a2475f8ce21e543af47cf845e08d44888c1f11c11e562b485730af227d446289f08ebf08ec3a78c6e8eb718fc13247598422043c08e870d03f61cbc338861d0c4227644f8474f80b2067c0d181a113ea33c4488421183f60474087870d0e5e040c36d8211086e0f3c4bc42118ce2227446480d301b2088410882ff0d7e20ec140421193020e241c0805910ce12ec24e8709042217bc480806317fd1cbe68a894a8e1b056408141fb823a043c0fd887705e6040c15181590629043e081811d02b630ac02d815b00b21d3c0968433089210fc0458099021e188c3128932821f1cbc0058379003e0cd402d870d114a2284454885307aa02ac3ac87070f421fcc64c84170ca60d5458a810f16511d6602d80570f2e0fc423c81068e1b1cbc1c08013003e0d2c386885f126624bc49b80ab0afa0f5432987f10fe61c44383879f0f2e326420b83f309460cfc196894f128624fc2798c8d11f206841188c6e8e1b1d6c02d8057020e11e43ac82570ea61d5c383870d0fe61e6c32983f10afa0f544d0475980ae05b40b781750ebe0f541f887970e0e1fcc329857d11aa1d644d4475f80ae23743ac89dc8eb7015c4ce857d0ca61fcc383875304ae05b40b7817511b227143acc5bf03fd1d3e0ad84db80b6015c26d81068e1f1c3c3ac472f852a0a2c44a47098ce21af2104ccff04111a8e4ea86d112f90836401879684132eac1a98ba8820704740818209041a1a8c39786d10d921c244ca472f94521b5c4cc870980b6015c0ae81008d470474104820d02061a8c51486d71332057443d831712ea092c16488f48de322c406546a3823a0834081805b00ae006c00586d10d92265435180a30922057408346a380b20a640ae8317062a0914178891f110e018c56f420d820608342f1c49310ad151e2dd86a6841b040c10684e5023a151c44e801d00161a9c11085c30b7617d44c48cf3032e15e45a0454782061394104811d00b61b443538cd10b8625d416088f4841b040c2498b0c8413040c08e85470ce2082426f86bd09ca280400d800b13fa18fc0518c06841319c4104861d09261a82104c493041a1a8c33885e305ae0bf43a786bd093212b43848819113a22444298297083604ec10487110fe21bc432942098e7a1d6c08a8273041230b2384c6710bc61d3c35e84ad05fa0b5c10686a3052a1c2432987f10e221d6c3978815104220dc0d080ab04e51cbe33886bd095a1a8c20d872e8e9f1aec275472f852a0bf416b86a30e12194c3f887fb0e221c343ad872f04e60684480885b02760332384c2fd0de315a430185fb0b86093a2f1c20d0d4619c42f186bf0d8217342ec85df093212b43ca82970836212c44e88991122214c45a82d902760694139875f0e121cfc0318114841b1a8c33882f30de2213c2f186bf0932136c25685cd0bb21e5414b841b0f9e218c44c889110a622d417081a504e61d7c384874f00c60832431c6f1095a213c17985e309321afc2ec879508360a5c2e6884b9096245c4b489e103420b84139875b0ec61c4438687f10f4e194c64c857d139210ec658484b8ae6068c32987f10e221d6c3cf87cb04e61534305841512be0b8c439484384e6194c3ad8829900e1fc23e7c61d0d411e5640c88151042210c4148837052a06841708573015609cc3ad87630e221c343f887a70ca6182420a45478206047447882f3111a178c23c84e509b61a8c37886c30c2e19942e6884f0bb220ec3e7861f0a8e206440a8821108620a414a81a105c215cc32987f10e221d6c3e582730aa20294055833d084a20da2a3c54710a6216c43f88630f2a068417085730e22212c3e580a50836154419e84248a8f029c2a3889911fa0b9c4254547814e0a5c171884b112222d40d282730eb61d743b187110e0e1c343f887eb0f4e194c65b88a1087610bc45288a907aa18342a3841690970a5c3ca87110eb609cc0d181a1122d1e5614b801b00261e543f886530afa15cc658843b085e272405e89e107aa0fc4140808d0532250a3e7c8bd109627a467a8971110e286414a82e30ae609cc3ad87610e221c2c3f887cf103923c6081811d189623c466c88bd1096265411a8cfd19ea0a544f480cd1a0a1c9c2b485730af21c4450c8a0d0eb617645028cb5123d33f609b813b0d46221a67ac059033e068c0d08a19123e33c62ec82fd0449336608e80590dae187c44e8cd919e2089c1148a15120133c614a86530ff21c2c3a48c6f0386067c0d18cf3131a16042ec8cb299b322742b485730af226344c485d9196a093c3014c6f852a3422625c11d183e312c36b861f113a240414a81a1046231bc6844c938fce1d22637c5690ae615e44c689890bb216fc2fd4c4b917a212c4f48995123e0a540a280cd0e4e1c443ad8a04983f016411f8a14940b0b6c67848f191a21b5c478488d8206215e0ae8b0c8d47016c02c84b10259178e02d8c92883702a40538872827b015c12581fd00ae0074005824b0b7e06640fb4103823a015c00e800b027a106c08188e10d46178c0fd82f3049607f40fb83130b7e0a640cc45e391c2178c351c6df10ed040e20d813d023a1b5436786a3111a040c4128cd910ad223645e888d0dbf) (ReplayFast.packedGroup 6 0xf363c283cc8f2b1f6c65684828f0b078c63343cd86de0d9c5bc85b30fb61f8c3d783cd00fe0204595836d06ce2b2407e848316e51dde19183a9007614bc19b47398fc61ce232fc65f08ad1d662d9830f89821ec2185c30b061e0a0238dc71b0b65102e01f83a508160cd23a4c11b023e0a0239fc1a319111c2e1d1802b00ba1c6c2d844c18f721f7225ec4c106fa12f21bfc37f070e12ea384c2f915f91c1e15481d68d47016c02c864b84f209d409a45e384121e322c4c2f7056913b6179831289b70f9424b441b90522012200c8010fad0f4e17986ef06310e263b68381900e20121bcc2a90cc50896231811101bd08460ae8316841320043bb411d8e3a1dac3bf41158f6a1ffc3c541018202047411282090702084426f84e502060de400f801d0016045419a89b1044225e41e986d1049226e433887090e921b042f7863f09b50456080811d044a0e0410884df09ca040c1c4801f00361124217859707c60884121824909da10040a88137022a106c02c888313ca246c512806309462f8a20dc05b0da20b043cf4115905a219c4c0897d1332240420d82eb09460452276c249003a002c33887090bb21d2436087590c76136e0cd8ccc8803206447a4381823a136c1c0411580c6326408a873f0f450e0608e849309d50d6e124860484130474249822500160de400f8351066a040408183d304122734504832d00160de400f8351066a016402b8ac700e62b8a104c101044a002c1bc801f06a20cd41e9811d04120a5c325829106b6178c0058379003e0d4419a838100b2015c009882d12fa10cc1a5898113120cb42008589131a0cfc61b8bc300de2fba200c05900ae30e45e3806f17e50f4e2c78c5286b708440ad882c841304041088b0d044a002c1bc801f06a20cd4080838100b2015c009820912fa0d6c1a6858918a626242bb832d07172f1c0398bf286b7188c1c583810f2a26242bb832d0ca61fcc38387c509da1a744c684ef0a1e16a43534209823a137c104822500160de400f8351066a04041c583810da22084351880d0fe61fe4383870b0f2e1f143c2835b07a6100450887958c761f3a200c62306a2040c1c5838100b215dc19684ed0d3a2874277850f0b521fdc3e586010802179234ec589035913b627686110c2a143c2d4869c87a70d441c0805b00b2004c1a684230b1204d4629888b142215dc3ca435b8da20d441c0801307a60cf41a6858918a628442bb832d06b50f4e13e82750c460e2c1c0842507a6184c30b869d0f9e16a42e18a1111ea15dc19682cb07e61464493894e9043137c1a88381002619c4360870904ea09ec13e85d9069a1094309869d0e92179c0eb47598716007c00e863f0eb21a72104c209026e2c32104c3510702004c00f834b044a0404081845500160de419a811d02b6016402b8208901b002c1bc801f06a20cd44ea86230ca615a42bb8c5314211d2633887490e11089608e848f0c7a2394080863d023a123c21d842706f2002c00f83810716004c1a587cf066e040c110824d10420894368880d1371208640689788f97093412481c90f96206466b89790da226c240cc8d10da223b23e5c7cb13711fde30285fb048617940d6c1ad0ac51f3e2dd858f0d3a18142fd8671048617940d68d208f97335c47a479f99a225d228dc51b0c35105e05583d5082d1e561968c1d17e6044463b475f8552342a3adc4ad0d8209f421245918b22198a39fc7f70e7d1d6630d85bb09f51d4e31d85bb0d3910060d4821a844b20344d84211849a0882098c2fd0bbe06a4112411d82020474098813d8b2a04aa098c101023a0a6c31f826103160614131805b19a20de402c801f001604f433883f70e9e1a8434f84010676116422980fb117208443a98a1502611d4e2cb85eb0e12107c1b2421192da254c36d89628263084409888ed05822642098c6db0262219c4808141045a30a2108c9850582238209ec11d02020a6c31f8263027a093418b80d5013e0934108411d82020474081c2a90c66040a08ec05b19a2040408e83f7044209243a987590db6258c15f893a8eb3254c49582c511a11d4e4b68947057e2642397c63b13b10fde15082f3049a0c4a08ec11d020204f4126831702b2084622c8597198904f63978cbe823b040400e800b0c7a125435086a70ce204f408e872f054216ec2e1824d033607ee189827b039d04f60878100823b016c668896d1976251a087c2a9020716543314101823a040c0fd8211027a1b6c08783f7113a0a543a7892b0c4a194c3f987070ea6189436d805b113a0a5402b8101020e022c4ad816f04ad1d3e31f870d853a31521fbc11d027a08440fd81030e1a0fda388c6231932194c096c8290f3d043e08e813d0db61b3c10881fb021e040c1c4838100b601642b487110e9e23042be85730af226e450e8a11086e13cc31d85bb097227b429c812d06ba222c687849d124605040318bd28e9f0a8c17983148e9317ac34e43f780b633441fb47118e5e227433888c887ef1b3c1518317062a0bcc4a78975058a209209ec10f07ee04f408181fb07ee1c3604c8830827b24ec43d813d12c60b1447043f7823a043c456829503f6040c39789850ce21d3c3ca87cf07ee194c3fc870b0e9206ec386893b059605d447089f10b8618ec34f470d82da0a7404c875a87ef0a54303861d0c42188c31289f11382)))) (q (q (ReplayFast.packedGroup 6 0x1d1e3a383068ce719cc33a838c91b300fc1ae88d8933b15ac6444999957201fc57049958012005c0cd49918432047c406498d86460e941c649898c4a194a4c2c2ed057126060ae83149143012c45046b18cce1ac24bec6e305fa177c66f49798c460324458865092eb17643614971811a03223ebc0e50fad25b64b68a3f147a15ac51d496d92da15e42b98aa292db2aa42b78aa492d319c436047a388ba1e8a4b1c465078e0e324afc8290d2a125a4a1c0411285256e26383d092af13441e84953865e253e47c877e929734a42a647dd8ec61f542d941d98072076217bcc930ea9036617b87dc81a703640698280928f0f24090806687f70fec30d47a18a6a1e824a1c53510ad24ce09087c68807048420141c78f8e08543a4830d038e093a2d2c3250b49213e18f884e8ba7190c49943738ba60dca49fc12700cd24ee237838c926f108c1a5493383220982480c405120116961e185a4925f0e641f488950f5e220a495c28b0c9d249e13f821c909f141442747c186c21f02491c32506c21daa17cc67d05f21afa44ac0331129247e0f9805e923711d423989168cff0ea41918057024a11c4033880d071a0054109867f01d5245e28f85310c3524461fe890186ba0cd247ec03b0752076247cc71d00b923d62ce85b091e318ec29d485b80ce216c65c47b3853a098a08ec11d00b91c9639287b291db0bd415b485b85f6216a441c4cb110519fe33f82b68a3b0cd419b851d07f1059e0b3828091cb138c24b48e18796019a3f6c3bd0fd91e860f881948f331ee43cc441587aa10541f8820d0f41237617c867d056d23661d384050669235600b819891a326f43a281c090c70c9443148c9809e0a02439c59f00b621ca462c1a904391f061e187c09183149c3f048638b3e218a45ec6770fad1f9e1e587e686830ef42a48340823b047419848b98b46168430d48b59052186c2d1838c915b0c8c1d3838c868b0ef41a2436d874e14d41b6485390a6098a454c4730c351fde34d869510521fdc30d48a585ea1f7244ac399112922861e28cb8913b0d5444cc509066122561f4832e912307cc66046c5808214d419d452585f219f4362451b8a4a146a446c067008e0a02445c4050675221e2fa853e88070f2425f43f987f2100c30d488388ba12021a2c50906aa0cc42a487750f020d1243fc3a70a62172c31e833a87bb0f74044482189d2208243dc6810fad02e605a80b9004d037e04180de8aab0e7c34485b6869315541a448778eea11843b14873878e328a407c6410a75201e018817d012613f41f2833a9007107c1a4480186c20d3229bc02b00b9148e29185370c35160e31a858309e614ea2e9c7e50ba5001e399846101be001c3b147ff88c2038604180e08fdb15241a247e7842a32e2205c35f08151f4e1e1834a8f8f08541e5880c8f8b0f14025806c8f8315541a64773878a012c033470b80a21c2a112c05504491dae1e087d283b3015c0ec432f863e0cba198c31f0661038602a80e086830c841a0434586420d1206fc05501bd0d0e190834280bb014402e474d8ee61d32398c7730e611cee3b5873a8e4b1dac392474190021d023d3c7c10f4d1e6e3e0879a8f731f9c3e3479f90061e7a3dac8030f891cf6403873c8f131ee440747698f721da23b1c7ff0ec51e1e3ff87b48c1b1fb430643738f120dca3b1c78706e509ce3b182728ec31d84139475d8eba09ca427c39b109d164615485908d0f160c34343f78dde0fda075c05b01d50d3e192834e86930c941a4406580b201920c6c059031901b602c806c90cf0a4451743e3864e0f8a19ac32306690d2e192834a89f70ca427d433386460cca19dc32306750ce61918338866f0c8c19b406780b2019a02fc05700bd1f8e191886680d30f2c034440b8646102a081c6f30205040636381008fc30c8c64847b78fc21f8c3db486780820e9420485370675218e1e1838c905311a4414485f864a0d74205485b841e0a023f2c7b90fc914ae28e852b0c35215e1d2832307fa0cea2eac6ab0ba9214e01e8196909f0cc4425ccc70b6120ee19183a507fa010419a48378d1e120a10bc2730c1a327c3ae419d83960a020cac19d001e0652034c0590092085c034482d8c761a92414c4670c3516d618785b4904b0954049476584e61dcc3b248218cba116239ac8010e69206601080a28e2b200438a48058312074a3fbc32707190db61918041066d0dae4c3899b0d9e264a1b3c03306da0dac1b383e9090a0cbc3d7c7af0fc61dea33dc67b0d811fbe34785b28fd730641f48c788faf0bdc15c479586de0db41b3868f0f2901ae1d9806a8f2b1e542d9479f8fd61832390c017032d1c7e00b8192827328d409c8a308d6f1204270c7850f190f363eb88010f190ec61d283b08773200438f43b18646125c20483fb0b490aae3f7872080d71fdc1e683b107720edc1da879f100a20940358081104101ae40c80570d0a048403580670092011c270868f190a0aac64344e1824231fc64082ab8616086427086b70e0205841558280904b31ec3478c82904330fc3478c3c8f3f1fdc07e879e8b4b0e342d385a50c352066345868d18f9203602c806a900b2fec3478bf88fef01fc564479792ae1e5a3eec677056d1f3e194861a8f971ccc3ea47ad85460c423d1c4c909051d9e3f187668e3b1dac38e479f81022caa3c2c8010f59) (q (ReplayFast.packedGroup 6 0x13042aa8b54833b01a44c883cb16962d3409084df128e011c0698161002e06746a08d3f061603e427e819316aa2be40ed8895198e15526a0c947002e137c090899102c234fc0cc81cb0bda0c4a69fc06913220f2c14c888c9a7703f41c88d3b1a7b2d2c4ad878d0412225407c8af89a772d3403489910796048426f804701a6058418586049a7306dc5a74d3783c61a3c1b44801878a20024adc3b512b51b9e3738cde990b321444a4d3583520742699c2ef062534c6177821c8ec716741de87629a5f1bfc18b4d2d85e61b0a695cd2516891c6e44a83e90e361dea693c16909f534960408b2493bb01544ee4d1f898e2cb268ec04b083e0d3a580cb091602078c3478d1b8b3a16ca68cc83f0ff11f363cf87cd0e7d277623089dc8eb31d641e8492784fa249a68ac2f1062130962868505184934062868d009a1b11844ee87d49a1311242218496978f06145e347378e6e0aac0474899806a2262683c0af050134062ce833099ff0bd410e4cfd896e1c02094c12904321f123f7c1e30fdd00561e48125002a03aa67ac32d09091d9e3b387db06d11f762ce87dc8eb327743c5419d838a0672265c4cb0d1e1d62666c055199933ce0408b3099071dcc64188a096fb0d641a98b76927f0d645a740878216021c08347198e320172023c047127d216e5be84cd16e9046e02587730236216a678c213023e019266cc46108ba2c6266bc3b707662dea210c4c709a22e3a093c3b3076a2dd2068c3531655021602381270842021406880bc916b0eac45a4cd5876e0f42666c4630ec532fe1e4812500cd005600a8066915311d44544cbb86ee0e1c2e54cb7879204844064cb1802200940c94087810e03aa652c60f0c2a14fa651cc9f069d22363a4888c993f02ec1404c1d853230722eac3bf0ba92eae0f68baa8a870a342a147a585121e9228ec3630a39001e02a800693bb0e544ee4979852e25e21a2c035068919fe1e4867e94a7188452949818532260244ec035113930e616f8c3898570b946154afd8ade2bf25d8c625176128061e18a0093130a2c4c4499187962642480c03f1201212e1d085368e7f15bc39f43318736212c1984a578076295a010c3a9004116be14e85ae8b2318d42c8485390a60652253c45d094d327632185388ed70c943b54c9188d2245a643c391076e2274642c5e307a1320e17d821c86e714a40cb4361877e0dca1a4c41f06c20d223e0c04b0f81248e025892299030e343e7c3270f9d31fe0fa85ca98fb012c1fa491189621b02445c03f11151b161d386c490f70e9448840e981d221ea63dc03b07fa295a228c41f08a11fb61ab87ec954b131c4ee87ab154931e629f83a70a75127624e80ce813b191404e87b298cf18842bc8c5b852a193a62ac2971431307e1728c1e98a702a40664c4d81520322625c299187f18fc13048c98c4a23221c4c3890d6130f617e86c298731b3461bc6670d6530b668680c6985719bc35942658536190c0c58264983f19bc24f86b2983b0bc418a4747851a1d1c0dd4c19853e098a602c29f0c720982375c645180913b615286eb09d9301e21c882e8f6f175c3db84a4945f28bc3274c01870a17925ffc3c500961dcc1a5810d081e129a5fdc27f039d2f0614e825e8ba3012c3c98bc10fca0dc42e848038782200a5fcc3b709a22fd6346895717e713842414bed8b1a0c6a5f1c21511412f760f3805c97b718e4386472180121c8229ec0170a7a0d325e9c4f30abd2f1e14d825e978714cc290861a97830f143c9878b0fca1e1c25484a5021a103c036834f040615142eb4bb18516095a5d5c68f175316741d14ba3876e0e4444a85e312ad2e7603b8aec83730a4c0dc4b0d85c61d9257ec1a3155313bc2a744cb89962a9622e839f106d0cbe1ce802f065d28761b183fd14392a8e0338161008e01241854a5b81a6058252cc581196925c608b87728c1304843b943f5864a0d743b543ef87ea18241f7426b851225c2067c0ab1931031e067826b018d23261458650809b01344644a5787520cd219dc7fd0ca5008601d833a801f008400780a2903300f440c819a94ab33ec0dd4a538aee194a51fc3d507e10bde17b8256947b0bc40978279062928ee2bc8c6e842f13bc10b4a3580960f141a5434987860d22518c653145f1ed43f948d58012235215ec2bd04ad28a61d2833a944b00f40518021033128761d283329433188c3284a1189620bfc3614a0d941a2f645ed850517b9283650685090a1a3002506cbf50a0e2fca504c52300820cea4fec1e103da316a2dbc5b714c2295c15f8a5a8b6f16dc52c82c714a916de16182cd14a5105624e84148b5f02744fe420b834a082a056c0b1015a009a1b4c5af06d216da502c39b0a0a0d6419849e180f22e720becca502f926664f08998940315641a749fd8c8a09924fac9f5178201e45d149f580fe01cc5f649f183c2079c62649ed976214345e649e995c601e45ab460d8e1e18322a1c22f0342150a4f2c35906ae2d9a4f0c07919a924ae312892a868f10941a3845893bb16741db876293b313f419c44ab821a103c255471b995a121a1d1c3a30e3601723ffc7ff01260b1c24249d58d1e121206fc46101bd2736389805c93930cbc3d78480923f0ebc48f47a58f4a095a4e2c1a30ade06fa4e0c193032e162c09549b18c4219324d4c5db036215824d0c57d18dd) (ReplayFast.packedGroup 6 0x46a05bc3df016e0222382c2ed0d0519a61bd8cb88aff012c1e2834c8a5f167c1d589628a4f0e9c293436386c61dda293c52706be0cda27ac5630bc9135e2e38540899f101452b417b806205ea1c7c36311810d161d58862802b11c400a408f8006023a048c35f01210d0627a8560812314bc69d408f80fa2b22001cb250006331c07f808f1982076c048840514ae0d445a583bd0cd1023e6638003006e247c0478b50812300dc48f8b50811f0ef41908d43072a023c26983d10f1627740798b10811f03fc5a540458a6a0e9c4454003964a0e3c66688250fb22cd40018b4716e23302001c353006a000c5838b05190e135c2fb8b0a800700d41a98391169e15241a28509113a321c0a38003008a1df43ba877b09ae133c38287810e4615fc1a0808f012223240968c988fb32be4666838f104a2cd45d487d9110633341c7882517522cd43ec83bd168e2d2c66081db0cd11f663ec835106ae31ec5b647d9872a2d3c28381e901ee23d458887d90982020c1558793170a051c66a4ba986a62ea2412cccd1a7a20945b88cc10bea2dba5b8c1f316a1209669e8b7106a60e441de8c85104a34f42fa8b8291070d441ca8b471982295c3f0810503b60f9427e867f11ea1f6c6568b4b11062d3269ecccd104a34f41ca859d020a2d1c660867f03b62d2c2658b4c8cd30e54269868f0cd20f4269ecaf906a60e541de8c8516952096666882506a634f45a34825904a0e5458a4b718bea2c1a412caf9104a2c562fa8b50904b33341c78ba90b3a03dc5b8878d08020ee46a28031162a020c5a38cc103b616c427e802107ca209258acd3d16292dc65d483bd07a2135c69e85f916e1351669e8b3897532ea40f48b349753226459a438f964a2be466681d9075a0e3c47e8ba91a8a0d4c1ab8b6c9a8b0ef45a584d307a21e341048895168d2ea666688fd1752350e1a98b469753333466481d9075a23f45d48b6f17062e8c2fc8b9697532ea46664c8589a632125d4c1d9075a0e3c47e8b471696134c5d44d4187ca295a69ec3fd06c6295a42bc04110ad34ee02083a5066d115e1c884d308ae2252695c52f143934062fb8ad49923119c64842d584aa07a434582d4999b2c94663c07d15851d9e03e8b3085ab1d9c16a4bdd852a06ea243c68f090d2ea6347871a950700b45ee47bb84aa2a0a39dc73b0f75001e00387aa972731140f58bb6970f232c0ba88e696bb141c5ae4b85806209540474b7f83ce31120bdc25502f5226601a8d0082fb2264284817c96bb07ac2ce870a83ff07fc1274a0581d604224eac1e7166924fe039893e92a710845bf84cd170d24fe57585f50bc50e761ce802f0e331c643d1484f8e6203223d1c68d0f45114626f84508bc701cc2f18aec80df01bc56f45e380fa049c59242d58d160c1416a430b80e62bc2093c30b127e178c2f881268bc72d4c18581ed005e2d3c2ce884e86df11dc1c6430b8bf2049e0938b54838f0b7c3a3412793aa24fc0e3812706162754285802f073a2e4c109884f140a2e341b785e286172754285802f073a0c7c2ce884f12a62e041098b8901e20c2c58d41c783d6076c28581c713aa142c1db821316b9049e2858215196e228409389d516bb00bc1ce8b4f169a28142f1c5e3129d071e5a98069038e2cd24eac9d514b717bc5a94a55852a29524eac02f0e3b07b438e49cd8a16084e4a3812109be0f2465b80490426296c186888c92a71a240178ba8929f13341e849238232140247cc12b033121de0398aee900301cc56e47df93ba1f523dec87711291dfe2868505168111fe1b8847e8e3b167434583a28cd31e342008d1a8cc301343b5450b80e62b7a280c41f078212ea23dcb0907d22e1222bc5e319a90c2e18589cc87af23e43ef43bb87d211744ea405d8cc20ab202ac3bb199900e601c839d063e01741a8835906a6115c5ac8b6116be012c1e2834d0ed61f042a28b5d16c6167402a8c82865f18ec2a0405d8072115c6638b6100ba07b41978b630b3a012c1ce802f063e213c5af892310022d742a280558ee6228408b820300aa2c4a197c7c10e3a2d7a02ec4570072331c5b08b590efe2d7c1978b6303da16741ce802f063e0cc4285850112a616741d9813700a201741d187130e2a1d8c3c683d708f619a41e88b5b0fd21ef4078868b16260c2c26c432f83da0e74017894f065e0f944c883cb00d2223433080d307660e74017805d0e261c543c0878d07a21314229840f0686010c4a385ed16ba13345b2477f88ae00e45b0871d873a00bc502877f0e3a07b402e4cc788ae00e4641c07d164d2c0614c828088af01fc01c43618cc2115a02ac05508c60d822aac04b078a0d341e6c8a10362320a185c3bf1999047e1e4812100d900e6695803906160d4c1a88b4900960f143b988a1069a047c0d8821c86170d641a9830b16910c3e187836886171f045a7419d87d21202023c3cd07a100e66958ac3168a011c01c8b5107220c7c07780fd033a18245a4404796a200e41d98391063e03bc07e8047033b2d345a5895b0f162d4c4ee8b10808f048426f8947196e010c024821d05fa0bbc25e8161081e03541a18783080208245808895169500e607e8b51072234ec02380090072251c5a68b4b12b61e341048cab1669011e1c88d3d033a2d3403489910796048426f804716962cd40698cab0a1a077c0b0877d0616))) (q (q (ReplayFast.packedGroup 6 0x2a845488a3302922ab40a18a7f012e1ff43b887fb121a1b6c148823b060e09bc066409d95422a445198149155a050c53f80970ff6243414d809d030a29ac14882cf19222abc51b863f014e02864848262813b050c53f829b04c2191422c409795222a8436d8291137626e450c8a99013a28cc0a486510caa18842b48aa707b22904132829b0316025c05081a703a90f6614886510c422a9c30f8aaf0caa15a43228573155629642798a7311e2150c0c880a914d62a6c1ec82c11976186a04eca9105222a8436d8a19013a2a620a1ca9115422ab436d8291059a0afc5578a89114a03645398a37028623243fe877117a1333e24a8cce99230b3c6488aae8eb30edc3ac4d078152344265dc6771511324616080d915112f4611982db060d091e150824706251eb60ac87ac977709a4136830711d2319a3c0c6350f012ad60d18575037d2ace13987a708312a5e0d28d488a9b34642a648d1814e2c32458c98911620322303c2990625146616d81a1051a2342289c5130c0e1462103c20718c529c65e88a6f9a762eea531c0631419297e2068458943b297c53145538352341a295cc91197510262958a1c802f0e9423384690a560ccc204837d070e20a42a984fb002e0d32536cab3156a1b5c54b4a6184f209d40994a5f94da29843648a5e94db1b443668a6c94c729c453186d714dd35a61ba801100bd359e3a681be8d231a4434b87ce9a9b07d460288dd1a9a264a3ffc77b195a1df4260868f090a0dc42d647758c7e098a399c08308c20fa444a87750ef61ccc3918cad0ffd359613d827503ad28ee0d285cf191106ae3108a3a816702cc0d54d63834208bc0dd4d61847e32e2641cc831589122e1f2848a9abf0a846a04d5d8eee087235bc777025d1576027855d0699122e1c986b707a10ec61e58491091612541d8412d8c46033c09686509ab70a943314d598c460f543cf4d0785f6341a6abc29f0c72214c6024d5587aa02341f94d118c623444135480b88de12e2175c4a305d6033c61b87a71015306631c8c1881cb03942c44d538c42194a3aac1770ea9230612383168eab18b431885150f721d52065c0a901950bde317817505ee06fa3dec68f193d0e6e1f288c086cf0e6c18f868f06ce1ef26a8c15700cd353e1ae857e990315bc6404d4d8d92266a6a5c5c30d92265a30bc57114150d8e660836303f112de25b82ff01761b0430b84249a930b9c05389bc9a8f1a0c3e74d458bca180a443c8870a81350e30185290c0135061778245063131e614a857d0ca50cd629f8c79066934f61e4807a997b00e44cc4c4d80fe2b524f2c9e518992f460f18cbc94a30cfc635460b8fe6194a1f6c7f90fe61ee410685150c160fb2037c06f17a201cc5284d3b83c232f2697c067133133ee3bb899897430dd41c285ca80f70124033407580f601d45d04cef849a2662619c49f05d630da600c37b18012fae6418abe88371b3c20d4bd584523182326c64d00f202045ea464d986601dc5f5441b8c9a106c6154ca982be34ba63ac07915cd238610d88e1043901be0378a5098c3068452a4bc183422f7414a862319f5033e25180ce974b07b46304b9b86462ade2dd853894a32e9403b8b9a949b056414e809901b525b6526896c949f02645e04a4d949a15b42bd857714a1293652685710aea293a526ca4d0afa2ada626cb7d16d92f2e5e585e318e92f965ee8cef0c9910de21b89e180fe278221bcbbd00e62f920d5c437069a10920d3c1ab034d12064ad848106a235023acc3950eb131062ef821c9877169c1c64bff88ba2ffa1b0c0d306c1309e0c28c3e984b0a9c2cb824303ad069e0d38026823b00bc08e4b818352088a59ec059079632a254ac4930d4d2a0659e8b81036e2d6a516ca81057e2a5230cc6190c2a11da27bc32b184a13dc62044f9852e31321b7c60f0c2a150209cca2d027105ae012816b0c32185427c836e945b04fc0a28a2c89ef13dc6138509187513de2828507184506be0d784f702d532060ba8b40927709ec13a81ce8b731a542dc869b1901248e26f847112451cee06f873b094d14761bb8323127614720c6c219031934d60d08231038130fe14d8c3e961706a45854d1b8b0a26a268ac29b050133963748bb294eb0b441648a74997b33946214a7985820b3c1658a78995f0c8c28f88b4960b1b4458240558642015247ac39511e9327e1ca8d1a990701fc641495b8726256a3e6c14f1a2902d629080b48f030a943e646318c621e02552c39315491ede1df87b68ba30efc2e846798cf20e32643c433098532161e58c7b80d22644446476386421d8a293c03b0a4d02d60b48559016914ee30c853a94b3176c52c48f18b7623c23a4c29b0e91212e657884a9767177c17e86be93e307b44f841e583ca2dba5d4c2ef05f605825b8c2fb04452c2e17d8c9e960b1b243678a9493db09041508d328c97192c4f641e583d6079462341df96de2ef40ef8bae8c9714142848bb28bc3192c65e4341848634d20d8c5e103620d024b1c42508a5230627e8020913b13cc1fc47ef873e1fba445c3f5001221ea441c125097d209626e82108fb306bc27b85628677029c586833a8f9b1bf42c586628f030a24046825687bb13bc3e640e383c2079c62340b1815e02c403340b58b4213ea04ac0b501c602541ee477799720bec03343df8a6a01040cb411b878a) (ReplayFast.packedGroup 6 0x32ec0c2816d13c2264c4c5856d09de324265dc9ed07ee3002648ca990b520e141bd83790c3a18dc28b87c90e1e324427689ed0bc93246496897b12fe18c4226882e955f283c2b689b68c2f2abc30b89aa955f15b45574c87953215a40e9823498c7267c2b689c6985b25044e3884113be30361448c2c846b27842b48323064a08d42e18c0d0ade31762ba8365135530362b48025002222cc2b6856b114622ec220812b0332225c45388bf07060dd419180110046111c2268497115e105440d847d011a303211ac9e10ad22a6401280111742065c62e8235116615ac45d812b1a16225c15282cb113d08d62b483230ade15cc505812b1a162504152816f131608d46234c5d91ce15bc44749e18ad22a645aa83750646004400c837b0b7e16ec4f08aad00be317445f88bb0d92230c3018c5f886e177c65c4c5d8ad20c8c19283651439300e0468c02985b02340c74a1d8ae615d44d949e1943a30b42c885bb0b7e2a64191801906f6332462e83230bbe2d5c5aa832300320dec62f8a2311de289c4f082390d96019c4c989fb02ae357a62fc56916aa0c8c1928571177b0d9461d4a1d953230b42c885bb0b7e15145aa838506ea0c8c008837b18be17944f68a1d175f017c071c0e3177a07745d74c5f86ea0c8c008801906f6177c02f8c5d997210da61dc9b3136e1b244dd4c2d8ad22a643014bf784da240a54cca990bea17ac5fb4a7f94fe22fa5fbcaab06460c9462e854918c52a6654c85bb0b7e0c942fa83290bd6157c1918c2d17ee317a616cb550b2209345394bf786460c9445b8aad1787285c2be8b7e955b0ca419180250022270431a853e95330c942fa83290bd6157c5aa8aab1532281c556824b0492170c4c788b714e6286c2bd86d9135e111c4fb4aad802217d419283290bd6157c5558a99123e281c1918ba1155a1d7c50b857716ff0d944d74aad91d6281c1918025002222dc0cb817116fe2eba555c32318bd2a662f5838506ea2ab455585cb11962a62555c5f5155a170c5e18aaa97df0d944514bc3864600940088325032e0d944f2875f13562abe2b589b2955b004448f4aab86462aac4738b7f176d2aae19183250ada15ac2b783651366040c4514aa7804a00440958a9b8b22064a54cc323064a2a6454d854900e62fba54dc32300e62fda539ca7314352a661918bb6952323bc4758573111d2a26191832513c929fe44f86d7117529ce50b86d7131d290619f8c72946f0d944f28a3392f626cc36b89b6940b0c8c59c49b98706008c0a68a049353035405149a5927a1b4c4a8494f864a0c8c1b2490987060dec64384be91e318fc0cc48cb80320dec6b048c191820b0416188f29183234c1648996910720b446982c5125920b616082bf11951e5e41782c1103d1cf603c8ada82f300140bc405d81a60172399c49908491c6e1cc86f580661cca370c3c900b211bc61d465787962644034880d196e045c33d861909e90cce1d283fd06ba0cca235c05b08d60d122e9c09f092d171e1da894e8aa70e6438d43e380e62b9a006c009001a10741f1837d0695150e37a8d5a89e711b45e1449d840e2fda242c28f185a0c1a20acc0501450fce29f81f10a710c3e1cf8a570fc20f9427e830f09090f662e186f30d4d0a9e1538552863319c431986e10d3d0bde24a89ac856b1be414c829d848a34ca137c6770d4909b649086d7123909963718cde825f11c41e4888281eb02bc17f84b1025e03d427540c5851218bc0ba857b04ae0bdc3ab8271121a0312129c2f105de2032123c6230ca506e605382dd1379069e14986210af2194a0c7c3d501961e5c1f9418385de090418c41538bea1a9a0a1c79d0e62031a089c0c71a0606e206ec6fd021d036e054826a813318d4553863914fe18dc54c8633155e183c32b865b013228cc06e8a9105a20b1c5358a8905da1f5c18a8247146e04dc52080db02ea344204cc63914fe18cc5578099059a2a4204cc637153218e453f8113146e18cc55786570cb2112c550847d08722a6c30e80db082a12743d3809902b229cc173825305a209cc53581a111822902089c6570cb618e453f8633155e037454882f102a60b444d28a6a81bb18cc5578639059a29fa06dc0a7015628cc21c8a9a813304ac53f82ef054a356c30886370c6a2a6404c8a41048206a418c828103a2034c09b80a502da34445194099954e29fc0da817501322d040ca823d1a6502662b789a91555025e5568a91012e026455780ad89261bdc36f40a18b8e20b204ec145018d026614886d7059a0b0c53f8a89013228cc04e8a4105362f1c0c2809f04c22a643078c550fae1fec51b890d01410276148809d154e190c0c88267013e2a6462a87fb121a039451b80a1814e04ec484409d8522319c3f887fd0e7a1dc404e827704ea028453980e5146e0ad416e80a7027603741838113044e018410d40a185b608bc183813b01ca28da04ecc670ffa1dc43fd890d0ff2324c2bc8291013a29cc16d822f1ac60c1c0b6813b04c228dc30787d6813b0a4407282f5146e0adc053813b0c1e028204cc9bb1372056c14e8099149e063c0c180ad01b5025e5568a910522050c53f80970ff2324c04e829d034e29ac2e98aa70e9e2abc1618a8901321c345e38a4f0c1e29040b685791ac623b453941d584da06fa0d3c09d028629fc54882cf0e9e2aba04ec09d1482)) (q (ReplayFast.packedGroup 6 0x104463b41c3864600641bd806713d106f60e1826903792e1e5c3816f02e225026a9ca991a770c8c5ab4c8d8b1a162c519434195320c8c1a08b5694631d5451586d313fd1d5636c86cd140514a636c86db1445143e69d8a230db627fa1a0c23b01c508d601280110a520662071ca9916aa2ef40718341046a143c3aa843d0b2a16e62dc88ae8eab28c43aa8595114d28c60128c050a5216542e18d568eab165419180110046225c2dc88af0896206c051808d060630222dcc6d312fa230a287c34101c625f464682350682038c5de8229153216a45aa838306ea0ca400f837b064a179c2e18c8b0a1e22ec50588ef142e289c2cb84ef0da626cc4fd85b91abe0cfc4f38433084e21244e78755129233e433b82c112dd143e14886d11426287c31084ef1462143a646c5bb068108d61a080e3046a2ef41148b55113e16544be89930b520ca4192899b0d9e16ec2cb869d130e262c4bd898f0c4213bc28787c30f6a34a43f98c8c9a930a5c6a94c8d8c42194c1348297155220bc19f843313050d060718235177a08a42d48b5506520c946468ba10b2a179c2c785970d3a28cc53983411326352c4c5899717c230f431384ef0daa21a424c850f130e1f0c2568ce113060cfc055841886832d545de8c8d0b2a2e841a08d491ac3289c3668a2286832a640718c8d177a179c1a04d5f86460c941818c6a991b038c11a8bbd045216a45aa8329064a227c45f8a7f181a1b6464688af116e179c2c9858b142230f445188b310aa1264256862709de22ac287833f01561f0c670841881c708d45de8a9916aa0c8c00c837b01c6227c4498d61117e303436c88af0bce28446af4d6196aa2a645de823501c6227c6b080250b8616ec4478d570596225a6b0c893113e0c8c00c837b14fe22ec36d86d1115e230c37285e71abf01b41034d4b9326352c4cd4d498dae1b442e18a2a99bf0bfc66f4be196aa265c4c986c90daa266c508898681c708d45de8a9916aa0c8c07185e70b2a2fdc3348206975f0c8c00c837b120632e4103cbe1040e315a071cbaf16aa2a645de823501c60dd40088c6d8b86017a071c32303ee038c2ca8ba111a623bc61f86d111ee237444188ce975f2a641ba8011175e07d402f4c2f86060c146174baf8cd2266211acbbd15320e141c18375064e08d41508baf062634cc17982ed0cd21a0c28d893b18fe26625d0c58f17412ebe11a82a115320c4c54c801906f60bbc178806d0b860f4e1ba801100be266211acbbd15320ca4191802500220c941e98baf0bce170c2dd888f1166065c625889702ee311c189827b0ace08d25d7c3d315320a641ba83230022170c4478cb1175d0f4e5de822915322d541948325117e179c63688bb0d921b5446188af05e6284442a83d304ee0a0c15182990ace206c44b88b713121fc454b821d112531b65de8a990bce0c8c2c282a5116e0c4c69984ed046a224c46185cf18d934ee36b86d913f5330e3da87f313112ef61148aaa8cd30064334468793ca269a331c9e512f5127649089250d9224721a0c2fd118908d645b832300320dec17782f305e2224c4618c0100da173c24e4229953215a411a86630d0e170c2dd834106520c8c0128011064a285c50588ef0abe06b42ed88bb032e24740b88229188d0d0634385bb0b8608d42b48a99070a0dd419480250022007c1bd8325177a15e41a086710fee33e40cd8cc31a3717642af4cc386ea0c8c0088baf11d50d062dd85c316aa317c3688bc3198622dc1a08c010c050d06150802500220ad40cd834099870ca41928563190f09dc6614c5f86520c9450f81ad11852f0e1948325131e06b444f4bbd8b762d541948325140e157c2b185d904ee09ec50983130da2262a343c663046a15a45aa832906460c943438bc30abe176462f8bbd0af615f45054c5f864a15a41948a99046a198c3438bc30abe176c19185bf18be2474477822918d60d5c4a789b298bf0c942b48329046a198c3438bc30abe17645aa83230afa2ef25e1c56906460c945e146878cc608d42b48a9916aa1a1c50b8a73143622dc36486d50542287c4fb83d382ba0f4a343c329064a1a1c2af49e186520c9450381ad11651a1e1948325035a176445d88bf0d92230a331c56915322d54194832513c2157c0d685631a361764343827704f6342c3318c5f0626321a648c365136d321e4cb889f1316266c2bd86cb12f6111c4c34c5f8ad204ac008802503322d541918c0d18be283c490822f188e05d44a64c5f96aa1b643668a031426111c2bd8098981b22fc36688c293c315a40958235128a27842e1863311d6150c165898e93c315a40958235128a2d5450d862b13c2287c36589f7089610f42188845139630344f149e1846a286c2b48a9913c213b44c749e182560b344a242578ce21f3a11ac9e1046a15a412b8ba10ebe253c30b470f932615ac4c54257846a27842a2856915322d542e182570ad6283c36b86031976262a12bc235190e06142e18c9104ae145e51182cd1291095e6488235190e06142e189e104ae283c1bcc2cd1281095e2b4823506f218746488a990c06321c0c281f50b8605b44f085a9064600641bd856d09de145c3e4870f18be095a68cc2cd1261095e2b483790c6e18745aa8257155e1b344dd425796aa111c22689a5050a0b3412b89d3011a2132648c545046a321c2b48a990c06) (ReplayFast.packedGroup 6 0x1c403d80f5035a1a9c4cb40f5835a03d225dc33f0862277a11ac59503a506b6191823481eb01ec35380f48267056c3e140f5835a01c45aa8383004614a451189ff0da228ac099822b138a12ec4f681ef0992041c08588dd109a03d407549ed864630ba4e2c16d14460ca4192818503121a744a68a0f14e618942b584ef19861452115cb5514461b44515832300e223cc46088f104da08ac62b8323064a072451b48f185fa177c466c243118923065aa8a230da228ac0388329004a004419381970326190c67b88b1918225ca3d2ca11111104ce03d832306ea00440998659916223ca283c6430a8104ce5aa8a230da228ac29489ff00320dec057824902660bf42ef81a91422019c111413396aa02bc1368249064608cc5ab40af96aa288c3688a2b0a5227fc03d8507109a056c2b6865904da1f0c44482ff015e12c40994659847e14b22b6c01906f6019c65c85df1421141e5aa8071097613261918145165112ee45f852913fe0c8c00c837b099110e629489ff064600641bd8a4f109a10e445f8145097613260a8888900ce08ec571806316ae08fc5fb44bb86462ca221cc323178e092410080f9185d06b647888cd031e30140c7894d097606b40874415811a0cfc60541ad80f625d450783230022008c31b89d3035a21344e28415011a30442838659181d06b61948323064a19642268439035a26dc4f58a1b0ada290225dc94d00f625d4507862f064622fc0ba8c4f0f4a2d541c1832306f6112c4ff8439099213546288c23029a12ea3d2c323064e21344e2842b0c6e10344f5808b01521e924e2c84d0646004401189d3082a300a4bac329064625d20c7c07b06520c8c0c7879b8c6a1d5e2c58538831f05b40128011141e063c4a681990c5e27144ff843d13a6112c42686310eae1e6c2188d5513d527165aa832906460c943698a2b0b2a043c34e82490c1e18dc50d8ce5124227142268439136e2abc52089ea938b274c4a683230022008c42680a3011a08cc604418f82da04ac0c28c1917b622fc045809f109a0a344e9862d031e27fc0a485930b0a26dc50d80c71a062ad20c7c84d0862063c4f548cd804a004446689c5033604f40cb49c58b162a9a4bac6350a81233647888f300f62332478c07b0d4d23361ba8323002222c602f81e48f8704fc4664781814e1c1604688b08cd70094008863b11e119a61ba801100321f9c276c05f00dd01c603880e300e213b418b452d8bbe1802276c01906f6104612282a3997201ba114ccb900de038e1ba8011108e017a038c07100f6038c15285850452092c2768d3318021802114c07101c616542c5807b0646009400889c11ad2355c1148411111d077e03f8ac681c70a8c6b4807b16aa0c8c296866901c6091417789ed1a660a6465881df11de238c367866b0bbe23da296c2a31ad201c403d8b55064614b412285ef061208a447788c70cd6238c0ab885900c62b8a335c6cf0daa23dc13288f28a5b0a8c6b48323086d0a8e03d824b05461a9c28dc0fd03f912760538d108547092c038807b16aa0c8c0128011064e05740e182f307ee0c4c30382a303fa03e407e81f9033216342968a5e846b01ec5aa8b6f0d122da20f2cb9316dd077e0f281de80e301ec5aa8375064600445b780710496017c1148235054a342c34588f2846b0c8c03883750022092c02f824500320dec65c807b04520e2c11a88ef1522127447b851386520c9468d449d80f601c412583750022017c191822916aa1b2436788f3152a238a038c32316da01ec2fe80710bbe34cc1528373046a0ca41928c870ac60c8c0fe822915210dce18b8b5501fa084435381c280e301ec1918b6f00320dec65c831700f62d541918b5715c61a2c0388ac701fa053c353888900c6248211ac329064a06b465d824d0bf908a65d28bb6840f22fc4db8a0f1a46253203dc229064601ec5b641c38386081c50186c913fd081e36786d51455070e5118a270d9627ea071c01906f6354203dc1c306e6179c03d8a9916aa0c8c0718299062634cc1798669040e1272071c07b0386144c071838507060c9c17982ed0d06146a071c66b0a2616fc07181b5046a2a6403d8c870bce354c1918223040e28140ee88c68cd72a6403d8c870bce19aa289c0e3036a08d42f38a9900f6321c6a985130cd734c433445138646087c103891511f605d403c8bd8838701ec07181b50b8616ec0e18c4b08232e1c502437380f6038c0da8323004a1e041b985c30386355c5c38c4486e70dcc32c87ce86e701ec54c82a5070a0e0c276870506250d0611b88d280f7354c1a080e3036a0c8c03d88d3177a070c0ee8c4483870094008837280f72a6403d81f70682354c07181c30462240a0e1c22902da16a41a081c30322262c28987c31a52038c54c8269131e1cfc2e686030682070c0c8898b01c608a40b685a90a261f0c694898f15fa1ed43f987c90e9a170c4cb86270822264c14a86528823164c4bd833f138a260c1498c0684d30ca419285db1915070e07181b5004a0044510807b153207da03dc34101c608a454c807b038624b203dc5bf1316170c4cb81f506f605d45a085e7175e0b1c10f895519fe039403d41c38682170c4cb85bf1316189c0fa80e304522a645aa8323064a30146a689931a96255436a866b130e070c17f84b117c212dc4ba85cd0bce260c4c783dd18e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee1328b550db204ec518891310f2145c45781ad0a37146c4f982ff87de0bfa0d6c22f0ad2164c4d381ad088a20f405385188a3713f44578025002204ac2898199127a32044fb451796aa1b6409ec13d059a24f209dc2cf02750bfe2c8858b155904ee132844705fe04ea1f7c5bf0cb104ee038835507de112c09d43ef80320dec03680710b2210f41b587c3122a0cb4485436b90fa0cb4438435580320dec03689070f8621b209dc01906f601b419283551046217409d80d086ab0c943e18233102e2154218814510ea2cac05483550a310bfe132844700320dec036830100e20c941f782ff10b2235c1b5823300c6093c57043ef86520c9c49282cd058623ec47f863919ed0bfe13284470032056c09b837b00da01c419282db05fe21b440b843106d60a3c43a8c5310aa02a439381a113790dae2ca8b7c85ff0994223815b00e22d54192823300c60bfc42889bb014e2b84572824906aa146460642ff80c6111c03888dd05860bfa1adc329064a26bc34e88a285ff0c944ac826d86a62b92132cb550dae0b0c4b788dd00f508ae0cf8b5506520c942b38a73034a068c5fb8a7f05fa23320e4c2ff122106b603889c30b160cb44f9418f8c8a10320c4ca311336265c365898681eb18fc12b40af8c560daa03dcd610dae1b44515407180e201ec5aa8323004a004407a81ad015e063c1f781890456124c31586710f9e1cbc335819b0392146a115c56902da0c8c01280110a1e2dbc248822b14fe06642c08a730346099436b89d30c460c0c52a422b8ad20ca4192858f0d3a29cc11587b50fe6145c36b8989129908ae11586d713a6283c27786230a2908ae5058a230c4e1e620c4c18f00f62d54194832306b614e431d8b6f04ca01ec1918b55031e01c41ad83290a7218ec0d6860f0c3a02bc0b686d70da208ac51581890a262ecc53f8a7304da08ec2b98c608a37146c617435b815e00441f780250332066c03d835a88730ca41918c9c87df0fbc03d832316aa063c07a81ad0cd22dbc057818b030a08ac36b8a0b0b5623ba1f7c07b06462d540c780f5035a19a45b780af07de064434588c087df009400881970a1e0c8c2728c2f03de1d5a0c7c0af035a01ec5aa8323004a004421c8b6f13820fbc18c868b031d196619483230f350fbe32c81ad16aa009405784390022270405683ef031d196601280af087200444e081ad01ea01ec5aa83230eaa063c31986590332306407d80ff185e1d5e465806e8cb30ca41918756887302bc0d680f516aa0e0c1ba8323020604f408783ed0c6e092424b84e5185d0fb601280111536066a057c0af180a02bc0d680f500e201ec5aa8375064600441f686d70cd210e432c46698cd22d521f6c0af035a03d403d8b5507da19a6249863f19c618aa1f6cb5500f60c8c1328b6e815f01ec5aa832307da19a45b7826507da02bc27e866901ea2d540d6850f0922191c19483270dae1b444a68a2b19ee0afc4b9466996aa06b41f680f5092602bc03d83230cd21b6c4a488f902ea05dc29488ef0492080407e8c2e91f318ac1918305057e308c4b780f1192919a65aa862b0ce21f3c30e897d127a27ec4898669115e05d42bc822f18c119a64be89130ce21f3c30e807b06520c9434e89f7034a0ca4192869d13ee15ac14286530fe234a44ce82cb0b9a238c12486008c5718ac50186d113f518ae36d86d3144d14a645786db1175132645786d311850fb61f680f5092606b403d8b550c661f3c18c8677134a0afc4b284158da625da1f6c0af09fa06b45aa8529129a0a143178415136e0fb445f820702ea15ec2c28a1b034613bc28a87c90e9a0c0c0dd43ed87da03d220ac0f507060dd42208447092d0fbe03d84c887db01ec1c183750b2a043c31b849709ca18142fd82490cd102be0d680f500e201ec5aa8329064600440118325065e02bc1f68975141e250445986d913e61a7424884470862281c22589c71356277c42080a308290fb61918a7f07da283c36b8a0a87db163c18d432f86520c8c24983ed065e27cc36d8a0a87db25d44f986d30632284a057c1ad01ea2d540578a0f12821b5c36c862b141627cc2488431089630b2057c07b16aa0c8c4ba8b6f015e09963458a22815f2d5403d81ad12ea06d436b894d015e0b2c47941ad80e201ec5aa8329064606b4132854106de0c6c4ba863b0c8615a44c98997125a1b242c7828b1312266c44f87f91766324c69a890284cb06b407a847900e22d541948325131614a44cb8493092a261c4bf862d11f2227c34e8103131e264c38786cf133625f448183ef034a24b44c487f107da34a40bb8c8911a61734124893b04c923e6038898b035a01c4294899701ea124c4c383ef125a05d450243ef80e201ec5aa863f180a1a7c4c986710d9e266a0d6c07100f62d5419183ef035a265a3ccc4ef0a290fbe4e280f508f201c42498495130e25fc038898b02da009400883ef0f32264c3af88f88f3318b4038807b16aa1b3c4cd86710a261a7c4c7863f0ad624b41f6898887df01c44c5862d02da01ec5aa856907de264c367899b07da19c44c4869f0c7e24b21f7c569131618b40b680250022040c2c28199131e3064277808b0a2a1e641f749c581ea01c403d8b5506520c8c4e284930c761a7c4c385390ce2266c367858b1325271603889970a5301ec5aa84c9864606b63458b6e81eb) (q (ReplayFast.packedGroup 6 0x22fc507856914460a2c61d859914a609a43fc8921192634d20c4c56902ae274c06e8a23129a18941458b550d52070c2c0858d143630ec0d1815f887e109c329884d13d61fc4054833f1a5226f4356855082af25341038a1b02ae057c0dd88be82bf2d5406e86a900e2163c2cb8a0f065a30ea0abc207129a01ec4cb86a902be085c0ab415f840e286c4a680dd14462d5435481c3064622fc1ee85730346057c0b6816f063616fc479415f929a0a2c31286530fe6328445f8a551762089c0c4415780f6265c5aa80dd0d52070c150824d03a205b418b813702ae057c444849d1099085e1c2837b042e09340d48d44842f09dc0128019053a06ca103c0dd14462534312807106520c8c192869d04d2081c45f89210b02068411889a11921081e19483250d3a22fc4a680250022283c0cc832d0af205d44db8587168106ee06e8a230c4a068c2b9807b132e2d5435481c318de089c108418980f6265c046884d02b60c5a06ec6a916aa0e0c1ba801106f6008c06e8189089a111c2c98441109a10d44ff812b13a6125c4f584b9129a028c24d80a9011a0a2464c8c130f521354427418985fe037450786a900e20e0c1bd8325136e0cb410389d3046a161421589ff143627ac25c849b067e2dd206ec2ff03121aa45aa86cb01ba27cc28c844b05fe250422389ab087a271c0088023064a2104051808d0376161450384bb15fd06ee21e89c7108202344d58323064a345a06ec66716aa1b2c0c482a50d5201c41c18375064600441bd80230c4e037422684470b26110441e84350256270c24b89db097224f405183d5011a085c60b8c150d56128c34487eb183621e42f587cc81bb2d5436581890d520e0c1bd8325037609ac11a89c3088a18dc215883d1ab603744ed84b90b0a22bc05489f705260cfc0d18afd16ea1f443578764846b06243548519087a24d4136816d02ee05d446d88a7049608d2136c43d086226fc17f826d114e0934108426d926a00940088325036a066459d8d23067e16144e5426b934e10f44cf41bb96aa1b2c0c482a50d5201c419689a704da15a42c28595135e228c28c8931037610c44d141bb82ea0a1c0d18b550d9601c419689a70a1e1d3413581bb1066089c6544519870a0e0c31c87cf0d060bb44c0450f8fa228ec14e890684db01c4196862716aa112c0958431106624c44d1808d04d61e743468a3e84d701c4196873105a2036c46b8137108d085e28484ff0c1a18c20c4c6a900f601c45aa8189087a25fc0a4c2ff088e262c09dc32d12f501ee0388b55060204ec35486cd031201ec223843d05fe26dc4e9832d141d04ee1808b55027628ac0a48a23042e283c13585690ad6144c539426b827628ac5aa81490602288c1488217141e1884135822f1a521fc4329426b827628ac5aa81490a1e0c045118291042e283c1358a33085e27ac3108a1111120b74055884316aa0ca4192819f082e159c53f8a730b2e0694301824317ed09ae511807116aa15dc19689d314a61fc43fe8d2919c208bc508888905f225cc135842713d509ae0558b0d16aa0ca4192819f0ace29cc0d2833f17ee106424c8c3c845f17342ef85d917ee29cc0d28c88842f08bc5aa8301029204ec515851714e6143c5118291042e09ac53f841714660bf42ef86c314221264256888913d60b7419f80ab156508be5aa8301029204ec515851714e6143c5118291042e09ac53f8417146615f400c837b17ee08bc0e085190b9a2844444806d04d914663a687fd0e8a34a440e426d80e20c94031826c8a2f1604289441783460684539826917ed09ae5aa8329064a1a74539826b034a23c45fb426b94462d545198329064a1a745398517082e09ac4e944178ae2188c32987f11a52338421989eb067e154420b85cd0f49145e5118b5514660ca4192869d14e615c4426826b13a6091c3fe8455064a12b425b8709111223444b9426b8b1e0ca419183270c82332c67b85bf1161085e19183250b1a0d920a4c2ff0276283c038814913fe111c4db832d087a274a0a4c13b1456099450d8a0f00e20ca4193826b0b2a164c45f89b7065a274c2228637109a33dc0a4821712e509ae09d8a2b04ca286c095894d050a081c4db844113a60f740878435089a183c4f5884d19ca02a40a4892104d60b6c0d28d1287bb25345078025002222fc0cc8c80840f04ac5078071004a00441a8832d13a618dc0878199040d09962c28512842f068c16c8445109a0a3c21589eb0152344c629413d8c6e085a09dcb550db204ec09e8a31176619f41618964842f0a7c4e8413d82760994038843d05fe111c13481ad08620bf42ef8bb314221b0c30786650cfa1264225810f027a0dac16e83dd114e272c41a8217137d0f7619688b3140e21044ef8217851a068c054833f156504f6451899f135620cc4d18959135e0a340d1862901520f5416c821682770994038813b027a10f428b83dd088e0bfc0d643dd80e210c450881c90cca112c22382ff0b9a1464451899f1356268c2ec862907aa0f744d745198bb2146c19689151166281c42089df045e15d428c451b9216229c4e5883518c626fc11785198152146228bc0710b22111c0d681c90c1e043a0d6c9bb14260cb44eb413d96aa1b641928a31122612dc4ed813d16aa28c4457851b051a068411785690b0a162c2c989f713e6269c19f8ce71551) (ReplayFast.packedGroup 6 0x14e42fb8aa685a306cc2c58a22838306cc511863506520c8c44341b3917e07040d982d112420684363822706520c8c19285f10bee17e45e985390636286c30e816d05c315cc5f242d1836607041918025002217dc11f85f90872064c18d41b380f6265c122807b132e01b451582f3038222fc14a822706520c8c0128019124202f40d082f90d7e25cc30782e1110e092c28b816d196206cc50d8b010ae6029440a8bdc838322fc1138a0f038224840d081aa838322fc0e081a3059309a450d41c1941e22fc2bc82c90d8e319c3fc8c93052a089c0e042c980f609144cb429d85fa31020afc2f302bd0a26376856c84ef188c51f4273875e31fa136c2cf14e90996015871c848f15dc6a442358d9630ca117c62318f108ae0d48c24845318cc2a1421787861572105c2f30dcd02ae34280aa840f1174552417d806a05f20e8c399139107261cf83ba83870e7c26541bb8742212a0c7c39f090d06261ac8456817b02ac05e41578bc62b4205ec323064a17bc4f28c90815702ac05e8155862e00641bd8149848a08a20a1c1a3134104ee5c388b3112e05dc44740c58342068c48c40ab80da01ec0388329064e266c09d892d01560bfc4c580c5065a25fc31b8cf702a9031603d80ab0286261c087882f02760e0c1ba897b0882125c0a380c4828702ac03d813d887a25fc0a48070815701ec09d892d00da266c055870902a902ae03d8b5513261b544c3813b125a0a2c036899b093212b4258898310d20554055807b13262d54036899b06520c9c33e8cf705f22ecc2e685d917ee29cc17381a50ec209cc41f87a7133a32644c5864112fd04ee03d8b550276264c30f86d5130e01ec4c98b5500da266c0a1897f027a28cc217898302ae183c32181c9131621a4055818f0a2629cc224870f105e0a5c0c48246831f01ec4c98b5500da266c2b4859714fe0a5432981898e221fc424c8d29045e1af20abc993146610bc4c187cf0cca253c2b48c8d0b2e161c4c58a7f14e613bc14a8d590c1504f603d814312fe264c5aa806d133601c4194801106a20cb409e898b0a26190c19a8a7302da06440c5857111a629fc5ea8417120629542ef82271a85050e1918327013e12440c7413d80f6264c5aa806d133601c41948327065a262c321858f0f9e33dc53f895518f21fe4649813d0e1a20ba09ecb550b1e29fc20b807b13260a542b48323067606fc434816d17c2179c1b7413b80f60376095807105fe164c09e813b131502f603d80bd01ba0bfc4c58071028604ac09e8593027704ec4bf414380f6037405e8143130e043c09b892d02ae0312087c2ff131601c4222897f065a11344bd40c5925a0bfc4c580710022008c41780c512fe028c23e832d011a25ec2c98435182a260c2848d06818b0bfc4c58323064e18dc220840d021e25ec04580c5113d055e03d80bd00da266c0788c9502ab0b1c4aa414380f602f406e84311306139400c837b02a2019c0ad843d16aa0044011814301f2028c09589990bea05520a1c43d12fe056c41783d50c5204dc5aa8c19125a0234346814307e102f60ae80dd00da02f417982ed02be25dc31c82c712a102f605e80dd054a0c4a0aac68d0d162e0a05ec30901ba0a94036838306ea0094008801900460bfc1258245049a35a46ab8159029e055413288dd036603ac14080bd0856028c24b810882ab23dc168895081bb2d5406e86d502aa055c125815d0386238c46e82c912c9055e5aa80dd0daa01ec4c3815100f603745aa86d5130e055c417818912aa0a5c036899b02aa089c09b8869014e0b8c0e8822b05c6029c14b8273121a06ea0e8c5cd0bbe17645fb8a7300c6082a0c4c06d00f606244cd415796aa037436a807b02b6261a0aacb5501ba1b54036807b02ae266c4c381550313137c384415596aa037436a807b02ae261c036899b026e0c944aa818917c212dc0aa85df0bb2260c4178bf714e602a414b82e1034a1d420c4c07b02ae25545aa80dd0daa261c09b886902b6062441741bb852e03320c4c0a7052e159405382e300da01ec4cd8b55137a08ac2ef85d917ee2a5c539415796aa037436a801906f605740e1814f10f2019c50a891300c62f7c11883f7115d0376036807b1326289c17980dd0532055c1894183845a2ed20abc07b132603741c1837500320dec0ae86eb029e27ec4e78497110a019c122847d123a018c57340dd80f6264c4a48183129201ec4c9806d144e2d5434682c707ee25bc45d867d192a2ecc078891d04622d6a036c07b16aa1aa406e81c300da1b244c9815702ba2d543648949062e060e12582d111dd055e06e807b16aa01b436489930d52070c0ae815712de084412582c911dd055e14c82ed062901b65aa80dd0d52070c03d899702ba2d5406e86a9038601ec4cb815705320dd4008801906f6350460e821100da092c276415f870a0e0c1768d4682af0374511807b132e2d5435481c306520c944a6828b03120a8434e8a1b02ae15a42c78597141e30ec52987f11a5228ec490815d0305055e06e8a2316aa1aa4194832503121a7450d81c302ae274c21d8c3b0ae201ec4cb824d05422534312828b02be067c0eb418982ae274c06e8a23129a18941458b550d52070c19288bf031210ec61d857d084e194c4f587f910d6324c50d82691a6a24820c4c8bf02ae274c06e894d16aa1aa40e181890876))) (q (q (ReplayFast.packedGroup 6 0x6cc32787f11a520e0416b827105c6246448a890f05ba13bc19f86a91872153c3808499033e073c0a88a6085c706a45b842dd85c6249216bc56900f61b1c0e285950be606cc32787f1070202f40f28205012e08cc16885ed05ae0b7409882e38dda0f3c48942dd843e249216bc09703ca081411981c500f617b405e8327064a30e424c821f10ba128c487842504f22fea168c07b0bda165c10f8906812f079410281c500f617b42f986c70b1e16542cb8569036a02f4168835b136e26cc4d581b3052213bc32787f10ffa1dc416b814b027e05144d3886d10661bb421f8271012e267c4d1866707aa1fa216bc29105ce2f4416b8b81120d0b4605e832516b2079410281c500f617b42f986c70b2a15a419483250d3a02f41688a1b142e06cc148864f0ffa1dc416e821f12310b7650b8291143601ec3638bd1059a05144a28a4f10890b4619180bd19da0cfc03d86c70b1e16542b482d105b60b740318271110a0b8c173c291060e1dbc3fa864f0c3e188450742e3829604fc0a288790866205a16ec2db0d8e279c4f589df0c3e0a4432787f10ffa34a43b88a3b060e27bc0a586ed13b50b4603d85ed017a0b444f5890f0352088c17a82c312c10b460e2807b0bda1b1c2ca8569017a09c449d8b81123a248442e861f05220b7409f864f053f23a41834205838a01ec2f685f30b1e16542cb8329064a1a7405e898b131e25ec102823d05a20a7c48182e1835224ec11142d186460c94635850d18e10a7e191833f130609c4434806319d909c603d8327064a09c211ec32300722d5a102c59712f60ca4192869d131e01ec2f98595017a0c9c00c837b040a00e4033823d067e260c138c0bb084a137467e423d86460c945b342058b1e262c19483250d3a263c277859712f616544c9807b0bda1b1c2b480bd047a260c19f89b10fe234a4670854b0a9e08140cf827112061064098822305f6266c2518868847b165c4bd8329064a1a744c785951326163c4c581c500f617b42b480bd127608f44178d490fe234a45c089031476266c37683cf130d08f64cb838306ea10b4219849712fe261c23e8c7483cb071403d85f30b2e02f411e81e512f60a7c03c8adc847b0c8c01c8b3883cb07940e2807b0bda17cc36385950b2e02f411e89b3053e08cc167c21f12390a7e191832518920d4c623423d8b2a06cc2b482910c9e1ff43b887f90f720b342c7859706520c9434e81cb043e23ec48c8915120e0a6c2778515065a242c322826083cb071403d85ed0be61b1c2c785950ad20ca4192869d017a286c5118a0f09de0a44310864f0ff21ff43dc87710a2a00e40e5821f1241072e1198bd100ee2f5a0e2c07b0bda1b1c2c785950ad20ca4192869d017a07140e5818503ca08f414f82cf1436288c4a6892b057e1fc410f89731a52248446e8a3b14550b3e31382cd128a2524148864f043e1fc447d82c31a5228ec49488dd12a10a7e03d86c7017a265c4c9898f125a24ac16387f1043e2554694890311ba28ec4cd423d817a00641bd8d5d1971079650783791315072e0e5816d00f617cc2c785950b2e15a419483250d3a02f41ba8323002200641bd805f133200e465c806716de2c2c11e8a071356239c4c581e513bd08f603d86c7047a23ac47788f311a613bc30f8291145e145211ec323064a16ac4cb8a1b136e27ac0f2c23914a102f605e824d00f617e405e824d04920c8c192836513ca235c4bd82cf136d0706191832506ca279446b89ab03ca178c325407b80f602ac4cb40c5815601b451540bd817a02ac2fc80c483670ca4191861d0c4e187c2a08a0a814f06cc63780a7110906ce63789fb109222140a08d0482e305140548d04819b02a40a280cc818b03140afc323064a27945f740c5817a02ac2fb815f064603140b6831b017a0c94465824b047e27941b289ab12f6241c506806310da0394161895882af0c8c1928365063627944d581570efe2db20afc323018a05b418d811386460c944f28365135605c446b40c586ea044c0ec80bd01560ca419185f7018a10e46658cb11196057c0ab868f03662f140398bf08367178c56541578646055c5b7415f87060dd447240c582be0c9419480bd015617c42af81130d8e089c0128011032e08fc06281b3140e282c30f82e083670c9419480bd015617c42af8113004a00440cb823f018a057c11383230c4e03544f2836514aa26ca0afc325065202f405585f10abe17dc1ba811303b20e0c191802500221bec37e86e90cb206640cb829f0c72232c11f82630ba6057c06a8aab17961a3c2f18bcc82bf02ac36389f31316284c503891502960a341748bd10b9e0e22089c0bd01560ca41918325168203542f885f70abe0c6c62e8a0681ab15bc2bd832906460c942f8855f16fd02f61948325117e070450780d50226057c5a0856f1436157c2f880bc82bf03540e08a0f0366288c0af88be822703540e08a0f0366288c45f811302bf05d4602894c822706cc511859301aa0c8c19289b7120a2cea06ac1c10366288c45f8025002205b40cc8197053e18e413182d10116089c32e807b132e08f40af8315124204dc06a81a102262132168c1b3144600940e080110332065c0b68a0f117e04ac363822706520c942f886fb0dfa08fc2af89ff132e24840628a1b05b6052c2b78746838306cc5118329064618d40e082d107e6) (ReplayFast.packedGroup 6 0x1f74336845f0fd109c6347827084ff0c8c19283650cc505ce029807b017a088c347817304e309c401c8c7501fa020439e427186462da407e823d81022ca2111c07b00a602f419181b396de00e414e417380f6014c05e8323197a077a0a3c6fd0dfe014c11b86c700f602f40b6814702e6088c0fc88e682e71bfc029816d046e01ec191817311c62e1c5f683cf11ad05ce0b6807b04e1051e029816d046208dc03d80bd064605d40b988fb12a224f44a48c670fe20e0411a886104fe053c413814716521434598417383f2238c47788f718ce1fc41c0823505ce216203dc05300da02f41948323064a16a403d86c70be617a40af836513ca157c11d8237135e26dc4bd88d70dde1bfc37e85bf1376269c4d9896d1356187c63384ef0fe21fe41c087b9046a1444436817505ce24c203dc5a900da02f4055807b018a22fc1798237046223cc49086070b7e09a44a68a0f14360a1c0ba862f0ade13bc0d185111ace1f22029c05300da02f4191832505b605cc0d980ab00f603144db82f306ca161c2c685930ad2286c5078a230346181c310894d02ea29520d9c053017a0b6c1948323064a17cc2f483650abe0bd44d74173917e057c2f980aa80a701b405e8323064a014c0b68173036622cc5f688a3047a0b5c4f441b3864602f45b082ef00a505ce02980bd06462d841778323017a0bac5af82db16c20bb414b86c700a605b40d98bed12ea088c2c089311a7626bc4d9816f125605cc0d183310fe213c42ce894a83672d7c16d89ab0b0e164c50381b305ba282a17acb5f16b215245b142ed817a014c0b682ed141e0c8c67442ef8a1a2d5a176c32317da0b6c4db429780a605b403680bd06460c9403880ab00f6031445f82f30c0e25340ba8a0f17da0b5c4db405380da014c05580c5117e0a5c2b48513143615bc2b98a0f05fe288a14bc06d00a602ac45f80bd018a02ac30282db0c0226dc2ef858d0b2624845078a230c423182029c06d017a014c45f8b61052e228c34782ed079e22ba176c4e316b50a5e05e805305da01b45af86c70b1a164c45988bb13621ff43b882970dfe1bb4224889f1186206c0a2829105be0c1a14bc06d117e02f41c18375115e0a5c24b88a708fa2d6a14bc06d116626c43fd890d088610a440d88ab052e051c62942ed80da15a40af405380a60bae2b480bd06ea0ca41918011064a2d8416d8365136e34ec01c8505133226ac02f83ef087214e450e89310c1e26bc163856312b209ec15b4053817a2d8402982db136e34ec01c8999026203f43478b5a85b70c8c1928cdc80a702f45b08b5f0bda0d4416d803913322d8c57081310b3a014c07e80f901de2d6c57d836716250ba60e7845285cf0a643e6413182622c9a0c8c19104450b8e41a814512fd0b864fd8c6112250b760d18c6e85b702f469d42d786a62d62168c62503c90b3e48e89930f86221215ec329064614fc6648538853b01e4576427f85de1eb2138c0bd03f1088e19483230a0d06165988b8317162dbc4978b06826301dc570406d830a04c44db832500da0c8c4f241cb84f2072a102c98712261f0c43c41e585160af446441cf864e0c9405d842482330e0c1bd8119097d072e13f81d6833f0a5c1478992826301b4192832306ca04c40e580bd00da2a244bd86a9033e0a6c68c41cb817a01b409886a90542067a0e2c61713c226bc2bb8a16833f0ca4192869d070a00641bd81d303ae06a465c85e5133233242ff4131815601b4191832502621bbc0cf4131838a02ac0368325036a02f41918131026e072c37486ed129e073c0a58686839f2f0c4c9897b0ae219320e5c137036a0c8c192899b18be052c3268a030df6289c2b88365137504c60e2806d02620c8c192819f929e067a098c06d06460c941b2813101561ba4363806d036a02f41ba832300220c944f2899906b625ec48389b300be08cc16d88050c2e0b9a0e2c06d017a00641bd8cb90352061414e8323064a067e4f289ba830b01b44a74097812e05140a38986812f20bc0a5883c80db025c03681850b2e0a8405e819f13320bb418880ab06460c9c07c80fd01de05644c2860f081a20820cfc06d015617cc05e819e80db025c0c2858f0b2a15a419483250d3a02f450d8a23141e01b436385ed0dde28ac4d887f11a5228ec49081a919fd06162cb80970542163c2ca856906520c9434e806d0d8e1bfc37781cb030a286c5118a0f12e627fc4d887f11a520e0451d8c2b183e248424d8889161627aa0c2c06d012e1bfc2f981c50b2e02f40fc8185039e0b1c49883cf1279073e4ac83cf12c9072e4dd83cf140501b604b80ab00da0fdc51541c5817a2e841e9819f80320dec65c8777118a17b401c8070812f163c2ca8569017a0dd4008801906f601ec36385f30bda071404b805f14e2239c47788d30c420a4432787fd0ee2067c0d48d5d043d067e008837500be0c8c00c837b1972231c21b89f50a1a072a04bc07b0bda02f400c837b012e32e43bb88c4812f025c0f28205038a01ec2f686c70b2a02f419383250466067c1428291051e2524511891d109216bc0d4813104460b8c48489cf144e09f4442842505d6279a0cfc09703ca0814119807b0bda165405e82cf012e07941028233038a01ec2f680bd033e0b84490419f817a07140f28205012e08cc168807b0bda17cc363858f0b2a15a419483250d3a)) (q (ReplayFast.packedGroup 6 0x65c0cd81830e9e240c0b08ba903521d2410d41e380da234c0298025002218ec31f8697131624b40cd8a6f13e205dc0f18bac81c701b4029802500221b1c07180af0ce233e436f897d0ea6066c0ac898b11a624b44818177045a310a0acc15903cb1b6c0d9c94902bb0b2c477415991c60b2c49e40e380a6040c02986c701c6056436f814881c7014c31986c704ae0bfc071414980da0d0444f40e380a601b436380e3113e262c0d980dd125a05d459b40e38c660ca4193861b0cee1b1c0d986df180a269416580ab905a233a03ac06d00a601d407186c704ae02bc0a4830500a61b1c0368257015e06cc081814909920bfc0ae84d10155057602989f302b205720d9c103004a004436f89c082bb30840ba8c0512790566119823b0b72224a0a4c2ff00a6040c036802500220374496810f113e262c0cc809702ea2c8a071cb5501c6014c379814902ba336c47740e380ea038c5aa815900a6095c0d98329064e05740ea81e5119e19dc30d41e591ee0b7c085808b0522014c1c182af0cde021c416874f013e207c46d8979143202a43f888df0702073c24c86b283ab336c02941bf839e25820d9c05316aa01b40ae8cdb11a5031624c81cf018905760ae8ba70d2207b461a415d8d22078c59840e38c92038a0acc05300da025c04d874f0d8e05640a5897f125a0504311886901b22554085808b03ca05b40fb888282b3014c03680970e9e261c49e813f10f2036405ec2bf12c901d603680530c3a18ec319863f17d6052403a86c70d2e042c0458159029627cc49e80bd02da05dc10088e282b3262c49681e502da05dc10088d2829301b44c9814b13f501d6029863300da2d540578beb00ea0c144c3407580a600641bd84d512fa32e403a8b5a81cb18842b5864e81c701b40298257015d03164c1849b1335029e06288c280db038c036801906f6029c2088316814f1be4029409b8136029a071c06d00a61be4071406d80a60dd4008806d00be03f437c86de814f18f40b9406d80a61be45aa814f02b20574072806d0c3a18f431d8633138620d44e389cf0d9e275c4be83f71216229c11881a10af2029a036c0530df22d540a7815d01ca095c036883102e6270c4eb86cf139e040c17f81490496336a0a4c9c316aa275c36789cf02760fb40a4417386460c9c24a840c82930e0c1bd84bf138621c44eb849f167d01b602982570df20dec00c814f00ce0574072832906460094008832501f61b7c35385bb00da066c677813b029217d42f582291682157c1b2896c82930dec00c8d2e80db0e0c1bd84bf004a004404f8c4b056a270c43889d711b6065c485849f049a08b403640e580a6009407281b5029218fc4188c4b053205cc07d86f90dbe1a9c2dd885282e705240298c4b06ea05cc0ec86f9062d05ce00c814900a60dec15a82a28293014c37c801906f605cc0a4831682e7014c1ba8011029e05cc02f80fd0dbd05ce1bd801900ce03940da801100a600944cc824b032605cc4008ac082e706d4012801103260ca4191813b0c7605be2dd854082ab05b41948323129205d40b78a0b11de18ec26b40e582aa0ca4192869d01ca1b1c65d805301ca05540df824d0d8e0f940b9858f0b7617f20b9c05304ae040c12682a10d8e0e0c0128011064e0dec192831302e609f417881b30336293410884bf12c506ce0d98052837f014c081824d0d8e0094008863b0c7e0fdc0b9819b0367170c1b981fc82e7093436382a103f505560298329064e05544618671041617640b9861b116e34a431d86330c7e1fc445988bb112e15ac4c441738b9a19c4194832712fa176430d8893116e18ec31981a51166267445d415581ca1b1c0298173115e05740aa414780e20bfc2238147116505ce36380710d9e22ec17f82291166164c0a3c32d1145039602986f916a903160df849f10a902f64f989fb127a18840f240ab8476052c618407b941615cc503406d80c62fa2029c06d017a014c03d80e50156031445f82310a5a2482072c05300da0c8c19280e50ad2057c1b289e5047608c44bd89070dfa09a450e89ae81cb01b40728147116e088c036805304d20dec00c8cb9117e01ec05e8172828f01b407288bf00f6014c05e8323028e06cc0b9c2711331051e1bd801900ce02f4036805300f6039445f8147064606cc0af80390bda19740b9889f0dde230c0df8b6b128e08f20dfc4990936073c4554173917e1b1c0b9814b117e22ec30f82910c9e1fec3df868f09b105ce24c81cf1156126c46185250586226a0a3c8110d8e0c8c18e8327064a22bc37d86ff0dda22ec44f88c30c3e08cc14882df0c9e224c3f8838118721ac424c85cd043e249c21288ab094200e40d98ceb0eb10396029823b046205cc072814704d2263c37f89f6828f244c37f890281cb014c1188173037e08ec36380e512061bbc37e8147124a247414a861f18b61fc43fc8381192608d442e81d50932126c0e7890e83ab1b1c0ea8c3681cb1b1c134898f0dde1bf450f8a170c3e316c3f88381046a220411b8c2b01ca25aa11bc4990936073c4f141bf859224820b9c053046e08ec363807b06460c740d181731026265c37786ff0dfa088c51589ff14460a5414b86550fe21fe43fd8081079e324c3df81bf09b226dc0b6828717da283a14bc499093e126c44481cf13d50a1e1cf8d2909de188457e873f077a) (ReplayFast.packedGroup 6 0x1d3c036809700be309c04f8987003220bc4bf889f13362554149809d10121fd43958a19018e264c050c08b183101ee036807b00a602844cd809b0dc61a9a050c01106ea01d402f80530b8601b403d801912aa24b44c380530d4e1b1c04e88090fea029c4648992813b19bc17286a9183e1acc0628868803301b44c3805300ea00641bd867701b222940338869120605040318adb01de0aea03dc05300220dd403a805f00f624f4142808707b227ec31286510ffa1dc415f896501b2229443c8913027e2f42043c05300220dd403a808700bd01ee029801106ea01d402f807b010f1b1c36f407b80a62d54371807500a601ec043860f0cca19dc0ae80a710ce028404e87f1070202cc15f89510d66307c24c849b10c2073c49c40b392ee1acc24c849f093606fc43240a780a600441ba807507b2017a04ec651119219543108569057a2502043c07b0136014c66786a50c3a18cc043886702960274452815d060e1dbc3fa86510141027643380a7013a1dba053c30717a20b7c492409d90ce1fd43958651139e2524424808d013902864a482bf12dd021e11d823300f6026c0298ccf0d4a18cc30e80870ad211642cb8893014e230c45d88a50836226a043c09b00a601ec66786a50c660c8c192836508b101ee04d808700f5026e029801106ea31b403a408780a600441ba807500be0f64043809b057e252204dc67702ba052c148812d0fe21ff41c0877117a20c1c11d809a810f014c008837500ea017c1ec867702ba19940a58329064e00641bd832512de24a44bb829111921fc40f183810d3a1acc24c849b0166258203dc05300ea01b400c837b0d4a18cc03d8949057e25bc06c88a500ce0b3c0778cd080f718740a582910ca21fc43fe83810ee22f4403d815d060e08ec043809b857e225c4a888fb183e0a9c430408791fe226c11583cf12b101ee148814b00a6026c32887fd0ee22f44194832501b222940c1885d0d3a323c11d889280eb01d40298329064a0284043863b0c6602f45aa85f10bf21b8c03d40bd836a01b402986c7015e25f436f824e810f0284043807500a6095c05e815300da2d54191832504fe0d944f286d3137502f6029825706520c8c19285f10bee17e4379853900f7157c05e80d500f502f619283290be217e42af832301ca02f40d1836513ca26ba072c1b5004a0044465819702262d0205ec5f90bee1b1c113806d06460c94227813704fe0d944f28157137605b40e340a180ea01b402980a104ae038c44f84c90179038e029825700da0ca4191801906f60c9412181030d3a32e40578b550bee17e429c8c0106460c941b289e5038a26ec1ad8907071624fc2e78bce814301d403680530652009400883250c7618cc31f80a11316227c49682490d3a234c0cd898f02ee1c3c5a085f902a50286029863300ea028429480bd96aa17e40af40a1810e014c31f863300ea092405081e516a9028601280750492090c1bd80191972014c31d863f0022066c2fb85f90381021e0368053010e028404b80d90e9e259449e806d057e261a050c06d130e01d402980a1127a02ac30e863b0c6627cc07188af02ea02f2071c2490596238a05ec9fb044e15e416582e1047e238a055c06d130e014c19483270c3619dc05e40a180ea01b4029863f04ae02842fb85f516aa04ac05740a180a618fc036898700ea1a9c12b8a0305be089c1948323064a1b1c2f885f90de614e42af89fb13e603944fb408780da01d4029801906f6019c04380a1114a0812050c0530cee01b44c3887906f600640338323004a00440b0874f127a0b2c4718249047e1b7c2e180a10332244c2fc8a6313e5021e1c1808712ca01b44c3805302c21d3c15f893c80eb038c5aa807500a60ca419286f30dc605240ea80eb0d3a04ec055811902ba06cc09b8291060e1dbc3fa88c903f504b604d88c90ca2188c49a411980da014c1c1832700320dec06c8161097e026c059812d059625244a8893510c2046449c40ab80da014c1c1832700320dec05580d902c212fc04d80b3047204b2055c239015504ee09b806d00a618fc3a7829b187e027c0b0877503160364045815d027605cc4b7896712d60396148829f01c905ce160879711de236c147829f18a9057616f82d912ed04ee09b8239046623bc46d881f118e25e40d48ba9014a0a02075c1d50292038c5aa805300ea04dc1948323004a0044075863f0e9e027c09d81970b7614e42c688208277014c31f8b550dc61bcc194832704c205bc14186910c3629c433288ef111e23dc47188e703c6319a096c8ef11ee236c42c88df02330a4409640eb80ea038c0a481d5027605745aa80530dc61bcc00c837b0212046407586770fae34ba075c10900ea0e0c01189b905d203aa0aec0750022008c4d4413b804a00440c98b5500a61bcc036863d02e6026c04580ed02c222f40fd816f02760b440ae416f86520c8c0b741fb905a24a204fc09f02e5078e16f87f10ffa0e043b886b3060e08ec053418380320dec1938383097e02cc14886510fe21ff41c0877103c6060c5e8892483070a4416f849b03061ad44e585cf1215078e5e8890e8307126c09686b51102173c42e414980a6336c03680e316aa014c194832303c6060c2dd85390b1e16340a482db12f5060e03680e316aa060c2f9827e830701b4469807500a600940088a7113fa)))) (q (q (ReplayFast.packedGroup 6 0x1b444d9409d803e00640298327064a19c43ad409780ea007c5aa80530c76095c04b809b93661b444dd409780a60c9c31d80230b02163c2b4816f02da01d4147801f16aa0064192808d0da222ec50b814504762ad40d187451a0a06e40528885095e1092046c0530c76008c2c0858f04ae01d451388c3143e188c11d814280f701d414783e5003e01c45aa801900a60c8c1928a0b1356051436889e5035a15a4372825710fa1e0403d408780220f9403a801f00e20064029832906460c9c19284550c66040c17f861b028e1994146823b004a051404389ab13be27942b4858502e2068c5034087865a18b44d183d518a61c9c39687e9192613fc28181bc804b20cc1968840802301d400c8447085e1124008828f05222122008c075003e2d5400c80530022009431d807b141621044ef81450da202a406d8a130e0a1c9c372897d0ad221f448a8513152e281a012c075003e2d540298329064600943688a0b0b76163429c402580a6095c012858d142501ee31d863f1281009602982570046284a008c323064a00442b48364802301d400c805300f6004404680ad0596207a008c07b011618b427e801900a600940088087129218fc056877504ce0a6c0cb408780ea007c5aa80530da2194c3fd890d010e025c4f780f51271025e0668074810f014c41380f510a101ee316807500a601ec04386530ff6243404d82570c7e24e404b88268137007c5aa80750da227bc4288097828a13e2043c075003e0064029894913ce212431f81450152095c0648a270e4e1ca4670820d1932033c51f8499110a11e40a884ea80f701d400f805304a201ec4f38849028a02a4688817702aa23bc45d85c30492165c302407b8c5a01d400f8b550032014c32987f30ff6083448682cb060a01ec05688de80f7007c029827701b611e436f881e80eb007c038801900da014c09e899300ea01ec30e863d0c7618fc4bf898b125a0cb4145897b085e11243298983105e1fcc054808d041a1c443828277093204dc23c84ea80f701b400f8019027a264c03d80870b1a262c3108597113e0a542c3898f00a6095c4cd807516aa10ec21784490ca625fc4c1882f0fe202a469487110d561cfa043c07b00da007c00c813d132601c40298323064e25ec043889f0b1e262c196897f091e1034213843f0116260c41780a9033e1bc4123408780da01ec4bd8087131e007c00c813d1326014c1918327036a0a542cc816f02da2ad43a5874d121a1ff4117897f091e1034213843f0116260c065882e810f01b400f8019027a264c194832504d21a742c08903113e262c11881a10c42268203dc06d04fd01d6036801f003204f40298329064615a403a863b156d01d62b489930e1e262c2bc8bc28047014c1948b9a803f014c37b801980ea007c036807b00a61b1c0388019015e264c338825712fa1cbc31e863f1206262c4bf892d065a25ec0118087113e15e40ba8bc0810f01ec03686c700e2014c00c80af04ae18f44bf83290ce21cbc4c5832d12f618fc496899312fa240c00f83250d3a165c4c7870f034a26243f88d29133a17342fd40239316264c1948325044e08c444f869d0b2e263c2fe870f09de06942e6854d13110066363806d00f6014c081889f021e20bc008801f0cb2262c00c80250046125406e897f125a0664051886e803f0064029838506ea0ca400f837b0fed01ee00f8329070a0064036807506f60dd402983050fee1b1c038801100f6017c07e809b03b208fc465832f010e13dc04b85ef015e337c04f409b860a0c0c614407b803e0ca41c2801900da01d41bd837500a60c0c3fb86c7004a004403d809b013a19a405786710e5e07f40cd409f859e1b6c102409d8032014c0128011020619640cc8c1901f6320a04dc07b003e0ca41c2801900da01d41bd837500a61fdc36383270402021c0ac88830c660c6430d89a50cee0b2c467407b803e0ca41c2801900da01d41bd837500a61fdc363807b010e025c057809b049206cc44188dd0db6259204dc05312fa01b40ff4097803e0ca41c2801900ea0dec1ba80530fee0c9c31983190c36269433b82bf082a02aa043cc050cd101ee00f8329070a0064036807506f60dd402987f70d8e0094008807b0cd6095c0578659138206644658c1901f601ba03dc01f06520e1400c807506f60dd402987f70d8e009400881b50492040c07186690c76066a03ac01900a60ca41938b550d321a4c30d401980da014c1ba801100ea017c03d863f0e9e027c6138257012e021c00c809b04de057404e885113ae230c147823b060e12143b7808b0fea306450c8a26813b006403d80530c7e095c008837500ea017c043809b04de05740c8874f00da025c61380a1107a22bc4b289f3047602745dd81aa8143014c008837500ea017c03d863f010e006404d86a50cca095c137815d03221d3c0368097184e027c053828f0142078c4ae89c7114e069c04e40a79056206c11d828d060e1db41c08c1f1856205c24c849b039e20e2050c05300220dd403a805f00f618fc043801901361a94332825704de05743a7806d012e309c14781e31432029c11d809d090a02844b740a780a601ec1ba801100ea017c61383d9117502761478327064a08ec18384850ede1db4045872b07021dd460c8c53185609e439989e68033021c029807b0c7e095c1ba801100ea) (q (ReplayFast.packedGroup 6 0x9640a985eb02a30f0c0a1cc7b1331035e2f580d7078601c46b288d519f5035e06b85eb0251035e0a985eb02b626640a9814d029e054403885e90bd60f0c0258cb900d218242ed85df0e0e050c06b88188287170c0b58953028505ae6268b6482b7053403888d5144a26640abc14d029e0f0c65c811d0bb60ab4220857e828729b45828ab10d9a2a4a099c3c3114201a42ed8ca2826304c45168a8a826304c416682c7150904c653b82c314f5035e02580d70afd04a63b98998823b01a4446411382b62b3a057c30b15a9021604285b704da29f41628a86810b0c0453c85b680e302142f38b3502ae01c42f580af0285036e01d887a815f17ac02b83af10c62d3c5a280af01b60d645a340db81fe0472057c46708d2015c05740d788520d3a057c03b122e0ec45144071966a01c4042c0a1169101c62f5814302ae015c1d7886300e211b406780af0bd6012c09485e700d21dcc2598a351402186c63e835103a62d2c06d8407010a0a0432d825d01ae114c41282ac817301e456f407180e2051a04ec13101020272038c157075e015c0ba80710076044c05c407182ae05d40b587c10bd601c454080db1a7205c206dc11d16ae036c57d407182ea1f040ab8057075e218c09985eb03a6012c1e18777114217a44a980710cf6176c2bf834f02e6291421a8a4702da15ac52141758ee6055c02b83af01ce218a0b9c04b02e5044e0258057075e218c1e180f9190a01a413c811282e715fc217834e82e32d5c1ac8b5e82df048c35d84bc82db292c5248a470d9231a20b5c3af00ae03e401b80b980960f0c034877302aa05ac05c416989a6347a043c393010d057e454886282bb176c6a741578142057456485eb02ad057656185eb13322f8c09f415b80fe2d7a0acc40f0949055e03f8b5882ab1adc033401f803e2e7c03c8bbe803f01fc00f41538bd604ea050c0a1164a02042f58b44814302842f5813e814302846648ac2829317ac4cc40e587d200cc0e840a181ca17ac2f3833d13ca02845a280f901de04745878af716721c6c07e8b4a823b077457c8b47169e095408e40a18bce0cf44f2814b158a0e5c5ab8b5f166e2754050411d836e0e440be40e581ca17ac07c814b1689039608e81470bd6179c07e803b168a2cd41d983a715f22d3c5a58357036e0e4c018878d12ae256c5aa80e5169904762f581470796167c02c88ad029204720a5c07f158505260fb848d0a5504760fb81090796167c02c88ad022e11d423980670012245c08e41478bd6050e56f8079168905061c98bf4827f01fc5a2413d8e362b5a054c0a919f104ee5f58081190504de1f383eb0f3d04761d3859f10fe172c2f4811c8267329430c84770c2614fa018c3b90e8200c2038c0a900e21a82096c05b1236029208ec0a90d41044e0b58089804e0f84044406d80b2167c1e588ad0d8a0f6c0208535074e172c03680a90396359408983f8823302cc00884f2822705a427d855b1a2a066a087c69311c9040e1fc86b9101503d63f180411452349c1fd40eb88c220da068c5a301a1039609080e389d20f2c034899101a62a8a06ec4d3164900c601881dd04aa05e40ee8255100d036e38d8b1281b30d4419e84cf13c900e656f8039168d0356347847f0fdd033e1e380ce81a311bc05240cf88de169c05240cd875a015c23283c90149032e2fa8aea81931a3c01d83a914ae0cdc1f284fd0b6a063a063c1e90f7903165768003172902f60f5809e8023004437040b9802202e2059c011167902be0088872815b004429740ab802222d2054c0110ce5029e0088180814b00441c640278022009a036c0110b9619cc03640a3896a0092050c5090239027e1ca8c9a813b2b6c03c8b268137099c6028a4f07fe116204bc725012502361a8848a81171a0415d408788ba131c241407b88ba131c0e8407587fa0082023c68f072a16cc3ca804680e3184c23b406d832e06540b486450c35014e32289f8804b004433d86790d81008e5508d2d1519007e0398be680332e74598401180ea007c5aa801900a6004401184470876273c36889d70dca25f4144825710e2242c31f87c309be1c24056882d12b9008e0088075003e0064262806d00a60c8c1928023087a112c08182ff086209ac1718835114e271c4df89e5047615ec05485851a0a068c4e54023802201d400f8b550032014c01189cf0da2275c372897d05120274438890b02661152011c075003e01c400c805306460c9c192863d091e10fc12b840d0116008c0a2807b004a031c26f80f90e621ff44f2854700a6095c2b48087144e3524509408786460c94669805300ea007c0388b5506520c9c368808716ea2dcc30d867712de0b041ce4087803e0d4c038407b80ea007c04d8b54804b0514068402380ea007c03d8b5480230f9403a801f00e22d5400c8011004a112c2198023010e06b436889b3065a282a043c01100a6006401280750dca25f4043815b06a9021e00c828900a625f437283e5003e01c40088025089610cc0118075065a0dac09989148047014c31d8257004602344dd402380a618ec01185810b1e05bc0b68075003e2d5419286d113ce26cc45d8a1707aa0a3411d82db156a0cfc2f7874516f633843558412804b004403a801f16aa00640438431013a009404b807b90921b44428402587ca01d400f807116aa009403d81ad065a) (ReplayFast.packedGroup 6 0xe4c34687a302821aac3d887ab0fca1e243c386dd095215c403185d681bf01bc06f868f01da001c028807303da2eac56c8c9f00023432003c68f0b3a0edc2e6839315722af40098acd0222001c04340df91b22bb40398ad0804f0d7401340d3822a037a033c3a70a6203a2027c35d007e101452c83388027004c1ae83c107ea107c26f88030012013c6598561066e18541bb85010972048c35f866101a6197a009c35f07820fd420f84df009e004c091836100cd031e3ef80c6809b11c400a88dd009903a645c812c804f15fc0258059007623f452b81af004e1dca06fc3b5098e129a009c3c109be0fd420f85010012004c1bf851c819f1a3c0f480d481870d7410b83c309be107c401816f0ab2034c081845081330ea402b835d0fc2295c04c8641101e030c1ae8a570fc20ea402b8803019e227205ec351017a28d2055c4c70ee6043406f873b0e72103c3c880ab146902f61e2804b0846107c0aa4037923e00dc082409587ae02f2013c095004d035e1a98ba281ab0e54023879506e22fcc1e840b7869614f405b4033970a051401940c38c321692060c351061d02d61ae855481671eac00d40ad8d1e0282019c0830a1a09540bd8b8505a6058c0b280c301820acc15880330eb902ae1a8895a815307243d78894802f0d7c43d83fd001a0ff41d280170811029e03f8ad0811b03f469240218fc2023401040a39a6e0e6c06a40a192b6138404340998c2614ea008c3e900222252045c02b160502261ae88a1066632d42bf40258742009203ec87715a501c603b8aee807b0f1402586ab076a13343c5803d0ba21e1c10185450f8a12ac1a7406d80fa2b6a01ec3c5009613341df86ab0f261e2c2e887e50f0e15142ea834f06e20562019c03504aa020c09b8092804b00b40f387188017179c005401f86fa028a00ec3990339006e1cf80ea802f11a40874011873e1ffa007c35f002d002e2f48071199200440078071001617ac2e1853500820114418819503360a840e58d6502cd002e050800b001e004411480710bd600942dd85c300660d946628b7714d229942bc8a38802301c4664800f002205242e180710bd601b2008c01d0142002c0078011015a0164080801a802317ac00e83c701120284005800f00e2167c0198365003e016400881130b86170406880a508da00f40e58d650116186c693855b1a1e34544ca8cb88117170c308869d004a2994534856b14cd00f61b2896d0e4204ec687811e802304ac3af8633032a1a842e48010803b01c46648071003a250c038801d0d8a17ac1d380a10016003c4d686750079007600785c30bd60284005800f003a01c405580250ebe00cc1b28d6514d229744b486d114d50076044800b001e01c42cf85c301160f7c3ec80991992007204cc69501e90076038800f0b86022c1ef801d011206542e08149079602a2045c07119920524044807107960284005800f0b860654095872106ca022a044c5bb001f17ac0078088811732e4687896d18c9013626f8402801f01c400781470b7a046201ec0b3003d003e2f4800e804b31640f08bb880372f240398bfc801f17ac00783ab014e006c2ee800b0142007c110813b1322009200dc0a1001601c400789430bd600cc1b280a7075602ac01e801f0166122442d801a807b028400585eb001e029c04580ab025600f418b82a5062626444cc403d8756167c2e580710016028400f8221079602cc01e804d08ce122446a8099197102ae5e4807f16c902664a183650066343c69381310156026436586d3151d029e6648070811701c4005800f0bd6028400f85330a420eac41480b2801f003c2f5808980e2167c139800b014204fc564404d8552022201ec5c501661a0407482b71aca23540c6403386a20db44f2400f80e233242f585bd0b7e003c038800b0a661484050859f003e04ec1e580b304a601a408e8d3f0cae22a4150814f0212238401e871e801f16fc2de80a1001617ac03885330a42167c00f813b079602cc4c888a9023a003c04282590211006e5508a9f0d922a72007c3cb0e121a0415c827b043213d2005c5e7001e002c4da80ac801717ac00783ab00e202d41e1859f01ae01c400785eb0016167c01982730275002e05380710bd6002c08381f502b5002e03880a70bd6002c13a810703ea0542005c071014e041c00783ab0bd617a423583c30b3e139400581cb030e05fc07d801b0bc204d4044808b02c225a433d8d088017003c0538071020e07d42f5800b0d360ffc099804d025104ce32d825b0c8d002e2728071016a20a41a2800b003a03ec0cc82630f661a8c0b0410780e2003c2cf83ab0bd602d41e185cb01af08843fb40a7801e17ac019c0710a6602d44148221068900be019802f1575022e1e1821700cd02266b281cb03ae325c0d485e480cf013449b8280801f01c4664807101ae14cc05a85bd001e04cc084401b80b2012c04480b2801f17ac2f4800f02b60c5a007c5eb01ae16f40388533016a0f0c0998107001e09640a1400f80e202d406b85330b7a04cc2dd85bf001e006c431808b0109003e03880b501ae14cc2de8133020e17ac4cc803d0786016402580670eee009c053814d02ae003a094c129133104ce02d815e82530f0c03387770265035e2f5812901ae04242f581530275056e0a7812882a7045c4cc40b7816e009a06bc0d700e2))) (q (q (ReplayFast.packedGroup 6 0x2d2c48f8009005e0d441a9876b169100be07780f9001617dc0168b1f0e362c22016cb5517462be2015cb170e362bfa012cb45000200941ac803f00022d14015802506a6142c4b88b48805700045a2802d15862d2c012802b06a6002c5a98cd906a22d24450857f146a0f3c1018545081e17dc5aa804f169900b65618001168a0094109802b86b201cc0654025804a00b4017802b15962b34263845d01ca03b455d402b87c601cc574802b015d00be016802501da00bc5a580ed00160104022cb8d08f601ea020c9710bee01040158b5480832dd458180d7171d00b6012800b01da013403e850b15962aec5d18d0080571a340504025969600940058b5319b20edc2fb895302822d52012c00b072227345658ad3157a11842fb8bf915a9005e1d7805707920344092801511da2032007c8a1078a03342fa81b11a3900060008b44801b019c05b4001968e00040068b4b001e03f45928017001601d427e80ff11fa2d4457c8b3505aa026200bc0fd002e007e5a4800316a5005e07e8086801f00040068b4b001e3334005801f004d003e0068027001e2c940478b32801f0004006800f1696009c5a48ac3162a03ec5a8894304262d341cb8af9169e17dc1ab8b550b8e2754012400f96a62d2c0138213001e2d24561801701e203ec2ce8395166a215c27e81ed0b621c2c3ea8af300aa2c0a00bc0f10b3a005a007cb4b004e084c5a48ac3001e34ac59a400f81e2003a012c78d0e2a14da00bc02b002e0092015c39500562c6a00bc395002d00961ca802b1711003e0f5802d0b3a003c1d1868b0bf22c82007c59d072a003c00bc0550e262a0a007c1eb005a01442ce8395074a2a0c07d87130e2e0e8c581876305561a14345808304aa116c5c7809309ce136a006c00d0002036c5a5400d8002003c5f1806f15be2d2c03983c300160e941ae890110f60ff4199888b09ca03c441d8abb001200a40068acd157a2b043e9834d0106108c2c1834704aa02fc39b8224801f00045a5800f002e00940208059078a0112020c06d1585009601280179586217c666835d1076005c0448ad715de2bac5768b5d15b9005e020801715ae2bbc576826515e1003e0008b4b00c2003c0378073004a2b42007c06100022d2c0378073001e03c4567888b159a2b4c2ce885f15762af4041835d10762b040f4809f0f960892007c88b159a2b4c42f8abb074a0d7c048800f158221ec1fe801709ca003424b8ad50136102433884cd0d561eea00fc7e7001201a42f783a507fa13945148d21003e0e1c2d384970c7617c434f401f93221f1c1d28215079601644c685e50be2007a022c87b06ba0ccc1fe800d0a6232ba020c35f0afe155c20580910096046c678830d039a139404d805c804b0ff443d835d06661394006851f0a620ff41d3895f122d00060008b4480430104504852308520cda003c3b50155000623c8b470002018c0038cc11122076c5a4802100062c9406e8b53008a04142f780d90be2009434780d4804b2c742308024808b0e4c0018b530f8e0f2c1d48cc103b6224402c867f01ce02942cd804717160114064404780062d4c1e583a900b21f1c07380a50b3633040ed889103862d42010cb49076633040ed889101de00844998cd9169a17c45a884c716aa1a3c0608140804303bc66081db11222d4c1098020808b0d44023400780c62d240038ccd12662b0c02285f1084101162f7800b16a22d3c34781ed06ae0352012c3b3172201945cb40079692018c00380031665001e5a4806300a62b0c190800716a6084c0288b51040e2d32003cac3042611e401280ad000e2cd2012c0450211001e5a684c707262a0c012871516aa1e3400385f9169d01961ab814080a72d2419080631586013402981ed01da022a029cb5100c6013408b809503e20db429a86c5008a110c21d816100a61e844ca824100c902b65a18b8d004a17dc5cc4095969a2cd401285f716a9022e347808b171a2c2422e84c70375022e028820701162eaa031c063012a134404cc5f116a90256031800b004e23f404a8b510d1e33040ed8b11166a118406080ce812b03bc0434063804e018c5a4832111fa22445a88b531622031c59a4071962227740594063804e0e4c0778b2501ba01c403b889111fa33045768add03b616740678351019100fe2fa8ace804f142c561400786ae3352000cb47000e009c5a3800717c62d1c003803f168e0004003404f8d561eda000c04f1666013c23c810b009632fc0278063198e2afc5968051175600041034063809e23643b38ad0809f25c401fc479021222841ae804f0afd001e003803f16a6018c043cb2500ee2b7a031c5ef001611e40778cc103de026201fc00700de018c0098ac300e62bb457481ed0d1e131c22e80ad010e06ec1a887b115ae130401f840513b20da2009c0c30025018e005807c800f0e4c00388911982076c03180190b3a025456d868f09a603241a880d4812b01dc59240638b9a03bc0098021876e2d342638cd90726008427e8b5111ea1f6c2608cad0f261202015c02d03d60252003c5cd01be01bc00380730056004c574402b80e62b5c0158bab01d22bb2003c0eb00de17340038ad10026018c56640eb81be2b0c0398ad700562eac576807300de03a44918ae881d301cc1ae836d15ba0094057c5f7015d018e55c85f5159e340422e84c7076e) (ReplayFast.packedGroup 5 0xc664801506a62d2c00b82270016002466b8010802f0d4c1c88af9112a1de43c7895b0dea2c62008c0f909be04844a38cb71a7a010c10e82fd097a103c1a18783041200445a5401580122dcc58b8b3b15fe00ac230803504aa0fa404183cf012e0072004c009001f34940014009801203f4002400996960024001807915be089c00583c500961dcc0868555079a0d441a7840f169a034c4ad40098006089c004800f0139004644a8af8801f000c00583c10096107c1a78227079900260018609017100160a58003968a00040118003001e0044592807715be33341d681d901fe2c9400f800b0fce002402f81db166a0e445a88af90e0609542868cab194e2c443be877b000a1d0c3b487230065003e0118003001e004607b8ccc801f00045a2802300062c9403b800f17c62b7a007cccd075a076459a807715be33343b98589001e2d440f480bd11322d4a007c3c500961dcc1d681d901fe07cc007815504f202c405d825f0bee28f404285f50d2a0bdc2498d0b08a5000e5a580250036008c5a2800100060054079800b00320044269807715ae1a3c2a98359004d004657a85ef165e0d642828010802b000c00587c7005a03740928353002a1a3c2a980f301422c0a00ac125065603cc0c24003802a021c0b480170d1e03cc5a983b700062be41f48553031e0d443d5878716922ffc5a6401781e62d44592891f0052005c01b803d16f60d4c022403d800606242fa8b76806f2c240018afe802f0ebc02d83c50ee6039c05285a115f22d4c450820f031217d42b08b890afe0d444974015810e11c403080170792049400a88dd101a1dcc09784c3114a2c9421980370d1e091409c4037818a2de2016cbe31691009e2f78aea80372d2c0128023168a000401b8087004e03745888be307222d445a4801b07660d4c656879107a1009e18f8b2509a62d4c0388b50804b3334011c02501e2009407e8027004a2d140008ac300460d64093802c8047142c0938b51007a008c588403d80162d4a011c5f500160e4419580fb09ca17dc5a68af916aa118c26686ab0b8e1e3401e87150e6a0d9429b80e10582008a016c03f16a1009e01280fd168a084c0134025805a00945a28001008e03bc5a58b5100822c441ac8b4f0d1e013452d404181f2010457980a91631011e01680ef004a00040168b4b16a2011c027835306b22d4c5a783491691013e3478b11009b16741c8831f08c227743ea87ab19ea16b2023c0f91622010638d8af8805f04f456c402d958600940008b45024e2d42012cb45000200940178b4b123e00a407c800b0bee00b41ac803f8bea2d3a016c02d008900be0128b450002)) (q (ReplayFast.packedGroup 4 0x2d2c00480030002002c00285a900d6089c1ca8363169e0d5c1e8878d0f0a10040514007800600040408b25128e01241e48cb7024200142d48cc10752089c0fc821d05fa137c25f84bd08da001a005c009000600040408b2501de33040ed808d000a2dcc58b868f08c2030406a400980060004113800b001e26640018001044e00240028003000201e463a8cc115d2076c22e868f01820282007c00b0006000411380130139002e56188a102ba000c0008227000a16a400785fe800f11bc010400596a2000c000800b000e020403c8b25000a0ebc6648017002200545a58b5315be00ec07c800300022cd45a78af906ae06dc01887830f1a1fb44ad8043128e2d3200bc003000202340024011800a0e3c00a40079692001c006c00301720002003c00300020044006800701fa33ca003c00d00060004679800d002e2e2c0088b8301f203bc58380071639005e0018001001a1824679400d80220054005803b0a4e003200ac003168d00460018001014e004400580030002089c05a40118006077c000400f86be1f842c0857e801b0d7451a841d11b20e9c02583c500b2003419b400981fa0272001c00300f200240018227065600e2004c005001202340014009801e002407780048013003c0028cc9000603e403c801506a62d2c017800501f2) (ReplayFast.packedGroup 1 0xc5a38003000201fc5618003000202345a58005098e00345a6800509a2000c0008081164a048400380e316a900160018001011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26973 : (runProg 6 (evenMask 217) (s26973,get4 s26973 0) p26973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h68 h78 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z5977 u4 4) u21 21) u68 68) u85 85)
  have u89 := (R (R (R (R Z5978 u4 4) u21 21) u68 68) u85 85)
  have u59 := (R (R (R (R Z5979 u4 4) u21 21) u68 68) u85 85)
  have u123 := (R (R (R (R Z5980 u4 4) u21 21) u68 68) u85 85)
  have u30 := (R (R (R (R (R Z6807 u4 4) u21 21) u68 68) u85 85) u94 94)
  have u40 := (R (R (R (R (R Z6810 u4 4) u21 21) u68 68) u85 85) u104 104)
  have good : Claims4 f s26973 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1147 u94 94),Z4670,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2156 108),Z7167,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u120 (R Z2909 u104 104) 120)⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z4236,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5636,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2351 u14 14),Z7786,(R Z2351 u14 14),(R Z2351 u14 14)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4378,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1606,(R (R Z6758 u4 4) u68 68),Z1606,Z1606⟩,Z2547,Z3313⟩,⟨⟨Z913,Z4522,Z913,Z913⟩,⟨(R u101 Z1897 101),(R (R Z6870 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u120 Z2674 120),Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1198 u85 85),Z4722,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2203 108),Z7399,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z505,Z4274,Z505,Z505⟩,⟨(R u91 Z1425 91),Z5773,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2394,(R Z3207 u94 94)⟩,⟨⟨Z759,Z4416,Z759,Z759⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6778 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2574,Z3415⟩,⟨⟨(R u27 Z941 27),Z4558,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1914 37),Z6895,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u101 Z2732 101),Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1232,Z5381,Z1232,Z1232⟩,⟨(R u108 Z2263 108),Z7483,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z566,Z4310,Z566,Z566⟩,⟨(R u30 Z1502 30),(R (R Z6717 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2433,(R Z3260 u123 123)⟩,⟨⟨(R u8 Z786 8),Z4448,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1786,(R (R Z6802 u4 4) u68 68),Z1786,Z1786⟩,Z2592,Z3489⟩,⟨⟨(R Z1014 u4 4),Z4594,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1995 101),Z6979,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u120 Z2793 120),Z3763⟩⟩,⟨⟨⟨Z300,Z4204,Z300,Z300⟩,⟨(R (R Z1355 u89 89) u94 94),Z5462,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u37 Z2285 37),(R (R Z7594 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u108 Z3098 108)⟩,⟨⟨(R Z643 u14 14),Z4342,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u27 Z1564 27),(R (R Z6736 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2471,Z3291⟩,⟨⟨(R Z828 u72 72),Z4484,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u108 Z1852 108),(R (R Z6826 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2642 u123 123),Z3577⟩,⟨⟨(R u30 Z1109 30),Z4630,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2109 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2845,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z4682,Z1167,Z1167⟩,⟨Z2160,Z7228,Z2160,Z2160⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z455 u89 89),Z4248,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1397 27),Z5671,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u78 Z2359 78),Z3172⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4386,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1640,(R (R Z6762 u4 4) u68 68),Z1640,Z1640⟩,Z2557,Z3333⟩,⟨⟨Z922,Z4530,Z922,Z922⟩,⟨(R u101 Z1902 101),(R (R Z6874 u4 4) u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 Z2680 120),Z3668⟩⟩,⟨⟨⟨Z35,Z4074,Z35,Z35⟩,⟨Z1202,Z4730,Z1202,Z1202⟩,⟨(R u108 Z2251 108),(R (R Z7411 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z522 27),Z4282,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z5780,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2406,Z3211⟩,⟨⟨Z770,Z4424,Z770,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6783 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2580,Z3433⟩,⟨⟨(R u91 Z967 91),Z4566,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1938 101),Z6936,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2753,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 Z1240 120),Z5401,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2267 108),Z7503,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3052⟩,⟨⟨(R Z588 u44 44),Z4318,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1509 30),(R (R Z6722 u4 4) u68 68),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2438,Z3265⟩,⟨⟨Z796,Z4460,Z796,Z796⟩,⟨Z1812,(R (R (R (R Z6809 u4 4) u21 21) u68 68) u85 85),Z1812,Z1812⟩,Z2600,Z3512⟩,⟨⟨Z1028,Z4602,Z1028,Z1028⟩,⟨(R u101 Z1999 101),Z7008,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2799,Z3783⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4212,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1364 27),Z5470,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),(R (R Z7629 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z660,Z4350,Z660,Z660⟩,⟨(R u27 Z1571 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2480 108),(R u120 Z3295 120)⟩,⟨⟨(R u65 Z866 65),Z4494,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1876 37),(R (R Z6842 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2647,Z3603⟩,⟨⟨(R u30 Z1113 30),Z4642,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2135,Z7113,Z2135,Z2135⟩,(R u120 Z2887 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,Z4690,Z1181,Z1181⟩,⟨Z2181,Z7254,Z2181,Z2181⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z481 u14 14),Z4258,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1401 27),Z5716,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u78 Z2368 78),Z3186⟩,⟨⟨Z739,Z4394,Z739,Z739⟩,⟨(R Z1653 u94 94),(R (R (R (R Z6766 u4 4) u21 21) u68 68) u85 85),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2563,Z3341⟩,⟨⟨Z927,Z4542,Z927,Z927⟩,⟨(R u40 (R u37 Z1906 37) 40),(R (R Z6878 u4 4) u68 68),(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,Z2688,Z3692⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1207 8),Z5010,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2255 108),Z7428,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z546 91),Z4290,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1450 30),Z5850,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2418,(R Z3233 u59 59)⟩,⟨⟨Z774,Z4432,Z774,Z774⟩,⟨Z1735,(R (R Z6790 u4 4) u68 68),Z1735,Z1735⟩,Z2584,Z3439⟩,⟨⟨(R u91 Z980 91),Z4578,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1958,Z6955,Z1958,Z1958⟩,(R Z2776 u56 56),Z3747⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4120,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,Z5409,Z1307,Z1307⟩,⟨(R u108 Z2271 108),Z7526,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u108 Z595 108),Z4326,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1518 30),(R (R Z6728 u4 4) u68 68),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u40 Z2449 40),Z3271⟩,⟨⟨(R u78 Z807 78),Z4468,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1818,(R (R (R (R Z6815 u4 4) u21 21) u68 68) u85 85),Z1818,Z1818⟩,(R Z2619 u59 59),Z3563⟩,⟨⟨Z1037,Z4614,Z1037,Z1037⟩,⟨(R (R u40 Z2032 40) u56 56),(R (R Z7069 u21 21) u85 85),(R (R u40 Z2032 40) u56 56),(R (R u40 Z2032 40) u56 56)⟩,(R Z2827 u56 56),Z3792⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4220,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1374 27),Z5508,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2317 101),Z7657,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u78 Z701 78),Z4362,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1585 91),(R (R Z6747 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2499 57),Z3300⟩,⟨⟨Z896,Z4506,Z896,Z896⟩,⟨(R u37 Z1885 37),(R (R Z6847 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2655,Z3619⟩,⟨⟨Z1134,Z4650,Z1134,Z1134⟩,⟨(R Z2140 u44 44),Z7131,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u120 Z2894 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1194,Z4702,Z1194,Z1194⟩,⟨(R (R Z2195 u44 44) u59 59),Z7287,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z497 78),Z4266,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1421 91),Z5760,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2382,Z3196⟩,⟨⟨Z754,Z4404,Z754,Z754⟩,⟨Z1657,(R (R Z6774 u4 4) u68 68),Z1657,Z1657⟩,Z2567,Z3376⟩,⟨⟨Z933,Z4550,Z933,Z933⟩,⟨(R u37 Z1910 37),(R (R Z6883 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2697,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4092,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1215 8),Z5317,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2259 108),Z7449,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z555 91),Z4302,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z6713 u4 4) u68 68),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2429,Z3251⟩,⟨⟨(R u8 Z782 8),Z4440,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1762,(R (R Z6796 u4 4) u68 68),Z1762,Z1762⟩,Z2588,Z3446⟩,⟨⟨(R Z1010 u4 4),Z4586,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z6962 u21 21) u85 85),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u120 Z2781 120),Z3756⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4196,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1347,Z5443,Z1347,Z1347⟩,⟨(R u108 Z2275 108),(R (R Z7569 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u108 Z610 108),Z4334,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1554 27),(R (R Z6732 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2458 u44 44),Z3280⟩,⟨⟨(R u78 Z815 78),Z4476,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u40 Z1830 40),(R (R Z6820 u4 4) u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2632,Z3570⟩,⟨⟨(R Z1041 u68 68),Z4622,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u121 Z2093 121),Z7085,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u120 Z2837 120),Z3813⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z4228,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u91 Z1381 91),Z5596,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z7763,Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R u78 Z708 78),Z4370,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u91 Z1592 91),(R (R (R (R Z6751 u4 4) u21 21) u68 68) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2532 121),(R u120 Z3305 120)⟩,⟨⟨Z904,Z4514,Z904,Z904⟩,⟨(R u101 Z1893 101),(R (R Z6853 u4 4) u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2662,Z3635⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z4662,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2145 108),Z7139,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u120 Z2903 120),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨(R u108 Z2157 108),Z7205,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u120 (R Z2910 u104 104) 120)⟩,⟨⟨(R u1 Z411 1),Z4242,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1394,Z5637,Z1394,Z1394⟩,⟨(R Z2353 u14 14),Z7788,(R Z2353 u14 14),(R Z2353 u14 14)⟩,Z3155⟩,⟨⟨(R u78 Z719 78),Z4380,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u30 Z1621 30),(R (R Z6759 u4 4) u68 68),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2551,Z3324⟩,⟨⟨Z914,Z4524,Z914,Z914⟩,⟨(R u101 Z1898 101),(R (R Z6871 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2675,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1199,Z4724,Z1199,Z1199⟩,⟨(R u108 Z2205 108),Z7401,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z509,Z4276,Z509,Z509⟩,⟨(R u91 Z1426 91),Z5774,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2401,(R Z3208 u94 94)⟩,⟨⟨Z760,Z4418,Z760,Z760⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6779 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2577,Z3417⟩,⟨⟨(R u27 Z945 27),Z4560,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1915 37),Z6898,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u101 Z2734 101),Z3719⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,⟨(R u120 Z1234 120),Z5397,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u108 Z2264 108),(R (R Z7489 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z577,Z4312,Z577,Z577⟩,⟨(R u30 Z1504 30),(R (R (R (R Z6718 u4 4) u21 21) u68 68) u85 85),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2434,(R Z3262 u123 123)⟩,⟨⟨Z787,Z4450,Z787,Z787⟩,⟨Z1787,(R (R Z6804 u4 4) u68 68),Z1787,Z1787⟩,Z2593,Z3495⟩,⟨⟨(R Z1015 u4 4),Z4596,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1996 101),Z6992,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u120 Z2794 120),Z3775⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4206,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5463,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u37 Z2291 37),(R (R Z7595 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3100 u123 123)⟩,⟨⟨(R u78 Z645 78),Z4344,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u27 Z1565 27),(R (R Z6738 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2473 108),(R u120 Z3292 120)⟩,⟨⟨(R u1 Z833 1),Z4486,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u108 Z1858 108),(R (R Z6827 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2644 u123 123),Z3578⟩,⟨⟨(R u30 Z1110 30),Z4632,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2112,(R (R Z7102 u21 21) u85 85),Z2112,Z2112⟩,Z2850,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1173,Z4684,Z1173,Z1173⟩,⟨Z2161,Z7248,Z2161,Z2161⟩,(R u57 Z2926 57)⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨(R u27 Z1398 27),Z5691,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u78 Z2362 78),(R u30 Z3173 30)⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4388,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1642,(R (R Z6763 u4 4) u68 68),Z1642,Z1642⟩,Z2558,Z3335⟩,⟨⟨Z924,Z4532,Z924,Z924⟩,⟨(R u101 Z1903 101),(R (R Z6875 u4 4) u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 Z2684 120),Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1203,Z4732,Z1203,Z1203⟩,⟨(R u108 Z2252 108),(R (R Z7418 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z531 27),Z4284,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),Z5782,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2407,Z3219⟩,⟨⟨Z771,Z4426,Z771,Z771⟩,⟨Z1712,(R (R Z6784 u4 4) u68 68),Z1712,Z1712⟩,Z2581,Z3434⟩,⟨⟨(R u91 Z970 91),Z4568,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1939 101),Z6937,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2771,Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u120 Z1242 120),Z5402,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2268 108),Z7508,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3070⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4320,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u30 Z1511 30),(R (R Z6725 u4 4) u68 68),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2439,Z3267⟩,⟨⟨(R u8 Z797 8),Z4462,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1813,(R (R (R (R Z6812 u4 4) u21 21) u68 68) u85 85),Z1813,Z1813⟩,(R Z2615 u59 59),Z3514⟩,⟨⟨Z1030,Z4604,Z1030,Z1030⟩,⟨(R u101 Z2000 101),Z7023,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2804,Z3784⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4214,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1365 27),Z5472,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),Z7643,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z670,Z4352,Z670,Z670⟩,⟨(R u27 Z1572 27),(R (R Z6744 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2485 u104 104),Z3297⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4496,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1878 37),(R (R Z6843 u4 4) u68 68),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2649,Z3613⟩,⟨⟨Z1114,Z4644,Z1114,Z1114⟩,⟨Z2137,Z7114,Z2137,Z2137⟩,(R u120 Z2889 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3966,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R (R Z2191 u44 44) u59 59),Z7278,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z484 u14 14),Z4260,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1402 27),Z5735,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u78 Z2371 78),Z3187⟩,⟨⟨Z745,Z4396,Z745,Z745⟩,⟨(R Z1654 u94 94),(R (R Z6767 u4 4) u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2564,Z3372⟩,⟨⟨Z930,Z4544,Z930,Z930⟩,⟨(R u40 (R u37 Z1907 37) 40),(R (R Z6879 u4 4) u68 68),(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,(R u120 Z2690 120),Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1209 8),Z5020,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2256 108),Z7430,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u30 Z1457 30),Z5851,(R u30 Z1457 30),(R u30 Z1457 30)⟩,Z2421,(R Z3234 u59 59)⟩,⟨⟨Z775,Z4434,Z775,Z775⟩,⟨Z1759,(R (R Z6791 u4 4) u68 68),Z1759,Z1759⟩,Z2585,Z3441⟩,⟨⟨Z985,Z4580,Z985,Z985⟩,⟨(R u40 (R u37 Z1959 37) 40),Z6956,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R Z2777 u56 56),Z3749⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4190,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u30 Z1319 30),Z5431,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u108 Z2272 108),Z7527,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u108 Z598 108),Z4328,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 (R Z1521 u14 14) 30),(R (R Z6729 u4 4) u68 68),(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,(R u40 Z2450 40),Z3274⟩,⟨⟨Z809,Z4470,Z809,Z809⟩,⟨(R u40 Z1819 40),(R (R (R (R Z6816 u4 4) u21 21) u68 68) u85 85),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2623,Z3564⟩,⟨⟨(R Z1038 u68 68),Z4616,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2064,Z7077,Z2064,Z2064⟩,(R Z2829 u56 56),Z3799⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z4222,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5550,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2320 101),Z7737,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u78 Z702 78),Z4364,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1586 91),(R (R Z6748 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2516 121),(R u120 Z3301 120)⟩,⟨⟨Z897,Z4508,Z897,Z897⟩,⟨(R u37 Z1888 37),(R (R Z6850 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2656,Z3620⟩,⟨⟨Z1137,Z4652,Z1137,Z1137⟩,⟨(R Z2141 u44 44),Z7133,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u120 Z2896 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u85 85),Z4704,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2197 108),Z7288,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u78 Z498 78),Z4268,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1422 91),Z5767,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2388,Z3201⟩,⟨⟨Z755,Z4410,Z755,Z755⟩,⟨(R Z1658 u94 94),(R (R Z6775 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2568,Z3378⟩,⟨⟨Z934,Z4552,Z934,Z934⟩,⟨(R u37 Z1911 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2700,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1218 8),Z5376,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2260 108),Z7450,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R Z6714 u4 4) u68 68),(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,Z2430,Z3257⟩,⟨⟨Z783,Z4442,Z783,Z783⟩,⟨Z1763,(R (R Z6797 u4 4) u68 68),Z1763,Z1763⟩,Z2589,Z3449⟩,⟨⟨Z1011,Z4588,Z1011,Z1011⟩,⟨(R u37 Z1969 37),(R (R Z6968 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 Z2790 120),Z3757⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4198,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1348,Z5452,Z1348,Z1348⟩,⟨Z2276,(R (R Z7575 u21 21) u85 85),Z2276,Z2276⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z612 u68 68),Z4336,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1558 27),(R (R Z6733 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u108 Z2462 108),Z3283⟩,⟨⟨(R u78 Z816 78),Z4478,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z6823 u4 4) u68 68),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,Z2633,Z3572⟩,⟨⟨Z1095,Z4624,Z1095,Z1095⟩,⟨(R u121 Z2096 121),Z7091,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u120 Z2839 120),Z3814⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4230,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1387 91),Z5601,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,Z7782,Z2335,Z2335⟩,(R u121 Z3143 121)⟩,⟨⟨(R u78 Z710 78),Z4372,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u91 Z1596 91),(R (R Z6752 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2537,(R u120 Z3307 120)⟩,⟨⟨Z908,Z4516,Z908,Z908⟩,⟨(R u101 Z1894 101),(R (R Z6854 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2663,Z3637⟩,⟨⟨(R Z1144 u85 85),Z4664,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2148,Z7142,Z2148,Z2148⟩,(R u120 (R Z2906 u104 104) 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1155,Z4674,Z1155,Z1155⟩,⟨(R u108 Z2158 108),Z7209,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u120 (R Z2911 u104 104) 120)⟩,⟨⟨(R u65 Z434 65),Z4244,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),Z5656,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u14 14),Z7794,(R Z2354 u14 14),(R Z2354 u14 14)⟩,Z3158⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4382,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u30 Z1622 30),(R (R Z6760 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2553,Z3326⟩,⟨⟨Z920,Z4526,Z920,Z920⟩,⟨(R u101 Z1899 101),(R (R Z6872 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2678 120),Z3656⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4070,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1200 u85 85),Z4726,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2222 u123 123),Z7407,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z2950 57)⟩,⟨⟨Z512,Z4278,Z512,Z512⟩,⟨(R u91 Z1427 91),Z5776,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2403,(R Z3209 u94 94)⟩,⟨⟨Z765,Z4420,Z765,Z765⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z6780 u4 4) u21 21) u68 68) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2578,Z3420⟩,⟨⟨(R u27 Z954 27),Z4562,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1936 101),(R (R Z6933 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u101 Z2738 101),Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u120 Z1236 120),Z5398,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2265 108),(R (R Z7491 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z586 u4 4),Z4314,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u30 Z1505 30),(R (R Z6719 u4 4) u68 68),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2435,(R Z3263 u123 123)⟩,⟨⟨(R u8 Z794 8),Z4452,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1788,(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),Z1788,Z1788⟩,Z2594,Z3508⟩,⟨⟨Z1019,Z4598,Z1019,Z1019⟩,⟨(R u101 Z1997 101),Z6995,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u120 Z2795 120),Z3776⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4208,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1357 u89 89),Z5467,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2304 101),(R (R Z7601 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3105⟩,⟨⟨(R u78 Z647 78),Z4346,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u27 Z1566 27),(R (R Z6739 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u108 Z2474 108),Z3293⟩,⟨⟨(R u1 Z840 1),Z4488,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6828 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R Z2645 u123 123),Z3579⟩,⟨⟨Z1111,Z4638,Z1111,Z1111⟩,⟨Z2117,Z7108,Z2117,Z2117⟩,Z2858,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1174 u21 21),Z4686,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2168,Z7251,Z2168,Z2168⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z475,Z4254,Z475,Z475⟩,⟨(R u27 Z1399 27),Z5710,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u78 Z2365 78),(R u30 Z3174 30)⟩,⟨⟨Z724,Z4390,Z724,Z724⟩,⟨Z1649,(R (R Z6764 u4 4) u68 68),Z1649,Z1649⟩,Z2560,Z3337⟩,⟨⟨Z925,Z4534,Z925,Z925⟩,⟨(R u101 Z1904 101),(R (R Z6876 u4 4) u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u120 Z2685 120),Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4078,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1204 8),Z4935,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2253 108),(R (R Z7421 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z541 91),Z4286,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1446,Z5787,Z1446,Z1446⟩,Z2414,Z3220⟩,⟨⟨Z772,Z4428,Z772,Z772⟩,⟨Z1726,(R (R Z6788 u4 4) u68 68),Z1726,Z1726⟩,Z2582,Z3436⟩,⟨⟨(R u91 Z971 91),Z4570,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),Z6947,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z2774 u56 56),Z3743⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u120 Z1245 120),Z5403,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2269 108),Z7509,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4322,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u30 Z1513 30),(R (R Z6726 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u40 Z2443 40),Z3268⟩,⟨⟨(R u78 Z804 78),Z4464,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1814,(R (R (R (R Z6813 u4 4) u21 21) u68 68) u85 85),Z1814,Z1814⟩,(R Z2616 u59 59),Z3515⟩,⟨⟨Z1033,Z4610,Z1033,Z1033⟩,⟨(R u40 (R u8 Z2020 8) 40),Z7031,(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,Z2806,Z3786⟩⟩,⟨⟨⟨Z352,Z4216,Z352,Z352⟩,⟨(R u27 Z1371 27),Z5506,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2313 101),Z7650,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u78 Z698 78),Z4358,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1580 91),(R (R Z6745 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2488,(R u120 Z3298 120)⟩,⟨⟨Z883,Z4502,Z883,Z883⟩,⟨(R u37 Z1879 37),(R (R Z6844 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2650,Z3614⟩,⟨⟨(R u30 Z1115 30),Z4646,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2138 u44 44),Z7115,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u120 Z2890 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,Z4698,Z1184,Z1184⟩,⟨(R (R Z2193 u44 44) u59 59),Z7279,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z492 78),Z4262,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u27 Z1403 27),Z5736,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u78 Z2374 78),Z3192⟩,⟨⟨Z749,Z4400,Z749,Z749⟩,⟨(R Z1655 u94 94),(R (R Z6769 u4 4) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2565,Z3373⟩,⟨⟨Z931,Z4546,Z931,Z931⟩,⟨(R u40 (R u37 Z1908 37) 40),(R (R Z6881 u4 4) u68 68),(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,(R u120 Z2691 120),Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨(R u108 Z2257 108),Z7431,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z550 91),Z4294,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z5852,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,Z2424,(R Z3236 u59 59)⟩,⟨⟨Z776,Z4436,Z776,Z776⟩,⟨Z1760,(R (R (R (R Z6793 u4 4) u21 21) u68 68) u85 85),Z1760,Z1760⟩,Z2586,Z3443⟩,⟨⟨Z989,Z4582,Z989,Z989⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z6959 u21 21) u85 85),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2778,Z3750⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4192,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u30 Z1324 30),Z5432,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u108 Z2273 108),Z7553,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨(R u108 Z604 108),Z4330,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 (R Z1526 u14 14) 30),(R (R Z6730 u4 4) u68 68),(R u30 (R Z1526 u14 14) 30),(R u30 (R Z1526 u14 14) 30)⟩,Z2451,Z3276⟩,⟨⟨Z810,Z4472,Z810,Z810⟩,⟨Z1821,(R (R (R (R Z6817 u4 4) u21 21) u68 68) u85 85),Z1821,Z1821⟩,Z2626,Z3568⟩,⟨⟨(R Z1039 u68 68),Z4618,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u57 Z2067 57),Z7078,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2830 u56 56),Z3810⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4224,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1379 91),Z5587,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z7755,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z704 78),Z4366,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1590 91),(R (R Z6749 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2525 121),Z3303⟩,⟨⟨Z898,Z4510,Z898,Z898⟩,⟨(R u101 Z1890 101),(R (R Z6851 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2657,Z3632⟩,⟨⟨Z1140,Z4654,Z1140,Z1140⟩,⟨(R Z2143 u44 44),Z7134,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u120 Z2898 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1196 u85 85),Z4706,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2198 108),Z7358,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2946⟩,⟨⟨Z501,Z4270,Z501,Z501⟩,⟨(R u91 Z1423 91),Z5771,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2389,Z3205⟩,⟨⟨Z757,Z4412,Z757,Z757⟩,⟨Z1659,(R (R Z6776 u4 4) u68 68),Z1659,Z1659⟩,Z2570,Z3380⟩,⟨⟨Z935,Z4554,Z935,Z935⟩,⟨(R u37 Z1912 37),Z6891,(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u37 Z2703 37),Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,Z5377,Z1229,Z1229⟩,⟨(R u108 Z2261 108),Z7455,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z560,Z4306,Z560,Z560⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6715 u4 4) u68 68),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2431,(R Z3258 u123 123)⟩,⟨⟨Z784,Z4444,Z784,Z784⟩,⟨Z1765,(R (R Z6800 u4 4) u68 68),Z1765,Z1765⟩,Z2590,Z3460⟩,⟨⟨(R Z1012 u4 4),Z4590,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1970 37),Z6972,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 Z2791 120),Z3758⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4200,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1349,Z5454,Z1349,Z1349⟩,⟨(R u37 Z2278 37),(R (R Z7588 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u108 Z3095 108)⟩,⟨⟨Z618,Z4338,Z618,Z618⟩,⟨(R u27 Z1559 27),(R (R Z6734 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u108 Z2467 108),(R Z3285 u56 56)⟩,⟨⟨(R u78 Z819 78),Z4480,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u108 Z1846 108),(R (R Z6824 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2639,Z3574⟩,⟨⟨(R u30 Z1106 30),Z4626,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2100 121),Z7092,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u120 Z2840 120),Z3816⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4232,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u91 Z1388 91),Z5606,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z7784,Z2341,Z2341⟩,(R u121 Z3144 121)⟩,⟨⟨(R u78 Z712 78),Z4374,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1597 91),(R (R Z6754 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2541,(R u120 Z3308 120)⟩,⟨⟨Z909,Z4518,Z909,Z909⟩,⟨(R u101 Z1895 101),(R (R Z6855 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2667,Z3639⟩,⟨⟨(R (R Z1145 u85 85) u94 94),Z4666,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2154 108),Z7144,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u120 Z2907 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨(R u108 Z2159 108),Z7211,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z437 65),Z4246,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1396 27),Z5661,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u14 14),Z7795,(R Z2355 u14 14),(R Z2355 u14 14)⟩,Z3161⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4384,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1631,(R (R Z6761 u4 4) u68 68),Z1631,Z1631⟩,Z2554,Z3331⟩,⟨⟨Z921,Z4528,Z921,Z921⟩,⟨(R u101 Z1901 101),(R (R Z6873 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2679 120),Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,Z4728,Z1201,Z1201⟩,⟨(R u108 Z2250 108),Z7408,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z518 27),Z4280,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z5778,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2404,(R Z3210 u94 94)⟩,⟨⟨Z768,Z4422,Z768,Z768⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6781 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2579,Z3432⟩,⟨⟨(R u91 Z964 91),Z4564,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1937 101),Z6934,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u101 Z2740 101),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1238,Z5400,Z1238,Z1238⟩,⟨(R u108 Z2266 108),Z7502,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z2998⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4316,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u30 Z1507 30),(R (R Z6721 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u40 Z2437 40),Z3264⟩,⟨⟨(R u8 Z795 8),Z4458,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1799,(R (R (R (R Z6808 u4 4) u21 21) u68 68) u85 85),Z1799,Z1799⟩,Z2597,Z3510⟩,⟨⟨Z1026,Z4600,Z1026,Z1026⟩,⟨(R u101 Z1998 101),Z6997,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2797,Z3780⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4210,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5468,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u101 Z2307 101),(R (R Z7602 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u78 Z648 78),Z4348,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u27 Z1570 27),(R (R Z6742 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2477,Z3294⟩,⟨⟨(R u65 Z859 65),Z4492,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1873 37),(R (R Z6839 u4 4) u68 68),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2646 u123 123),Z3602⟩,⟨⟨(R u30 Z1112 30),Z4640,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2126,Z7109,Z2126,Z2126⟩,(R u120 Z2886 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3891,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,Z4688,Z1180,Z1180⟩,⟨Z2170,Z7253,Z2170,Z2170⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z480 u14 14),Z4256,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1400 27),Z5715,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2367,(R u30 Z3178 30)⟩,⟨⟨Z728,Z4392,Z728,Z728⟩,⟨Z1651,(R (R Z6765 u4 4) u68 68),Z1651,Z1651⟩,Z2562,Z3339⟩,⟨⟨Z926,Z4536,Z926,Z926⟩,⟨Z1905,(R (R Z6877 u4 4) u68 68),Z1905,Z1905⟩,(R u120 Z2686 120),Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,Z4988,Z1206,Z1206⟩,⟨(R u108 Z2254 108),Z7424,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z544 91),Z4288,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1447,Z5788,Z1447,Z1447⟩,Z2415,Z3221⟩,⟨⟨Z773,Z4430,Z773,Z773⟩,⟨Z1734,(R (R Z6789 u4 4) u68 68),Z1734,Z1734⟩,Z2583,Z3437⟩,⟨⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1941 101),Z6949,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2775 u56 56),Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1248 u72 72),Z5405,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2270 108),Z7525,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3074 u59 59)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4324,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u30 Z1515 30),(R (R Z6727 u4 4) u68 68),(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R u40 Z2444 40),Z3270⟩,⟨⟨(R u78 Z806 78),Z4466,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1817,(R (R (R (R Z6814 u4 4) u21 21) u68 68) u85 85),Z1817,Z1817⟩,(R Z2618 u59 59),Z3539⟩,⟨⟨(R Z1036 u68 68),Z4612,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u40 (R u8 Z2029 8) 40),Z7032,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,Z2824,Z3789⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4218,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1372 27),Z5507,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2316 101),Z7656,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u78 Z699 78),Z4360,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1584 91),(R (R Z6746 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2490 57),(R u120 Z3299 120)⟩,⟨⟨Z894,Z4504,Z894,Z894⟩,⟨(R u37 Z1880 37),(R (R Z6845 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2651,Z3616⟩,⟨⟨Z1133,Z4648,Z1133,Z1133⟩,⟨(R Z2139 u44 44),Z7128,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u120 Z2892 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨(R (R Z2194 u44 44) u59 59),Z7283,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z2940 121)⟩,⟨⟨Z495,Z4264,Z495,Z495⟩,⟨(R u27 Z1404 27),Z5737,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2376,Z3195⟩,⟨⟨Z752,Z4402,Z752,Z752⟩,⟨(R Z1656 u94 94),(R (R Z6770 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2566,Z3375⟩,⟨⟨Z932,Z4548,Z932,Z932⟩,⟨(R u40 (R u37 Z1909 37) 40),(R (R Z6882 u4 4) u68 68),(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,(R u120 Z2692 120),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4090,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1213 8),Z5276,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2258 108),Z7444,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z5854,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,Z2427,Z3245⟩,⟨⟨Z777,Z4438,Z777,Z777⟩,⟨Z1761,(R (R Z6794 u4 4) u68 68),Z1761,Z1761⟩,Z2587,Z3445⟩,⟨⟨Z1002,Z4584,Z1002,Z1002⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z6961 u21 21) u85 85),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R Z2779 u56 56),Z3754⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4194,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1331 u25 25),Z5441,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2274 108),(R (R Z7568 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z607 108),Z4332,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1553,(R (R Z6731 u4 4) u68 68),Z1553,Z1553⟩,(R u40 Z2455 40),Z3277⟩,⟨⟨Z813,Z4474,Z813,Z813⟩,⟨(R u40 Z1824 40),(R (R Z6819 u4 4) u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2630,Z3569⟩,⟨⟨(R Z1040 u68 68),Z4620,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u57 Z2070 57),Z7083,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2831 u56 56),Z3811⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z4226,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u91 Z1380 91),Z5591,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z7759,Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨(R u78 Z706 78),Z4368,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1591 91),(R (R Z6750 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2529 121),(R u120 Z3304 120)⟩,⟨⟨Z901,Z4512,Z901,Z901⟩,⟨(R u101 Z1891 101),(R (R Z6852 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2661,Z3633⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z4656,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 Z2144 108),Z7135,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u120 Z2900 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1197 u85 85),Z4708,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2201 108),(R (R Z7398 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z504 78),Z4272,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u91 Z1424 91),Z5772,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2392,(R Z3206 u94 94)⟩,⟨⟨Z758,Z4414,Z758,Z758⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6777 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2573,Z3413⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨(R u37 Z1913 37),Z6892,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u101 Z2729 101),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1231 120),Z5379,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u108 Z2262 108),Z7458,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨(R u30 Z1501 30),(R (R Z6716 u4 4) u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2432,(R Z3259 u123 123)⟩,⟨⟨(R u8 Z785 8),Z4446,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1773,(R (R Z6801 u4 4) u68 68),Z1773,Z1773⟩,Z2591,Z3463⟩,⟨⟨(R Z1013 u4 4),Z4592,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1972 37),Z6973,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u120 Z2792 120),Z3762⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4202,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1354 u89 89) u94 94),Z5461,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u37 Z2281 37),(R (R Z7593 u21 21) u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z640 u14 14),Z4340,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1560 27),(R (R (R (R Z6735 u4 4) u21 21) u68 68) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2468 108),(R Z3289 u56 56)⟩,⟨⟨Z822,Z4482,Z822,Z822⟩,⟨Z1847,(R (R Z6825 u4 4) u68 68),Z1847,Z1847⟩,(R Z2641 u123 123),Z3575⟩,⟨⟨Z1108,Z4628,Z1108,Z1108⟩,⟨(R u121 Z2106 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u120 Z2841 120),Z3817⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z4234,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u91 Z1390 91),Z5616,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2350,Z7785,Z2350,Z2350⟩,(R u121 Z3149 121)⟩,⟨⟨(R u78 Z715 78),Z4376,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1598 91),(R (R Z6755 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2544,(R u120 Z3310 120)⟩,⟨⟨Z910,Z4520,Z910,Z910⟩,⟨(R u101 Z1896 101),(R (R Z6869 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2668 u56 56),Z3641⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z4668,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2155 108),Z7163,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u120 (R Z2908 u104 104) 120),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26973 ok26973)
