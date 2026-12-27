import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s29758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 106113677861009) (lf 7822284264148849655836) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472891) (lf 9372026976508780085344) (lf 139101174472891) (lf 139101174472891)) (node (lf 8255299691) (lf 8781343811501069385742) (lf 8255299691) (lf 8255299691))) (node (node (lf 7379382255801213173892) (lf 954848892573876252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2751766537) (lf 8855473070163815612446) (lf 2751766537) (lf 2751766537)) (node (lf 9445602264933595545776) (lf 98416223354900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121131093) (lf 10335322138) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136283269) (lf 1135012668878323776) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695688749) (lf 9150368781461153497132) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287650685190164) (lf 16577708126) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141304358756543) (lf 8781541981979301953572) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537319477269) (lf 9298023787849274884120) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515699) (lf 9371954891426951331886) (lf 1515699) (lf 1515699)) (node (lf 141302345490593) (lf 140746616209416) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244303) (lf 1071978764487721054) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8855401011470265925660) (lf 15235080355) (lf 15235080355)) (node (lf 7084401006900703232156) (lf 135798812934152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 110621361578709332567638062) (lf 130851414065166) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 9961593105864873598986) (lf 1116979578671136798) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 828759099802157192) (lf 6862999535715749363752) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 98531217821735768159698950) (lf 98417028988960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443416757) (lf 9445804907121590779930) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 1117010364996714582) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 8855301941074556616748) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950551) (lf 1153057310265835630) (lf 16711950551) (lf 16711950551)) (node (lf 70927023743073) (lf 96764271558704) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52229017165839) (lf 6641539521041959993372) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825639449) (lf 7822320312737077985344) (lf 3825639449) (lf 3825639449)) (node (lf 6778560549) (lf 792721498568917004) (lf 6778560549) (lf 6778560549)) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 9298275991627431346204) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 98415820259340) (lf 12819325103) (lf 12819325103)) (node (lf 7584210993) (lf 7305703368091958116372) (lf 7584210993) (lf 7584210993))) (node (node (lf 97317584773257) (lf 837764098355052588) (lf 97317584773257) (lf 97317584773257)) (node (lf 59926403915789) (lf 8855337967672552390696) (lf 59926403915789) (lf 59926403915789)) (node (lf 745551) (lf 11812134960) (lf 745551) (lf 745551)) (node (lf 8389615723) (lf 10737975328) (lf 8389615723) (lf 8389615723))) (node (node (lf 101715631349909) (lf 1144046256412147824) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 8412679162496524402732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008923978503880856) (lf 693629116653715464) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358969585) (lf 103361341325372) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 122608365592731) (lf 8264898035527627112476) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622809) (lf 9150666030031676768320) (lf 16711622809) (lf 16711622809)) (node (lf 1108012517094375590) (lf 891809487940616204) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532515) (lf 9150359766565317345310) (lf 6912532515) (lf 6912532515)) (node (lf 106115691421857) (lf 16576774156) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007267) (lf 140747421515796) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 864790094165835828) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 8855473075661373751336) (lf 97318524477583) (lf 97318524477583)) (node (lf 1974417) (lf 135804584968260) (lf 1974417) (lf 1974417)) (node (lf 141304224719037) (lf 792723698934480932) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85232590957988797898440714) (lf 6346436649659320827928) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93091568007182266614972436) (lf 9298276000423524368428) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123710025162911) (lf 96766150443016) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326211) (lf 140746079174724) (lf 3326211) (lf 3326211))) (node (node (lf 35736342732825) (lf 9150359765465805717532) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 9371972920119112007752) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121000009) (lf 108858899480588) (lf 8121000009) (lf 8121000009)) (lf 3227973)))) (node (node (node (node (lf 286727) (lf 3408215) (lf 286727) (lf 286727)) (node (lf 8265006124671624773784) (lf 9150449837458353291292) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 103916399599773) (lf 8855473108646722584676) (lf 103916399599773) (lf 103916399599773)) (node (lf 68727060930605) (lf 90169483231246) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7379454317793767399556) (lf 1116978479159509020) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 7084324435803647606824) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602263833815416992) (lf 135799619026964) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8389566517) (lf 1153006175592677402) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 1026930675867746376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 8855247897879028072492) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 15973376110) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106302) (lf 130852890460196) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914654638235) (lf 9371846792941266337816) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023609) (lf 8855337974269622157364) (lf 2023609) (lf 2023609)) (node (lf 17248821409) (lf 9529573388) (lf 17248821409) (lf 17248821409)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 55528894308389) (lf 9298167905236374257692) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298010295745849426076) (lf 846775145363636232) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132507192058031) (lf 6051252713483388846100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938927759) (lf 783718703803252776) (lf 96217938927759) (lf 96217938927759)) (node (lf 12483674284) (lf 7822257249148155150376) (lf 12483674284) (lf 12483674284)) (node (lf 117661167575174) (lf 11006271524) (lf 117661167575174) (lf 117661167575174)) (node (lf 974935) (lf 7305649331493499338784) (lf 974935) (lf 974935))) (node (node (lf 7895918115861830975622) (lf 1080987065535823968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318390276241) (lf 7896107278036934131756) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711868569) (lf 891787497707765768) (lf 16711868569) (lf 16711868569)) (node (lf 70926889590881) (lf 891809490490933296) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521357615247) (lf 7895918118056491204636) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825541145) (lf 8486403099391829803072) (lf 3825541145) (lf 3825541145)) (node (lf 134155788370084) (lf 10737680396) (lf 134155788370084) (lf 134155788370084)) (lf 3178801))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 6420223629252828135454) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 98418102239244) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186161) (lf 846758098370002964) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 792721505079378056) (lf 963864887921655852) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12684992677) (lf 8855401018067335692328) (lf 12684992677) (lf 12684992677)) (node (lf 12175328519692063621130) (lf 103366106054716) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16980598971) (lf 108862389141536) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393365) (lf 5829873772398985314328) (lf 12416393365) (lf 12416393365)) (node (lf 483379) (lf 8486511174787770613804) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 7305631303900850290696) (lf 6376087635) (lf 6376087635)) (node (lf 141304224751809) (lf 130854501072956) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191075032088930599054) (lf 9150341751067296202780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94905178124558541550665754) (lf 9372062987713613070400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121016421) (lf 1071953475719790604) (lf 8121016421) (lf 8121016421)) (lf 3359035))) (node (node (node (lf 79791760605869319544422404) (lf 774702708455473176) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766215) (lf 8264952079822667284510) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744801) (lf 806232303759261710) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023651) (lf 87971265249306) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237074) (lf 900822189719748666) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 9150666016837537234984) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079569) (lf 135805658841156) (lf 16175079569) (lf 16175079569)) (node (lf 140754468946108) (lf 792723701618835492) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 86871888846994) (lf 8412490000317058220056) (lf 86871888846994) (lf 86871888846994)) (node (lf 103915996881045) (lf 8855247898978539700270) (lf 103915996881045) (lf 103915996881045)) (node (lf 123160269340830) (lf 8781496930589865377800) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178761) (lf 140750776959046) (lf 3178761) (lf 3178761))) (node (node (lf 10625612834976808796184) (lf 7084333436405832597532) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860061) (lf 9150666034429723279432) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121098281) (lf 884748) (lf 8121098281) (lf 8121098281)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 8855337961075482624028) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 9150666049822886068324) (lf 106115557138589) (lf 106115557138589)) (node (lf 13429788193594314407980) (lf 103363622961166) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206980094170578948) (lf 774706006990356510) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318121808009) (lf 8486276985408123666472) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940565910847266882) (lf 16577151002) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16712114405) (lf 9445624763136495632410) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080579607) (lf 1135017066924834888) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 8412553061706957799468) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038151) (lf 17180917879) (lf 14967038151) (lf 14967038151)) (node (lf 2105473) (lf 1071946878650515492) (lf 2105473) (lf 2105473))) (node (node (lf 87971467575444) (lf 9371954879332323426328) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564839) (lf 7379562422871689527354) (lf 1564839) (lf 1564839)) (node (lf 15504007331) (lf 81368424022028) (lf 15504007331) (lf 15504007331)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 9150611967044938924060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341807) (lf 12013600776) (lf 4228341807) (lf 4228341807)) (node (lf 131957436235950) (lf 8191075026037589147668) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95668115996815) (lf 963862688898400296) (lf 95668115996815) (lf 95668115996815)) (node (lf 33538393350181) (lf 8412580081105698816040) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 90167201652772) (lf 4899528773) (lf 4899528773)) (node (lf 2023639) (lf 792721499911225376) (lf 2023639) (lf 2023639))) (node (node (lf 10330428900450345598996) (lf 1035953268285292644) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833297) (lf 9150485875051465343020) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711852233) (lf 78074452492296) (lf 16711852233) (lf 16711852233)) (node (lf 70926889394241) (lf 130853695766576) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326807) (lf 9297870667660967264284) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622761) (lf 9371846814931498893376) (lf 12416622761) (lf 12416622761)) (node (lf 16376438948) (lf 846766893925957644) (lf 16376438948) (lf 16376438948)) (lf 3326257))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 8264898036627138740254) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738356162593) (lf 108863664209932) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175194289) (lf 81371108769812) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 1080958478233501740) (lf 10403094675) (lf 10403094675)) (node (lf 26941189316623) (lf 9150593959243499175976) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 1071960077420576828) (lf 7449862223) (lf 7449862223)) (node (lf 70926889492541) (lf 10738303008) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12416393353) (lf 8855139800492854706200) (lf 12416393353) (lf 12416393353)) (node (lf 1466531) (lf 8486529189186280128556) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 6493992579054663139336) (lf 8255135771) (lf 8255135771)) (node (lf 141303419248833) (lf 1071965570347876420) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8191210140077751713934) (lf 6862963500321660567580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107355) (lf 9371909869724328706120) (lf 12685107355) (lf 12685107355)) (node (lf 7584145481) (lf 108856349327372) (lf 7584145481) (lf 7584145481)) (lf 3277117))) (node (node (node (lf 110511187370119) (lf 1080947483117223960) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419399) (lf 8855301933377975222302) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 12013649934) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 1116994971833925690) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 9372062974519473537064) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 13288529990) (lf 14295916691) (lf 14295916691)) (node (lf 70927023726687) (lf 103365099356196) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1286173) (lf 8855220865286147522584) (lf 1286173) (lf 1286173)) (node (lf 6936804533563976614036) (lf 8412616113201252728878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 70925010329633) (lf 108860778528776) (lf 70925010329633) (lf 70925010329633)) (node (lf 3178765) (lf 1071965570348187718) (lf 3178765) (lf 3178765))) (node (node (lf 88521357631641) (lf 9150368772665060474908) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311917) (lf 9372081006510169096264) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196226605658701864) (lf 130849266565132) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 8855392004271011168284) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 9372063014101892137072) (lf 139101174472861) (lf 139101174472861)) (node (lf 69826572574767) (lf 78072573886478) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 963857191340261406) (lf 1171471) (lf 1171471)) (node (lf 828759099802173604) (lf 9371720700947792756776) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 846775146974248992) (lf 1630279) (lf 1630279)) (node (lf 16980549845) (lf 140747824168986) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 1117009265485086804) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661736) (lf 9371783753541599313964) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430150857) (lf 130853897093228) (lf 14430150857) (lf 14430150857)) (node (lf 70927023841345) (lf 846773494217146416) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1302559) (lf 9298275989428408090648) (lf 1302559) (lf 1302559)) (node (lf 2023591) (lf 8486457139288823463994) (lf 2023591) (lf 2023591)) (node (lf 59930162520133) (lf 891797393312530444) (lf 59930162520133) (lf 59930162520133)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552483) (lf 9150620974244193681436) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575611) (lf 98415418376200) (lf 12953575611) (lf 12953575611)) (node (lf 7584211053) (lf 738671707312914452) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956873) (lf 1080956279210246184) (lf 9731956873) (lf 9731956873)) (node (lf 59927477755949) (lf 9371810772940340330536) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646791) (lf 1153019921904435236) (lf 1646791) (lf 1646791)) (node (lf 16712114361) (lf 846764695439769632) (lf 16712114361) (lf 16712114361))) (node (node (lf 88520954929289) (lf 1144039659342381156) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607889) (lf 8412670155297269645356) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101141145) (lf 666607516205088776) (lf 15101141145) (lf 15101141145)) (node (lf 70926084087873) (lf 1071953475720282160) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 87421577519247) (lf 6862945485923151052828) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526425) (lf 9298167925027583557696) (lf 12953526425) (lf 12953526425)) (node (lf 127008828350631) (lf 999889283538255884) (lf 127008828350631) (lf 127008828350631)) (lf 3506485))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855876) (lf 7895981169550786134046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35737953509409) (lf 2023436) (lf 35737953509409) (lf 35737953509409)) (node (lf 1007699) (lf 8781541973183208931348) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 864786795630952494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 8855464068462118993960) (lf 11879702695) (lf 11879702695)) (node (lf 1974473) (lf 557107) (lf 1974473) (lf 1974473)) (node (lf 14020102025499227553852) (lf 8781650066171335786528) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 50029859676187) (lf 7379409281792660979736) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661720085) (lf 9150620983040286703660) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701855) (lf 738665112927502344) (lf 69825498701855) (lf 69825498701855)) (node (lf 9482770504547611443392) (lf 15972810820) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 53328528793629) (lf 7895981168451274506268) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845856923) (lf 9371954905720602493000) (lf 16845856923) (lf 16845856923)) (node (lf 6912811049) (lf 130849266237452) (lf 6912811049) (lf 6912811049)) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 774704907478728732) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 9150539910550412492830) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 1071955127135223822) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728691) (lf 96767358402586) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 1008911879311720512) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715618958) (lf 7379481350381815316524) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 135802974470214) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304358985967) (lf 999889283538518052) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15944730714125) (lf 8855247886883911794712) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 9371846805035894243374) (lf 516153) (lf 516153)) (node (lf 17248821471) (lf 9445624753240890982408) (lf 17248821471) (lf 17248821471)) (node (lf 3293453) (lf 140752387571806) (lf 3293453) (lf 3293453))) (node (node (lf 106113677910161) (lf 7379535384781250838556) (lf 106113677910161) (lf 106113677910161)) (node (lf 95507501207548606221221916) (lf 8855473106447699329120) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7449976939) (lf 666610817424326670) (lf 7449976939) (lf 7449976939)) (lf 3260747))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 8265006121918684200988) (lf 123708011454617) (lf 123708011454617)) (node (lf 103916399665325) (lf 9298276029010826690656) (lf 103916399665325) (lf 103916399665325)) (node (lf 68726792478765) (lf 720654010268516366) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7379454313395251101828) (lf 1008892088102420508) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061833) (lf 9372026940224896368670) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545760) (lf 135799618699284) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121131061) (lf 999883785980379162) (lf 8121131061) (lf 8121131061))) (node (node (lf 6641530511650192507012) (lf 1144019868133081152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 6862999537914772619308) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916693) (lf 1466476) (lf 14295916693) (lf 14295916693)) (node (lf 140204578824415) (lf 9445624768634053771300) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 33537319477261) (lf 9371810764144247308312) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 9150666020136072118318) (lf 1564857) (lf 1564857)) (node (lf 2105569) (lf 999873891315466248) (lf 2105569) (lf 2105569)) (lf 3293455))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 9371909845535072895004) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697964) (lf 806222407751811080) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 110621361578709332299202606) (lf 140747018862606) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044522893318) (lf 1134993977180651550) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550791341) (lf 7084360464600666636328) (lf 12550791341) (lf 12550791341)) (node (lf 127007083520135) (lf 1071955128343183392) (lf 127007083520135) (lf 127007083520135)) (node (lf 991351) (lf 6493992592248802672672) (lf 991351) (lf 991351))) (node (node (lf 10671546503) (lf 1135024763506229334) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783057) (lf 9150449846254446313516) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255833) (lf 738665108095467528) (lf 15101255833) (lf 15101255833)) (node (lf 70927023743041) (lf 1071953475719954480) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915343) (lf 7084261378811794538524) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 7896107289032050409536) (lf 8120639541) (lf 8120639541)) (node (lf 64328745918533) (lf 846764694902669324) (lf 64328745918533) (lf 64328745918533)) (lf 3227941))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 9372062967922403770396) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 98417028366348) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202545) (lf 96766955749396) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10805715081) (lf 864785696119324716) (lf 10805715081) (lf 10805715081)) (node (lf 59927477723149) (lf 9150485872852442087464) (lf 59927477723149) (lf 59927477723149)) (node (lf 876623) (lf 16577331248) (lf 876623) (lf 876623)) (node (lf 8389615675) (lf 999887084515262496) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780629) (lf 1135043455203901560) (lf 10805780629) (lf 10805780629)) (node (lf 8855301943827497287824) (lf 9150548925446248644652) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867253227672) (lf 6051252706886319079432) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304358969537) (lf 108864268189756) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122606218043535) (lf 8412471988117571960860) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150449853405299277976) (lf 9298239982621621616704) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1108016365720617126) (lf 11811553292) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473719))) (node (node (node (lf 9740061028098481635332) (lf 3309953) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6912598055) (lf 9371720695450234617886) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744829) (lf 130853897093132) (lf 141300197744829) (lf 141300197744829)) (node (lf 2007251) (lf 999880488385232916) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 1008905282241953844) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221927) (lf 9150620980841263448104) (lf 131403519221927) (lf 131403519221927)) (node (lf 16175079625) (lf 12013371460) (lf 16175079625) (lf 16175079625)) (node (lf 140754468946164) (lf 7305703376888051138596) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 87421711769747) (lf 8264898033328603856920) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 9372062976718496792620) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862815) (lf 792708308456046600) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 122059079008326) (lf 3350935) (lf 3350935))) (node (node (lf 53328528777241) (lf 9297933718055750565916) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860085) (lf 8855473093253559795784) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120999977) (lf 1071965570347876364) (lf 8120999977) (lf 8120999977)) (lf 3293509)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 9371810766343270563868) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100906021037) (lf 9150621013826612281444) (lf 139100906021037) (lf 139100906021037)) (node (lf 68726792429613) (lf 738668411462385678) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 106507) (lf 1134992877669023772) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 7822194198753371848744) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 806241100657721370) (lf 565315) (lf 565315)) (node (lf 7852564533) (lf 108861986488346) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957683957892) (lf 1035937875122503752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 9297969755648862617644) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104422856248672278) (lf 15972884590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445881521099733975230) (lf 140748495257636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386186389) (lf 8855446045267516456984) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 1859683) (lf 78072573444108) (lf 1859683) (lf 1859683)) (lf 3408153))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 9371954881531346681884) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 98415418048520) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140203907735727) (lf 6936696429023057936404) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 837761899331797032) (lf 96217938911367) (lf 96217938911367)) (node (lf 12483657890) (lf 9297996775047603634216) (lf 12483657890) (lf 12483657890)) (node (lf 126457260597382) (lf 12013830180) (lf 126457260597382) (lf 126457260597382)) (node (lf 2040055) (lf 90170691190816) (lf 2040055) (lf 2040055))) (node (node (lf 1253401) (lf 1117015862554853472) (lf 1253401) (lf 1253401)) (node (lf 132503030833321) (lf 8412616112101741101100) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239497) (lf 9126903816) (lf 15101239497) (lf 15101239497)) (node (lf 70926889590849) (lf 8781541988576371720240) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014166282395) (lf 8264852999531353325596) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639529) (lf 8855337980866691924032) (lf 8120639529) (lf 8120639529)) (node (lf 15369781412) (lf 87968178241548) (lf 15369781412) (lf 15369781412)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 125905692565637) (lf 7084306415907579953182) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 103366105989132) (lf 17114325151) (lf 17114325151)) (node (lf 8657969201) (lf 103364025614356) (lf 8657969201) (lf 8657969201))) (node (node (lf 1204243) (lf 1008900884195442732) (lf 1204243) (lf 1204243)) (node (lf 103915728511141) (lf 8412724196293774934056) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 891816092325429308) (lf 6375989319) (lf 6375989319)) (node (lf 17114816699) (lf 891800694397911072) (lf 17114816699) (lf 17114816699))) (node (node (lf 101715631349897) (lf 6198808653873847435288) (lf 101715631349897) (lf 101715631349897)) (node (lf 417827) (lf 8855446056262632734764) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 87970057289736) (lf 8255168603) (lf 8255168603)) (node (lf 141304224686273) (lf 140750105870396) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8191210140627843104918) (lf 9297915703657241051164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104750433446281242) (lf 9372081002112122585152) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6913040457) (lf 103358656905228) (lf 6913040457) (lf 6913040457)) (lf 3391803))) (node (node (node (lf 9740205152083657170950) (lf 810731505474502680) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503532199) (lf 8412526032412612132894) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 846775145766289422) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023635) (lf 6493992588950267789338) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371656237060) (lf 1008908580776837178) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11745419407) (lf 9298239969427482083368) (lf 11745419407) (lf 11745419407)) (node (lf 131956429357200) (lf 140749501890628) (lf 131956429357200) (lf 131956429357200)) (node (lf 139105000128700) (lf 8781442902787499622436) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 102265185861787) (lf 8855211858086892765208) (lf 102265185861787) (lf 102265185861787)) (node (lf 134702859460773) (lf 7379562416274619760686) (lf 134702859460773) (lf 134702859460773)) (node (lf 139653010940062) (lf 9127362568) (lf 139653010940062) (lf 139653010940062)) (node (lf 3211529) (lf 999907976175927366) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652056) (lf 7379481341585722294300) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977645) (lf 9298239987019668127816) (lf 35738221977645) (lf 35738221977645)) (node (lf 7583899689) (lf 15972810764) (lf 7583899689) (lf 7583899689)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472885) (lf 9150666050922397696102) (lf 139101174472885) (lf 139101174472885)) (node (lf 13429788193594314358828) (lf 8781496933888400261134) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1206988890263601156) (lf 837756401773658142) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716168319113) (lf 8855211866882985787432) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953868501719538221060) (lf 98416626335770) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712114389) (lf 122056126218266) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 1144024266179592264) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126824) (lf 8855274919476792344620) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038103) (lf 17181892736) (lf 14967038103) (lf 14967038103)) (node (lf 70927023841401) (lf 9445804912619148918820) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 103364831715482) (lf 9150666008041444212760) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564823) (lf 9298023806540972556346) (lf 1564823) (lf 1564823)) (node (lf 126459139874978) (lf 891794094777597964) (lf 126459139874978) (lf 126459139874978)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 9298185919634883772444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 9127780360) (lf 4228341791) (lf 4228341791)) (node (lf 139654084812974) (lf 720657311487754260) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 95668115988614) (lf 1008898685172187176) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941055082509) (lf 8855301938875533361192) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 98417297424420) (lf 40136939708425) (lf 40136939708425)) (node (lf 2039929) (lf 96767761055776) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929301) (lf 1080989264559079524) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751733905) (lf 9298059827641410191404) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295834777) (lf 639585921125171208) (lf 14295834777) (lf 14295834777)) (node (lf 70926621089889) (lf 140749300564016) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 105014166282383) (lf 9371657643955939688476) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622745) (lf 9298113881832055013440) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 90164517175308) (lf 1892455) (lf 1892455)) (lf 3375413))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 8855193846986918133790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738221944865) (lf 135802974158860) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248952497) (lf 1071938082557165588) (lf 17248952497) (lf 17248952497))) (node (node (lf 14161191059) (lf 1116987275252531244) (lf 14161191059) (lf 14161191059)) (node (lf 34637904994319) (lf 9298167911833444024360) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 1112519962461585468) (lf 6375989263) (lf 6375989263)) (node (lf 68727329366077) (lf 130852622024736) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6789122479188201341064) (lf 6198817661073102192664) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 738665110243147784) (lf 1826911) (lf 1826911)) (node (lf 9482770506747171700960) (lf 1153030364848504900) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1318945) (lf 7084324429206577840156) (lf 1318945) (lf 1318945)) (node (lf 16845873339) (lf 8855446071655795523656) (lf 16845873339) (lf 16845873339)) (node (lf 7584145449) (lf 557068) (lf 7584145449) (lf 7584145449)) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 1116976280136253464) (lf 84122371432581) (lf 84122371432581)) (node (lf 15503581351) (lf 8265042151815214858270) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 9530433550) (lf 141300197728433) (lf 141300197728433)) (node (lf 2056371) (lf 738675008532152346) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 1135009370343440442) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452239) (lf 9372080988917983051816) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 16577511494) (lf 14430134419) (lf 14430134419)) (node (lf 115457138711704186634747966) (lf 846766897147379748) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 18143888236565) (lf 9150368770466037219352) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002857885867424759972) (lf 8486403089496225153070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585337444088922144) (lf 8191246156226359771144) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3195149) (lf 1153030364848816198) (lf 3195149) (lf 3195149))) (node (node (lf 88521357631633) (lf 9371729701549977747484) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570810925) (lf 9298167936022699835476) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282160192310947151912) (lf 140746079174668) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 9150539909450900865052) (lf 1351843) (lf 1351843)) (node (lf 103915996946589) (lf 9372081028500401651824) (lf 103915996946589) (lf 103915996946589)) (node (lf 69826438291503) (lf 108861181181966) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 1008893187614048286) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 792726454291169416) (lf 7379481348182792060968) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217821735768226848834) (lf 98417028661280) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980549813) (lf 999883786920116250) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 1135023663994601556) (lf 10268893319) (lf 10268893319)) (node (lf 97318524526761) (lf 7379562415175108132908) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711868629) (lf 135805658841196) (lf 16711868629) (lf 16711868629)) (node (lf 70927023808625) (lf 891809487940780080) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 18144022454287) (lf 9372080980121890029592) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 9150539925943575281722) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 59930162520101) (lf 10334978060) (lf 59930162520101) (lf 59930162520101)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 9150666010240467468316) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575599) (lf 135798813720584) (lf 12953575599) (lf 12953575599)) (node (lf 70926084202605) (lf 90169885884436) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 97317584773263) (lf 1116985076229275688) (lf 97317584773263) (lf 97317584773263)) (node (lf 59926672416781) (lf 8265042157312772997160) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512009) (lf 98418102403120) (lf 13490512009) (lf 13490512009)) (node (lf 17249018041) (lf 103364830920736) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780631) (lf 1117019161089736806) (lf 10805780631) (lf 10805780631)) (node (lf 7084346957107568115856) (lf 9150539918246993887276) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711950489) (lf 81372987424776) (lf 16711950489) (lf 16711950489)) (node (lf 116061638510497148659695680) (lf 1153018270220910640) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 122606218076311) (lf 7084306414808068325404) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711688377) (lf 9371954901322555981888) (lf 16711688377) (lf 16711688377)) (node (lf 131407143297191) (lf 90167201529868) (lf 131407143297191) (lf 131407143297191)) (lf 3522869))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 8264916051025648255006) (lf 1368103) (lf 1368103)) (node (lf 70922862469153) (lf 122057803939852) (lf 70922862469153) (lf 70922862469153)) (node (lf 111830139851395718072385586) (lf 122055723565076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 1008901983707070510) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 9150611973642008690728) (lf 12819243183) (lf 12819243183)) (node (lf 1646737) (lf 1466436) (lf 1646737) (lf 1646737)) (node (lf 14020088513050675347516) (lf 1071944679627259936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 85231410240267290920763402) (lf 8264852997332330070040) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93089501971846011145191444) (lf 9371981911925203976236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 69825364418591) (lf 8781388844198808289288) (lf 69825364418591) (lf 69825364418591)) (node (lf 9482761497348356702400) (lf 17180917828) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 35736342749209) (lf 8264916049926136627228) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029082) (lf 8486529204579442917448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121098341) (lf 140746078846988) (lf 8121098341) (lf 8121098341)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 837755302262030364) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 8855446048566051340318) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197695649) (lf 1112519959374577678) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224480056518695862450) (lf 8781442897289941483546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525703317) (lf 1026926277821235264) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 8264925065921484406828) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1071965574978715718) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304358985951) (lf 1071946878650187812) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33537051025429) (lf 7379562404179991855128) (lf 33537051025429) (lf 33537051025429)) (node (lf 466967) (lf 8486511175887282241582) (lf 466967) (lf 466967)) (node (lf 15101321377) (lf 122054918258696) (lf 15101321377) (lf 15101321377)) (node (lf 3326221) (lf 15972810860) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454623) (lf 8855274910680699322396) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187765) (lf 9371981940512506298464) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315742819) (lf 8781316789903305113614) (lf 7315742819) (lf 7315742819)) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 7084274890716363292816) (lf 8412580074508629049372) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399665309) (lf 9372063005305799114848) (lf 103916399665309) (lf 103916399665309)) (node (lf 68727060930661) (lf 87970459942926) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7379454317793297612932) (lf 1026906486611935260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825606697) (lf 6420241649148895789096) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933595480224) (lf 12013699092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8389566565) (lf 84669643653146) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822122132367603810436) (lf 963880281084444744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 7084360466799689891884) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443416725) (lf 2023532) (lf 16443416725) (lf 16443416725)) (node (lf 140203773386943) (lf 122056797306916) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33537050976269) (lf 8265042148516679974936) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515687) (lf 7379562419573154644020) (lf 1515687) (lf 1515687)) (node (lf 1843361) (lf 693632409685573644) (lf 1843361) (lf 1843361)) (lf 3326223))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8855446047466539712540) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 806234502379896840) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 110621361574202983892762670) (lf 84672327663636) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 87420906365063) (lf 1144001176435408926) (lf 87420906365063) (lf 87420906365063)) (node (lf 102266259734690) (lf 9297969753449839362088) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023044231) (lf 1153019921635999776) (lf 127008023044231) (lf 127008023044231)) (node (lf 1040503) (lf 6936714450018637217824) (lf 1040503) (lf 1040503))) (node (node (lf 14429708439) (lf 1144031962760986710) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607919) (lf 9298023798844391161900) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868617) (lf 792708304429219848) (lf 16711868617) (lf 16711868617)) (node (lf 70927023611969) (lf 1153018270220582960) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 86441664369572614550798358) (lf 7379409283991684235292) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543129) (lf 8265042170506912530496) (lf 4362543129) (lf 4362543129)) (node (lf 59930162274341) (lf 87965493886988) (lf 59930162274341) (lf 59930162274341)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (node (lf 125906229469349) (lf 9372080982320913285148) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 135800423710732) (lf 17114325179) (lf 17114325179)) (node (lf 8657969261) (lf 792714905525813268) (lf 8657969261) (lf 8657969261))) (node (node (lf 11879456905) (lf 900814493138354220) (lf 11879456905) (lf 11879456905)) (node (lf 11879686309) (lf 9298059825442386935848) (lf 11879686309) (lf 11879686309)) (node (lf 745539) (lf 98418102730800) (lf 745539) (lf 745539)) (node (lf 8523833403) (lf 87968178536480) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715094446217) (lf 1144050654458658936) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 9371909854331165917228) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1117015867253129368) (lf 6493974564656153624584) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304358904001) (lf 122058407919676) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 122608365592719) (lf 8486258964412544385052) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 9372026958916594040896) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 999895880608120844) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506487))) (node (node (node (lf 9740205143286557491204) (lf 702645114417414168) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766243) (lf 7084333437505344225310) (lf 11342766243) (lf 11342766243)) (node (lf 106115691323553) (lf 135805658841100) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007219) (lf 1071938082557493268) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 1135006071808557108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 9298194933431208296488) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101141137) (lf 16576774212) (lf 15101141137) (lf 15101141137)) (node (lf 1153060609606975676) (lf 96768029491236) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102815008792731) (lf 6420241640352802766872) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 9372080991117006307372) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202699579551) (lf 8781442887394336833544) (lf 140202699579551) (lf 140202699579551)) (node (lf 3547567) (lf 13288439878) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 9371720694350722990108) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064438813) (lf 9150620998433449492552) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778593321) (lf 1153030364848504844) (lf 6778593321) (lf 6778593321)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 8412616103305648078876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100906021021) (lf 9298194966416557129828) (lf 139100906021021) (lf 139100906021021)) (node (lf 13429788193594314408036) (lf 8781388847497343172622) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 122891) (lf 1144000076923781148) (lf 122891) (lf 122891)) (node (lf 97318121824393) (lf 8264916056523206393896) (lf 97318121824393) (lf 97318121824393)) (node (lf 581699) (lf 98416626008090) (lf 581699) (lf 581699)) (node (lf 7852433461) (lf 891797395863027738) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309060) (lf 1080973871396290632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 7084387488397454164012) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038163) (lf 17180917811) (lf 14967038163) (lf 14967038163)) (node (lf 9445881518900173848766) (lf 999889284478255140) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 103914654638229) (lf 9150593950447406153752) (lf 103914654638229) (lf 103914654638229)) (node (lf 1466535) (lf 8855446060660679245876) (lf 1466535) (lf 1466535)) (node (lf 6913024035) (lf 738671705165299724) (lf 6913024035) (lf 6913024035)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 88253503491431971867082756) (lf 8486529180390187106332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 891811141637423112) (lf 4362592303) (lf 4362592303)) (node (lf 140203773452463) (lf 720657308803399700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86871083442310) (lf 864783497096069160) (lf 86871083442310) (lf 86871083442310)) (node (lf 12483674274) (lf 7379562412976084877352) (lf 12483674274) (lf 12483674274)) (node (lf 126458200121478) (lf 11006828580) (lf 126458200121478) (lf 126458200121478)) (node (lf 2089207) (lf 738678307067035680) (lf 2089207) (lf 2089207))) (node (node (lf 18143619768329) (lf 1135030261064368224) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766673) (lf 8486403088396713525292) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950549) (lf 6493893499862860808200) (lf 16711950549) (lf 16711950549)) (node (lf 70926889525345) (lf 122057602613296) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 122606352326811) (lf 8412426952121298173980) (lf 122606352326811) (lf 122606352326811)) (node (lf 8120639513) (lf 9150485886046581620800) (lf 8120639513) (lf 8120639513)) (node (lf 134155788370084) (lf 1071944679626637324) (lf 134155788370084) (lf 134155788370084)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 125906229436549) (lf 7379454321087469649950) (lf 125906229436549) (lf 125906229436549)) (node (lf 9371810785588751483038) (lf 12013043724) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248952559) (lf 891794094777991188) (lf 17248952559) (lf 17248952559))) (node (node (lf 1812111379) (lf 1026915282704957484) (lf 1812111379) (lf 1812111379)) (node (lf 103365905588388) (lf 8486511172588747358248) (lf 103365905588388) (lf 103365905588388)) (node (lf 7449731143) (lf 12617932860) (lf 7449731143) (lf 7449731143)) (node (lf 139654890217658) (lf 8781541979780278698016) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10805780617) (lf 7084252369413516525592) (lf 10805780617) (lf 10805780617)) (node (lf 1482931) (lf 9150593961442522431532) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 8191075019440519381000) (lf 6376087579) (lf 6376087579)) (node (lf 141303956250817) (lf 13288128580) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8191210140627843104910) (lf 9371702679952213475356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819341499) (lf 9298113886230101524552) (lf 12819341499) (lf 12819341499)) (node (lf 6913040425) (lf 891816085010481164) (lf 6913040425) (lf 6913040425)) (lf 3440955))) (node (node (node (lf 9740205152083657170948) (lf 864774701003046936) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419427) (lf 7379562407478526738462) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171361) (lf 98415820701710) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023603) (lf 6936714446720102334490) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657363) (lf 1026922979286351930) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 9372026945722454507560) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 13288128563) (lf 5839167571) (lf 5839167571)) (node (lf 140754468896956) (lf 846766894463025188) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 102265051635858) (lf 6641611576436974796824) (lf 102265051635858) (lf 102265051635858)) (node (lf 134702859460757) (lf 8265006131814288850990) (lf 134702859460757) (lf 134702859460757)) (node (lf 1144037465621446814) (lf 999873890375729160) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227913) (lf 8781650087062056714310) (lf 3227913) (lf 3227913))) (node (node (lf 10625756967207516225564) (lf 8264925057125391384604) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 9372026963314640552008) (lf 68723839311925) (lf 68723839311925)) (node (lf 8120770601) (lf 17180917772) (lf 8120770601) (lf 8120770601)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 6644080675) (lf 9298059818845317169180) (lf 6644080675) (lf 6644080675)) (node (lf 106115557073053) (lf 9372026979807314968678) (lf 106115557073053) (lf 106115557073053)) (node (lf 1957999) (lf 9530015758) (lf 1957999) (lf 1957999))) (node (node (lf 1206988891270258698) (lf 864777999537930270) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 101716705222793) (lf 9150359772062875484200) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940559313576148996) (lf 135800021680154) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712114357) (lf 10335649818) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838725143) (lf 1008922874427998292) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678124) (lf 9150422824656682041388) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430036119) (lf 1071978769118249054) (lf 14430036119) (lf 14430036119)) (node (lf 70927023841393) (lf 846773491532791856) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 103364630364308) (lf 9298239960631389061144) (lf 103364630364308) (lf 103364630364308)) (node (lf 2023615) (lf 9371846811632964010042) (lf 2023615) (lf 2023615)) (node (lf 1876069) (lf 9932275724) (lf 1876069) (lf 1876069)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 9371972895929856196636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 16577003528) (lf 8523341883) (lf 8523341883)) (node (lf 139654017630382) (lf 8781370836397368541204) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 88520417992841) (lf 1026913083681701928) (lf 88520417992841) (lf 88520417992841)) (node (lf 59926672416805) (lf 9150449844055423057960) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528713) (lf 90167940317220) (lf 4899528713) (lf 4899528713)) (node (lf 13872528070710259515448) (lf 792721502595579936) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84122774184073) (lf 1117018061578109028) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607913) (lf 9371846803936382615596) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852185) (lf 8781289765007005958152) (lf 16711852185) (lf 16711852185)) (node (lf 70926621089857) (lf 999895881548021808) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606352326799) (lf 6346436651858344083484) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622837) (lf 8855446067257749012544) (lf 16711622837) (lf 16711622837)) (node (lf 7449927751) (lf 891802890870751244) (lf 7449927751) (lf 7449927751)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 7084324430306089467934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567473) (lf 417804) (lf 70922862567473) (lf 70922862567473)) (node (lf 140753663541424) (lf 108861583835156) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10403111059) (lf 1135001673762045996) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 9371954888128416448552) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 108863664209988) (lf 7449731087) (lf 7449731087)) (node (lf 114852675792889672658419772) (lf 140748226822176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 6641539518842936737816) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 9298185928430976794668) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 7305649318299359805448) (lf 69825498701911) (lf 69825498701911)) (node (lf 9482770506747171569856) (lf 14898937924) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 18144022470681) (lf 7379472334386467536924) (lf 18144022470681) (lf 18144022470681)) (node (lf 138001394393243) (lf 9150593976835685220424) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121016393) (lf 122052099473420) (lf 8121016393) (lf 8121016393)) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 711654512695427100) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503515783) (lf 8855337962174994251806) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 16577052686) (lf 141300197728417) (lf 141300197728417)) (node (lf 1859795) (lf 8781388854094412939290) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1144016569598197818) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 6641611587432091074604) (lf 131403384938639) (lf 131403384938639)) (node (lf 117661972979858) (lf 999907980940656710) (lf 117661972979858) (lf 117661972979858)) (node (lf 115457138711704186634616894) (lf 891802890871013412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18143888236557) (lf 9371729699350954491928) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759956) (lf 8855337970971087274030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193522637217824) (lf 891787500258377736) (lf 193522637217824) (lf 193522637217824)) (node (lf 3244301) (lf 14899052638) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910173) (lf 8264952078723155656732) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810909) (lf 8855464099248444571744) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605658472488) (lf 1153052355081388044) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3195211)))) (node (node (node (node (lf 89070240841860) (lf 3309929) (lf 89070240841860) (lf 89070240841860)) (node (lf 15235063971) (lf 9371900838335818137628) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 9372081032898448162936) (lf 139100905971885) (lf 139100905971885)) (node (lf 110621361578709332567834702) (lf 122055320911886) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 9961593097067773902854) (lf 1026907586123563038) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 828755251310133384) (lf 8264925063722461151272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98530627489893313900199942) (lf 12013797408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547861) (lf 8781650062872800903194) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 1008923973939626070) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 8265006130714777223212) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150809) (lf 140749501890668) (lf 14430150809) (lf 14430150809)) (node (lf 70927023808609) (lf 11811717168) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52229017165851) (lf 6198817663272125448220) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543157) (lf 8486529196882861523002) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 999883785980035084) (lf 7315693637) (lf 7315693637)) (lf 3326241))) (node (node (node (lf 1006706695) (lf 3506547) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436579) (lf 9298239962830412316700) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 1071955126732570632) (lf 12953575583) (lf 12953575583)) (node (lf 62129856946225) (lf 738671709997269012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805715087) (lf 1134999474738790440) (lf 10805715087) (lf 10805715087)) (node (lf 33538124849165) (lf 8412616109902717845544) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 891811144321777712) (lf 13490512009) (lf 13490512009)) (node (lf 1153058410315284664) (lf 8781496943784004911136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 1117024658647875696) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320616) (lf 9371900847131911159852) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711753881) (lf 666607518889443336) (lf 16711753881) (lf 16711753881)) (node (lf 141304359002361) (lf 891816085010546748) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014032031887) (lf 7379454319987958022172) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416524441) (lf 8855464081656258527296) (lf 12416524441) (lf 12416524441)) (node (lf 1108016365720846534) (lf 846773490995822604) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 8412490003615593103390) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241696) (lf 7248175116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2023669) (lf 9932996628) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 1080959577745129518) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702671) (lf 9298185926231953539112) (lf 11879702671) (lf 11879702671)) (node (lf 1974497) (lf 974916) (lf 1974497) (lf 1974497)) (node (lf 14020102025498824900668) (lf 1153009474127888416) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 85232590831888008332066826) (lf 8855148807692109463576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 9150666019036560490540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105784551419033653416149022) (lf 792708305771692040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3252619) (lf 1071978764487606340) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793625) (lf 8412490002516081475612) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548349) (lf 8855464086054305038408) (lf 1548349) (lf 1548349)) (node (lf 7584129097) (lf 13288128524) (lf 7584129097) (lf 7584129097)) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 864776900026302492) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 9150593953745941037086) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197630113) (lf 1153019920428040206) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007157) (lf 103364428267546) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 1080969473349779520) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941189365801) (lf 8412499018511429255212) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531287650685304900) (lf 1153030368271532102) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141304358887647) (lf 108862657576996) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 33537051025421) (lf 8265006119719660945432) (lf 33537051025421) (lf 33537051025421)) (node (lf 516119) (lf 8855446057362144362542) (lf 516119) (lf 516119)) (node (lf 17248821471) (lf 9127690248) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 17180917868) (lf 3162383) (lf 3162383))) (node (node (lf 106113677893785) (lf 9150422815860589019164) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187757) (lf 9150666047623862812768) (lf 106115557187757) (lf 106115557187757)) (node (lf 8255283307) (lf 693632412504244238) (lf 8255283307) (lf 8255283307)) (lf 3375445))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 8264866511433774596240) (lf 8855301932278463594524) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021045) (lf 9372081019704308629600) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129722662957) (lf 738668408778031118) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7379454317793767399558) (lf 1080949682140479516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288670217) (lf 6862963506918730334248) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933327044768) (lf 98416223682580) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8389566549) (lf 1071941381092048922) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957885309074) (lf 1008916277358231624) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 8264952087519248678956) (lf 62126769446959) (lf 62126769446959)) (node (lf 134154714497172) (lf 15972810803) (lf 134154714497172) (lf 134154714497172)) (node (lf 9445881521099734106334) (lf 11006738468) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521223397525) (lf 8855337958876459368472) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515671) (lf 8412580087702768582708) (lf 1515671) (lf 1515671)) (node (lf 17248821409) (lf 78069889089548) (lf 17248821409) (lf 17248821409)) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 9150593952646429409308) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 806241099449761800) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140203907735783) (lf 693635713723482132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96216999387271) (lf 774711504548495400) (lf 96216999387271) (lf 96216999387271)) (node (lf 11678351522) (lf 7084387486198430908456) (lf 11678351522) (lf 11678351522)) (node (lf 126458200129735) (lf 98417297096740) (lf 126458200129735) (lf 126458200129735)) (node (lf 974951) (lf 738678304382681120) (lf 974951) (lf 974951))) (node (node (lf 14429642887) (lf 1026943870007279712) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766697) (lf 9371810775139363586092) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430052505) (lf 74771354189832) (lf 14430052505) (lf 14430052505)) (node (lf 70926889590897) (lf 108863462883376) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88521357615255) (lf 7822131141761518780444) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120705081) (lf 8412616123096857378880) (lf 8120705081) (lf 8120705081)) (node (lf 16376439010) (lf 891800691847462924) (lf 16376439010) (lf 16376439010)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 125905424130181) (lf 6346436652957855711262) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 98417296834572) (lf 12819226783) (lf 12819226783)) (node (lf 7584194609) (lf 8781442893991406600212) (lf 7584194609) (lf 7584194609))) (node (node (lf 11879587985) (lf 954857688666898476) (lf 11879587985) (lf 11879587985)) (node (lf 12685025453) (lf 9371846801737359360040) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 1071955129416925232) (lf 876635) (lf 876635)) (node (lf 17114833147) (lf 1071944679626932256) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268876937) (lf 1144052853481914492) (lf 10268876937) (lf 10268876937)) (node (lf 434227) (lf 8412724198492798189612) (lf 434227) (lf 434227)) (node (lf 1117015867118911640) (lf 720650711733633032) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224751857) (lf 12617351228) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 7010483411371519295630) (lf 8855193845887406506012) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751533025091634) (lf 9298276011418640646208) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7584145509) (lf 96764271394828) (lf 7584145509) (lf 7584145509)) (lf 3522871))) (node (node (node (lf 9740205152082650513412) (lf 756688309945958424) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745435815) (lf 8855220868584682405918) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 140749501890572) (lf 141300197744817) (lf 141300197744817)) (node (lf 2056439) (lf 9445804903823055896596) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 864793392700719162) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 9371981909726180720680) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174882961) (lf 130853897093188) (lf 16174882961) (lf 16174882961)) (node (lf 1153060609606975676) (lf 8191147092427720228900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 837756402579759250) (lf 7084324427007554584600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 8264952088618760306734) (lf 101716973625493) (lf 101716973625493)) (node (lf 139653010940118) (lf 103363220307976) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 130855172161606) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 6641611578635998052380) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860077) (lf 9371981927318366765128) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121098313) (lf 14898937868) (lf 8121098313) (lf 8121098313)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671490523280) (lf 8486403079600620503068) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557138605) (lf 9371981942711529554020) (lf 106115557138605) (lf 106115557138605)) (node (lf 13429734148749317144620) (lf 96766553096206) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 221195) (lf 756691608480841758) (lf 221195) (lf 221195)) (node (lf 101716705222821) (lf 8412490009113151242280) (lf 101716705222821) (lf 101716705222821)) (node (lf 55531042054213) (lf 12013748250) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980582645) (lf 8781541976481743814682) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 1117002668415320136) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 7822257251347178405932) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134471) (lf 17181335680) (lf 14430134471) (lf 14430134471)) (node (lf 9408965512754617893054) (lf 9445732855025110859812) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 846764701413228692) (lf 9298167903037351002136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1466519) (lf 9298185932829023305780) (lf 1466519) (lf 1466519)) (node (lf 15504023779) (lf 792714901499052044) (lf 15504023779) (lf 15504023779)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 8855464061865049227292) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592287) (lf 9127223304) (lf 4362592287) (lf 4362592287)) (node (lf 139654084813030) (lf 87970862596116) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 95667176464518) (lf 900812294115098664) (lf 95667176464518) (lf 95667176464518)) (node (lf 1417261) (lf 8265006128515753967656) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 16577232932) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 8781388857392947822624) (lf 2023655) (lf 2023655))) (node (node (lf 18143619751945) (lf 1144037460319125600) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 8855337969871575646252) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101239449) (lf 7305550239107557474312) (lf 15101239449) (lf 15101239449)) (node (lf 70926889525313) (lf 11812044848) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88521357582479) (lf 8855148809891132719132) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526453) (lf 9298059838636526469184) (lf 12953526453) (lf 12953526453)) (node (lf 134155788370084) (lf 792723697592205324) (lf 134155788370084) (lf 134155788370084)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 7822176178857304195102) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 16576446476) (lf 1581121) (lf 1581121)) (node (lf 141303419363505) (lf 9932668948) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 1035922481959714860) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8855446054063609479208) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 16577429564) (lf 5302181903) (lf 5302181903)) (node (lf 2072701) (lf 122056528871456) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 8264843990133075312664) (lf 12416458905) (lf 12416458905)) (node (lf 1532083) (lf 9371954890327439704108) (lf 1532083) (lf 1532083)) (node (lf 6107586587) (lf 720650714417987592) (lf 6107586587) (lf 6107586587)) (node (lf 141303956119745) (lf 999907975236206660) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8191210140627843072142) (lf 6420241642551826022428) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105016045559963) (lf 9371900862525073948744) (lf 105016045559963) (lf 105016045559963)) (node (lf 8121098343) (lf 12616957964) (lf 8121098343) (lf 8121098343)) (lf 3522875))) (node (node (node (lf 92919001325703) (lf 1026904287588679704) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515811) (lf 8265006123018195828766) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 9529876494) (lf 141300197728441) (lf 141300197728441)) (node (lf 2056419) (lf 738675005847797786) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 1080966174814896186) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226767) (lf 9298275998224501112872) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 13289021510) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 7305757420083579682852) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853586) (lf 8264925054926368129048) (lf 102265185853586) (lf 102265185853586)) (node (lf 134702322458773) (lf 8265042160611307880494) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 74774039003144) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 9445732873716808532038) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516209176) (lf 8855220867485170778140) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221912093) (lf 9298276015816687157320) (lf 35738221912093) (lf 35738221912093)) (node (lf 13282196226605658701896) (lf 122053039210508) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 10699552943005363372067) (lf 9371846795140289593372) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472877) (lf 9298276037806919712880) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826572574823) (lf 999877188910612494) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9887652997285959254020) (lf 900806796556959774) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6789194545579406164104) (lf 9297933724652820332584) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940565910645915652) (lf 1071955127940530202) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980549861) (lf 130852219371546) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 1026937272937513044) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678120) (lf 9297996777246626889772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798001593970114710) (lf 1071978765091717214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023841377) (lf 103365904662576) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 103364831715476) (lf 9372026936926361485336) (lf 103364831715476) (lf 103364831715476)) (node (lf 1368215) (lf 8412670162993851039802) (lf 1368215) (lf 1368215)) (node (lf 6778806341) (lf 81371108376588) (lf 6778806341) (lf 6778806341)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044227608580) (lf 8855473069064303984668) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 999897532694511624) (lf 4228243487) (lf 4228243487)) (node (lf 1974385) (lf 6493992585651732906004) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015049) (lf 1035920282936459304) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538393350157) (lf 9298023796645367906344) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899512329) (lf 135800692768804) (lf 4899512329) (lf 4899512329)) (node (lf 17249018101) (lf 8781442900588476366880) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893333) (lf 1135032460087623780) (lf 10268893333) (lf 10268893333)) (node (lf 132503030800529) (lf 7896161321232462676012) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950537) (lf 6493920521460625080328) (lf 16711950537) (lf 16711950537)) (node (lf 70926620958785) (lf 8781650074967428808752) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365609119) (lf 6420223628153316507676) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526441) (lf 9150593972437638709312) (lf 12953526441) (lf 12953526441)) (node (lf 131407143526599) (lf 11006148620) (lf 131407143526599) (lf 131407143526599)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 7822194193255813709854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 1466380) (lf 70922862567457) (lf 70922862567457)) (node (lf 1007733) (lf 891794097328144404) (lf 1007733) (lf 1007733))) (node (node (lf 14161240211) (lf 1144008873016803372) (lf 14161240211) (lf 14161240211)) (node (lf 11142328850567594819598) (lf 8486529186987256873000) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843401) (lf 135802974158916) (lf 1843401) (lf 1843401)) (node (lf 14020102025499227619388) (lf 999887085454999584) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 32437673631771) (lf 7084261376612771282968) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286613) (lf 9371972904725949218860) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332690001951) (lf 90169080578056) (lf 53332690001951) (lf 53332690001951)) (node (lf 9482770506746634698944) (lf 884804) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 35736342749213) (lf 7822194192156302082076) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325083) (lf 9298167929425630068808) (lf 12819325083) (lf 12819325083)) (node (lf 8121016361) (lf 7248314380) (lf 8121016361) (lf 8121016361)) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 756690508969213980) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 9371846796239801221150) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 98415821029390) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859763) (lf 9445471640749164757018) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 900825488254632000) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458745999) (lf 7084333445201925619756) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 108863664521286) (lf 1744981) (lf 1744981)) (node (lf 115457138711701987074490430) (lf 11006410788) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537319477275) (lf 8264952076524132401176) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002839869819446395028) (lf 9150485876150976970798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843423) (lf 8781541966586139164680) (lf 1843423) (lf 1843423)) (node (lf 3260685) (lf 130856782774366) (lf 3260685) (lf 3260685))) (node (node (lf 106113677910169) (lf 8855247889082935050268) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570745373) (lf 9298185957018279116896) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605524254760) (lf 81373390077966) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 8265105201110486532124) (lf 1368227) (lf 1368227)) (node (lf 139100905906333) (lf 98415417589768) (lf 139100905906333) (lf 139100905906333)) (node (lf 110620845065368920025317422) (lf 9530343438) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105863866925062) (lf 1080950781652107294) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 828759099802173576) (lf 8855220874082240544808) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217785703672605851654) (lf 16577200160) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547829) (lf 1071941381092376602) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 1026938372449140822) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 8412580083304722071596) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255881) (lf 1153052358504087662) (lf 15101255881) (lf 15101255881)) (node (lf 70927023808577) (lf 999895880608284720) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022421519) (lf 6346391615862070296604) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639465) (lf 9298194943326812946490) (lf 3825639465) (lf 3825639465)) (node (lf 7315693605) (lf 738678302235164684) (lf 7315693605) (lf 7315693605)) (lf 3457315))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 9372026939125384740892) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 1153019920025387016) (lf 17114341567) (lf 17114341567)) (node (lf 8657969263) (lf 792714902841458708) (lf 8657969263) (lf 8657969263))) (node (node (lf 11879456911) (lf 1144006673993547816) (lf 11879456911) (lf 11879456911)) (node (lf 59927477723173) (lf 8486403086197690269736) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646729) (lf 12013928496) (lf 1646729) (lf 1646729)) (node (lf 8523849851) (lf 891800691847757856) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954912905) (lf 1135039057157390448) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 8265105209906579554348) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867253227720) (lf 84671522357256) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304359002305) (lf 12617023548) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 122606218076303) (lf 7895963154052764991516) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622825) (lf 9298185939426093072448) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365720846502) (lf 96761587040268) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 8855211861385427648542) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 12013371404) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056437) (lf 130851816718356) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 837768496401563700) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 9371972902526925963304) (lf 16040468655) (lf 16040468655)) (node (lf 1843345) (lf 2023492) (lf 1843345) (lf 1843345)) (node (lf 141304224768189) (lf 6936768495413189017636) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 85232590957989897477251082) (lf 9150296712871999160344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93091568025198314593337364) (lf 9372026947921477763116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 105785658228184424395685918) (lf 7305703361494888349704) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3318163) (lf 130849266565188) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293663) (lf 8855211860285916020764) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026805) (lf 9150611991234194735176) (lf 35738222026805) (lf 35738222026805)) (node (lf 7584129065) (lf 999907975236206604) (lf 7584129065) (lf 7584129065)) (lf 3195205))) (node (node (node (lf 6198790635083801870468) (lf 900805697045331996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670245) (lf 8855464062964560855070) (lf 3288670245) (lf 3288670245)) (node (lf 7121298999747529801888) (lf 806241100255068180) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8389599349) (lf 891797393312874522) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136316053) (lf 1116998270368809024) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 8855220876281263800364) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531287650685304852) (lf 14899634270) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 141304358887615) (lf 891802893421166628) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888187405) (lf 8855301930079440338968) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 9150593962542034059310) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101321377) (lf 130851011411976) (lf 15101321377) (lf 15101321377)) (node (lf 3211535) (lf 140753461313646) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893777) (lf 7379562406379015110684) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557187741) (lf 9298240000213807661152) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449960547) (lf 84671925010446) (lf 7449960547) (lf 7449960547)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p29758 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4392879cdcf1d7605d473e50f1850e01aa877c76b0ee721343b950ed999a333c1cd50eb89ee151a874c02121613e2e1a78f8aa0e71b4483950e7876e083a872c16921c7005c05650e19bce05f474950df80420a1c04990dd9f8a0c6286dcaef15a61c7457950d99f8a0c5286bc2ef07354356025803500fd434e37f82f70c65430e21e90c3039d43461dc908702a54336242887c87b70d3c22183da82ef43340c181771b35433e17980b2a19b36a40be8e688a4b14942b350cb8cde170431a50c9920623e438e88fea18f0d3c1ed50c585e60a9a861c38708fd43063688ed4a17f0d5408450bd804e376285dc453062942e60a6820ca16f086c15550b58022427a859c293028a01fa858c2871f5120ee41d865aa15f0064129509f8032093a83fc2f3213d2086410884d20fd42b6016859d0eb91c0e381867aa15742ac27484e311ed42ae47e84e5175501b60df8fde80d701b4000806aa10f0e4c23f507d807a41f23c3c83f0f0d202e423880a8a3314642b447b18f62421c7db50a984360952853c04b017202b2852c0190549428e1798632a0f71bf483d50a188a607b284fc2ad003202ca412c02d104a024a84ec25506ce0e6a412c779102a20947db509b84460ab284cc03702960a4c04450978c6618bc17686af0b824256330866f0dd53f3e3268fcea1271a3c375509184360a92847c21b049d2a9655583df154942361dc847ea1170d9c084508988d20832843c7d3104d421609f8080a107012c05c80ae8fa320c43e8508185720adc6f0477b8fa61dea3cdc8310f3541fe3d58314a0bf0ab482f82a8a0fb0a1c033507b8af215aa83cc2f30dd941de02580b5015941ce0109072a0eb008404950738986414a838c6b10d5a159a837c1c5089202ca836c21b003941ae2ce85a11e2141a61c686770b7d3ff635686bb1ff9419e01385a10502207640e8494a0cb02ec17480aea0c711dc10650618042019a3c9c8310f25417e10d82cca0bb417470281bf1cd141760da81ad1bfd1b8610d82ac8dbf1b7c370867aa0b709fc7e550598cf60f4c36650578d76151282ac2c90436094a829d04d01254146165833a88d311a423d839aa09f0d4c1a8801ca09b3e44308504b85763f2601082871f91412609581e7010a09e418c50478d761d6a822c2f3015d1ebe40a87aea03f00b480f5043811600a40bf8090a08306bc0d9839aa07f00a404b8f910c1d40f640a88249f371ab42228f9a8e171ab4385503b877e0a7a81cc34d01f20ecc1ba503780ca1df63be884b0ed140d60a1820ea0670e1c1c181d08ff71fec26450318eea019c3b6c83f0ed940be426882081f703ec0c8502d8d261af2815c43f0e8a121a1e4c34902ae0f22814c349079121761c38383038d216e42e885a8d7b1aac1df86bca04f15340d1815ca04b0e4c2435023a03a024a3efc84d0fbd40860ae878d0ee1407e0488493203b1dec3e987e4a0371fac41f8780a033051c04047b7908e1eda80bc0e106bd1f2642e87c8a02b107c0c9483990720d7a809c6ab0d7940460a680809fef1aac7fb500f8a2215a2806c6970dc5402e21e8486a0131aac1df8ff68f771a5c37247658eca1eea1afc34706bd401e35686c70e0d1ffe42987fea00b0d3420983af0d360dd27fdc6af1ff51f5e3eb8845908e21120e6c7b5108507260e4839303991e663b9884d0f31400e33786e28fb31d943ec50018b1e169a7ffc6ab0d2a0ed435e48398f1604c23b3c7671072196a3c5c7b50f153ff61c283830e1219bc2df4ffb8b1e17023dac8530f693e6e365870a8f7b1d9c3de837e8f1304c41bf8f9b0f113fe613986290b853fde34786bc9feb19cc1cd4ff38d8e19ea7f8c69f06ed3fbe0ba8e2e86e70d341b94377869a0dda7f6c147010910c621886c3078f0d241e3480790ba201a7f5c6c70e111bb610d82a686e30d341b846e98dda197c3744fe98cde16a22d8c6990dd516ae357826f0b2216fa244c5ab0cc216c2242c4890706121255acab9155e1c7455a4fe79776300439a8c049fcb0e0c1c8829c9fc72f0460b871918313f860d68fdf81a205a27eec69d0b4d3f6e1de829e88cf11e4233839a9fb314442544fd79f72167440ec7e30be61d7e3af881c9fab208c3f0c83f0fc13f4e1db83bd04193f461de8353022e3e327e7c6fd0c650a8613585c285370a6c1c282a09f9b09cc2c785be9f9700ac1598fc981263f1e1898fc58ee621343d54fc3877a3e327d4c4b51f513f063238fb68ec71d8c3f84fbf8ca23ef616f86309f770a1c1894fb98916167401384948ebb024c3ba875d0fc212527dbc59d0c1d3ed61d784829f67167c14082309f6309bc13686309f5f009414080669f5b1f8c3d2c8150f493eae16a809e8f4700ac3d180938116024a7d4c04300cd027e046809e9f4f00cc13f85a104613e9616e80ae9f470ee42434fa190a620ea3f3c84b0fcd3e7e31e860e9f3b0dfc3d98f9b90ba1ef27ccc29101053e5e024809e9f2b1dc47c9c84b0ef904e609c839a8f1b212c3c6478f8f1e21343bf4f91904a20543bc47a384620df63ba883f0f450dee1bd837d08b93e3e34386d69033206c40c40f789da142a076c0ed01ee00727c6c6af04d60e6a7c5c4450d960f6a7c4cf891826177c5714f898b8e17345744f878b8e172c5f44f8584d616fa7c1c32905992e0e18682ff1705090611c82410039) (ReplayFast.packedGroup 6 0x482602884bd1fb13eae26a8faaa40f0b547cb87810fd644928edc0cd23b5111636584450e114816221816ca407016c2df84a6a4031da48ffc7e7224947f630f91fb90661e0a8fcc19b20cd1e463f587909f4f08447d351f7856602443bc87a51f4d3e7e2fc8f9e816f012c05b413d82a204f41cd51f587ae0ab28f9c23b02110b8605682e1015d47c61d98374a3df469c04b51ed82ca0ab28f5c01b019609541aa80e4a1af0bac86b51e9838607141cd42e1888e0b828f3c303151902de05b8fa4a3cb1dac3b990caa3c71dd43f08fb8a3c308f400e51df8f660d728eec3830395476e0ce91d98a9a05728c2c17f230a46f2845c1492115424e0298055073515460de90928a9f153c2a884ff0cb7200c32d47ff89da142c27f87ff1011475e00c8254a3ab052409b839aa3a700e41b947bf828e1efa7f6c0351fd9474602d839aa39f134c0d0809ca39b143427a51cb82fe472625891c0a38f0124267819b02ea471604e8f950121444610d9110a38700f403251c1805a16748dfd1a7012146f60978064a037127c80d809ca3770a9c155826708820be28dcc2b3012546de0d18836a36b46947cb51b3876e0a628d8c2d9054d46be26981a3014146b611d801ca3571b241ed5077836a41da8d4c02d0566168404991a7a03a12528d2c77f23471dcc0494801819a05e440051a1893e467e167919d8b6618c28cdc5e11391466617982aca2c713348b1519787b205b28cac27900cd464e25b9188a303134c8c051918036094a086c49f20363e5a083c10d0026041a8c7c27d20ea46368779060a317053c107518980420a048b2911320c1460e8c190e8a30f05e48a75185a1de02428c1d0ef20e946060d1809ca2ff12c48bec5a1092945ee3bf8773012945e63ad875922ef1b1c3875175888a1b2c3875173808612cc892c4cd224945c62c785bea2df02b4029839aa283088c155479389aa4502264c7930991003e24580430966003c3f28492a2db0a1c25b80672226124a09cc14b027145ae3f2877b012145a624e91670925458e2d084b122c5459e3f387dca2cb168425b8494a2c712542da87dd0fce127a8b0c441218d457e3f48773012113c627880d8a2bb0144040515b8dfa159a8acc3db1f16211a8abc39b22ab047c091801ca2a700247d351519f2602728a7c0cd02b9453600b8080a297191c307514980a200728a3c511094d45160a68086a287440403f4fbb8f5e3eea8a0c03d1f5544fe16f8632a27b17742ef8066a277061c7ef51398af615a289bc6350ada16cc89ac509094144ce16e80b0a263015c16780b2a25f086400e512d830e4452895c2cf2235193e23e864f068544a60c387bea22b00e488a51279066187a892c5b5093d448e24f91218c3e443e41987eea20f00dc148807ea20b119488350cb80420242856c54d106d419e01e809ca07f0aec83a5027826605041cd502181760ba4058501f807a027a7f7c05720893f5e02b80b28f7f03440824217842e1efa7c3c2d51f2d218e0d18801000e0272429c28d052a0e6a428c0570159213601e87711f26027a425c051221d2076245881c908f199c865483f8116407a41ec4b720cd20ee045903e8ebb00b43ae483780524082414c48b2159206e25b8fd6902b122c8824801811e409a37ac1791fdd124e2458492892f122c24b44918916124224ac48b0929142e354850a81ef1aa407b46b58d461ad2352c6a50de91bde35286f68de71a9437944a1891a12821e5c3490795056e047815a82c3023c0b0415f811e057a24dc48d0935127e246849e8fb717247c3415d811e0572050c08d01410d6e1a3835a86bb0d1c1ae4361868e0d8204dc08d0135028e04680a2813b023404e449d891a1272048c08b012102560458094812f022c04b47cf8fb61f3a3cfc8470f3d1f4e4238800801f1f4c00747858fa61e123e1c84d0f851e8642687a0901b206c40648039036200a10bc837042d2046429883a8ff3214c42847cb90a61f2a3fbc81510c51fae41f87ea8f83212c3e047f5909620a23f9c84b1021196e41e865a89931fe426447c58fee13223e1c7f509911f063f984c886ff1f141bf47bf8f860dfa3cfc7c106fd1d863df837e842f1e7c10b400f8ec2003a87dc48b096e167401390fa9f2f133c0468f969fd71ab47f54ff98d5e3fe27e6c6af1f990a8635782a09f7312dc7dc47078d5a1c1a387c6ad0e1d1c2635687088e1b1ab438640d986a603621bac34d06e9170635785c08b8b1abc2e245bd8d5e16f27c2c6af1f0916fe35785be8b871abc2e145178d62145a834c66d20d140263a39008a23f0b740d480b0a23b02ec418c0571f4920be41788139062204a810c08b02f203348108096a2370b14376511980a204fc01a9117897a020288ac39b02820d9c08151138fbe1daa888c2c504a5443e01b906c85c30b841cd4833902a20ca886c2c505ba1bb2885c6f10c4144261748630a1fb04fc87e510788ee4402882c02d058216943ae5103811a1dac3bf8065013a04ac0cc8206a2030134027839aa1fb43f408250ff8bf2188287ec01700fd43ee24a90f99faa183a3b7c06501131f4c3b74087810e004404450f785be0a9a7d0c04320c109661bf865b1f421efa128c259002a094217ac05505ea02ba849c1b907351f1e1bf87db0f8d1e763ab90930eb11d8e3b1879ca1eb006c08450e5837e)) (q (ReplayFast.packedGroup 6 0x1b1435251e5804200f48f28066a6c70ec434f824506ed4d862ca91bea6bf177c8df44c1898205729aec3b506e94d6e1da869506e5468626791a08fa31f443bb44c1898202729acc76d00c54d5e25c84eaa503111c9405355862a3f1404b5019806a40629a9c3191f8a02529a8c701036e15aa9a7c6910d794d3620a8484a69700dc1b18293049d3d067a082b71bad46e601591b8a6930e6c86b83cd054949b631385668083062c936403f807e01029a3c5150b760e6a9a2c79305aa4d029a1d31d05594b3e26992cea68348bc189533f877a0a5a99ec397052d4cee2e488ba86e30ecc1b85339855e1bb2310c621013d4cde0609144a66b0144041533387ae0a92998c0492249067e1749016808b01140cf809ca65f051c0435241a4820192996c3c11fed42be00890ae8c431e0c4198620a65700642d584aaa653133424f5121899a448424f5327897e021a992c03722214c8e25d932180a212aa98fc92b0bda22ca98ecf9b0c694c6e02580aea403010c25a92011f514c667e38094a62f0da4127531585921bb2989c28b0432093a988c29101820d122f7c6b31ffe17d42f782790b2a09423e3c34908661f1a987c4170dd12c360d08b0ca61b015c2db84aaa6170f441545305899e4c1285cc0c30b0a42e28d0c0491f261f9c8d0809ea613060c04b5307805a124a982c7e71f26012424e809d260714249465189896e00f48c4530184360f44155449f8086127a97fc6cf0c194bf615d8092a5f702b4106805300aa11a297cc58309d54bde06384eaa5eb19d43308506a5e706d44284131874204c207bc11501ed14063438500a5e30e8c35a51d180b247428e9c10701a21a541da91d302094bbe97592ed872e0a7a975c079077a054a974c17d10c54b9e25f81470a8d4b8e25c92e2808301043de50f5807243d412b52e58436095a854d0a905994b8e288853ea5c313b427f52df86724a5296ec17524dd281602b84a8940327fc500848f14094b6e1dc8482a5b3222496bc8850bc621da8ebc01123ad07360e68360a2cb00cc8b252d580720424969c01b04a94b46267849ca59f068c83352af90fe22042478884922b241c48a848f124d045e08b80d89c331a0435a4e0788961c32598cb311c0e16747054b318b42167c70c4b17a55e2b0c2e78abe961b00f4920806696172cbc59585db16612c167798dc696072c0c5928b0b07be2c5a581cb03161a0f8c5824b0387c20fb458147ff8aae1ffa966cf8b0c653c6607f8f18a597046c08b801ca593440400e52c7805a024a81bc03d206e027a962c2ed05e20e6a961c27f15b1218e3c68f9309a6218a960d25124ae08322a1c6b10d56150a694c03d009234a295fd1131f5146fe01691bea57b048400e483d891620f2951c6af0d5a18d278cc6a106ed36f69518dbc9dbf0b0c1608ede9de73bcc78c82bd1dd13bce15b82b31de50ac61588dbaa57700f404d52b9888e110c15646f38d7e1bcc36b885f8ff2217a125c24b09114a5e02484cf01454a5694b9294a56f0aec15a82b91b614ad634483f506be1b74959c76510b128de2eb8a36a5631f2442752af8bd2174c5f252ad8ba2179c2f58ae2a55700b48118492a5531abc356862ea54f00f403352a582fa0252951c2bf1b5d4a8601c8102a53f033c081516d804e45b23aec48b0eb94a762ce859f194d4a6e63b8f9719ed4a6601c8107020a0d349135297a52e4a642f585dd15b54a6694b8ae90bca304294bc5e70bda178456c5295a52a4a5c5ee85e317d14a5e2ef85e917bd4a565608ac30bb62af2949c013002204a2948c77101254a3e9048fd900ae03228a8c03d22a21dc2939c18924e5184615d863d0c214a360cc8568a517015c7ec52898a3612a2943c049093d4a1618a87ab0f521dcc7c980930002026a941c17505760252091c12302320202940c0810106099c09e48358ef620d2826d04d012d1276024849ca4ff161c23a820e8283050423b820ea4fb06a4056527b8352429a93cc14524ef0d9408152758ef21e0c0498001013949ce1e8816d24e3006c155526f805a02428a7c54d229d49b606883d102d949ae25e80850a5212a2934cfff049d499e314926584e616fa931c2670531498600e904f04da0e6a92fc0110032095a92ec2f724b706cc05852358056167c91a52598d8a40a292bc439218d405e02b80ae8de71afc37943a58d0e0e941f69016a4ab014425485230101494e217845c82630384098525182ca0f6a3ebc7d715862afc2e48abc8faf1f5c2f185d717b51f5e5f285cd17bd0e9e39583a70d6a1f5c22e524f8d8e1c2a926c011095548a604681a30a9a48a404e524b805649261608092a48f167c3d147c5891a1f12922c5b50be717cc3af87eea487112c3875205a40a3f7a8dec023237904ee0a7813b073549068a887689fc3061c7f0523f836a02b291ec47d041d48ee0cc856a8f8b44942fc87c4a473010c8c2c021230948de817860ea46b183c919cf91012548c60148092a45f3e4c3d440a189a60684050522d9f264842915c017010948a63c287faa41b1a7c9065227819e0e6a912c1490209488e0048066a4431b248634fad9f5a08c290fc2870c8e206a90ec279067d486e0448066a433459c24a5217838602b290ac00700c5484e01985a5092d484602484cf01391f163f587c4a41f1454254520d84920dca905c2d50141) (ReplayFast.packedGroup 6 0xb42ce93e6a75f00b431c84b1275d52762fc8fc0a39b033c8e64fa189663e82845c0392115526e265940ca9330a1c9005497857652562ce84b10eb9524e10e801ca9230d3408453d98c924f622a5c6010a961f02a47c2730b854a4e2899292a91b13bc28b4fc79f8e4bf2a45d0791aa152262d08ee8a90f0acc77f5485875e0e6aa41c34f06a20ab2a40d47f0fb9404601b9010a8ff1344a0651658fc24592a3ec7dd1f714afe0138fb9050e4afaa3dc50506de0422844c587211151e61b38106a18f3e2c86354778d621ab42b6547585e64fe2a39c143031a0da408354719f16417aa37c2ad054e0b34a36c3fd0812083a39fc73f1fd551ae0d790d6a80710ac1518424829700dc0a59402a8d310ec24054678b3a2332a32d3f328c71aac2a247c58a9a1f12a30c0cf003905861e28160a8bf006c950545d8bf213343e047c38bf213343e15453901a03da281c43f0e19034e28180d2a39b03440e540d381a647323e3c7c7101d488ea29876a845b488c116545b8a1a456a32dc4ed0cb64b82a2cc10b0036095aa2bc36725a9514e3ef91648c6b1ab435782f30c6951262fc863d28a5449e2669126828b0514a2451278b6a167431e85f9092a43e440e87e305fa449aa2ad03d0c25035606a801ca8a700cc2d282b521f151461a6835104a945f6019917ca89f0d341a886650cee169c12a4135806a04d40678104a263033c950428b85260a2c1cd50b3831605b20e1c0a9038642cc898544d86120bfc54e544b82320e6aa24c367254142ee15c90baa88f086c1649316a88b0b2483c53eb8bf243e2898d3eb0395070e01b804b038602a4a2250b3806e012c05490b30aa1132601b829309910c5618a819922614b9616492e4a88b42cc1cd544385ee3f5a871c1bf21c605baa20c2cf202d50fe40f87f50c3907b622d857103d950f610d83d105920a92264c367049d023e047854d0992476aa1dd02f0f5550e63e58760a86f1bc45e2543581a2062c950540d811e5032a19c3d1084d50c622181caa85f169415a860ea85b10f423f542b88b60c62a14c18303d9509e22b81eca84b012c01b904ea8471bd4a11817f1cd1508e37a8e24a3c309348f0519180264642a10c34d06a2095aa0fc28f06ce09428cac03b232a42baa0ec19727ee064a90bc053242d506e238842a85c30154170541985ca02c2a0bc6af0d62015c2565415835205aaa09cf4902fa3a5aa08cebb030a38ba80ec097203a124a86ac13f21a9503e35784aca81b15343e050f586d243d4128812b04f201aaa05c25124be0cdca04c321015d501e2a6819d02bd50161a6834f08511f461a9834f02d90fe604b87d107f1500e149807ea3ef00b48fb54018aee15aa9ffc0d1031600e41b4810aa7fb02d484251618556458415353fb8036059a972c03906d24b929fcc1b5016144862da9120a7ef03440b753f58d3e0dca7f4c65f1fd145be820916ea7e71ac4092839aa7e3108c0b2842aa7df0cfc1a093ed876e0a720adc17902b5442e268910a982b16d431f86f118294fae09a90d4a6f30da4128522989a648a2007c027001d4d463469378961b134c586526b80a249aa8dbc54d236d495625e9254a46b0b0491a51638066458a24ec4cf093908ae342822aa61316049a852e38aee4b8a956c02126114a9616192a49dbf0aec76f4b17a55a2c5a93cc03524f14fa61df9262a2ff00cc8bf5389887a4e22989c03726254a1e2679286a6cb10d49b2530185924c0292cc43524b143e687c8494a6eb104c9ba4f1987663c629f3c4b109294f964a289030e56251a9f1c47106894f86882820ea7bf12c489253dd80a212ec7cc53db8232073a9ecc45b06294f5e1d78486a7ab18f430f53d38b0a050c0638206a77f00e49df53bd85824ef29e8c59d0b4232c29e7c14924ed3e6601b8f988357061c0d59387087208229e6c0c321091efe01a87bea7970b7c985536f806e4dba9e4c03501a24cac00e53c7805202429e2c58f1f094f0e8139276a78312f47f6531780724c5a9dfc369225e409c95053bd86960d1c0158234a777122c41f53b9859e1bb29dbc12f01c94ed616383cd05b60a92940c0b925013e660628f98a10b00d484253b3827e441a903c049240d4e36328938ca26b16cc89a8568a76304f40425011809602d480853af8b6a20729d6c59d09294eae7ca92cea75343bc03553a781de00729d2c03d239d4e8e05f8830a7431d9c42786d6a73f12dc9cec2bb10514e6e25b939aa0fb12dc83e539b850e486c7dc51db82e6476a9ccd1a10ed14876167921ca72f008487490ef25f94e5606e806a893b12cc24e539389724e462888540a71f134c04e521ba4361f929c6c58509d54e2e25a9124a63717e431c860ea18f211c86352818096429c940931aa71307dc96d538781a2059a0d3c1870266069c2c28206a25f016c8975385830a359a9c1c5130ad14e0616f911aa6ff1b0c36b537d8d0a1b0c30286d48d171a2c1af50f382f237a20bbc17721e54dee2ab80f6a6f3038c97046a18d4203fc8f8422b87e608ac1ae43ad875a38629bbc68906bd4dd61d793738d360dca0c7c0f9031d4dc639b92f18d064bc29b7c29104a54db63619028a6d711243865369883a1ba28a8d15121951fe63fc88428c431354310524984b61e7a909c02d24924074909437d86fa08d21d3c67f074d4d9e224924ea6cb))) (q (q (ReplayFast.packedGroup 6 0xcf495d9017096e12c46b852bb891212bc05d858509d60c74a334d558272443409c911d05820cf425b84b11aa90cf609c871101760cf417482f524ba194480b93f9249b18c431985c1246719bc385522786820cfc23b829ca28b061ca5a512ba21a04e288ac2dd02710cf63229115027202ec016833d0b3a12543f1903d0c261b4416e80af00320a9c1638f48a22b0abc09c80bb05ba41460578e0180320a9a19ec02d0b3a45120b0c47120a1056605d82dd27f104e60ac84af018e4e340b08139067a17dc7bf4d5b835a403a0b0c159095e38046ad80c70b0a13ac3288637027200b4245859d096e12c46bf8d710bf2527c40f8823104e1fd43f0877b092e025c27b817102c235ec895910a9c0305642578139018e161427584890c6e00b4700814d266e0cac19a820f02e2025c3bc903d0b3a2c7c5a387310c2542662d2860e9c0305642578139018e16142758651096e17dc6bf41618b0a30c46bf91471fb2144480792e304ea15042b381f7035a06dc7fe81609bf748cc3094d69a8aa1de2202d1d30a8d04e60ac84af018e4e346b480c7055e0564257821b080a00dc1488f99040a42641278087009e1a7c09f8375276a04e2202cd6902b212c425b82c3055e12bc6b884051acd35a60638159096e0b0415784af1aae16140a684eb010e0c8415386038032180a669c18d277e0a3c14492268c0700540404405818e161410d94af069e13ac88d8321276a4c042388cd30c061014128824f22e24932301c6032972082c306d07103a1180e669813b041d0d8e33886e282b30564414420585224c920acd2bb02b208149969381058600b42ce8495018e1f743f3836326623d221b1cf49007a00b42ce84950fbe13542c29102840b4cb495d82af04364ed40ac80c708e2334c09c802d0b3a12543f280890fba3e4c3f1903d040a0d8a09cc03705224dbc127834d06d60d1409c4363a7021674157848b1afe11c40638cd304364ed42fc90270d9e5014a0d842706c60f440b0cc351a7e0e6ca3f94b90afe35ea09cc037052204e20acc2c31c220cf47118645005a167424a87dd0f1a1f8c81e82c3055e056495d848b02c2180c99686cf04364ed49c084712836109ca02836307a2031c6698c751c4237fc1cd947f297215fc70e4161a702086c3069027098e38046fd94af02f203340b04cd385120b6419d415982b220a2668c291215e03049d94c7b8b0a40d20acd2bb055e0b0c63d94b127024c44996847708ca00b42ce8495018e1f7401c8159297a33446698d69027e0a448a1415988ca00b42ce8495018e1f9404487df0fba00e4045848b007a41848e0827902b23344669821b049e094c1b785a70cde458488d80d1034e0b6488a4159807a3e4c2fc84d50f82440c04e81fb02b244ec73e5311805a167424a87e501121f7499680c71f260814a5e8d69262204fc148820f09c6021aa5ec7e72663359c9ee93311e8552c695d833d055e0da40c6941b08e210843649130a13f00e409f8291213e441a898d00d25c931ee1618e11005a4aec161859d092a1f8c81e82af08e206341b4941b08421b3c813938118f5409e2fc86390c1931ee1a78369031a52c463d828f05120f34813913107354aee19e882905820b0c95d84711de14cb60b891c0a577031c2ce82c1237e05c424489091e1623ec322893309c6249c10787310e6e24dc9968934840b00f48e19061025609e410292bb0675490601e9240a8bf0da4a2f54bb8036005408554b7858e0ceaa5ac0d12229517ea2f9316a95f0b1415554a98c7617e49a353eb8afe52d29bcc57f09d54d1e36881852099451631d93ea9fcb061404b4fc3a0ea43bc8e14e0d85964de26adc0c105224512327c6ab0d5a1d6219ec33d097e384a1a2c6690b4d04e69a58138867b383419e94af068917de2fc863910490d1623e802d018e194c2c492ff0c9e0abc1608345068209e416f859d1ab612543f1903d0ebe17da327c589018e11f4016859d092a1f8c3f2903d0ef6025c0b8820f297252dc32980c718620b7c32786311fca3f0a97fd2ff055e0d141a08279059e52a219ec653295e0cf2919c02d24651bfe3ad87570d761bfc8e884a9268e12aa19ec33d1c1952e6a5c820e867b1624063859d005a12543f1875f207a11f4a5d82af068a0cf413c93810bee35faa5dc59d005a12543f2877b0fc640f483a9381296f52dc2fc8d7ea96f3edc31c8d7e867b167401684950fca02243ee8f93007a01948e08067025605c413c820925760cf2a56d1d11fb152a601e91e520c205c43b4820b1f2652a297fc02d20ea00f43b887751f261db40328067025609e4a564e0d8ca652bc01694b7166212543f1903d08fa52ec15782c1018e16241a2834104ce0b7c14e8e0d077e17e431c92ff0eb552eea578828a96f194c9c094af005a167424a87e30ebe40f441482af018e1674a57847d068a09e4a5b54b98232082aa5bce210b1217de2fc86390bee183435986cf0eb552d60d8820d023a15a2a57c4af1c27194ca574e018bf2384c9808e00a96717e431c90faa963511c70954af818e162427541398272450aa56c20d06864aee0cc82cf257552ae16794a98332026aa53c1490a0a151aa52c175033a07b28cecec90966127c179919ca94700d4940543586d250d2a50d41719e54ea613e93a92371527e2fc86391f6d4ebe2ce93aea7cf) (ReplayFast.packedGroup 6 0x243a668c06b1afa01ac996817100d600b423880c70b0a083c97f820b025619440cc922724810cf60358e5c85130a3c144839a8467069c035833d04650fbe69e817f1a9d0cf603593ac846700b46fc8d331c162cc4140917d232646fc3f187e500121e9404493950465069e19f81a7233a0abc0b8833d0991069e19f8039271a01ac0d383ef1af930ee16d933287df46fc2ca83ee834f0abc9c6833f034e1eec035883f9e8e060c76847bb80d600b424583690f7646fc048883f0b2a1dc43ba84f724be1db49ff8d211a82353c8e388631aea360c5c9c4b91fb11eee1b4803900d600b40b88d7d1aaa1dac3ef8441892a124c2ca84f728b1069e19f8039055e069c060829119a2427c832859506de46fc2d381710cd243f20d3c2af271a0cfc8a1803900d600b424581a7237e024441f85950ee213dca0f94210f7630ec06381430436444489482891a82218c6c194af2236110418f93eb07351eee8df859500720fbe74891e4834f01ac6be806b1e8e00f40638171055e01ac01683f707de0f940be8d031a0a3a549c080d1034e3dec8cb84d51726165424a87df2042440c32987bb09c624425c9c0d1043600e4129825705120dbc89686eb08ca0f5c5c94cb189ee32c4016803d2386473c09581131e1a3a8477f433f80d64e349d68489275e168419f53af80d63c1a9d6cf07231235f29c9c5a11e0d4e460c68c7aa28711c40c69142a71b01ac70f433d85220cf29b0c051097612a299ac4bf09d5441e14890af220d4cc60a6849d097e021c19588c4a65f4984138839aa65b39740c28f46a64f037c249532580a212ec9e6449d8b0a12fc97b425f8d7a151a089c02d254e0ea401e84cf093a127c9088f970d52044c12f84370f120dfc8e794528f130ea401e901f013a09743c44135806a04d4085835307354c460c68471041d4b262bd9390a5774d6c2a3500f8aee403a913c4d51ef51e2608884370f11487610f82aca3472f4c3978ba4a33b4d84102517389a649028b0c1751d29450e0638c7aa257031c9f150fd827e030401a807f27c204fc01a90fd0a56021a810c7dd0fca3e4c04490209aab00b46aa8279254d4086953921d203d01ae035882889930b14264406b855e01ac810912b22860a4401b80c5040a086c127869f23e24c9a8a1c06b204244ac15784c9852200dc83282050436093c264869f0b4e19a43379161054e034416d92c8a2570b0c1608ef0a22b10fc31942e3805a468a04dc2e3013543e61a99490a1ef05fc04b50f583163f7a84ec4bf118940868108828a0cb0d341a8824ea0bb06fc0565021855e01ac0629021022f0a44a238116a0a3194c97c5021891201ac2ce833e9edf12fc997436b89764cd219fc0c505cf12fc4844117852200dc102821b276a4d2c127834d06d6169c33486752286440400e9301022d026e173839a80d73dbc035809b1d52470204dcf6f00d6026c1a091c081370cfc0359381288e09e461a8c311afe026c9d78d709edf01ac789c1391a953aa60bf8d3a8683060c6b3433f80d620546ab406b805a3ee43f2808900d602fc19f8829055e0b7405880af0022006401d805500a6465483082790676093c21e8e0d0d3e0d1219fc06b017e3ee43f280890b3a00b42448ea9238220a41578f1305ba02bc1a0833f00aa4fb2789c0bf1212138c49381e303ca019447d803b064a02ba754c06b017e02647dc87e501121dec3ee87e70fc61e942ce8139005a3aa43e2809705ba20c478980b1015e005c008803b1ede05f47698651233a3b2482e84cb1d9d3dbe0b88ea5050208dc03483550256040ca084f13817e0b7416390509d5302fc7dc87dd0fce04e415782c105ba20c40578ea9003245cc87b8eae8137086c9da94470512086c01c9447051e0e6c8e8946080d701ac7dc87dd0fca02248e08829055e0b0c88d8f1280d73ee43ee87e50ef602248e08829055e0b0c78981711f2600b41678f6f208605d404d8e111bee0cf413c806b025650d46ff4f6f859e3ee43ee87e50112470441482af05863c4c7c981391ede407c26a93811da53dbe09c8e049e2720547c981391d5605d440a802d1e26470c0ea906709aa3bc478493cb1ce1026e01e91c303aa026a789c8151c113c3e01c94510032014c84e4f038aee13aa750c57727253a4613c91109ccf05fc71d4e0d869a52126bcc2df055935560168e0d06d24c5c2ca801b092a4a843f2812b0112470a690c2cb21e9347e13c82508d9715e48ad433d80720da47069317003608747ee810a82c31bbc864871f0e4a24aa09cc139222a420c09c80bb222a405c0b084af067a384c25b84b11af1058609c8161222a420a0b0c13901760584174902120ca0bd492e901727f206a400c86510c6218cc2e0866f0e16355417482ad21460b1c36583da82c30cf409c80bb005a0584748911527f202bc0588055035206cc9d680bb0fca1dec04b81711a3e11f42c48e130ca645e429e820e9a3f05c405d8d1f1a423a848b7817908ee31ec7334e9182c239de01687c58bf2167431c90f882c304e415782c102c24454886813901760cf46aa8f1282c30b0c16082af067a04e405d802d0116122c2fc9115202e4fe405780b1007601540d487c51aaa3d2c0b082790b3a4ebc24a8e9129023dba6aac47d0ca60d023e2d2270ca63c3c7818e7709a21f1219ec139016e44ac6aa81390176)) (q (ReplayFast.packedGroup 6 0x4c8c28b81ad29220b340c682af02e218dc1f880a326322e3ca448f56971f0b3c0a680c3097e021c13c858509d618dc30683b7041e05c41df8545070e151c277832105263f4c0cc84f704ce4d0417c86292646145c0d69491055e0b340c683f101464c642ce859f1dc1028e31b8b8701463d5a5c3c02d1e19028e6c880970ef21dc481e8f930c1e130c0518e1487e318dca408dd31b6e00cc24b87e30fba40f43d28f930f1a08c400583f10c1e378494b8d8a87e3130c26380a302ba36121f5c3f1177e0fac5c743f187e20fcc5c34f0d9e1a025aa48c1712922122431b94b11eae52d4595859f26323b82a5ac2c105763b82a58d4b10b3a2cac16082bb1dc952c69c9916b805a45ac24b5491891252045958db71bd20ad46e154859eae36fc15a8db2a90340447ab94658b3e36ca808c59d0b4236ea595cb51165617545a9460d829a030c25f80870b0a13ac19082670c064d04a32882f006e404404082f9009a1934a3482c926020aac4a683ff073618341035465829a030c25f80870b0a13ac190826728ca0204a33c03705315196061814d0b0a083c0b890b9097e021c27583210c6e099c9a082cf009a519ca32839aa8cf09e44a682af18ae4c6465f53418876111c85c5263a682027a417c32124c5157e2af882f0c395186236820ea8b3014425593c50105515615180b0a8a706fc2b5542182864b22979c0bd25e5507e42c86d4a837008404b459184de16442e05405833648429ffc74d20254fb61d080e106c14fae1c285bea7c728fc51d871d14494a2694493e3176e1c8c60253e38e421ce45e452898e6a1ccc38d8bba84af00e41b482568237046408d80ac89e31c4c480416382c224ba08fc531251103ce08f816301e613c2362c0af088e02b21e3c6c5078d4f860be82b7012d0486279812101b14e3e01e938e915322e4456830711514f4602b84aaa79b0d441a6803904a94f061679482a77f0d441a7919890c31edc430494d86a20d3c15541d5929a07740ea8a02929b25f40ec894c91cf0d3c1a688e191c2239c1f18900a17748bc85d53b39af231e29d7cf9524dd4eb623986ea99270d3c1a9816f1925419601790649af30d441a78d78a45b48b43b84c8d869e0d4c0cc819b02de32329cac2c51f854e3616782ac9f870a447e1514986a20d4c8a450f9806a051c87c538b8d124dfa999c379078d42ce01680970ef240f4a4f43d581a20f548595331896e01aa8ffc7c5293e00048ff881ea65305d47404cb7996e1fba940d281012111e623c875aa5ff06fc058476f8ede1f92786cf0d0ee94a063b887e72473010c9c5522785ba0b1c1e882a4a37b0674856519da14a02ca8cac4b32471461e0df93f6a2cf0344859513d804a0a04900512d80864f7c8b38fb8a257010c8b15107858e4c2a2f9c5b50c7212d4140859f0be64ca2881c3d1032d43f605f8fa4a1ef00a487b45f58ebe17d284fc4bf25011e462a68791230d42762cf8ea0996b167c65a4eed85860b04776506586b208d26c8d0211b2200bc6d95021805600a471c437d830a0d641be8096905b20ac41687df0fd6125400091249feb1bbc2b34fc3806e4192786c7e1092d233e2da88ce9d432d4454785d716a53a460bc8e7c9c170b74a5b4df99a32346c1cd4d839c9605f47124d5582fe060c7254cb7906618720adc11903950336066815a996b0b042fc8639107532c616382a68f13199c7fa45ef9c0a060c708411786d2045a220cd4b067b05d469f4329962e2fa45f185d715810c6e443887d0e46223208bc0390881037e08b833d01be0314035802d01264aac3ba84f70fc212548be85ef097e231441f8329032e064c01a81471ede406487c8291052a0a3418d8019009a32dc8fa839a8bdf0314998411380a24f0206fd38d067a045c035802d01264aac3b887750fce1db43f08495022635f401e8fc3254e44f42e685e3250e037c2f78197065212e43c445ef80d600b404987750fc245f478387790ebe031c2f740df81be39723c4cecb230a395a2f7c2c511a2234c32985ee8227044c0358d7d007200b404987750fc212542ca876d1d224a9a089c0db005a024c3ba87e122fa12543b687710fce3e4c955806b1ab24f4465a8fc3254e32c40898ead1dfe031c3c4858526ae13543288f108f7700f48de432990fe2754198832907df28442ef89bc867f12e48078fd90382474219ec117067e0b2c19e80c521390cf69c6833f0596045c035802d1aaa1eec955833d1c160fbc06f8fc29aab4e3419f82cb022e01ac0168d831afa3f0c6aa80df2555360e8a1833c99a3106c08442e78b663ef2119c2db0511069e0d6857f0415045e0d3806b0466045c6c191bf0b2a08149c9411784660abc0608117237e16540a691070b424eba08bc1a700d60cf40c28f470466030415781170466030403584891e0e16841734233834e0abc0358233271a33446fc8e0b9afa00b404887750eda1dc43f38f93237e1654035803d23ca46542e692871c1638ce8c28ed09c1700f47198e57239e2e4c7314df9834e08cc9c68cd11b0701ac690ce5d02fe3b42668c06b1afa00b466880910eea1db43b887e70ef21d7c8df82af00d600f48f2913d0b9a178c94380c71eca12e47098d209aab00b404887710fce46fc8f285cd250e1dd43b6803d227a178c13c87790ebe01ac7b280c7225612e43298d218bde) (ReplayFast.packedGroup 6 0x11942df913f065e3f8a232c4651f120ce41978ea1199e3d1c2cf8ea51b6239b40ba8878a14b0ecc1b880ef01fa4d6c9fa816904d20b647c4832f064a42941b8821f0e01333e99e85c90bc6333a99ecb6113c20fa458a4a8d951a178c5a65257947217344e44b9f973e0f9c1fb89b90bc627f25cfcb9f07ca272c2f18a40973f2e7c2e68aaaa43f175c45a42d984de487a0b4c3b3087205a41b893f506e64d6c32e8e0d24ae0b6410f80ef01fa1c0413482751f120cbc1534f89a9c63e2460894e51815495e1b883b3028611fa90fc2750e0146c602a80aea0730d046a34ccf938a2a441fb8ae4957f288c57085cb1581288e2e685e517c50dbe1b78a230ba617ac5ed4a2386de2af42e88ad686df171c2ef85dd157d05a61d9843902d211fc10d82c506de46c43c4436f876610e40b4847f14460dbc88681ce86df10e40b492db199e15e41b74ccf876610e40b4847f199e38321b7c43902d20ecc23f821b25b61aac162933d0d5a0dbc37586530ea5288e51183b3087205a423f8ccf84360b148d84a23876610e470687890cba495c1ba90391fbd287e62c8ccf0306327a0b4c14302d126a64d489b3143e156c51549b38ab2155c51149a9935626a42aa89b287f30154056416983fa07dc1d9843904360f141ba865d0cbe383492b936f055e08fc16282a302d2005c13b83b306ea1a7c227835529da0fe42d98dc31bd2053490f8d2a87f304ac01693a707f2390c04987750eda05348788d3a87f300b409583f91e2e4bf43ba876d0f0e47ac0a690f1270953b61d983750d3e04ac6e98e4f005248c43ba878723d6061479f43f9830a0fe29d3cf47265a0fe29b7c43907660dd432e8e0d0d3e4dbc8c882670dd93d067a082b90576372a9b7c1f703fa0ecc1ba865f02d2495a99ec3b306ea054c34f936ea3c347849fa470181fa4e9a134c2690e014cde1de92eb00f24cf288bc051029a445a946cf93251a02728b9c1a122e54a4e7ca91cea34b00b48d291ce821b133c08651a7804e469c83a51058342482a7f1c2df05511e8611f8fe28e03099400e423784ea47820d8d2e5287a0362060c14d266e0a5414680c1036e06c49f9946310a5030699b814d018251dc106910508ca02049498852845f1c04223856a845b00943d587ad0f421db41164005846e001411754eba9d23b941438d56a9d309fc1408d60a9cf067444e4ea58b3e3a92a72c5d315b5538ea7194e515b2172457054e58bc6175c60454e38bd2173c2ed8ad6a9c3538475685a11d8953862ce859f1d4d537e1c88383052d537601e939b804e4e6aa6dc57729b312c4982515f8042457c94354d78c6618bc13985c0a4fb02f493e486382ea218c3b892dc878f1f241e34801887a12023c7c8010f1e4b3a6adc57b1ab5535628b8544809f021c041804f02790bde17b80b2a9a7488c9534fdd9f360ab234ec69d0a0e19d47ee5177a56240a27f1c3b126e51b6636c86570db92d3e1a683b107352d1621e81fb039d2cfe224917696631c8c6034a5b87b20ab252cca59167e296c2ad8b4e94b32cc452c855514c52cc62ab855916891fbe5c78fe316622f122fac5f50fdd392e0bf8e4aa317161c8c54b8f8dde2e3a306c71f0c194e2e1f1938aa3ff12c48ff54a78d72529aa4dc48d293551ee01c947aa7ff0eec9ff520581a24812666c183199953460bf8c9ca7db1a349f643c7886a0f1aa57c183193940860169020a1ab086ca5740b5816a43528f5c01323d5533e0519082a99b009ca4c51a3a3462f5aa65d03b1fb6151aa64c4b701bd49b69369356a98f12c406f516d89ee45b29acc27d004246e43d1877500124d62a62c79924dd530e25e9018821b012437e86330c5e0b3c2d9810ca9830bd492e916ea31711ec8c5545d8bf213449ea53f7891a5172945c4b9251507060e083d727ed45968b2877484630ad411854bf88b63d2a308c5f90c2152f632082d520b552e6325942aa92352443ee520b89aa482aa5bc7810fd64f7a878c4b721e152c605f80aea9231f9c9ef53cb858e4f2aa43c2bb290d4536009914ca16f0b2485b5489891e231a792cf251ec2192c7904f258c8e19147925469a73a3c9a981d3050ee14a5e94b930325a14ff631c85b50bf2133430f462b8c564d0622487089f5b1a5c80185ae9de7004c00b80829dbf3b7c7794f0d803200540414ee185660aec7834d91a96a3d5a6c5c43b088e08326c3cb311fc636165988d84971f361c7f18b31171d361e38d87230e2a2f1a6c2c72f18392cc639a871f16612e3e38d871317852cc63958c1a8c1b1c4c38e8bb887e30c7c1db94688147030c0a684bf0b0a021c275860d070e0efc2a3854509de028c83b804b27fa145c25585070cc2499a051c585097e030c0a680870c1a0efc2a283870a8e13bc27b83b7041e05c47e98199052613ac190863704ce09e49a082cf05f218a49918517035a524415782cd031a028c004800107e22e3c5988f56971f2e1c24b8fad1b6d2cc600080091662025c3bc903d0f4a183c11884c71c7220dc7374b319ba201246c343f18146002406184bf0b0a053427580870642183414983b7041e099c9a082f90c524c8c0b88b3100920fc42ce859f1de90fc67ab8de11e5247dc77f40a3818605342c284bf010e18341db820f052613ac19083bf0a8a0e1c2a384ef059e09e47e9819909ee099c9a082f90c52)))) (q (q (q (ReplayFast.packedGroup 6 0x37a415a8db68d4b087c15546a191aa2304469867f26fd178e3578cc318b2341465782b32139175648d8937091e24422b9c43d168a02dc243455ba9be121a2acc85f0d49129601b90af0105128e11d816885c30e6417043e9a6523b021e4cd25050236ba1bac16904764b5c1b9cded02f2398211dc23b06e2055c441872911150dc6479872911d508ee44d8729114505a644488f102ae228206cc88300eb1ca4444406f87220e6493080ae80bb05a41b983b300ba0e4423f806f04ce050c51a837080df0ecc1b9805d072211fc0378143200901be1d9837300ba0e4423f807501b201bc1d9837300ba0e4423f820102d223c41d9837300ba0e4423f820102d222ac1d9837300ba0e4423f8201040605a4475816906e60ecc02e8391090211fc0e9820103ee224c3888e91109220642b9855907660dcc02e8391090211fc100816911ea1d142f488ee80df03641d9837300ba0e4423f806f09021c440fb820104761a1c1f486c3031e215442788450f920de41ba8373076601741c8847f03ee0804450437988660f221bace911c320de48148157111d08ee1d9837300ba0e4423f8201117a0dcc1d9805d072211fc0a18373076601741c8847f04020dd434f89370bc6250a06cc3b306e601741c8847f04021a8448d806f07660dcc02e839109021c4423f81fd03ee05a435080d914f22e6c219815707d21b0c8148e7d0f9e4e1c42c83750cfa063a06cc06f07660dcc02e839109021c4423f81f702d21a8433f80d90756178c2eb823b031e215442286b484771a841d98b9717321a7c16c8374831f0fa49bf40d9949e2aa4219815707d21b0c8bb937e80df0ecc1b9805d072211fc03780758d2a2f92037c06f07660dcc02e839108fe07f410092d880df0ecc1b9805d072211fc34f8be480bb0dcc0b483b300e2304c608843d114a24940c7805d0d2a3ffc294855b06ea1d3c3a4853d028e26a414f806f241a129455585eb2336277a037c29f267628341b78a23138d0176492818f01b222946088395182601c41b981690d420ecc11d806f00ea01748f0874b1276128c4e2863289470ecc2df85ab0cc21c041ba405d87661a840b4807118220e54452892501b2063c11d837300de01d421e8c130baa1d2c49d805d094618cc2e145d587661a840b4807118220e54452892501b2063c11d837300de01d4609869f27ea483425284d921a912964de85d513d6275417e8f1680eb0d342578d830d9a1a7c8f08ffb0b1e1292037c3b305323f6c03a806f2359271627392d880bb139c02e474b8e96495c518474b8e96270c2e489c48e97175c2f18a2c84770ecc9b9900506e61d2c11d8fdb00de1c023a5cc13114a24940c7874b00e205a451b933ba13639b286ac245200228da3a5c373200a1d2c86a521f91021a04444519b947a0f9c4fd50e1911622343898888a1ab050c24250a58d021a1c5204fe390b64d920c7c1fd031d3a9654c85e316ad3a461d58e189cdb18cc2df4db18e521c5c5214a35847608fc1524a1d943a285c2478a34941b270c50685eb145d17962ee85e5138d2c2e6c1893a8d9b1b345854d839b0617948cd4d83946217b44e14ccf80360ab25edc8c511a617844664b9d926e250c2f08910924b304c0b48b9d01f2249249dc93b14192e766098169182210f49c389258dc20dc22e8c7db0ba122960b88c11087a05a44928b9d182210f40b48171114924960b88c11087a05a40a188a582d605ea44ccbdb124a22942aa8898924b155c2ac892498230dcc1d98c1098270dcc1d9843b182311fc706865d17c9303e0fb843d039509c621d82711c1903661d980ef01b1283e0fb8a0e948b1c745224a29944e28a43898a2a981b28e43938713147d086610c8252981705f4648417b82f6302c7488d82981705ec6e7455b8e9a3ffa07bc55b01ed2f960a1837497b724bc48e855b11352e7e35586ad0ea52c5e79f86d11ead28e651e8a410e3629124fcd3e313f21cb438a8a2a93f329043998a28894b129427a45d5942a27e41f389d486532f6c1948b170baa17b45704a37947228dc4e285cf138d28de2f48a369473272451d85d31471283e21e8b9e935315b44d48f448d9b1b342ea85ed13891b364de85d7141d13d627a86cd0cf501c6356843f1c19017603884a3016201725efc43b0d5e09cc7064bdb86522c5c60985d915d12e7e0b681c6973b4e1c0bb4b0b942627242ec8a388fb71f6c5858be50bb62f8a0bdcb9d1b2a05ec6cd4b9d830a360a1b9c16921aa0dca56dc71315a92aae55589b913960f9c4da4aab8ada438452c83f707ca2aaa49dc9bd0bc6284a3ebcad70fad03661ba866301b111960c28e4e86e70ecc1b986610cba0dc407c937526b64fd40b4834d214a3834233843f08ca0abc5ed893b1fc616fa49dcf89067224ec56d8b9d145a302c6068c0f07ca1c4c7a54adba43e24d249dcb9f1e9624ec2e6933a927724ec2f18ae50e262b9a56bcad70b9617942f08ae295af2b5c2ea85d915b52b5e56b85ed18152f6e1d983730cc24d6c9fa833506660a74667807d1b6217465ed85d11812179c60545d18baa17446084bdb97be2f6c2e78bdc9b631f6c4858b0b8bba17846094465887e0ecc1b9866126b64fd42328335064e0a7403e8b0b199e2cac3ed85e116b1333e89f8f8488cb0dc407c80ef087a059c21f83b306e619849ba935b27ea) (ReplayFast.packedGroup 6 0x42420f7d26f0ee21ddc7c9879b03de13d67028eb31da63e1c76441ef83de07a40cc89b30ada38747968f771f0e3d8a252c4731ffd117e2f08dd282e7508c6cd8d9502e636a216cc24d26c61aac20783fb010609c4848428d8d0a017203dc1150aae01ea0d2c55702ae10cc08a807b834a1e5c3ca880b0f96142c32c837880df01bc78c805d07f642da03bc729119501ce2478bf280df01dc03980fd00ba03bc03d841107f60ecc1a6828d05b2050c6d4916718b2374c6cd845f181e283c8f4805500dd117e22f89150aee539c6f342d980e6051c146805d00e60da403d840f05b213d46db8d2b017e370c366827d151d0b66100805d00f6103c1fd8c590d420322146c07300ba0da403d948084333d5c03ec59f1ded01ce03d82d91ba6167403e84a500ba104403983b30baa054c03d8d951ba636a403b821905b20fec209845f122a178c5188a330c1228bc3a88ded0e262874038902b051a2c2a2f1c17302d6366a22fc89d03b2221203ec4a500ba103c03983b30baa054c03d8c5900ee0d3421e845f1b8601f4366445f80ba10441fd83b308be02dc0098a0e8bab0174238807b07f612946e190b70d99129602e807300f601dc2078dd3118a522446642d980f637a2039c3b30402054c03992eb00ee017420783fb20aa0ddc34a82a917be1f5a116c4350ab108160c78f8f0d7e2c6203dc07700ba103c208822d040a080403d82d925d6175458584a50bc3393c0bf8ec08bab10446908b0a85b30814116807700ba10441fd836909ea0b641008b0b22ce166e8b08ed089eb01e4199829a85b301dc102822d25be0ecc02e83fb0822103c03b822d040a01ec1b482011616178c3eb82d9090e10f49c383e9094b20a42ce8b530bda2a3a16cc05d08c60b64706407b840a08b403b805d081e10441fd83b300f612941b48b0b00f20ccc42f44a580ee08b4102807b0402017420892eb161501ee100805d081e0fec1d9807b05760b0425283690baa32bc35044a584024bac0a9807325be224a22fc40f069a117c25283770cba214c02742058b36080c116807700ba103c20883fb08260f741d98bdb0bc2221449a891711da24dc33f86c300f60aec16084f50a46054c37a891f07961f343e992e102fe3acc1028eaa89eb01741b485d5028e13d203dc05d08220fec768807b02ea05fc21e8e95270e39722f0c05d0826103c03b822d17b6178448789191286123c3058f568bc30174209840f00ee08b42cd8bdb0e8a2e742f085db0c1624343a88f7c8e8b01742078077045a2f6c2f0805d08262444305871300f610fc489459b845a01dc02e840f0b362f6a2eac6cd1dc9129614884a48b37166c116807700ba10441fd841307ba3d5c3a285d511091d163058b9c8bab249c49a891711da1d1449b459b845a01dc02e841107f6104c1ee8915255e17542cd843d00f6182c49a891711da1d16394867f0d86063c42a884f108a1f249998e1880f7017420783fb1a0a01ea2cdc41107f60f743a2860b02d610441fd8e950b3605d40b483691da21ca4366847108ea3cea3a2c93511da2274394867f0b2f1b0c1bc92b1031d08b602e83b30b2e08b40a9868588ea3ffa2cdce5d21e63a52116c05d082601dc29d822d0a521aac20783fb01b60da43a288c51192233446a88c1118e1aa4276868506921b0c24785011dee3d5c3fe859b0ecd1d1602e8369081e0fec36686a500e2383421e845f0ada2264796422d8d56017420783fb045a1a8622f807a845b01742cb83b30402054c294840f07f60324116843d08764672116c0ef0d2a1aac02e83fb08260ecc1a684871c1a1d0c02a822c8b2f1a5403b805d0766051c1bb8037043201e482a421987661a540a383770d560174207834d094a3ffc231828a80fb0a2c25240778a7a01dc03e85270a7212fc27a805d081e117c1fd841307ba1a940388e0d043234141608c5889eb017423883b302a60da4207845f07f632bc03d407d80ee017420783fb08be0ccc19c807b0d5e3e2203dc6a51c1901de02e807704020ecc03d815306d2036c3b785270a7212bc20783fb08260f7403e8391090e13d43a286cd11560a6ca758a930bb62a5227ac3b304020e441bac48709ce1d4a116c4f504421c0203ec40f0826113c1aa8071045a10f423186cd0ada29647ba8f791af63c14324827d00f908b6038844f06aa38342438c351a0a32bc3a982b504fa18dc03ec22d063101de293853900ba01dc038807d03ee11842b688991a02383203ec05d07ba104c1fd840f0a72149c208807700e208643b783b30d9a0da40a9807d2322165c706843d08c615b444c816706ea3a4a2cbcd050576316210cc8c911aa2304465874b0d42235c42785551fc501de02e84130ede149c20783fb07ba0ecc1c888ef090e1c4403b86cd119a232446a88c1118e1a8435484ed0d0a0d24361885527421f4c2cb84fc80ef01dc02e840f07660da410c807d02a523be02e876f081e0fec0a690b70d9a0a6ca7588a691572d5459c8b1116a62d1c5a086c30d024b8439486d71006215a452cb0117be2d623b7c76f114a3b923b7c76f00ee01741d9836902a601f482a48a5914a3c7203bc3b301fa01dc0a948a5895e3cbc40a8dc28edf04ac0a68143095e12e47978d611c863c7479380231f72010c3b748939e5e0b0482a8ee490bf1a9414b474b8e521c5c5b146cd9dc2)) (q (ReplayFast.packedGroup 6 0x4d1c1648cc882d30d441a78c4702af4e347e440f78ca2331462480f720ea1dd43f08fb9197503fe45d88b70b9222d207ec28704fe309207bc651184d03be9c6926281b31b4422a88210c2501de47283df11e501c622a88e680df159422581250e1619c428b405d8766017420980fd01ee07bc037820102a603fc038807704021ac41ca86ad06ea14fa038c05d08e60364689807081b30364037833900ba07bc1d9820102a603bc07b80fd08220fec20980770d5a27e464f817502da324206ccc5900e301dc02e406f83de01bc02e83b300e2054c1b4848880f724ac4968713125d01de20783fb0d4a383421d82a880e301740fb80f701fa01bc1d981431fe201c428e852726c611d420883fb08260f7406c81570946104c20783fb082211c423a936307ba03640ab807700f64c046cd407b87ba01ec9808e7880f70aec03d8943122217b445e407b80f61ca445985ed120d01ee47889190d860f2c34383c680ef235403b88d280e301bc0a1936307663fc402e847503ee074c07b80fd08220fec20983dd00f60364038815786e64c0474c407180e224b44a1892311e6228c11d823c80e3055c49588b311d6226c48e86a307561c4c11d834908661b0c08a892f205201c492487cc82af1ca4478892102d208f445040d9845a0364445407b80de050c9b1805d08ea07dc0e980f701fa10441fd841307ba14cc0d2807b111217b443b407b80f623c41b8837302d63a6203dc07b111e17b4450407b82ae10cc12d807b263d096e45885ed124106964748905120e225c0d2887e847b10cc03d422d910221dc445921f111221ec9bf87f91d2107be02e83fb081e01bc0f7823d0555081610289c9142617ac51d4205840a26f42f389c6840b17b42f48a10840700b4811849683df0ecc03781471fe103de03780f726c6051c1d980f700ba01bc12282030b06156c18f822c81ef017420783b30406160c07b820503dd03de1d9805d0822103c101858305b201bc7f8815301ee05cc1fd853902da3bcc12d909085b314e402e836900de1a7c16c858f0b5d0de638988be85b303f419440f781fa017420883b30406160c07b820507d103de02e841101ee26dc16c853913d50b6602e841101fa17b44f840f781ee160c29780fd00ba10441fd841307660b6443b88890bda14e443f42d984060b64243843f09d20de451d89c7181a0bf4799437986023ccc6068a390e2a290a16cc53907ba0ce416c83791482272c2f68a1486f318241bc8a1b13fa42943618431078f1f3c42c86da86f31c9c2f489b908624ac427a42d99476271c2f68a1081ef160c29780fd00ba103c20883fb08260f741d980f7136a21e416c8339094a277a16cc203136a27444f189e1090e10fc4f28713078e2104285425b88760c8c243420588760c9424340f781fa0174207841301ee2a5c5b085ed0a722cca07bc20501fa0174207857304b62d7407b8523168503de07e805d081e0ecc2c183fb162a1b0c21a820307ba03dc21e82d9090d03de5b18a6106f21f3440580f6886b080c81582d98672234a12dc573040a080c02e840f07f60ecc12d8b13150e0b6458c902b0672230216cc05d0a5e104c1ee87130d7e156212dc5730d0e081402e840f07f60f741d986c304b62a4c21a8a990e26165c7c7884f0f92216c16c4435840640ac19c88a684b71b0c1a486a30d0e017420783dd075610d421983790f9a1f3c42c818f0e2617b42ea80710a46096c3cf81150a722ca22eac05d081e14e459a44358b0614bc02e840f08260f741d984350baa178a21ac5830406017420783b3087e10d42438a5f067222422f1c20316be298c21e84870672235a2eac6c30e2615662ac8f8e8ae714bc07e805d081e0fec5458b3b161e0eac36185d5167a1c4c2b945d58a5e01741fd840f161e0d2407e8b3b0d46160c1ee83b300e2148c21a825b166e295c2198379022a50e22b9c52f00ba0fec2078b0f01fa2cec33f8413031e156642a88450a15081629780fd00ba103c2ac83b300ba0f741fd840f0b0617543438205086a15cc39385e90b2f2a1c2cb8a468ae71a1c07e805d081e0fec1ee8b150d8629841bc87cf10b2063c32286da886b10fc10185630ae61c2c60783d502a5081634380fd00ba103c1fd83dd040a2c545b18715086a1bcc30c8617114908163938205109e1f2442d85e915322a1c35f82d906f2291a2eac0fd00ba103c2098a970bd22d822acca8b0bd22cea285c3ab0a721ad4340867f0bda2f3227ac6c30c121b54852867f143512962f489e087d32f7c51b42d9a4b24d940aa8553181d08163438204851b0fa46e940fd81fa0174116c40f03df0fec15440fd8d5607bc07780fd076610ec138926083df0ecc146805d00de4d8c29a853b0a521294126869f27fe1044209840f07f60f740f78fff0e22117c27a82d91432289451f8a3d13f608b451044f593ae276c4f189d913a22794116c6bf1f1e155411642d985b227044e689b9139626fc21a86c30c121b642aa855885b30c2c78e424d887e1d0c24341ef80de4d8c1d98ff1049a0a340a9926b00ba14f429d852905b202e4252869f27fe103c20883fb025607bc3198bdf0c5d07be22781ef09ea370c6ee8d891f0e37aa27ac7810fd637746c48deb00924f7a0f7c02d03de142c0bf84f51d661dfc3b992fd1da1142e72f8df71caa0124a5b8f97059e) (ReplayFast.packedGroup 6 0x12cc24f437386e6340a1bac4b909550dc61b8929486e7315c65f806b026a12dc61843398bf213543fd42d9807a48a209ac339026a185465f80b70cee199406282d90b5a41a49918375253a0dca1bacc5f298e33da1b9c0710c7224ca1b8c0710cca0e0497c9012867332fc9ca8ce3026a185403886770cca16bc94e90690c724c8c60485b519a90cc68d08770826b04d465f8071054b031411ec4bf1e0504d60388cbf093a32fc11e82a5026a32fa16cd395197d0a9616c82a5071e32fc05b838b039e01c433b8665018a0cc46368cd503424f7425d889f112e16b42ee889c86630e3c05b838b039e0d3c1a9816f1af231e44318c9685b30b6465f42a5997e0a9416ccd7919450a9665f823d197e04d465f80b727660d341a98049239e1dfc3b982a5006a051c081817124de336a152d0431909096e67f81a118e108f66bc8d1483df3e549c741578a6214ac3ad41359af2318a07bc38d07020a7ca2740ef971e361c5e5407180e20abc4a640d98cee19941a685a704a101c60f780d9026a01c433b86730cca0e2c1c08653017e41a468e8709202603bc12d8057202e12ac190831d0b4e12bc07b823d0b923a82077c135070219943299013071619cc038870901de07bc7a38d1d20d2036405b8c3902ae19dc25a85b501ee0cbc19582cb0b5232cc3eb828109c62ad4573871f15c503de5968b5b16b2138c38e8b4881df04d406c80f7221a03ba07bc0d9017e04d2077c3dd026a07bc06c80b71872055c0388677071a0e0416c85c504b60a9414e8cb3050216d40778a9115ca0cbc07b42d987ba036409a834f069a405c192831d16060a9633986650ca61b9212dccf703df04d406c81ef06620c7480b80b704b63144616933119a9096e09a81ef063a0364a58803b070219943299013065601c483481570bf218dc33b825b0b522b5c89287e9205e4a74307425b826a0b140f7c6770cca169c1c08665026a194c80980d900e241a405b838d069a502c14e823d03de427465c423d96a62a542e68b5883df04d406c80b7071a0e041a6940b053a0e2c33980710ca61c24752813501b202dc1c68381069a502c14e86650ca6404c03890690e3a07bc3eb84e3151907be1c0866520263a8206cc157026a01c433b86730cca0e2c1c080d90ca641a43849013264608f47e185a904b607bc94e8b5116ae2d4c30d871f15fa0c9458f425b99ee317ca638f56847b04d41a8834f063a0ab20f7ccfd23fe33aa0d2c84d20e9036609a80d91eae30e4a648c5e81b3055c2fc80d9026a194c31b8351069e069487d8c4d18da33ac010907509aa00f43b890531f261b4404f8cc9059e0b2c15241a58cca04d433b85a70702194c809807120d230ac60f859d01be12bc56b832b1655036606c8f57187232cc63b918918bd03661c6813507020a7403890690cca194c80986770b521f5c27380d882af01c409a906902ae4c8c67d80b718c6531c673415780e230f4038813507160e3c1c683811bf2318c9988ce6826b069462f80711a3204d40ab863703de33dc11d8c3921060b3ca12905b196508ee010949883df069462f813502ae01c431b906926464f4461c84e728823f220d2c0711a1201c48348157045a336c8ff8cee826b01c40d281351891069666385f9198904d60ab8637034a07bc09a860f198904d665d802d071a0e2c1c0866d069a208c41387e10ef6125c04b84f702e204d463f817929a249ec64541ef984e18dc0f7422d89724f420f7ccc521f632ea0d2c1a5198903fe01080ff012506962ce8cba82af0e341c5807105f2520a09fc2d509aa498a07fd0ef1f4103de1a7834d15460f8c55340ef869e0d34552834f069a0f841f68aa081b34a7449888cd126a0cac2eb80fe80e30d441a7865101de01c462480d9264618a415640d9998a32f406c80930eea1f849f38cba81b300b465d407181de193432893bf0c6e0e341c0807101b209e414c80f707020e3414c827906a20d3c156894d05920b3c98c94af199a326207bc351069e0d4c6338c411886116c18c87a9055a212c7c982cf1f2e314206cc637277e194432680ef00e203dc1a8834d027e00dc12782550b2a055c1a8834f06a60ab442582c9059e03646528cfd1e9642ec7cb40d981b2332c64c8f97245e4f620abc351069e31f415682c9059e0364635413f8c6e4efc32680ef01ee0e0433290130cee16a409f8c47034a2b5c3149482827f18dc9df864d01de0e04328838b00e2121c09f8351069e4e3482d413f8cca19dc2d48c672902310c13f845b156101c6038827902ae04fa0d2c829194d04fe13f8caa80e3030c07b807118ae04fc3bc92fd246200b4640413f86a20d3c3d7938d062501c6339866507160e041a68353006a04fc0818171031a1b8c24081a518ce01c462541a586a20d3c9c6931881ef317c63b8d1d2782416c65980f71942055c13c83130f561ea43b98f9324624a6c9928c8682af00dca2740f7a782116c94281990336324a077c64d0ca24efc31b80f701de317c61c93c11f9103be1c0838d053e03bc0ab8c1f187e4f0482d80d9184a30a4164894c82af0d441a781a502ae31020d2c03d06a20d3c143938d24c60c4c26192370f5505a6a1d831281df0694077859d185503be01e8351069e0a1c0b484c301dd06962ce8c6c82d316541a6859f0b3a05a41289451279a007c6408c4d19d6))) (q (q (ReplayFast.packedGroup 6 0xc9c21c86d484570ff459a41318d222f8434a8b8b0d262f3c3478bf10cbe1adc35c822b13120d5c5d884f507ba0fcc1f183f5166a2e5450b843924a2120c3a38a7703a62b1c423822902610d5e34a8b8b045626241d08693179e03843478bf107da0e943dc8803109a14845ec873107bd08ae35b869517161a4c5e7868f17e214ec2948bd917a2110c53b937b101e1f641158bb1073a10bc1f687cf03be1172115c693179e1a545c5844314ee1a3c5f886b70a762f642948bd10cfa211c3ff80e3142e4dec40487cb0f6a20342ab856d0d520d1c3488be1104207f45bc843706ae08ac1bf8b3504ba10d4563435786ae10c47a244438d6e1ae43488be10d2a2e2c3498bcf0d1e2fc433e844309fa2ec421e81f72712121c1ee8501073e1a92280c22b0d7e2cd432b8a1689fb1a4c5e7844302321a3c5f8869517161a445f0867d073a0fb4285868b0d7e08a406d8a17158e07c49758912888704642948bd109da1ae43488be10d2a2e2c33e86650d561ecc3dc87650f92200c42c935109fa285c221850116f2097c3fc8be70b9a2b1a221c6b70d2a2e2c3478bf1087a110c5d88b950f9e4e2a280c6b70d222f8434a8b8b0d1e2fc42808bb107da1f3c2ce86d88a034e241ee843187fe10c227ac69517161a445f08bf10d0e262407083a106be1ee43b2880310b2140427a859d0db5213634392e117a1211e0888115131214a45e848219ffe2e2c355843b0776156433286610d261a445e78821158e0c7c133848707360a6409d81d3021e0894098898890432f842ef85cd17da499c5f347cf878214ec7fb8bd90e622fc23dbc16508860fa23d0c41d0f4110c62188b948e8f0edc19384808e8312141dd874d08fe2fb421d830516f11b560fe908c88e70cb4489418f88e61c441ee874d0e922fb45f88689031e2cd430487cf0e8e2de450b83ff172a1b0c36a88550f6e0d74112822727d22b1a0c7c68907ba10541fe8a17172a063c42a87b726ee1afc06e87408f9f1a241ee86090e8e285c1ff8b9508621b0c3e7941e8e8f4ad406e80e30e83262429a8bce8d4b2b1c301c3331225164e84980b28a1b08047d143db89ce151a19ac3af081e120212fc6af04e60e6a0e8c85d2859053631782730c65048e3c982d509aa47f2060c45303064d4a051c14d0186161425f881f010e03047e984eb00e2048c12f9101010200dc10683350c06028ca3741238b0a12fc06184eb029a021c060820d066a3f4c991911704d6519a060c4bf01860534043858501821ad427588451c26048c0388603103e028c2c981d082470e5ca33812283a3180c043828b28dd03062c284bf018613ac038814d0c06021c40f80a3024a0744331866107b651bc2c284bf018613ac038814d010e030432885171f0a4c8a1edc125006e0a2c88b81b70a2d074625f858501860f6c35284eb0a1a1d3409280c3029a161410784bf0c06028c8f684bf0186053430180a3299e07442c9c82105591436061814d0b0a0f6c25f84eb0d4a1d3410787410e8e1aec326812500e2180c043881f241206b4984850d05420a2c8808489210a164c82c81948d4b12fc1ed8585018613ac0928071029a180c043914d103e028c2a384ef109a141c28b8035203206b4984856504d24404234918b0eaa0fa415643db824a161425f80c309d601c40a68603010e453440f80a30d7a151c277884d00de145c28380c1035a06dc01a82690caa2d3c4238103031a0f6c15646a18d4a1a82426c0c32232141a12fc58507220e2c1ca8393041a422421f8845109a198c277825e909b15ac28b48458a8240b42a248218872110c85c481f8d62518a405c2ad1962431a3fdc4af0b0a4bda3fcc2670a391f4e01692fc8f9b2ff45ff872b17691e7e25e85b726411bd61988e7e8c4f189c3aa417b8dea05fc0bc8e6901b605c40bd8d3f01863244647814d097e16140438207041e13ac13c844f08e211b421e86371cf2440404080371ce20acc86e91b88f2f170c7fc8275015d1e568b7813b28c11e2e37884d10edf16d465b92388ecf12dc9554751859e4c523a5c4b301bd129e35886af094d1d1688990f08deb05e474081790dea39e425b939d1d291d0e97e8f951f551bd60bc8e8102fe05e473481391d291bce15993588dcb3014603872b17751b5e1c38383039d1afe071835e8d6b0ef41df85448d4b1a94592871316451a9638f871916c11a865b28b270e562d8a34fccd102091a1625d94588d030ebc1db82548cff0e441c1829e8cdb10b41d340c18af603022d6c5f90b59196615d8f9f103e209c7c9877b1f56000497e4657882a120a30ccdab0bd30aec76845e7a88e033c14543d387a642da2f1c5e31412282c38e8a028bc7178c5218725144d178e38f87371455172601685c88baf1b140e545d580b616ec25545c9a3424a422e2c03d254e1df47d545138a26071a2d7c2c120e916b631c92348b5312c4035459780864e64033457390ee221c187887c8ab70fd407183de8ab30eec809452f8d0213b4408452b894a00e49ad4527888e455a28ec4472895142e34483ed06b904c69f6878b026113d632b865909fd129634a935c89471a541da8376824f049c95e449f88261d24240449d81f2104434a91f0886b0c9c9a643e9881a48821efc68706be1ee43b2880310b213fc32c86d687970414084836903250f1e1b98cda8757) (ReplayFast.packedGroup 6 0x4b2c0938128850b0a1422c831890734c143b490b090433e2c370480f80264b4a406ce391cde3f8477c45878b0e48f2405ce09016e355a404d1350c61201e82481e88e7f066489d458d80923e4c3f3809f0e7e484210bc58d042d20162c382f524ba200e09d92fa8fff51e494c47fd962e3d6a3fcc48517550bf617e8b6c89930a44a2384c88fb30f4487147cf8e923ccc22b8f168f970e1499747c78e3225023e1cccf02dd1ee622d93a089371a9c354849a8e9f04bc8b9474d802648aa3a4c453297d1d061828af68e7f066416791368dff46843ee46d58b62151a1d2c59f04fe1b52012c02507490d8637e83608dbb47a42c946db88aa0c6236cc021004e369236ac613000a0fb418c46bf8e522b1235cc62d167d1a960c393868d3f09ac7fd46958bd24b1a13ac275149629941828a7084eb09d4524830714a509d6181830f14cd07560ea81df03b6075c4a74123804e125a075c7190e3e250a074c5f90c7a048a001c0eb000603a2137c26f04ea0072349c449265d1a2e94a8ffb06511a1e0e585928d0705d48bd94048cfb3acc0ba8e788c4f189c3ad465787a206249fd82ac8c0f12e45024403855a100c15346038c8e437a2efc0212062506a299c10b0a66040a2cbc0210b2d0cb6358832c8bb3099c31845d38ac23cbc3208f7a8ac3191c31c8f308ab70e1c843455785aa00b48da407980f24cfa2aac1df24a5153e20f86e88a9700b48f741cd8d060732158cf471dbe0ac458243a3870e4bb20e6c3a3039a4bc21bec02f06f90dfe0ba837e89fb1c8c27e44ed805213b229fc02d092909361dd824c86af1a3c1ab41c3887e1cfa05ac0b50385142e32786fe8a031a1c2a7437d857a0df227fc0551e1d13f631b8d8489eb008c9db44ed858652a2260c4d10a95123624687c2894b05b40b9449f834639a224ec24309110fee21c83af07f6120223fc561039511d634786c70dc511ce2098fb4887710ec88a445d9b225212221c1811ba510d634c8506886310c478a845b1d7110c622a84571d6110be1ce850a81bb0edc06e43ff809246921fac021206d0fce2f5935e87cf0a1c2e243e585763e5483a43e3818e4c421d9c6970b4d0dfe00580090f1a3e4c1bf43a5850212dca6943a1870e40921cfc2df10150dfe0cd84c0831f37ac60a8ddc830305ec72740d5831e03540c181811b290d860a68ffb0c5d0d7e2da915e86672bb42aa8ac8865b1aac29f4327850e2c32191c1e7120d0c7e084869f26b50a4e55f8bdd15b21764604425d999e05b2127c2f30b2504fe31e82bb027e0b540008fc684930bc415682a7079a0b32122d293208508de266912284570ef43fc422982f6370a113c43d03ea11fa100c44f0c6e0c3c45441f984360b249a5418fa82236a2098c6c90dd504661498037010e3c341d9824e81ab03547258dce81ab50446d1404d809a0352071c43d087602c202ec13100ba156206ec43b063e121a02ec0e30e921d345f88bed031e07e408c8b8b00ba1d34071818f12262fb43a48bf10e2203741dd832d074a11fc563839108722e5414c8689044a090c1ae8be10eca21649be411981c6063c48980dd26b6046459a832d047e0e945634119831e1d340718bed0e9204645f8405d831e1d345f680e300ba26241d083a917162b1c9ad8245047e2f8459a86071e8d063e100874f17b21d345f6874917e21c44071818f1716103c59a86090db2215c40c8574831f01740c7898884031d3c5ec805d1312078c50b820108222e2c0c7c3a1031d08063a78bd900ba26240ee8a77087a244c3a68bed0e922fc407180dd077611fc19681f9966a04663048f4681c70f7406e83bb04561d245f880e317160f8c1f98b95166a10e4239847e81c708ac3a68bed0e922fc41ee80dd07764d6c071847f08722e541f3820081c7180c1158ac712260c8c5bc83dd26b612943a68bed0e922fc416785df0ba6244c5f08be7065a163c59a83f7142e03c411b8e6c81bb04c42ac805d1312244c0fc8a77022207fc50b81d30e921d3423a847d17e22fb406e8b8b26b604640718201966a092411f8be10bbe2b1a08ccf170c8e3d1a06ec3a101ba1a241fa883881c70eec1fb83e517e22e5421c849e80bb080429d8bd901c62e2c24e805d142e046408e8a770ada2f442ab81d91d9d038e29d8bd901c6089c563839f04ba1d240c78bf10d121c441cf85290a6a2f445e784ed09fe0f7c2ad87fd100a0f8c50b88070eca2e549bd836114ee089411492511fd22f8212ec25d044e2b1c1cf80e3077614d42418529179e0f745e8868d06be1ee440192e084bb089c563839f0a762f6421d843d08722de453b8b9504ba14d42948847179e2f449bd86a90f8d089e113822b82621562113c0e30776089c4898079066619fc23f42278e922fc419386890e2204c41138bed0a5214d45e88bcf09da13fc40188570dba4e2c304822b1729038e29a813101c60d5e3a4855881c7036c1dd8bf101c60e7c563891300f20ccc97742278e9a1af2071cbcf01c6285c06d835706b2244c112837f266e2b1c1d28227082a2cd21d2c7411e2d0dfe199832d158e089c59a435782624ffc5f6853b17b21cb45e7868d06fe0d743b28859074a4e2c5ca860908720ffc1ab8b34874b1b64959835c86ff0f741f983e3166a2e5421c835788e61b52100c20112250c9e1ee83f307c60fd459a8b95142e)) (q (ReplayFast.packedGroup 6 0x6141ac802d00060394247800b06f9284e78b8a131e6507e601b821b05d607e42934a63a4f209a2530d3b51c2127ee4fd8dc094bf4adc6de4a5983820a2a52bc257278a4c5a524ca4915f5294e98e9386949f01844324821a62a2082525c9d7207d29268f38b1c8b8b0a1c01185c4948f00ec83646e788a61b9a4fed2dd033627f218ac143041907a618a81e885970b2c6699316873f4ae41cf4a45a3aa229215fc2bf2131290e0c39034948319f49374a3f85ca496a51ec6db0ec11a4e356869294730db433d4a3780720a4a44cc2c3113128d6161907294674e049e58eec94634e0477a4233a22208cc88d4a2f85820b0c7774a2b80c22b3a504c661200510860c48471058e0f4451584210d3628243714a2d81aa065c445422384460a9a515c189286528a69c08db894470b748834a2184f2517a50ed3811b75286e02b85150a22175a50cc5ad1d89285e2918a04937726ec87a49bf93ae26fa50ac84b07ae0482509c6d11e5d283e0d6817a941b0adc15d8f46941349c48cb4a078576080a4f1cf6525fa1de441989e31ec9024e15d89d7012527f67ca920a93f742047a382bb1b99150e32e866b0a0e150a4fcc2b721b2025207acf4101e927ae962931493d313dc47749e58dd20f543714699886a1a641b1446188da11841cd49e3927a3d9a486c4a926562432311d10f0c4527860c4820a93b716742a549d98c8e167449d49d793921de22c6c4cf0b191b96966905e86db0db4372446588ca3cfa4eacf3f02fa3a024e8d22d012927360a1818d041d272e9d5903e939320cc49e49c785e651c485149c5a82e335a4dfc2bb2461243e145890e937b4ba43b892a4813b127c04e49bba40a4f6ca1a49b9856a46940048940874b191c1d249b78b3a080a4dac5fd0bf61b6a093c5470a8a13bc09349b38eea1f849f349458c8e25124d4c187040d106620c8166874b0ae41d249899cb20344747423184fe167c11846b98eb61ae43ac494f8dbe142a4a6caff06062c824a2c59f2585246e48d819684b30b4c12c46f3825e1bca4a1d2c50c651fbe00d87ee88c711bc231891e92830aec13f9246927b18f42fc82d509aa196409f85cd0c3d24ee01682bb1ad24bf2203c69b080d13c62788b31177122a626a91f88f3352943cc92dc9137226c0c194c48dcf0adc86c92c683df07bc83a46c99306018455c45e591fe401c1f644fda51213f42f287370e4a30622f2c4fd25122f1438e8bc0880f1b2420386e685b3122c16c4201915224ec10085e4927723f418188dc91472eac4518b88926f2eac3988bea92471c3438383830cbe404a2bcc57928b5236639a8bd48edf13343b74847908e3b4a3f7c01312451c86396872089e31cbc27844478d5a1fba127d3bf049d0b861c682e0816b111c05a465b8d52196a1e5c0390795030615b80c0849f18d4127452f8d4614ba19cc08d06710b861cb82e08bcb0c1446c43ef941a17941f749318e662eb217ed44d05fa2aba492c1b52271046601b808302324402407c80f2541248e279812692430ebc1284911850e3c6a46fc8df1221049e0938516833b067470b8ec303363a0a0cec49f1c0606746fe490f80a2176425e85d5276123fe48788ff0e5e1cd44a148ff91fe1c9c48049078e5a241a48fc5d50f8f129c3e34163a1b61c5c3948af082c343240b081630e6e251248ec88b11061cc443e407580ea222a48dd3010321246649e89410e2624fa48bcc0117fe1c645da47c7a3a2483c1cd467f91fa1f1c49f43a38cfe0edc1d14915896e469a489c87d11121c7c44643ed87da244c39a87231289244e49e871f1281243e49f893d0e5623f22b6c5d50ad92436090801c920f1ccc39c8bc6920b2fbc3998bea91eb23b4a2148f391e6281c4e3830313dd23ce4798307060a26ea479c9b7061e27a23e6c7cd11e6300c39a8bb891e71cbc3968727176d1c8639c8721179513c638a872d177503ae9f280eb09e223fa400c2071002083a1bcc8bd06f222ea478d0db15b62b42477c02d203923865148db1148a290246fc90f0e26244a372c505020d1ac601c80d1225e451217bc1bd05ed1836372860d18061c645db45d98d62503a1f6c8fd11fe1c6c481407791c201dc1f083ed11bd0e8e1d185d9053d23b622584470c6517667c685d88fdf1a647f944fda5123f9c5fe871f176903be5c780ef0fde13f43938bc891d73d6c8df8dec8efb2f5c3938bd48adb4fcc8e884a88a3f00f426992a70efa027a256c05727a2147c25641b7836e1c142b648e791ce2aba474c44b249d239e569871915a923960c693c29173192c45c489b8342060c44d48c9a7963cfa463c27900c5175e2eb80ac918339fc7a790ad1c9922fe227850a916f0144a6148b1806a0a4a455c03b234922960158b87046a13dc85f413380720da40c68133253d228e1f68bea914316842a5426984d20a6244dc571284d127e0d0849e913300a47f248979f8a03d236dc4f909f6204227fc6710cbe141a1b7c89304fe348a149c0d1003908761b7829281eb192c36d40f1843a00e427f949304aa1c0407880f50ffd224e14383c8912312cc440c0272436125243dc2c305763c5a43cc59504ad217e0a1943490af05f46ff485586d20634950484f82fe3972426c17f1cbd211e0c18f488bcf05c4937412986d200e410d82c9216e07e498a9313079a4b1429391010bce) (q (ReplayFast.packedGroup 6 0x414404fc2df1f7a44fc2c88fdc8137026c6b5809b1afa07fc04d809f01c234ec2ce8d570582492c3bc87a50f5e40f490984f909f635846178c33091253a414d87a3116a2764323914b074a251410a84e9063217f49d087311595038604d80e11a7507ae1e0815281c3026c17d8b1103fe04e404f8d57058216946a59213249613dc3bc87a50ca212e4253913f01c235ec28885771fb24b8c382854107824742070d1b7048a34fc00493cb20ca359a04dc1ff013e03847ab8489013648240518f1d1c9e3b0477b82b51ea9026e9b080510bb212ec04c82fb018a194409a84eb2412028c28a905124aa148c2f08013010e0a54429809b11da18cc7cd816f033a06444d289ad0bba26ba070c09f03fe1b5c070920901463cbc72e8ed11e0e3dd415990430ef21e948a9824481c3027c0ff86d72042482405180e11c5e38ec72189b91cb5038605192090b3a4c8c2d982590582492c3bc903d0f5e1e943af80e11d660e944ec827f0c8e3f2c18c85f105a60e9a070d21309f213ec0bf80e124961de43d293bd0ebe1ebc81e82c123ee452c1d289d904fe191c10a85fd297217c435193a081c305fc92587790f4a4ef43bb879b207a484c27c84fb05823cb466081a1048a00241be87a3046a0fcc0708dfb0c1e07ac2fd85fd0ae24e8212cc59d1d56410c0bf87790ee245ac81e87af1f263b946548cad1e0a13ec27c82bb2296191c2698245014217ec2fe8285008a011c12c46db9dce218c73546d780a217649b084bb05f60314328813509d6482428a905124aa148c00a8087052a026c7ee8632856b28544a041ff813e34ac6e98de926c2142424484bb03fe48240518dc31bce36a42698db7056a16742ea8099034209fc32386d70c9a37b42b894b90f561ea481787f3285e131c2ae46d78c8e251453f86d7053107fe2ce80510bb212249b084bb05f60314328813509d64824051851520a2148c043914d052a214c04d88ed0c663e6c0b7819102e6221204fd38116b626d46b58d7d097235843e987711f2607fc7ec803b164a1f4c3b88f930ef240f415d8d811f82276426186d1013e1d446b341ff9a7635ec6b082bb236e086c25c8d3f2602359c9c288750b0a074c6178c3318621f4c3bc903d057612e42ce86471f82281c49d85fb0bfa1b3c36886db1b02205c326850b0aea13ac0ff8a2490eb30c425380990192352c0cb81a110ea1b5c95c856c936b26d49b04a15801209124dac51500a2176401b8a152292243a3b0c761136a45aa5afd26d228d2d6e69580510bb24d8401b851518ae243c50ac2f1142a1b825acd39d1e612d5e9ce8d6496a73cc43248f7e96a30f0c1cd48e58022005c47291d086c7198c1b14b499e523bfca43918e955319442bf92f7095e4e045544a919522083a5a2cd271b7e0a1c6eb8db328ca122414d8945144322d42738abc8bcf179c3f28027007a019c8f2876b02e21dcc08b90748bcf1dec2f38a20822f0abc08b8a0c9443009c3bd808920ea4a9c8e182af144228325a1c027007a1dec044907515ae49bc8e18067055e05c4095827928be390a54dc4cf15352d0601394811bba125459fc4cf0fba1f7c3f38a9b9536467c1d542e785ce0eaa59ec69720012cee0c69276967317a48c14b37804240fc14390ef254d2cce5998da8966b3acc6a594dd1da12cce7598d4b0d2a00f4143918c8f870f443e14b31893e1572593cd471a9e4e746a2494983aa252459389a2965b0c0c4594a03897645724f6c8f309d2280c4f6830313812cae7bd82bb1bd52ca674f8f5f10c63e02593c12b03ce256a0cdc19b03423a724e9c70509c2137c476856a9357064c0bb887c91570a4c6958d6b115635ea44fd0b7069e04a244accdb1d024a0c3b8837f128204a477b486186b6218437b41d193a607444cf488f913e223c187889484d34404134808492b7256c53781e113550436326810c964b15f437e8fcf295615aa591c2df196216447de4b21960620a258ecec1005a2afa54ace2d1b4a00a454a4b19897601449e44b158b56295a3e5ce7910c63cb20e0c0d103820be41cb87ca93af060c4e8401f9ca219644eb8093057604fc2ca801f2042025413c818320aa3922589d1051ee92c461b98c2a961f48e47b24b0d9f224c6a585c18305861b448264b05856e506a581d30110f52bfe024949095fb024c78e4af781263c7a578ca97005234e2571c5f927a928860958a20929f193c4a749bb831626ea04ec4d301392b6e2589126905b12c441642e1870a0b8256cc5951f1102d6a1280b481e319a40784ad790f641d2564d1071c552b1e2d68d4e957f3b440498eb28beb16d42fa4ab59dca3c748c48d60949753ac30a85d3149600ac5558ab105664d12558c5ad1e5d2aae6b080931af9292e7838ee51496355a554caa51ad62a8c7ab93030b5d2a9e7b193251af52a9678381391ded2a8e7a681391ec92a863ac8b3f0eb52a6e3bf87e9252d2a666af80931ae92a5e6ae80931add2a5676280931d6128668c48a18952304ac0cc802124812a36985817a951735440498d58950f0b0c04b4a798c8217e415c90fa87cf12dc1f34a7796ea2a6c1878b6a94e30b547c391fb27f929960d08a6485b70b6c88d4a658336367248cc63f123111566ed84551b7d292625a8d6a88ab11546e5482d8b3a20b21accdf723b637fa17ed41718a5039617e8a488007) (ReplayFast.packedGroup 6 0x12e49ab8fd913a601640e3900e8bbb00942488de9008e0bec1b9857720e20cfc2adc55b1bb90cfe2bb80d309720cfa2adc651046a51f219fc511067e451c2b394a70b6e1c0a248c0250ca20a946954129804e41f47974025825212446d594dd1b424e040128d9e892304a42ad84910daa37ba248c1290ab6009c9d2877f0f021f7c3b684908ab7156c25b93a50f021db43bf87df007a3ee47d78a1c8af753746d0455b804a28a228fcfb91bd1124683e83d99f72371a1a2cdc329ba37a20e8cdc129ba3782094c3d91a5636a46f48de70922299404c81c9008e051c25f8129032605dc04c8c5918ae370c6e784530572268c0e884850ab60b3432686e508764b14145874d0289095644f92e50cba0d12094c49114ca02640e4804718b2315c6e181291b6e52040198489052a22743238113264616ec53f91b30c9a13a412a8dec892337a46f381a1008e010404c8dc31b9e114c15c8491059a52042448a5d21862c7a248c2b918aa034406d884b1bba48443bf8781205e1f7c3f5859d1f82191c25885fb0bfa184c24892d10da6196a1eccd2b0ca2011c25f8035028e031497c8a03013d09562b8845b14dd085672d8e2f10c638920c4cd7b239e352a0bccde7239e36a2023c179008e3d5a03ec4b52341011e1ec8215008e147c011818902f200f402f857b0bba19143bc87710eea1d7c7c9876d0dea3d3425c85111fb217548a38b25002200642d98f251e3a0a1c031812b2592151434e86b31ffe40ec2f8825500f91bd69cb8f1c8c8b4bf478e45dd8af6017c063865126ae2aa210ac189008e017c04c85770bba03243b0804702f2147c2ee80230bc202443ba876d042a3afc9cb8eb0842b011c28f802302f200f40978063042a24422eec51f008e008c0bc81890bc202443b88f930aee00f404c8651046a177425c93571fb22c944e98059201e06640e391511eb6191451a88c88bbb008c04887750eda3afc0978063050228c2285c4b5107106260c483d982f2393a0c4c1791eaa1774023802302f200f426985850a3e1e3c0c48f1d272e40fc15d82870c8e1dc43ba81a521be3e4c3b682cf089e4e3c03181990256083474092a32906195c82f83d707b21384319870b0a163d320c4c58509a605e402380c70ca24d5c97b84af03121bd439dd3811dd91bd683a877123422a8a0c4c4710c5e05c40c486f5012118be548820a8bbb011c0bc8023007a147c2ee8ec3025e410c3ba876d00c60a041438ef927023c7a2eec04702f200f41228ec08a3f05e46e942e79eaa4e94760417982f239741738179008e147c2bf8027007a026425b8de929923cbc143806723ca1da40bd8d5b29b23d9228fc179008e147c01e84b71c65147e0bc8de885cf05e40238027007a02641738e63096e17746cb918920c2147c71e876b059e1dcc99c90748bbb12dc1438e4501be365a173c179008e37a47ba878f0132532425b8f2f1d2a46241438f0723ca4c04996417985ce17740bc80470c5e04e439d462f8c5e15fc063865126ae13ac6c984af167e3ee22eec17905ce011c02f80990aee177499880c90ea21d84a6e8e408ea312dc3a745dd808e05e4a6e80251b1e4e046c64179808e1d443e1813929ba12dc8e081790bb91f0e0238751007a017c25b9331230a2cca3b0c4b90a222d7a3a8c2e7008e1d442bb8761097253746e187bb8ca24bda3b0cfb90fba1f9c3ef94dd096e15dc6e18651153637723a8c047096e3ee43f280890f7636a23a7d30528f906ee0dd938285cf0b9c02387051b291ceea6e8fb9231212dc3f28b431c6d1c1699894dd1c8518bea6e8d8e85cf011c173862f0daf4cc4a6e8f2c8dab53746e2462f9bce0b9e02382e70f1e4cc4a6e85dc8a1719342c284b90baa142a2eec05f156a39e425b8b2085cf0b9c023450b8276247c23d86bb0daa142a173c4d3004e53747dc84b71b861f743a786510fce36a4063858526ae0b9c6ee45d9896637721d3c4b7238107fe01e84b72309026e25b874e808f011c6b580471afa07fc023809b074e15e6a4b8d70874f07fc023809b1ae204f46b041ff9a56011e0238f5703fe026c02383a701463b021d3cdd31e9a08560e985e1009208542bb8f1d057602544e887790ee206643d787f71f2608d45928637074d0fce3e790cc874f3e4c7cb82cf05761a0c7ad8e812972116c2c693050f861bbc2f687fd0e75085602481d30bc2085415d89d103423d5210ace3f048a3c7a0ffc09b0429011e04d83a7008e07fc1f98e54886b10d42a343f39cba525c72141ff9caa04f604c94c6808f0e9c04d8047027a028c764413d827a028c768413d83fe028ca4b8eb2808f026c1d381ff07e63d9425f80470aee176432692f90dfa15e483889d30ad6053431994d70c5e159c09286770cc2097c09e85070569176682187790f5e3c9c291c2bb1ed24f64a5c89d9059e09fc3688efd262a3d0a023cf270576410c3b88f930ef21ebc81e817f1ec633b467884d3048a0284323859d1f6e0a14022804705a61d821f9c3a72396410c3b894db009209147ba42358aee08d20ffc09901be194406284af03fd0e9e04d8d951bd2028c6d4803105290df698287dc856b1aec2a342959bba01242ce84b1092a1f747c987e7239e48449688de7033214242bb8568846b01242678f930fce48447cb8199059e202210ac651018a12fc0ffc23d01c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c27b817100fa338c66a80a3057627446468c9a80fb45ac93787711f2616740994033821a01f40198f571e3a3d34007804da72e35aa019c0a3021a3d5c0868f4d001e011c01a810d06620aec088823d046a274c3b8809503a205c4146821b01a201340a2803282230cc4086800f057604447aa8ec11e7e06844eb4111801e026403e810d008e00940ce8110866301f478e810d80fa003c023810d04aa09a413081179e5e12c48d48117050e165a08bc02d1ab246842e487dd141a063408b426984d20ac606d82b101c24e72158cd5f096e3ee48c487e516863b8a12ac00f008e0ac412a826184c235d4794803d16920c9e14385e684ab003c02382ed046a1dc49378255107d0bb62588f2f05da2ce459342ed896200b47ba83271af90ac61348f2729ba35c2134c4b10dfe4f9a0e3c04110f504360518047001e01f40868f65021a02640e38577047a274c15286fd20f6456c13494d7029a19bc84a93f30f3a0eec3a942a59d923c9c3e987790f5e148a134c0410a25071e25f8147006a02640e380d1004a21ec2ce820309ee04140b88ec910f64b1c3bb879b0ee23e4c3bc87af1e4e3d8c7a186470342473c22990a10076201a0e3cec91d16218c7b1410d821a071c41f926f0ee212c48d041c7821a071c11a877124de0956020859a838f043402484cf005a02640128f750b36127c8e2410d821a04f643d9494821b026409e8025021904f611a8771008203d2012c4bf028e00d406889bb031649e401292a904d104364d980f4813f062ca1a8a6280fb003c03e8aa300fa0264007809f1eae01f4086858525ee12bc023814307c60264007809f0e7635ac1989074821b028c03e409f8ff6037a03ec00f00fa043404f813d0ee208d47a6413d9eae4e045918eed038d0436007809901be027c09e80e1896e35c204fc2a500fb003c070810d1e9a3d5c591873b013e1dc47c9921104aa068403e8d4684ab468425a8d6c821b026406f8b230962098412a810c84c312dc6ba4255a70228ba086d2c70ee21dd47c987e104aa04347658fb91a9109567b58fb91ae5038625f80c501c1085e2678049203507ce15d82c11dc507469258ef6838f492c83a8d52836f3cbc36692c682cf1f4c9258ee4826702649e0929a8223011c908877f0ee6492c12a94b51d4e1a0c737410da74a35c207ac02d25fa290204fd07520720252012c3cf11da059a007c047004a027c007806589723f6400880170286161428885450652403c36581f31ffe040a007c00f004a028c03280f50ca2043207ac065001e009405180f5021b0b3414d8345091203dca408a8e81ef297c15840f5801e009404f858501464bdc2578d2b1682374a032c00f008e00942c280a302860f8c03284891a5603d45a284b51ba103d61a2829b202207442598a2080cb011c01281430b0a0f8c00780a30536122469580651bae36fc4a28db280cb028c1a28d2920220bb2007c09f004a1614023814301ea193400784b90a224b248a38fd90a8a211428290011ffe475a007c0f50c9a18dc9c08047004a027c7f08585014634a40078d2b00ca36fc6e884551e820a1c267926306320b3c3d4821b055a3e2c2c6406583a2009c0e394dd09660df41ec400f81ea19340389381008e00940518143031a0db41b48133021a003c62780f6801f050c42a80cb28e613dc6948225011a009c0e884cf0966003c24987dd0fca1f9c04483ab04c2133c3f3849b1f260d2c7cb921100ca4a9c21b81110752085a086c04702660da40c68c2101ef0f4c4f582c90dc611b421540f5a702011c01c809f004a1614051814320e203d425c8511259217548a38fd9036e1514282900101ee2394a5683b5077e42a485740f5a702011c01c8025013e028c07b836f1a4e36fc6e88235050e12d43d4810d1bb60d8407a8dca86c3050c0c6836d06d2511c972931507a60e8c1b086e32805027e6e98025013e0dbe051826e868b0dbc1e442ed9122074214ac14310aa0d4c00b813306d250d40c6836d0b0a028c25c84a7095617548008461101e0824819829e84df0d14695409f804a161402380c70ca24d5c0a1931105be44fc7de809f0b22161c37c82ad030e4b02113c5711bb500960128dd280674aa4145839b22024cbc1378fb104ed00962488025008e0264019805f01920a5411382ed0af636aa176c09900be032419481d109660434176819302ee0fca194c5770ec10bb601e84b325ca511c2ca827911010a5602f901109120a6c45a805f1125089e012857720e21244019805f004e011c01c80f7067e12dc0e8874f038f142c6e340339bd200940e38d2b241236a46db80330529071e0128491044e011c2bb8099007234ac0a3855b032605dc176864d090a086c0e389491b51071e95c9155038d0bb60c985771a56051c25f881f0072026411e89d304361b9462b82ed0ffe149c2b58569270618b428d828b0651149e42e85268ab7095402345138d96144c83d42279bd236a402380250922156c80884890082297c16682270c9a12143e78b1e844f15dc5a38099119a0324904814712d207740f181e714ba277458f8485044e0eec37e90970ea5156e01280470ab634ac0ddc0710aee41c40dd84e114b23dba2adc0250922011c0208d2b1b86373c90484bf0c8e114c6ee84b1021a1fe2248c0250922177404c86510bfa156c6f445fd8aee) (ReplayFast.packedGroup 6 0xa410480a31555098657f93e684ab167432c4235a75e3e1a104c00f014635fa0e8c00f1afe00a455541ab805604f6160859f161a025a088c2b72559019620490e30321013615d82c11aa1011e443841f127d00ce09588c6804b06648a8400f808e00cc0128065009a3d5c0268f550222003c09e80250b0a00cc25c87bb009a3c744e58e80822304f402380250b0a00cc25c87bb001e0134253814301b605540c3811103561f4456b891f0ef21dc41c3903d0f5e1e947c986b103a23c7c7a283a51019074639f938e827b011c0128033264a35ac026c047004a00cc032800f004a00cc023804d027a07441044117896e045a104c4b90b0a1eec7ba8e95259e1e043b6812883a30134a6e8047001e00cc0128099097216143dd804d027a39e479692cf137a1dfc78b8773052a059a09ec4b90b0a1eec2538143030e06ac08887d1123e0e1c3588edf080a13dc3b3404d808e009401993251afa011c0078033004a013425c85850f764c946b087d30ee23e4c15d84991a7e2a9c4de9181235e359c00482cf262a53ac2ce87a31aad0136992804d1af904462c28143035612e40c387d1094e247c1c386b10f76175499288e508da0d94083829b023e0f0a026c1870fa204442c281430356061c25c891f0b3a013450341118b0a050c0d5818709721eec2539325197e247c1c386b11aa2484c026c4f72252041c2a383650a5500960198099004a044402680c9065101360198111009a011c04c84b90ca2129c2fe8cdb067d0446007804d022200946b58f1d05ce0f947ab4111801e01340888ec11eaa0684269813d051a454209ec111009a003c173877f0ee63d5c5199074822300946b5804d804a00cc0078047013203d402681111afa3cbc25b813c8223003c08881bb81325322088c0470066026407a804d004a35f207ac4b9094e0ca494782fb0ca20dcc19f85fc809b003c012804d0222027c8f180f4813f027c6a54111804a003c0268111166a00f40ce91a50dad067615d82c110f64c047724111804a01340888d4a828b193497c4111801e00b40238d611af60aec26981a1234a49d400487a50462355c01c821b115501360078025009a04449988099039211046a6859d093e4e042448d43135a0b040c982c714b90446998809f9af6218c69f404d801e009402693311a9501360079331001e0bec1b980330972129c328806b004a011c6bd81a10b3a01346c093810912355c160924b234a1dc40048f930f46028413c85eb059e4a5453f86330d76112c2b6404d9af6226c0208d66804b01340128f56809b00940198047022609e445b9209001e027c0628111009a3b0c73489bd1d7104460198047001e009404f8ec1008e00cc25e84a7116e03140078047112a3c7204fc11304f222dc02880d11162084402080c5009a3ac44a0884b1d4d013678e8f3f0c8e0302012c033001e0094026809e821b118c4a7409fa4123b447ba88631d2901360198047001e00940a38113116e031404f804d00a222c41088035209e03449b08515097a129c904810d0c9a3dd4768883f1e8e28340d091f708a63c1c4878241087623b452a410d828e044c45b80c5013e013413c810d1daa3aec34a85e9112d04360a38113116e031404f804d04f248240868f791e8a192c060410d9e8e226c7be409f81a200d404f404d916e03147974025806612f499085b326c21424023811304f2051c904800f009a043415d87d30ef21dc481e87af0ebe1fcc01286470b3a3f044ec8319140e17c426184c70e5613dc35985470ade160c5988f78804b22dc27082bb0fa61de40288035209e1ebc04c811304f212f490480250222160c32389d906321b3c45f41118fa61de43af87af05764c842d986470b3a276418c83130be21f3c860866c821b011c01988b709c2013465f8047001e00cc9b085150a1e12f4253879f021a160c088867d0b3a45ac27b92e70d6e1aec33d86f91285044665f809900a2044c0a380352412034401288b110f63c5c96387790f4a0844759859d030645ac45284f723e63b92086c04d197e011c00780330132482408680250f963aca086cf331e2e3cb444d8eb2809b00cc02380c5116d00ce0868f4d001e00cc086811101463d5c02686511e390446007810d00663d5c3268651008e3d3478e8ec11eb60aec22d86831d0201043748485162e1384480410d8066003c023810d0ca2044405182b104c10446019810d001e3d94326865105490436019810d008e003c32880a30c9a044479784b1027b46a478383271af904462c2814309624f9c41491c90fba21ec0b88f930fce0db490892d103321424103820909ce15642a2410d80661944007810d022215dc09e8f2f005a142c6be413d89620df49f34111801e1944326804705da12c49f391c902221f740b88f930fce3e5c9089287059e06642d98a52822f46a46a083271ce50446024939d102a4f9c41487dd055e3e4c7cb809d059e1bb4773410d8066003c0238111008e1944007810d022e12c48d4802d1da23c1c8e381bb1d29045e023800f0ca2525c08641118ca21934258810d273a46a46828ed11eea3df4783889b113e3d1a086cf2f00fb12c409e91c1008219f2019c00f006601f40868ce319aa30ac9cb83c6821b01f4019800f008e0dcc17d825504d2045c67b407d801e00cc1a68353008e00d40a3813521f2)) (q (ReplayFast.packedGroup 6 0x397a042c041108d01160c387711f264e3c0cc8fde805306640f74003808a00a40018d6a808b00a400780031afa35fc07084b9024200ec2548515008a0214007820920861dc47c9802902fe000c06680db013216b46bd809f1aae068405082c504360b3c61d943d039e359c0cb82c3133d0486022800f0412410c3b88f930052000c0668188810b00a400181d0808b038425c800f0006033406d85110aee3f6402c83270cea198428392e303d61502014c00f01c2036c01485110aee403c2b3844b0972451c28884a720d20c9ca5692f51ffa4b8a014c00f03fd000e00780e100a2000c7ac834b1ead000e02280e124120824014932320861dc47c980851e12000c1b0866f0b1e031408c8f070e0e3c2c2ce86f11271021610490430ef21e9402282450012068407084bb265648249b0851502fe00a40668099010a06142d091f71e923cc40628489113a4ed40e740858412011482187711f26028416782450012038425d932b2412410c3b88f930ef21e942d6818504b20da2022c0e1241200a47bb8f050b5a3dd2014c00f01c2482410490430ee23e4c3bc87af207a00a468380e127ba3d647bb84d3014201146858f7b1e62158459582d105a63edc2ce89d9050a1b042fd8a3d140d00a6070920901c218541049361057a212c06d812127ba00a482187711f2602841b482cf287a21ec042402980520d4e57e8f56857b038430a93dd00520af410490430ee23e4c070817f09aa1de441993dd06a64c8c2d982d515c60da21a9d3dd264616cc9b080db1096048479a85f90c72187c167943d10f642ca042c08504110af657b8f56810b05fc01480970ee23e4c07093dd21660da2001c0e109724cac10482bd20861dc47c9835326463e14932808500060da65898f2e86c33c148828ee486bf293455d81df1559000e070805120861dd43f08787097203147cc80871e0e04ac001825999623d1a042c0e106a64c8c2df92651f0a014415e84b9064e026404280c51f32037c043859d091214a445a85ed1269021610485f901c2014482187750f0e05fc01480db04b200dc042812b225e2434a1e91eb10f616542b0883a84b303342ce82590cb22ac21a9c209057a07fc1a981ff1af90d4e82187711f2605fc06685f90c7242cc91a82c31aae359c04f8d7b287a0b3c05042bd841207fc7ab82bd1ad60d2e2fc80e1097200a40d68f990c7248d477b42bd81c200ec02882bc864f480c25442bd848a35b20ffc20903fe00f415e42db80c22bb2104c209064e0b6c066809901be12dc6a542db85b6033475580e127ba0c9e19380cd00522afa16dc2db01c203341a592091a950d2e06680db06963b1c76285e119690d2e1a582db019a3b4c0668ac701c2033499181190b663b3c26a80cd1da23b542fc86390582527c378943e869703341a58eb70b5a3ad21a5c0cd297a3b4a16dc0cd1432462406682da867f003c76642db801e3b1a104c0cd1d81038610480e105b6033419f80db152a0d141308eb4868b17a42ab433f801e0c9e0668ed285b7082407080cd0132531c760420981c203347644119897e031482840e181c20cc410480e10232012415ec2451ea904661048049099e15dc8218771251a1f9c08c420981c23d3208cc5090b6a1282070c09901c2531c821877101c21f9c0248209001e4f7c79840e184123c9c04c80df095e08241b98cf3057a3bf416280e11ae2031414882db0231038602f80e0857b003c7b382a58b5a3d92104c00f04123dec0bf91c9001e00a44f14209a0861dc47c989fd1f0e52f44df8eff1d1a190416a86e726023d1a0d3c63b2215000e001917c830b0af42d09064819b06140d380cd001e082404c82a51eb1069e066800f1e61033626a82090132069c80f82cf019a0a947ab911b0b5a2a92152c13905d9033626a8209034e419c0cc901f059e0334796878f1cf2195c7978ad710f61de481e949f1e39069e04c8209034e1dfc3b98327054a3c72193c0291c260bb409c889901223cfc210817a85db53247ab40cd867e13541938585034e082401e802905da4bdc7ab86370bf2033480f86210efe1bbc3b9856b141e0242066c2cf034e0bb42c292f70c6e0c9c7ab8e13067e003c014911b068a10841638cb102f60aa49958091019a1dc21a2c5f901b61194776821910750bb619f832705d906160c2833f864e0cc60078f58864f0c9c104803d00520cc419f874305490cfe19881851e5d0a9626a8029096e0a9479782cf0f8a47041578a8d10f50cc60dd8208864f003c1048099064e53247984327801e082401e939b1ef50bb60c28f1c835b2bf47ac40cd8f1a3e4c2c2800f078a11142b58199035a48440668e7e830b08240c2803d1f561dfc3b9817b278d0616104803d030a3eac3bf877320ea0abc9394185841200f47d5877f0ee6061401487431e8d069e17684af041216140d38b370b8a003c7af42b18bf218e43c541a785da12bc10481a7001e0ac479141a7834e003c17682091eb212bc1af84b91545069e06382ed095e082406d817102f61194238862f034e1354269800f1eed0bb610484af0132037c00782ed16b23dea176c4af0132037c2e28f2f225a12e4a344185830a2c12158c5c51e390096106817100490a96014901f07ea1dfc3b987df264e49ba104c0a304110a565558269801e35fa104cd6b0146082409c8d7c8413) (ReplayFast.packedGroup 6 0x3d5a002c00f013200cc00e82af005221ec0029447043646ea002c033003a00a40e382c1000a028c00f802d1cd63a8c8e386db241207ca014cf2f000b007405180050066007c00782b3057628342f489fd008239cc972859b005208d4746401d897e028c0028033028e00d400f800f0132007416a8557258e1de43b887af1f263eac905803b1fda09e409f83110626190c0228ecb026633e47b989fd220a076c0ef85831d1a3dac0e0896e808b12fc7f68279027e003c9048b19093e3a6c4fe8ed6803b3cbc00285f7003d00160518033003e003c002801d008a00b400782b305762834788930125ca3a7c01491c71ee1011600f800f000a00cc79c82c110f63bac972802900fa3caa00ec5e91d6d0016019801f001e001400e8eb71db63abc3e987710eea1f849f38ecd241200a458c8ed925ca39a49748ebc803b007c0198035000a007404992c70eea1f8400780510089024e007800310c60ffc8d28989148e3c02028c01d003e15dc9638771001e0144a6c8f7080a34b1c3ba87e1001e4f9c7b340459eda4f9c7c0401d803e4b1c3b8878d000a003c6838033006a000c04c811300a212f49049323005209ac58c932b0b7e2ca40e4819b0b161674101801d0196011479b8d171d3a27640ba850102b901162ce820314ba09e496387790f5e003c00188631cea39ec11f864713b252e453580c1050a0f7a002c01f001e08948358033028e00d400f800f0006011404992c704061e8c3bc87710eea13dc004837f0f4a1f848d2800506aa04240688e9d241245fc4c44093808a007c0078033028e00d475b8edb2372281c3d187790ee21dd427b80090f4a3e4c3f0800506aa0424068809d1db248248bf833e808b003c13c804504fe3ada022c033022608940a38035003e003c96382030ef21dc43ba84f70f4a1f8429f84af1fda1d3401d8105021246940b888a506fe45fc7b68e8f0aee010495d4033801e000c72f801f014600cc99185b30006390c26a800305aa39743e9883515c500ce00f800f000604840198e651c6a21348e48e58806700b400180330126395a019c02d009208d41a28743109d007e0518331000600cc71f801f1c5900ce78e84bf00663fb401d83311f561e0c419893d1ead00ce7ab8279066204fc78e402982264f149914025819a011478e8045019a00cc73c80e1008a009404f8029022e033401e8b1d156a2c0c8d240e1808a03347964045813e045c07080250066011409182c320ea1dc47c9933105cd048e04c94c91e7d011604c804129923a02012c029022e17e4070809f004213542c28143008a04e48a180c71e7e009416186390ffa414a022c0cd006639e406680e1022e048c04f802902ce21ec022416790be292a091cf5502723cb2012c47d004a161a08bc0cd1e5e027c04c82ec81c3033404f80030132038408b8e4481c3038400181230272393a091c0cd0243000c72140e1819a000c721800301c2397208bd4c91ca1038601980031c4a045c04f802901c200f426a8003024241d40d28771059e3e4c8e7911b1c51048607080030586048471493011c55048600180e10586027c010802909aa045c090877f0ee602446aa93011c75048601e8003203e473c1678ac8822f000c72d40e18052027c00191890b5a3942066c033013e00a4066803d00421d0c74287930efe1dcc070907500823d02070c03d00421d0c0018e50819b027c01487930efe1dcc01e80210e8641d415b80cd01c201047a340e18052027c01980cd007a00843a18116819b00f4010874305f6000c0504033813e0084014803301c23d1406687931f2a4f82066c0e1019a3cd407080cd013e00cc7a2817d074e3c7a070c0cd0066027c01092cf0efe1dcc56b80e11e8e4f8479040e1a59e1dfc3b98ad7024249ba066c033013e00a406692cf0a9a1dfc3c2877301c2122c9378339024305f47a340e1813e0334967877f0ee60084019815513aa3cfc5438f56819b03847aa4033813e008401e802909aa000c06687710eea3e4c3b6901f259e419c45482cf033204840918e31058e16140638471067600cc10641238242027c01480cd0ee23e4c45492cf22863b3a090c09f005203343b88f93024103860dd809e819b033404f802901c2048c96e926f22863b3c8a1848b02aa00f491485f90b35048e07080cd013e00840aa80290c2a3d5466d8cdf259e1e043f592391e9a12e49958f570b5e024477b93b505960a32070c0cd02aa000c727809f00521354001926f042a05c42c280c708e212dc31740cd813e008401e80290006033472187431cb90336014809f004204843bf87df019a00f40b387431eae050c04f907501c20abca39885509ee006c43c812282cf03340a1818d013e00a430a80991e3a41d407082af28be215400d91ba82431e4c9678f2c81c3059c0db40cd813e008401480cd25ba0d4a066cec10d2a3aca050ce4507ce394204fcd7d000634ec6bd80291ad6027c0168f130529027e4318d3f00820d046b382c32165021604c8261298e12c49038d62805309a4007809f1eb23ddc04280291e9202840c380cd03324f4c79882b7008b011483a40cd9e9207bc1618f7a8143134c74b941303464542014c0850b0a050c1f18f3100523a5c0d18b2b03dd00a6042858502860f8c79883d10d4a2cac014408589a63b4c0d0886322a2021474b409f8006))) (q (q (ReplayFast.packedGroup 6 0x401480b70232388c25f80c518ea001409a85f90c7600ac2648f99052200dc6c48df70032013c2768a608057000405b880b1b12000470a800100560b040518e050b4a183c41188270fc21dec24b809721ee13dc0b881751bee1efc6ff4029800a35846be8029009335c46b585a91a5500a60008d31000a4e8c6b0400580520124002808d00fa509401b808f18b2427a047c07d011a026401b90a70436455484182eb009602e43629425011e02540a5927b22de302c8764099a106429c05c9425059207e435788cf2941025601b90a70436455484182eb009602e43629425143e035414580b4811f00dc0259083059e02e431e931904f212fc041408d800201f46c4808d0186381404785ef02ea4c046ff408f800242cc70a408d800201f404782cf012a023470d40958002362401b861526464d84342836b1406212c7c2811d1fa213cc84d81b11c2a0f5c70888572165023e000807d006e18f42fc808f1c360dac13c8e150f620c4a047c001011b47fc70a407d8c7a17e404682cf210601f2046c63d0bf2023477b88251b6d02362cf827f02d2183a03ec0011c1248d46c4404980521904002803d21063d5c16780491e0e09fc18987ab0ee64b1c6f44049807a34146818037213d00f60008e1e805334ac6b58d7d000a007c3bc903d2939007e3e98d6a801f1aac0b04005800200140078d890576387a007d0a721061b34a12800f141a0aec68281f8801f1b34a129083214e37a462c82b903f2373a002cd7d057634aa000c01f005201f400780011bce37ac00292090079001601480011bce01f40078deb003e34ac07485b3000a00f65388ddc803f003c0008deb005201f40008dc31bce00f4695801f1b6e01246ee80050b6618e4140881b1ba50126000801f1b6e00f469585f300f9007e000803d1a560b1400080291bce15dc03e85f909aa02343768dd3059e122c8968fb91bba1f8c3ee80050a2220cc3e085b3003d00f600080291bce01f42fc80c5047a482431b8ddd1ba601242da84b123fe458c11b82af277236da014c08f005200046e94029801e00046f58029012a00046d493a50efe1f7c28f4029813200f40a1807d0bf2026c04a8001018e450c6cd8dcf030e18e4014859d096e161c87d86d107ee23aa04cc09900f9026e0008dc2813317e416c8095811e00f4269807d001e00046e18deb1a56374c08c80c51bda22dc31c86f101323772047c2fb011d00f601e808e812700c404a408f8002023c051826f1ba5023e000808f1bba01f40078deb1b860b542698da9220a1e0c4198dd315c616cc991826e811f01f400780011bd629c46e1403d80fa003c0008deb013e34ac01e8ddd225a374a01ec09f00fa003c0008deb012618e40008d2b014200f403e800f1bd617e4269808f0b660dd400c809b21fe0b3c6e982a7055e43ea04dc4b9004600040078deb0de237b47098dd3013636a2047c4b900fa003c0008deb0bf2134c2a9861d0c3e1bc41678ded1c26374c6d4848b011e05e488d8d9b0efe36dc883902f057e373a050c00110561f7c28f8dd2813f01f400780011bd617e426980a3023236a46f681a10ae218ec378809f1bba4c8c9b085b30a12157a04fc00100fa003c6f581191bda134c378863b1ba602662fc8098813b1cc45ec40998b6a20b430e4095a7be16742589218812700046ca40858972129a03ec0011bd1016e09780e680b317e431c876e805300a47ea8fb880a3190ca1b40458bf2069a014c59d204d0096111867a803f131c7fa8624803b053c83140058972451a001c0951f221842000c01d003e000401e802100061e4c3a187810eda04a47ab4003803a007c00180051495000e0008021003e007430a80031e5e06b42e985f910f643ea001c21b0006007c00e86150132511c16491ba8007007c0018e430002008400e801f007a000c3a180a08003007c00e80050006000469e8d3704aa2bc2000c01d000a00a40128001005a3eac6b789c90f050096014801f003a18540028025152e0214a5e8a99151612e47ec91470076016c8b88fab25ca1dfc50682e2805300146b0801f800a026400f82ed1af9007e00280250aee0bec00e86150bf2007c1e3804519be35ac31c85ad1dee00e40148f4d14921dbc2da86ef2476085a014c4b91fb200a48a340458132001400e802505f60f1c00f861501be12bc0dd8c35010a16b46b88d571fb2451c01c802980b601648b88232803f000c0028d3b0e0a393a00ec00f008a014400f8f2b1ea20074014401f803e074c04c800500a203240128577000612e42889147094e4d5c038900f0ace112ca568ffd0a8a052472f4051800a009417d805100fa024c25c8511064e19bc25c8fd900b6129c2888577201e159c2258709295a475482b40938132011401494c91ea101f61b98ce680a3026400180292992394a022c029013201143a58f58808b00a47bd93971e6100ce2d484b116ad007e00f8029800a35fa00fcf59003e00140128003007a00a476981391ef500a625c8ed31cbe3cc48b69420803f0264a64801f1e623dec259939c803f3cac00ed4dd1ee1001600e8005018a003c00180991eb2397c45b94c71ecd00760018005003a007c72a84c9054a3bf200fc0c5116e4f7472e85ad1c75007600780050006026400e94c71c9d00762da8499018a12fc2648f6f0542242c2588ef70b5a) (ReplayFast.packedGroup 6 0x48409484b7273a00f20ddc121299203320dac01503630b7c7ee913e83434cc400f416f8146007a070c3031581033600280cc809b0a9c1568403079a1024026401f803e038207ac5a51bf503260d489e0809b47540834049817a31ec05780ad08da51aa00fcd2b0192007c0248c31186a068402680bd029501366be81b502de013407a80970ee21e343bc87a51ad6355c2d281a1186a30c400f8d7b0092352c0d88d3f23b6501c0dd8d3b078a19348cc90d3038106c60248d7d036a05bc02680f5012e1de43d28d6b1aae06846b080c907a23e9c8cc40f583420bcc06480f502e207cc6a584411d520f440d841f383420bcc61a8c31019202f40d680b11a7606a40bd404d809201320e0c01b0422005410f8a44836303448cc907f243a005491281bd00f906b605e81ad298105be06494450341052ea2282f3208a0bd4058801900a643148cc824907a20e6c0e5814f0b0a51b2064cd7d1ad601240d0814b055e032483c8a5e829734ac024813f1a960d040a589db095e138402482f320be18d49df801f0dca18c485183d71f36160c0b781b102ca433c7eb859300aa1aec34541b187de081435b900082df03d4024826b2995052e024813f1a960d04179905f0c6a4efc07a801f1fde411417a80b10022006402992b9218a072c1cd82cd02ca052c31881c10b823fec84a8681028a135c823414b89b219343e7848526863fec500413f85e6417c05e8fef05ea02c40d4915882474314205919881eb068427b8d2b1afa35ac06489b681d30e1ca4686b48193012415780c90296358c83c82b31ab10326157804905760b04a45812280db1924a15401f9a5601246be801f05763582019c16f002e41ba00fcd6b0066007c6be81591a960124064928b01d2357c2ce84b10a9605c4036833c81d300cc00f81b1019335f40ac8049024603d49ce84b101d100ce00f8159009200cc6b581b101920ca409f41b1a51604fe2bc8d7c806735f40ac8d4b0092048c69b928b21ee357c3ba87e127ce35aa00fcd7d0092007c6b281232516357c8ff8d6a803f35f400f813f251635dc0198d6a803f35f40d8801f1af907ae2d881dd8dbe103420f9140809335f407080bf106201220c3c4b1030d073e01d8b92836b00b40108d6a82b30564090803d018204e409482bb0b3a245405180e082b306d483b81cf03ba025497980bd0afe48fc0b3921727f251dc00b8011003200ec167815921ae3f4c0a7805b0342081c1068b3b02e2113c138810909ee15ac4928519088a14249bc82ab0c6e0abc854859503e6374c6f58ddd099a07aa0f9cb871e7e27e478e41ef888a0aaa0f5c027096645a20eec0950b0202f49fc822f017a16040da947707f2200a0e8cf431e9217cc77841cf817a51d20e4c68f0dc5071e93790ef21e1070617990a31f361b820cac1950e621c9457941bb9a5636043cc8d60836f015c4288a050d8a049423f41b18ef240f4a4f8d6a835b11b405e9390834b0bcc05f92ff02d1059e871844528a5045e37885710b6a2fea07ec1c5283102d638481c50349026e0a49456812b0f1c02880950136315c94580b4812b01442bb80710376026a028c6770cca02542d38051097e336c08b82fb00e20e341c081670172509407e41178c8e167403889330172026a06cc647159d02d66818cef272e30c2028c051012a036405a8117096e4e740b3405180a20d441a79199024103f614c837081b34efc028409580a219dc1c68cbf06e6045c05f82e9202e170465f805106e6045c038910880a30f1c0388051012a06ec834822d01b233ec61e8c63272e346206cc38d07020bec0388051012a06ec14f8679071e41a41168517071619cc38781b1036e190419980fd01b20abc0d68287095e307c6158e77187106de17d838d070201c4028809503760a7c32081b6837702e499a41b780e241a40288bf9071619cc38781b70cee19942d385cd17e906de5678acd0c2e2b520d8cc5b186e08ec67a41ad80e219dc33280998b4e087204ac2fb071619cc3878071071a0e3c04c82f9035a02540e790690c82096c5338a810c362a0a0d6c2fb07160e3417c80990ce61c3c0388381014602d4834829f0c820a1c0d5caed15c2186c54f40518b060e2c339870f19fe343c2c28c9d078e160c2c2807107160e0417d845b090e014468441a7a4861c3c0d2c4490161068e5768ae90e262baa0d0c0051afd066e4bd8ba503ba29b20cacab90e2e2ada017c02f04fa04bc90a802283131d147dc418789122af20c2c18b020d05e635d847882d30b7417088311f4a02c400c839e82bb4594937400d801a13140ae400180020d620b3c00118ed052e0008d32827f000469a4135800237fa099c00105ad04a60008e0e8247000469641218002362208ec00118e5045e0008c6c820b00046fb40e9800234ba073c0011c3503860008d3081bf000471140cd80023882065c0011c09031e0008e1c8187000470440c18002385205ac001184502860008c74813f0004637409b800231c204cc00118f102560008c68811f0d9486b8402811b22ec18488d280fb18d49df8551049d016e0a7820d040e11b40ca404f802e0044081402b837e51548c3402980324662011c02300b5000e15d8002800b0014014802b0002383c6618135014612fc84f8eb3294600dc7218dc31dca05fc0d58f2e8057000401480b71c3e)) (q (ReplayFast.packedGroup 6 0x375c0138495221a4042038c00105ba000405f901700e204cc03b8653023205640514133800202fc51f4077800201c408c82fb078e02fc17080b7003e01dc8b782fd189e44b4632407782ee000402b807108ee0e241c3811905f60f1c0ac80bf05c202dc00f85850266007403b80ab077e0d0a0bbd0fd000101de38684fd00ed046600080bf023101c6000910d0002003c05f817702d201c20bbc0011436181a038c001017e01c400780b7003e05e40c382c7091240440c981771109061e00080bf05ba0b8405b93ee82f337646e885f31b65059600080bf001e0b747d280b10032014ca1882ac826b17e431c811c8253526ca3f8de280e3000405f8831000202fc09480fd242e19440388637016e007c6f58ddd18b217e42f9811d1b6e0b3c144819d058a0cea094c001221a36dc26c8001026a194c05f800f016e007c2cf8281025205940db8ddc82cb12245658abd096e37541138da4826b000405f82e1001e02dc190829d01e202c2094c001016e007c140859f0ca217cc0c38dd88233003c0b441178d0e0002080c0010a72285a078c38723b903be35d8aa0806700040df844500663faa073c7cd120e039c39887291781039e4838bc30e6e305a066c4f1122d030605b81a080fb00042a88592801f01f40cf800e8147000405b801f0382028c9988deb225a3772007c001001e12e42578117017e039c09a81210e1a136400080bf05c2170c05b801f0382030403580a28183063c6f340a39e9a3d541588f5880ef05e46ed400f800202fc88f8001022e02fc073810501461ba406681c101e21b4409a870d012a0b84007881f145a0e6ca5380ef1ffe156406094b10162013c0b2807681df000405f810505c20254073881f073613ac05185450a8e13bc28b8057202e4cac1928321052604041e1400fa5b6003c1cd91d507820462066c001019a161407380bf020a045c05186e9012a0b8409481c109121c348b884ad01de03c43688a2d01a251ec2d3866907360a240da908b0a5a1a2a0dac001012a02fc170839b05120d9c845819d0a5a0f0a0cec32f033903c600080b7003e3cfc9988dce819b00042c280e7017e045c05186e902520704066870d01df4b6c29d80ea819b00040dd8171017e039c0828095022e028c2c281b502520b8406680ef0512337ca5091c918b103be00080f10b7e1f5c2968fff25a903360008117017e039c08280a30dd2070404a8585036a0344094870d05c202dc00f80cd01de073c355852d0a423ffc1cd81090c0e0eec00885c303a202bc10e83eb0da20c745aa40ef800202dc00f829d07620efc1db80ef06420cac80b86a107d607420ddc001022e02fc073810501461ba40e080950b0a06d4094870d05c206ec50f839b03aa073c5a783b7009e502407741cf800202fc3eb9295039e1e5c192901683ab14b48e941cf800203bc05f87d710621e5a0e0c001016e007c7ad93311bd906ee00086e9016e007c44281b1019a0a2414786ab1a26120c07541b58dd2065c06a8a2d0ffa167444241b190fe293c43b419f944600020cec001017e0b841928e0d216a52c20bccde5225a37d20b3c1e710f904d600080bf0ca2067c09a407d8002028c04a80bf020a039c17086530b06059c03e813282cf1974333864f275a2e7a09ac001017e039c17082e90c663efc05885c1037e48ca08bc00101ce02fc05b801f05ba3e9441880b1003206640df81a9244e3d1c08b856f0b0637a47688f7d0252115c7bd94290ec62c3a08bc00105ba02fc7d2801914b6489c05881a9037e20c408280e705c201f42e181a7026a3dd47b28ed11ef6045c7be407d800202fc7d28019244e0b7405881bf1062039c17086511f7a01f40d885c1212a05e209ac001017e3e9400c82dd012a0b8432981330cba2e7c09882ac82670e6c23386bb22f104a600080bf05c219440cf82e924990486000857702cd047625a9120823303540cb88e0822720c46f041058002014c0dc80ac81ef100420c40e7800202fc17281bd0161037e000815902e6064424480cd110a02e405f829b29d6270a066c2190b3a4e4a065c991131e1c644be40c782b23b02062c87110da0c3c43340c380020564871910321c9028e00081bf0145030616e8000814702fc899403d82b200f2050c28f0135027e76f80f680a300040ac928b1d9500f69988ed08063271c000402d929207544ad81e303ca255a000c0310242000400f8147006a030401e802d018a531c50180e6805b0004060859d00620484016801f0146032c06681290576191c97e939d1bf61de425886cf0f5e1d7c0738113264609e42d994b9063217c406f844f0d66160c31340318242030425b803d29924e7409440018002056408280cb0062007c06084b70242465407381cf230900c6060810500020564065812102fe00f490491c901cd000600080c1018e04140dd8051007a048401886512992007c062811926ae06d492a40318b3a00c4050809f023a185409482bb0c8e245400f80a326c2032c28a817f21ee46f45038dfb10761de409a84f909f61b042fd87af0f4a20443d3819d018609fc118905b0632084c2168132833b00dc487821b05e247d2000c0c1018e039c000801f024200f4a6393970251000605180cb09620414018803d0b3a12543ee878d0002048401e84b102fe531c0ce89da837703040dd80c1019a) (ReplayFast.packedGroup 6 0x24c0dd42e18296098216fc1d30532003a16ed22321e1030632080c0826f052409b80a283ab160c3aa419580ee0752064c19511cd01b605280ec806340fc7e2806c8017002c0184001819200020d3c1a7000102d605a800082970004005814a85b31f64000422d845a0002024c049000106b60d68000805300a400042d78016417a09fc001001604fa091c123000100ae0158000811f023c000406580ca000216ac00b20150b4e0058b5285a33fbc00042cd801627ea165c2fd00010b1e0058a12858b286c00042c3a3320002160c2f700010afe0058800857b002c86842b9a982000215bc8f500010ac62eb8000854f002c43d42a580161f3a150d44500010a7e4028000853b181c000429b8dba000214cc00b0cf901e60058078852f002c218429580160fea148d0cf000108a60058228851f002c1d0428b801651ba144c00b06690a163ca80008503164c00040e381c6000213fc00b0a190936005824c84df49f40004269a5f60002130c00b1e2d096e005908c84b3002c799425580161172127c00b1e49092694580008237046c0004245a7a2000211ec6c5000108de90b8000846b41740004233a3d20002118ca05000108be8228000844f45bc00042239fae000210ed415000108668378000842f405c0004215a6920002109c00b26990846986800084134974000420590a20002101d0d3000107fe851800083f3439400041f3a0fe00020f4d04100010756005903a837b06f400041d180163ce2059c0b30001029e053800080ab0154000405380a600020e7c00b1e5d07160058eb48383002c79641bf8016330a0ddc00b1e6106e60058e42836f002c75941b580163c720d9c00b1c8d06be0058e7883530bac00040ab815600020d2c2f3000106860058484833f002c243419d801612020c7c00b0599061e177800082f7002c793417980160a620bbc00b053d05d60058296817302e4000404b809600020b4c00b0535059e0058ee882cb002c772415d80163baa05ec0bd000102c60588000815b02b400040af815e00020a0c1bf000104f60e28000827306a40004133835e000208cc1b900010296052800081fb06cc00040a981520002065c00b1b91015e02b8000818f21b447b8061115903061439245247102fe005865481770abc9f88096816f032c05b899b0e62260a05bc7170e4a2602051d0d70001028600584850e9226aa04fc001291e46c42e1409b8bea48e204bc00b013d02461e0851c80ef000402a8267015d01c600583850722121a035d0c5000100f6306803d0e521c7439b8bca807b00f43928731183900f65e3871717910076005842727ae10a2007c00b1b85000e00082bb24de1ddc3cd87790f5e40f43b8848b011613447cf863d000613043e085990b4607a42a484530f71002e000803d01760b7400582af1c023e92006c5b50c45002e01e8071001e01dc09c800b13aa0004038800f001605ec0b8803d00ee04e405d82e10b0a04cc04a914319061e52005c00100e201dc05b801f0042025c3b8878d0ef21e94048803d0272046405d82e10b0a04cc04a800f001a33a4743916f003a06648ec800b00d6443477d400d800201c403b80b7003e008404b87710fce024401e813901760b842c28133012a003c26885f9247227148b7801d03323a043c6800d28190246000803d00e201dc09c811901760b842c2813302b2025405b801f004233847ae916f027611dc1078171027a443477c4077807a05647ba800100e200f405b801f0042026c04b87750fc23d5c08c80bb05c216140998095001e024468d8e9f22de12dc2a693070a7e007427b8199106e01da04dc001007a02ec170858502660254038800f02e205ec04d8f4702fa3254713814122dd026e0008071001e05ec0b8803d01760b842c28133012a450c6448794812300047ab8071016e007c01080970ee21f9c25b88a12472000401e911d02d101de0008595007a046405d82e10266025468d906b1cca02848b7406b800202dc00f807100423eca02ccb0f1ef50146441816710c900f60b280950aee41c4000803d00e202fc2bb928b242e03f417084eb073612bc0288f4d00d63d92028c001017e15dc27584af00ee02dc00f80710042003c028828d01221dc47ac80010fce02dc91c801e80a3000403b8071016e007c2d480511db644ac8868eac80a30004038800f0b52166c03b80b7003e00848ca8091277646fc3ba84f70eda3e8413c80c10b2a399404d906a807b000403b8071001e02dc00f80bf2516485c07e82e10736014402180590b5212cc01e919501823a7c732817523264eec8df8f1109ee1654051809a8183000405b801f00e216a4010800f0b364a0201ec001016e007c01e807080b3000403b928b00a2031c00080b7003e01c405f8f5725161e5c07e92170ca615dc010800f096a03047438e89227a480402c85b51cde09e4377890b033a14940b040c1800201c405b801f004205d404887710fce48e47ac4051800202fc07e921705c20e6c3298637016e007c038802100a23d5c7a88ebf1ea617e458592351e7a3bd423580a31c1501460008071001e02dc00f80c100a23a340ba815d02d3443477f40c18002030403841138c6a0002051c001066e03f41444077834a0002038c001001e02fc0b4800100e202fc08980711be2000403880b7003e12d491c87e90fbe)))) (q (q (q (ReplayFast.packedGroup 6 0xc4c3d5877320ea36a2033c4df09b6138405c80bd01ae2f4c5d58b7500da019c17f80ca80cf2cbc03c824317ba019c0f281df1422049453a4067965e1e845c4839d068e2dd421682790db203845f486a3020641d43ba876d00ce00fc4209370820736ac2ce8da481c32dd413c82e503a218c41228be317da186c7668dad01fe3b1a03cc7a1031e102c20f81af055a0974508807900360054081817280db2eac5ba842d17a603845f483bf05ca18c41228be3008a1a9c13182ff165e01b40c78169035e102450881e51da63b0476894491d5501b65f582e71756089411f82391712228c1a3839d085e1ecc3da87bd0faa043c1bd812d0aaa07944c38a75142201b497540e197a62dd45d586b3029a0bfc59780e104d6020412185d081c31acc0408175047e0ef407040d789be136c27080b901ae2e941748bad0e660bac0a6875b0c8e3df2175c4db01ae02e41748bad0b9e2ea459e85db174d04c609882d685d32dac1728245175201141808b1b0b8e12745d340d789b602e417480d7048a2dcc0228081061a2be412185c716e1035e26d84df05d22dbc39c80b905ca2ddc06b808104b20c3457c824305d5035e17484db01720b945bb84df09c21d6c3ac80cb061a2be406b869f05d7176c5b841258f6e107c3708f8281af02e4172826b09be136c05e80570462088c09285650896072c0408175047209041de8a3701ae10d2174c0b9060e032a162c73911b10536073875b04b103864518bab16ea261c5f58be903ce19b2045ca77011603845d5408b860a0c1c556407389be136c27080b90152029416280e700e60b940a6808b05cf24dc39c872d175d05361e08529202608c432f86610b8216f41c8870b02990b9613582c7877e05d2045c0a50172138426d84df01520b1403980e7058e112c385865f0cde400480983850b82022c39c872d05c326040308ab68117138426f80e7014a047c04582df95661cc4575408b89c2136c05c80a9011501ce07380cd08961c2c32f866f20021af480983850782170408f91a300e60b46515898a80e7093c168872f00e62fda168c97d00c22aba045c08b0e72093c3968bb3177e123c5d7408b926e022c0308971060625fa163c0cd016e03243908061126d0b16474863309fa07247fb866f27d50b0e27384e509f90b0610b862904590af69ce884e84ef25ac4b3830f12c108ae05f84fd1bb63d2c6fa82771be505de02580b9015d020e041822b003d054e1648b1480bf017c0a9417580be05da0b4c05f02e9020602f8168803f020400f40838106007a03fc07f003d021e043801e842312fc00f4147828e007a0a8c151003d00d601a801e817302e400f4037806e007a025c04b003d0136a41804c829702540a5410d84220432050c1d30141012604a8048801b1334006408f869a023a032c065032d026e0ca809a838f071c06542a9965606ea153cb3901950a7e042856c8533437c06541899f92032a068c1890195024e068809284ef29e40654271a306032a130d39b019508ee95f80ca845306549004207832a206a0eec1951f51074639e8474806700cc80341c58c3207120e7c05304e1070611d80ca837f4e5c06541b9a1d2032a0d9c05504ed020602580808107012c041407f809601fa0d7c1a9243906b60d282a8832b0a1c065416780d60ff41614165887e05761db819e82033d94a668f568197024405e81b702ce011411685b3036a12dc02280570202032c2d5815d05be065451b883d02c90406022829d0a1e05c40428057012a16dc2dd810105be0b040ca83d523aa28e20cac00f02fe06e2080c091017a04020aec639039d032e2d581b503a2032c414881502fe0abc153815d14ae06ca0b3c00f036a12dc8e081ce812301141688045045a085c25c8091036a3f3404589090b3a16840b34183a6560aaa080c00f04c2060c0db4091808a0b440228249008a085c0d48057047a08140428095053a08b425c850f0a2a4fcc2df86610cde490c04882c50b0a13ac05f846923161aec0ea81dd0dd502460228205042e06a411685bf0cde490c25c821b00ae017c1378a372602246c97a80d5212a02440ca8101057a13ac3aa80be832b011425c8547145a160c1634091808a085c102808500be02540ca8091036105f60c380b082f747545a840cf8a6214f418f4093802e033c158408b896e06d2022c00f012606e41148159038208a414c817b0b0a050c14f81b50116009c04a84b3037e073c0d7854d040e03f417282e102fa09840d6828524fe06ec02a8259091a02bc41582cf00890b8617281bf0b0a0254170828500aa0122170c1cf01160b82172c1cf011605c40c682e184c22a1c09f877127ee06ea103c1430b0a06d404a80ad0162081c10680170022014c6c5932f02e206341d782a713d2042214fc13913510a6605e800f045305ec0da84b3039e16740da881502ca46fc3ae829926020a9a049c09302f606d40e0815905c9024e0bd800f05c2096417380bd008606d404a81bf039e024c9f3829f0fba066409c878d0452453c0d742e185c202f417342e585ca003a170c2e105cf003c0da82e5a32a06da170c553036a0254172800f037e073c9f387e50ef6226417042e58996010c0da82e501620b3c0dd86f10c7e003600693de85cb06ec00781390332010c0da81af0f224f7a171ce0726d602c2049c1b5039e) (ReplayFast.packedGroup 6 0x4d9c47480b082f305e448189010e2e23e20bcc179128e1cc449741798e321c944964147911a21f438c888a816b00a405a403582e2129200fc147006a007a0b2c00d02b202546278dd505721bc46ec40f7815a005c07b411d80ee025435583bf0116019c0bc408d82ca235c04688c30e461c64392871f11a2235446588d3201214ec271811c811b059446b808d0e2201a402983b907760474469871b0e3a234427188ca82cb023438881af11a2136410488c302ca01a41dc811c841306bc46884dd11961cdc3988208835f06bc46187350e5e082646981d111a906be0468711049a059403483b911a6047439984d71195047643488a7118a0184043408d812a1c440ac800d036a047446b86ad1f360b8c10482b9249e235458b846d0846230c1d883b50e56023208ec6ef0b0a06ba061c0c3032221f4029811c80d701ac00c822e805300a4117406582b20192023c8fd008e1cc449441eb80424d520f4c389072a067a0d1c195034507660ec80cd0e621c9460d41e38e4a2aca0ecc0cd178a1c5c5e141d58e2e2e920dcc64b008906be46588d70e3a1c9438b88d311860d5c46a41ab825e071a0d4c1551bc9002e326800a834f04bc068419b8d1a477a0bec2bb0c0505761cb8399070a0e440d48116829b014c0ca8866827f21bc49388cd03c6079c0c78885082a23ea099c0530bc904a604480bd023b065443b40ff859e085a07dc15b01e2007c0438037105d03be4be898b061e258a070c7271319027e0a68da48137099c0ba406981c6067a029c0e302b900360b784b70b0a014c05e800d01160ef41df808902e201a49dd926f09ee1dd42a3876d097206e47b2400d82de074c00680bd02de12dc0ca88af0972014c0ac8f650382044c7bd4089817a022c1de90e6810b499c05f92f5056901a60e9800d02dd014e0b781d3001a05bc9cf80ca801b032c092814d00a60b3c013813f0c2a027c04280bd012a12dc0ca864101c237846f78c5d023a010c265809b001a48e426385ff0c021bc43f487ed0fe237cc3ef8813011216242498069075a04ac421884904d214bc40c81990aea1572070c4b7004e512456d94b301c236d498082cc80a7009c09f8615013e014a070c615004e122c2fc8adb1f72377c6cc81290fb9027e07d8c6080a7161405e80af00a600640608115012a027c09d9315051503060c380fd0161027e2c280bd022a04fc30a8085012a04ec1cd80ef015e004400c809f017e1aec26c8126813f02f405881390b0a185404f809509d612bc16b91ab22ea03840ca864101820efc0d540ef817a045404a839b0b0a04fc30a8085013e04cc27584af01de0b8c37481950c82030435983bb077e026c0648de48183185411583b715b224640608de481df161405e809501fe03ba099c0bd022a02541cd813b0b0a021409f8615017e03fc35d813303aa069c26c867129a904ce09f8615017e1aec2c28085026613642a241338a2e198c33886ea823b04746f04085827e185405e809500ae02141028217047a04cc2c284b9045a0a74287935724ca097c13980bf0cde1aec8c5814f01fe069c2a381eb03a904fe6f58c59027d044e089813f817a052c09f414d829a032c6d58647040e05562d9822c824b05640928249029b369c11d8daa824b056412480cb0d2a1dd43b684b7024904b62598ec8824b4e740dc8eca822b01540d480ae81c3038407f87590d76040e0f4817d044d03fe071847b044d03ee1658adb18c903860d4807701af087c0d9408b80ee05d2036c3810716067a033c04b017205dc1088037010602b2016c02d00ce02f40708ed0805b136c270802d00da02e2033c02d09b6138405c806700db06545604067805a137c26d84e1017202f403680fb0116019c05480ff06be035c141830f04f609f41858ba514da2c6c5d781d91efa27fc3ad82a3283a106c2948b9107ba2e145d1834908661a241ae86a9022a3e72033c08b01520d7c187830b174a29b458d81d900ce27fa036c0bd0172138426d84df005a01b407dc0cb017101b6324808b01520d7c06b8283061e09f41858ba514da2c6c0ec89ff00ce2ebc151941d17220f7420d86c308662e14344835d0f661d943e4885926da3e3c0aa80fb1741019e151841f283900b605c806704ce0b1c01680bd0172138426d84df00ce02a403687590206032c09286470fb619043168eda824b032c32381c51b56469c762410380ce137c05484db0172035c13383bd02e9035e03c819b12b2077c4c240798256066c0f381db14e500b605e80b909c2136c26f8067015201b403c802d1efa0b144988ba4805b00b437480b900ce099c1df81c907a605a203cc0bd0172138426d84df00ce02a4070806c805b02f405c84e109b6137c03380a900da01e407f8103077e0ef40a6875b005a066c0b8830d01ae3d846f990eb11dd040e033826702ea02e207fc2e72345035e0d282590c7a0b4a03cc0bd0172138426d84df00ce02a403682cf04f2032c03c80d702062f5c39c864701fd043e1d8823f02d103fe13c80fe820702f405c84db04f2019c16784e109be02a403680d7019601e439780e101ff3b746d58ec50eb603fc17282451d95038605c86470195035e06580790db20c445d787ab0ee61f7c83a8dab1b4a181424a4079861a07143048bae80db0b3c13c8bd3175629d40ef80cb00da17a46d4406d8196)) (q (ReplayFast.packedGroup 6 0x454008803900520eec007813a807b02b4007800d04de07ec0fa844311c100a605680e3012a1c4403481fb03ee150c113400f809e00f4014800f012a027c6228066801f1c4404a8013055e045401e821b00ca013c02d800e80cb0e4c1ca8383042a1ba202dc71100b61ba400982af00d600f4014871107a60b640e486e30d2e1a6c12880bf0265016e00982af0e22116c01e802901420f4c02d819102e621f40298473201a094202dc03d07a61c44898404f8052004c0278091057600f4388805b0b364c04374405b8e221ba4027809100ca00a493787790f5e004c157806b0bd2116c01e871107a6016c84882a90dc60b3c32186970d36347c18b40658026013c04882bb1ead016e206840110f9013e01e8711012a0824033403d802600f4024c6cd012100f60278013055e01ac01487110096084400f80ad007a066402d804900261c4415985e91cce116c937887d0eee06443cd812103da3c1202dc2550025013e00986cd001d012600281ba8053161438880130dd200a400680950092013c1c28383050a0fa485b8254809f012404a8115020501263888208805700342c2812902dd00a609c80f70001004e388808d005200ac089930f0056023438880e3051200a40098143003e01940c6804f00b61aac024405b8b0a022402d40658056023438880e300521614009801f033a1d1c1dd805b832a011e0b188f08057004c01485850e22273402d402980ca004c00f87110052014c04884d901f900a603b806500260234388802900de1ba420f8209005614cc049857702c214c429e81068057007c0488095002200e412580af01020a1c45a813710ce22b443b81e129c100a60328711010e14dc0bc802900ca004c00f80870a6e136429880770a7a041c0b8808d0056087c023407780ca02343888fff00ee4da4043c4d911fd01de20781a080cb004c046871100ca01d4043808f012601dc08d853b0a6a05e4347854f26d227940858011056101de009801f012201943888075010e023c049808d016213ac2968077020e04240088039015a063c20f8185022a020c078816880ef004c00f8091011a1c449b4808300ee043a058c013003e0244032871100ea021c0478093011a18dc08e80c708b6027c05881790a5a3ffc0098093003e0244083810902e20044a0d80af0ef20b3c7dd40b18c6e1b3c347854f26d227940d892a10b360a3407a8eaa811f004c04687110aee05e42a793690ace146c2948106810f1c4403280750026007c0148577023a021c0478529027a15a2047c6ab012a04548ea40878122031c22d81251d8101963888065005201943568013011a025438885770056021c10980e300e2103c8ea804f0a8a159405640878e22023400980650aee007c048802b09d618dc11b86ad012a045416480870a8a159405680b1002e004400c82cf089218ac051808f02f63fa49e7827902e24c6404f9481027d021e0a48137046602c2015c013003e023438881a1005608aa037c1af016a1ba2032c08d0e220194037807b82c213741f6406f882e0682032c013003e025438888df01d6038c03881e900a6475406a8378803f084400f403d80d2014c1dc808680270194037871100261ab4093401380f6004c01e871101d601a402983b90296053610880868297004c03d803d0e2203ac029813b86f20a1c04840d580c2053203dc013011a01bc01e87110d5601d406a813b00f6051c2048191029606f40c3844c829706440828095022a0e6a09dc711007a01d4009806f02e605c41e88fff084903561e083bf0e2200f403a8065002601bc03d81790a6e021c04880830e221aac0a580be810708e411f407b8e221aac032812700dd01d61dd806880cb004c046803d0e2215dc03281f902e601ec4418069077601d2009c08d00de00f420b841f002615dc0fc817310fa220c3928737111a0744444401380de0234205841f082e00f438881af0412004c048808306360fb40b981c9020a05ac0de80d501fb065445c40d580ee0efc3c440838e2206bc10480130d32137426c8161023a0724337808302360f0402f40838362150401a80170fde02bc933822c802702540258177042202b411e8083002600d40b6891302b60474043406f8e221ba40378711007a068406a8197005201ee2bb891c80df1c4401e81a101aa065c0a3403d8e22161403d803d00b71ba40898178807b01ec006858502b202343888001088600f40d7841f00b62234392888280b702542c2820f041603f42f186ab0276015405782cf0a7a13ac31b814f001a06d40b78a0b03d6059201ec07b0b0a00040ac80950e22081401e80e705c607f426c82c1029e016c0378544840b01ec2c281590e221aac0bc812782960b8a03dc00d02de1614046812700f60ff410e8129888604a20fec1590d5a090a03dc08d0e22038c2c2819d0e8e1ba41dd811300f605bc2c2819502c5044e0ac811305c5049e071800d02de16140ac808d0e2205c420a81f503fa067410280ad0776004400c803b024e12bc0ca85df1ba5090e15c82e2847f19fc45e830f120108e633f872f0e2a240a115c711012226ac0508125052d087e0488649043e116c0928ec4843f18dc47f8237012a240438a872d120623e42b184d7015a02c400b80110d260f041df80c6816b102c36380b48413197433386e280530b8c7cd8028835f) (ReplayFast.packedGroup 6 0x3d5c008800d036a005c15d844f0b1202f42218019041a066486587790f5e05640ca864704e20c4c167821711810066008801721961dd43b68021017a04ac00c81f1015a00ec0ca80628033004405e8589032a022443b4017802200346e94013889e12dc0164011836e004404f85e920ea1dd43f08ed11f723b02008c0b9009600141178ed2801f004c38886e900220b2400880130e22003c34d802a801f00c400d801100261c4492f92e507a60a840e48033001e4c0400c400f8036003c009871100220f4c0e4803124be0a8401982c304a2005c2748f850ba100ce0098711200e08647f540318022004c388869700570f4c371401b802e1c440098011001e104c20b80bd00360ecc92f825101ba02ca00dc00f0026100420b801101524242008c01100ca069400d80110092004c040802b0062105c20081ac806323cc20f840d035900a601880331299006e01580130052102c20e8171001e02f404a80110e220d8c00b812303fe006c00a8447021600d2014c00f09c2003c05e80950022004c3888363002e06b41e881ff080e111c0144033861e1d02018ca93150a0c1c544402982e205cca5d81228023003c05c800f09b61c4405f80131f5a00a400892950e2202fc00b8013001e1a3c7fb8559070a0f0426f85bf048a011401e828715da078c0344019801e02f40c881730bc5005e00987111411004600987110d8e11149a0909b001e004c388900702b23fac1c9838b0706086402b80450022005c3639341038600cc0148019083a107c1b181d1088e042c02f817313da23cc2b783da80331c440098feb0722401c10c86ad07260e2c1c18019042900a604080488027003c05e8711005207a403881a100260edc147806d009200dc0b44029801e02e426d801309be138407382e5048a00b4029800f0172136c00984df09c2039c1728245008a09e4016802908b61c449a7864917862ef430580310bb2374a014c00f017202f40968ec0803b0e441c181748027003c05e8013003a017401580e6803b00a402d801d280100a601580490026003c388843f04fe013c26f802900d2011c03580610ef901ae0098ad30e4e2b42023c0e1131d00a6009804700521ccc3968aef00c22662014c013008e00a43948ae900c2264a034c2d117a5016e00e87110342016c148801902cd016e02d80658196012202dc05b0c92190c7bd405b8e2202fc02480130e22140c0d140498172003a00ec00f015205dc02e81950039011e482872d0e522fa200ec013008e0074024804f89b6003a024c01315861afc55d401d8e2210f416a83b9051e0684257801d02823e6c385916709fe151a00ec4af0a8a15940e5401380ba003c05e8711003a092402780710776093400982d5087207cc024404f803a003c124805d005600b400780b9008a1c44143805b049e1924027402b89c2003a00ec00f017a1c4400e8013005606940328f9b09c207cc039863080cb003c27081fe80571c4400780bd003a004c02e80b90e1a01a406484e70056018405b852904620a1c022401d801e138400e403784360b2410a401d80ba1c4403781ff00d612e429e8065006e0072037cf9b089607cc491406b87061c448098661072201740ff85bf048a0194034c03703b101961c8804900bb137c007405b85be2b3a00ec00f03b2139405c801d00521c645f682db132d014e7b284b31ead013e00780b909663d92024c00f0172011438885590b861a44143803d0092139c029804f15ba2b942e58ac480a72b3456585cb1575013e38885590d221c5c02e8ae70b962b7a024caed15d61c5c567403d801e06e405c40378c6e1c84066402b80562ebc0ea8bb0805700ac5eb872517e100ae38c809c805326545f5806115d5007600784e909ca02e400e80290d921c541704029975e1c545d8401da15625fc0308ab280270eec0cf400f801e007c00980290091003e0098029012e00f401b82af00d6003c0158711032205cc029805b009608f400e8445009d016e009802900561c44048812508b6030a029c013055e01ac007802900561c44171804fa1c201d40a3403d822a004c157806b001e00a40158711012e4c2c1e882d9030e0b8c00e818b0556004c014800f00561c4400c8015015a00f4027806900ea0ee409d807e809f004c00780290176128c03d403d820a014c05d83b1169e19741bb4037802600a412a402b801a0952014c02b0052004c1578095022a030401b86ab00b6089c1df8250806f1c4400982af0436013c00780eb0052004c1578711006e497c14a909100260abc014803724be42bc388821b009e00ac006800f039e0fc4627825708224c040c090e0806f1c4400982af0436013c0158029015a00f40fd81f703ea00e49728681057d00ae0148013055e003c388802b006e005402780eb00d2014c4904037805600a400982af001e1c4410d804f04a6014c075402b8052004c1578711023a3ffc128402980260abc00787110436013c014802b006e091c048808309ba05e202dc6ab076a089a015c013055e00ac01487110436013c934807a805700a43888013055e086c027800f269e03aa014c1150026025438880e3005200ac02983b7001a089c0da8c4f05763392015c0e30e22004c157821b211e0ebc0ce8069262e1044980802a80531c4400982af0436013c01b82470051013e03581ee8053))) (q (q (ReplayFast.packedGroup 6 0x28dc08b85530066008c17f803f0076079c0f08b4b202a289201dc00103a600ec4c581e512a100fe2948566807703b40c9841f12d5008e0008b7d03ca079c0114033844a0004228845308b2036c1868307007e07940f38041006600ec076896480670c1c112800108a2114c22c80db0f42011c1ad803301da25b2023c00f0f66216c32086f6808327cc0768974807f003c5c08afb16f61e8430b886116cd00d60018025005e002c000801f000e0114229858301b61cf401a8041061a0c1c01f8b7f15f600dc3d08b66807f000c00f80db0002079c01f8b0112ca00dc07c8af48083000c06d801f006a0004229803d03ce00fc02082ff170625c401b80f916d1010606d8b5d12d600dc07c8b08807f05c4014403d97fa2df401b82ff171a1e845a54035800200d43d0803b007a07945be82ff169500f64f782ff13bd00ee000830d060e273c0f28afa806b000401a8307006600dc5bf81e513e100ce0198000806b000401a8037171a07944fb4035806a000201bc00f039a08940404035947607945fe403396ce07944f3402f8136007a012c00b0006007c0038045089e160c3278095000200943ac801b089200ac0f281df03ce00bc01a80a9015600cc0624035800207940ef802f00060254227888f006a029c019c0ed04da4752017c44f0ae602a44d7830f133900a6014801e80370004001801f000e01142298583089e006a014c41f0065009600580010006007c003804508a6160c227802f003700940f281e711e600cc20f80290612006a019cdcf038e3cfa017c003003e001c02280010b06113c01b803303ce076c01740378006007c00380450b06113c3278037030e00aa01bc0a90006007c0038045089e160c3278095026e00d600081e703be00da005c003003e001c022800b0136113c2c1875708921d6c3278003012a000422c8453005607940ef81e70066029c0548035006f25741878952806b003c06d91d50a6a09b438080ed134e26841ef89b080674be429e80c4803f02e400f402b805600be017830f006324a40548a7a805f294405488b28057000c04a8001089e076c0eb80ef23aa015413680ed13820c3c512400b8b06113c3ab8007000205dc022800b0896007413a81df004b00941878307153900965be8303159d002e0038177008a00042c1844f0c9e000c04a828100160bfc184830d11ba006c5be80a502ea07940f38265004727bc07689708017113c2c181770eae000c0058175010201541328a37104100563f080151bc23ee46e840158fd61db40ee92392179002e0058583089e1d6c35b87570c9e000c04a801501a61bec14d867b044206ca00ac44f001602542c1864f002a035c03e4015812a113c2c1864f050200040e98003239a001c0bb80450052002c3ad86b70eae056c0118015004a18c4387866f0131009600081d3089e055c1e580ce8047160c2278757000e05dc022844f0402008c016400b812a113c2c1864f0502001c0bb80450eb61d5c1728591040200940058119050e006c0168023005100960038177008a113c2c1875b05ca08042c886b70eae193c001809501a61bec0a0802d004a008e0bb8821008a00042278287031e0ab420488f303ca0364029400b889e160c32780950502001c0bb804500021d6c1728201014a164400181d3022e28dc143801b001600a200dc2ff061a2a7a005c041031d001e2c18003012a113c25c822d053a092428a850f000e1aec004932b00161d5c8ba82ad0892097a005c44f012a000c2c184b9045a092414e850f000e1aec00486b700ae047c28a864f00160e44051822d0b7e425425c932b009a000a005c0950736097c2dc86df02610026101891e800f1d643ad86b90d8e088c2259243053e0434a5386ea8007000c6e9800b004206540008003036a1144229845903a6117c7278cd919ba04bc8658f570eea1db43c380630012001c01f894109ea066c0114013853a143c2c180950c9a0432001c0030026002a00bc0d11bd1000e00185830016005c0058091000200ac00d81a71bd100ae25b939d057a06ac72e401b801612dc0008d9701a208ec19184b91b25005e0488dd31eae0aec32381bf031203fc7a6400b802e002c05c804b015a08f40bb8003012a00040e98583042213ac0a280fb020a00640a8801b0d56028a00dc017000602e40bb82110002074c025823d015a002c2c184eb01f6041404a81450032054412f882f09121f5a00cc0b9042213ac0bb814d105e0efc0428547045a03a200bc003002302542c1821100ce197433585070659002e05c804b000600040e9844f0afa08d40c8817300a202e411b857d02ee02540a890710145000e001800f1bd9000e007800b0002000c7bc800f012a398468982491ed2465402580b900ce08d406f4003801e002c0008259054a3df47308d0d1a2205fc0088f7f000a17e4097919500063da2008c00f1cc205fc0d282a102ee003c12c926f0eea1e1c3b68e611e1604bc01786f3091e4ea2005c00f1eb500060078011001a3d6c008816f0022113c000800b017a31ea005c011001a3d5c0088159017a003422785890002290c00b8315033205c40c681b521961de481e87710f1a3d547408f3f0a9a057c1f086111eb20044000818d089e02f42c48a43001500060088589002e003405e844f003604e4000820d08ca006200dc011001a) (ReplayFast.packedGroup 5 0x12dc0aa881c801b06d400180011ba5002e24c8045000600046e9804304c2000a000c00102f9002604a80a2800f003c7bf40039bd2001c24c8f57001a000a003cf65000e000404a8de91eae12dc0658f7b0c820a641578a0d001a0714004858309720a7412481830a2a0f441e6859b02ba1f1c0e581c708de01e2004c00f1ef9001e0078f7d1bd23d5c25b80950c9a00342c184b926ae004c016883f056e00249dd825b077643aa001c021000601140ee876b0ed21dcc3f3811100b209c47a382a10d99000e04f82a71d950006007800300023df2001c00f0006000412c801f0c8e001c6ed823b0352081a003c00f00020964001801f207e1dd43f08fb91eb500060008003003e001c31b80cb08a6002c1678017002a412c6e5823b040e05546e64015802e000c00f819500160b3c003864d019618dc82580150626006c11d82070b6608b46ee401b803e376412a813502a608b46e840158f561ea43d687df0fea00547dc822d049237642d9945d1ba9005e00582cf0002000c00f80070c9a032c22986371eae3d1c25b8017235206241548f070202054c1164017803e009c6f882291bc208b42d9883d02a636ea005c0010006007c003864d0196002c22981d30036005c0e0801d1e7e3d5c7a685ad045a054c77b401d838e034416e859b107e4c047834017802e374a00dcf5901a23dea005c0030b06001c00081e70016007c27088db01162cb2005c00103ce04ac2c18003003e113c35d800b07860d941b380cb031e0392005c6bb07060e1c003864d0006007c00081d30762020401c800b01220114273805704924cac11182930395002e0038003003e020400081db03c2079c095858301b6008c2738547001600dc5bf8a2714fa0bfc07980a504822d32005c00103b607840f38a6913ea2d9c05280f305fe090458340078b06000c00f80db0002113c00380450016052435d875b003a0c1c012801b076200a40f38b7f006e2d9a014c973006e25b2012c003003e001c022801d061e0c342c1844f00161aec3ad81490002114c32780db004a00ac0f281df006200bc4a5802904ed00be1d88037005d00c64af80a910e500be4aa80a910d500ae012800302920e0c00f80db005626341d8803712ed00961c180010006007c06d81e703b600ac1d88023015229f401b8a68804724ac01b88e2803b000c00581490002160c00e802303ce076c01840238002262c43881df0152257200ec583089e002c35d875b00060524000801f000e011406d801b007a0ec40f38979006e264a005c003003e001c022844f0b06193c04a800103a6002c012802f006a1d64172801d02ea020402a839704ca)) (q (ReplayFast.packedGroup 2 0x412007c0130282003a009c00b00260004006800f000a084400f816f25f2004406f80fa800f000400f40038006002c1174005801a06940008005000d005600082108027000c005823c801f000c00580ac801b00040bb400b800202e2001c04b0003000c06580010196000c0068027001637740ca86470b3a) (q (ReplayFast.packedGroup 1 0xcb2000c00d001600040044003800e141a000c00300020542001c0050002003c0018013000e0062002c0070002004400240138b060012005c0130016) (ReplayFast.packedGroup 0 0x9000e000c0028000801319ac00040078cba0002002c013002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29758 : (runProg 6 (evenMask 217) (s29758,get4 s29758 0) p29758).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h46 h52 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z820,Z5139,Z820,Z820⟩,⟨Z1530,Z5849,Z1530,Z1530⟩,⟨(R u37 Z2714 37),Z7066,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z189,(R Z4759 u8 8),Z189,Z189⟩,⟨(R u52 Z1005 52),Z5303,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1654,(R Z6194 u98 98),Z1654,Z1654⟩,⟨(R u57 Z2949 57),(R (R (R Z7356 u46 46) u98 98) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z505,(R Z4857 u8 8),Z505,Z505⟩,⟨Z1205,Z5428,Z1205,Z1205⟩,⟨(R (R Z2143 u44 44) u46 46),(R (R Z6656 u46 46) u110 110),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨Z3247,Z7537,Z3247,Z3247⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨(R u91 Z1378 91),Z5571,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2471,(R (R Z6873 u46 46) u110 110),Z2471,Z2471⟩,⟨Z3385,(R Z7846 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z872 65),Z5168,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1547,(R Z5956 u70 70),Z1547,Z1547⟩,⟨Z2830,(R (R Z7161 u46 46) u110 110),Z2830,Z2830⟩⟩,⟨⟨(R Z324 u8 8),(R Z4781 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1041 u116 116),Z5340,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1791,(R Z6338 u118 118),Z1791,Z1791⟩,⟨(R u121 Z2982 121),Z7397,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4880 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,Z5460,Z1234,Z1234⟩,⟨(R u108 Z2255 108),Z6712,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3272,(R (R Z7649 u98 98) u118 118),Z3272,Z3272⟩⟩,⟨⟨Z733,Z5060,Z733,Z733⟩,⟨(R u27 Z1397 27),Z5708,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2557 52),(R Z6934 u70 70),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,Z5190,Z921,Z921⟩,⟨(R u91 Z1590 91),(R Z6030 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2866 52),Z7229,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z396,(R Z4801 u8 8),Z396,Z396⟩,⟨Z1114,Z5378,Z1114,Z1114⟩,⟨(R u37 Z1879 37),(R (R Z6471 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z3110 57),(R (R (R Z7447 u46 46) u98 98) u110 110),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z603,(R Z4900 u8 8),Z603,Z603⟩,⟨Z1251,Z5482,Z1251,Z1251⟩,⟨(R u108 Z2271 108),(R Z6776 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3295,(R (R Z7694 u98 98) u118 118),Z3295,Z3295⟩⟩,⟨⟨Z766,Z5081,Z766,Z766⟩,⟨(R u91 Z1430 91),Z5747,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2644 u116 116),(R Z6973 u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3575⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨(R u27 Z951 27),Z5219,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1635,(R (R Z6092 u70 70) u118 118),Z1635,Z1635⟩,⟨(R u121 Z2932 121),(R (R Z7282 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z475,(R Z4827 u8 8),Z475,Z475⟩,⟨Z1180,Z5408,Z1180,Z1180⟩,⟨(R u104 (R u102 Z2053 102) 104),(R Z6552 u98 98),(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨Z3197,(R Z7502 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z643,Z4937,Z643,Z643⟩,⟨Z1331,Z5506,Z1331,Z1331⟩,⟨Z2415,(R (R Z6823 u46 46) u110 110),Z2415,Z2415⟩,⟨Z3327,(R (R Z7767 u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z789,Z5099,Z789,Z789⟩,⟨Z1504,Z5778,Z1504,Z1504⟩,⟨(R u52 Z2661 52),(R (R Z7006 u70 70) u118 118),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3718,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z826,Z5145,Z826,Z826⟩,⟨Z1534,Z5853,Z1534,Z1534⟩,⟨Z2768,(R (R Z7089 u46 46) u110 110),Z2768,Z2768⟩⟩,⟨⟨Z193,(R Z4765 u8 8),Z193,Z193⟩,⟨Z1016,Z5316,Z1016,Z1016⟩,⟨Z1658,(R Z6224 u118 118),Z1658,Z1658⟩,⟨(R u57 Z2953 57),(R Z7361 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,(R Z4862 u8 8),Z509,Z509⟩,⟨Z1212,Z5439,Z1212,Z1212⟩,⟨Z2170,(R (R Z6666 u46 46) u110 110),Z2170,Z2170⟩,⟨Z3259,(R (R Z7555 u46 46) u110 110),Z3259,Z3259⟩⟩,⟨⟨Z700,Z5020,Z700,Z700⟩,⟨(R u91 Z1382 91),Z5613,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2481 104),(R (R (R Z6895 u46 46) u70 70) u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z898,Z5176,Z898,Z898⟩,⟨Z1551,Z5986,Z1551,Z1551⟩,⟨Z2839,Z7188,Z2839,Z2839⟩⟩,⟨⟨Z334,(R Z4785 u8 8),Z334,Z334⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5354,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6377 u46 46) u110 110),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7402,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z560,(R Z4885 u8 8),Z560,Z560⟩,⟨Z1239,Z5465,Z1239,Z1239⟩,⟨(R u108 Z2259 108),(R Z6722 u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3276,(R Z7657 u118 118),Z3276,Z3276⟩⟩,⟨⟨Z752,Z5065,Z752,Z752⟩,⟨(R u27 Z1402 27),Z5712,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R (R Z6940 u46 46) u70 70) u110 110),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z5194,Z927,Z927⟩,⟨(R u91 Z1597 91),(R Z6054 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2874,(R Z7238 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R Z400 u70 70),(R Z4805 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u85 Z1126 85),Z5393,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6494 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z7455 u46 46) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4904,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5489,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),Z6784,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3303,(R (R Z7721 u46 46) u110 110),Z3303,Z3303⟩⟩,⟨⟨Z772,Z5085,Z772,Z772⟩,⟨Z1470,Z5751,Z1470,Z1470⟩,⟨(R u52 Z2649 52),(R Z6980 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3589⟩⟩,⟨⟨⟨Z165,(R Z4736 u8 8),Z165,Z165⟩,⟨(R u91 Z970 91),Z5240,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1642,Z6110,Z1642,Z1642⟩,⟨(R u121 Z2936 121),(R (R Z7301 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z482,(R Z4839 u8 8),Z482,Z482⟩,⟨Z1184,Z5412,Z1184,Z1184⟩,⟨(R u104 Z2057 104),(R Z6564 u98 98),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7509 u118 118),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4960,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1350,Z5517,Z1350,Z1350⟩,⟨(R (R Z2430 u103 103) u109 109),Z6837,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3351,(R (R Z7786 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R Z798 u8 8),Z5104,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1510,Z5783,Z1510,Z1510⟩,⟨(R u52 Z2665 52),(R (R (R (R Z7024 u46 46) u70 70) u110 110) u118 118),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z830,Z5153,Z830,Z830⟩,⟨Z1538,Z5857,Z1538,Z1538⟩,⟨(R Z2777 u38 38),(R (R Z7122 u46 46) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4769 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1027,Z5322,Z1027,Z1027⟩,⟨(R Z1733 u38 38),(R (R Z6272 u46 46) u110 110),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2974 121),Z7369,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4866 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),Z5448,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2201 108),(R (R Z6671 u46 46) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3264,(R Z7564 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5041,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u91 Z1387 91),Z5653,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2529 121),(R (R Z6907 u70 70) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z5180,Z906,Z906⟩,⟨(R u27 Z1564 27),(R (R Z6006 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2855 u103 103) u117 117),Z7197,(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4791 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1106,Z5367,Z1106,Z1106⟩,⟨(R u52 Z1821 52),(R Z6389 u118 118),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7424 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4889 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1243,Z5470,Z1243,Z1243⟩,⟨(R u108 Z2263 108),(R (R Z6742 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3280,(R (R Z7676 u46 46) u110 110),Z3280,Z3280⟩⟩,⟨⟨Z757,Z5071,Z757,Z757⟩,⟨(R u91 Z1422 91),Z5716,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z6948 u70 70),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,Z5201,Z931,Z931⟩,⟨Z1614,(R Z6066 u70 70),Z1614,Z1614⟩,⟨(R u104 Z2895 104),(R (R Z7254 u98 98) u118 118),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4809 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1154,Z5400,Z1154,Z1154⟩,⟨(R u37 Z1972 37),Z6526,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3173,(R (R (R Z7476 u46 46) u110 110) u118 118),Z3173,Z3173⟩⟩,⟨⟨(R u108 Z611 108),Z4917,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5494,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),Z6794,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3310,(R Z7739 u98 98),Z3310,Z3310⟩⟩,⟨⟨Z776,Z5090,Z776,Z776⟩,⟨(R u85 Z1481 85),Z5767,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u52 Z2653 52),(R (R Z6992 u70 70) u98 98),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3602⟩⟩,⟨⟨⟨Z176,(R Z4747 u8 8),Z176,Z176⟩,⟨(R u91 Z979 91),Z5264,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,(R (R Z6146 u46 46) u110 110),Z1646,Z1646⟩,⟨(R u121 Z2940 121),(R (R Z7314 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z491,(R Z4846 u8 8),Z491,Z491⟩,⟨(R u85 Z1189 85),Z5416,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2100 121),(R (R Z6579 u46 46) u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3219,(R (R Z7516 u46 46) u110 110),Z3219,Z3219⟩⟩,⟨⟨Z671,Z4975,Z671,Z671⟩,⟨Z1354,Z5545,Z1354,Z1354⟩,⟨Z2445,(R (R Z6850 u46 46) u110 110),Z2445,Z2445⟩,⟨Z3372,(R Z7794 u118 118),Z3372,Z3372⟩⟩,⟨⟨Z804,Z5112,Z804,Z804⟩,⟨Z1515,Z5788,Z1515,Z1515⟩,⟨(R u52 Z2669 52),(R (R Z7034 u70 70) u118 118),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z859 65),Z5161,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z5870,Z1542,Z1542⟩,⟨Z2815,(R (R Z7134 u98 98) u118 118),Z2815,Z2815⟩⟩,⟨⟨Z300,(R Z4776 u8 8),Z300,Z300⟩,⟨(R Z1037 u116 116),Z5326,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u121 Z2978 121),(R (R Z7387 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4873 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1227 u8 8),Z5453,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2251 108),(R Z6702 u118 118),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3268,(R Z7640 u118 118),Z3268,Z3268⟩⟩,⟨⟨Z724,Z5054,Z724,Z724⟩,⟨(R u91 Z1391 91),Z5675,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2547,(R Z6923 u70 70),Z2547,Z2547⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,Z5184,Z910,Z910⟩,⟨(R u91 Z1580 91),(R Z6018 u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2860 52),(R Z7205 u98 98),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4795 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1110,Z5372,Z1110,Z1110⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6398,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u108 Z3094 108),(R Z7434 u98 98),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z596,(R Z4893 u8 8),Z596,Z596⟩,⟨Z1247,Z5475,Z1247,Z1247⟩,⟨(R u108 Z2267 108),(R Z6754 u98 98),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3284,(R Z7685 u118 118),Z3284,Z3284⟩⟩,⟨⟨Z761,Z5076,Z761,Z761⟩,⟨(R u91 Z1426 91),Z5736,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2636,(R Z6954 u70 70),Z2636,Z2636⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z935,Z5214,Z935,Z935⟩,⟨Z1623,(R (R (R Z6080 u46 46) u70 70) u110 110),Z1623,Z1623⟩,⟨(R u57 Z2924 57),Z7263,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z455,(R Z4815 u8 8),Z455,Z455⟩,⟨(R u85 Z1175 85),Z5404,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R u102 Z2049 102) 104),(R (R (R Z6545 u46 46) u98 98) u110 110),(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R Z3182 u46 46),Z7481,(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z622,Z4927,Z622,Z622⟩,⟨Z1324,Z5500,Z1324,Z1324⟩,⟨Z2392,(R Z6803 u118 118),Z2392,Z2392⟩,⟨Z3315,(R (R (R Z7757 u46 46) u98 98) u110 110),Z3315,Z3315⟩⟩,⟨⟨Z781,Z5094,Z781,Z781⟩,⟨(R u85 Z1493 85),Z5773,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2657 52),(R (R Z6999 u70 70) u98 98),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3619⟩⟩,⟨⟨⟨Z184,(R Z4753 u8 8),Z184,Z184⟩,⟨Z989,Z5282,Z989,Z989⟩,⟨Z1650,Z6162,Z1650,Z1650⟩,⟨(R u121 Z2944 121),(R (R Z7337 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z497,(R Z4852 u8 8),Z497,Z497⟩,⟨Z1199,Z5421,Z1199,Z1199⟩,⟨Z2126,(R Z6592 u118 118),Z2126,Z2126⟩,⟨Z3239,(R Z7526 u98 98),Z3239,Z3239⟩⟩,⟨⟨Z676,Z4987,Z676,Z676⟩,⟨(R u27 Z1363 27),Z5550,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2467 108),Z6855,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3378,(R (R Z7836 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z811,Z5128,Z811,Z811⟩,⟨Z1521,Z5843,Z1521,Z1521⟩,⟨(R u37 Z2703 37),(R Z7050 u118 118),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z822,Z5141,Z822,Z822⟩,⟨Z1531,Z5850,Z1531,Z1531⟩,⟨Z2762,(R Z7072 u98 98),Z2762,Z2762⟩⟩,⟨⟨Z190,(R Z4761 u8 8),Z190,Z190⟩,⟨Z1006,Z5309,Z1006,Z1006⟩,⟨Z1655,(R Z6196 u98 98),Z1655,Z1655⟩,⟨(R u57 Z2950 57),(R Z7357 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z506,(R Z4858 u8 8),Z506,Z506⟩,⟨Z1206,Z5431,Z1206,Z1206⟩,⟨(R u108 Z2147 108),(R (R (R Z6662 u46 46) u110 110) u118 118),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3251,Z7538,Z3251,Z3251⟩⟩,⟨⟨Z685,Z5011,Z685,Z685⟩,⟨(R u91 Z1379 91),Z5581,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z6875 u118 118),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5171,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1548,Z5958,Z1548,Z1548⟩,⟨Z2831,(R (R Z7162 u46 46) u110 110),Z2831,Z2831⟩⟩,⟨⟨Z326,(R Z4782 u8 8),Z326,Z326⟩,⟨(R u85 Z1070 85),Z5341,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1801,Z6342,Z1801,Z1801⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7399,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4881 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1235,Z5461,Z1235,Z1235⟩,⟨(R u108 Z2256 108),(R Z6717 u70 70),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3273,(R Z7650 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨(R u27 Z1398 27),Z5709,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2558,(R Z6935 u70 70),Z2558,Z2558⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z5191,Z922,Z922⟩,⟨(R u91 Z1591 91),(R Z6042 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2868,(R (R Z7232 u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨(R u104 Z397 104),(R Z4802 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1115,Z5379,Z1115,Z1115⟩,⟨(R u37 Z1880 37),(R (R Z6472 u46 46) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z3112 57),(R Z7448 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4901 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1252,Z5485,Z1252,Z1252⟩,⟨(R u108 Z2272 108),Z6779,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3297,(R (R Z7699 u46 46) u110 110),Z3297,Z3297⟩⟩,⟨⟨Z768,Z5082,Z768,Z768⟩,⟨Z1446,Z5748,Z1446,Z1446⟩,⟨(R Z2645 u116 116),(R (R (R Z6976 u46 46) u70 70) u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3577⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3891,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z954 27),Z5221,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1636,(R Z6094 u70 70),Z1636,Z1636⟩,⟨(R u121 Z2933 121),(R Z7284 u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z478,(R Z4831 u8 8),Z478,Z478⟩,⟨Z1181,Z5409,Z1181,Z1181⟩,⟨(R u104 Z2054 104),(R (R Z6558 u98 98) u118 118),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7503,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z645,Z4945,Z645,Z645⟩,⟨Z1344,Z5507,Z1344,Z1344⟩,⟨Z2418,(R Z6826 u118 118),Z2418,Z2418⟩,⟨Z3328,(R (R Z7782 u46 46) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z790,Z5100,Z790,Z790⟩,⟨Z1507,Z5779,Z1507,Z1507⟩,⟨(R u52 Z2662 52),(R Z7007 u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z827,Z5147,Z827,Z827⟩,⟨Z1535,Z5854,Z1535,Z1535⟩,⟨Z2771,(R Z7092 u118 118),Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4766 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1018,Z5318,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6246,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2955 57),(R (R Z7364 u46 46) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z510,(R Z4863 u8 8),Z510,Z510⟩,⟨Z1214,Z5441,Z1214,Z1214⟩,⟨(R Z2193 u44 44),(R (R Z6667 u46 46) u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3260,(R (R Z7556 u46 46) u110 110),Z3260,Z3260⟩⟩,⟨⟨Z703,Z5038,Z703,Z703⟩,⟨(R u91 Z1383 91),Z5616,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2488,(R (R Z6898 u70 70) u118 118),Z2488,Z2488⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z901,Z5177,Z901,Z901⟩,⟨Z1552,(R Z5990 u98 98),Z1552,Z1552⟩,⟨Z2841,Z7191,Z2841,Z2841⟩⟩,⟨⟨Z343,(R Z4787 u8 8),Z343,Z343⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5361,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6378 u46 46) u110 110),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7405 u46 46) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z565,(R Z4886 u8 8),Z565,Z565⟩,⟨Z1240,Z5467,Z1240,Z1240⟩,⟨(R u108 Z2260 108),(R (R (R Z6725 u46 46) u70 70) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3277,Z7658,Z3277,Z3277⟩⟩,⟨⟨Z753,Z5066,Z753,Z753⟩,⟨(R u27 Z1403 27),Z5713,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R Z6943 u70 70) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118),(R (R (R Z2590 u98 98) u116 116) u118 118)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z928,Z5197,Z928,Z928⟩,⟨(R u91 Z1598 91),(R Z6058 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2877 52),(R (R Z7242 u46 46) u110 110),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z406,(R Z4806 u8 8),Z406,Z406⟩,⟨Z1132,Z5397,Z1132,Z1132⟩,⟨(R u37 Z1969 37),Z6498,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z3144 121),(R Z7458 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z608,Z4905,Z608,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5490,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6787 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3305,(R (R Z7722 u46 46) u110 110),Z3305,Z3305⟩⟩,⟨⟨Z773,Z5086,Z773,Z773⟩,⟨(R Z1472 u21 21),Z5752,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u52 Z2650 52),(R (R Z6982 u70 70) u98 98),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3591⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4738 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z971 91),Z5241,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,Z6126,Z1643,Z1643⟩,⟨(R u121 Z2937 121),Z7308,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z485,(R Z4842 u8 8),Z485,Z485⟩,⟨(R u85 Z1186 85),Z5413,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R Z2062 u103 103) 104),(R Z6566 u98 98),(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨(R (R Z3209 u110 110) u118 118),Z7510,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4962,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1351,Z5532,Z1351,Z1351⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R (R Z6842 u46 46) u98 98) u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3352,(R Z7788 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z799 u8 8),Z5105,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1511,Z5784,Z1511,Z1511⟩,⟨(R u52 Z2666 52),(R (R (R Z7025 u46 46) u70 70) u110 110),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z833 1),Z5154,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1539,Z5863,Z1539,Z1539⟩,⟨(R Z2779 u38 38),Z7126,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4772 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1029,Z5323,Z1029,Z1029⟩,⟨(R Z1734 u38 38),(R Z6282 u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7383 u46 46) u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4867 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1224 u8 8),Z5450,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2203 108),(R (R Z6672 u46 46) u110 110),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3265,Z7566,Z3265,Z3265⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5051,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z6908 u70 70),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5181,Z907,Z907⟩,⟨(R u27 Z1565 27),(R (R Z6007 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2856 u103 103) u117 117),(R Z7199 u118 118),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4792 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1107,Z5369,Z1107,Z1107⟩,⟨Z1822,(R Z6390 u118 118),Z1822,Z1822⟩,⟨Z3052,(R (R Z7428 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z592,(R Z4890 u8 8),Z592,Z592⟩,⟨Z1244,Z5471,Z1244,Z1244⟩,⟨(R u108 Z2264 108),(R Z6745 u118 118),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3281,(R (R Z7677 u46 46) u110 110),Z3281,Z3281⟩⟩,⟨⟨Z758,Z5072,Z758,Z758⟩,⟨(R u91 Z1423 91),Z5723,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2594,(R (R Z6949 u70 70) u98 98),Z2594,Z2594⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,Z5204,Z932,Z932⟩,⟨Z1620,(R Z6068 u70 70),Z1620,Z1620⟩,⟨(R u104 Z2905 104),(R Z7255 u98 98),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4810 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1156,Z5401,Z1156,Z1156⟩,⟨(R u37 Z1973 37),Z6528,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3176,(R (R Z7477 u46 46) u110 110),Z3176,Z3176⟩⟩,⟨⟨Z612,Z4921,Z612,Z612⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5496,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,(R Z6796 u98 98),Z2382,Z2382⟩,⟨Z3311,(R Z7740 u98 98),Z3311,Z3311⟩⟩,⟨⟨Z777,Z5091,Z777,Z777⟩,⟨(R u85 Z1482 85),Z5770,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u52 Z2654 52),(R (R (R (R Z6995 u46 46) u70 70) u98 98) u110 110),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3613⟩⟩,⟨⟨⟨Z178,(R Z4748 u8 8),Z178,Z178⟩,⟨(R u91 Z980 91),Z5270,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,(R (R Z6147 u46 46) u110 110),Z1647,Z1647⟩,⟨(R u121 Z2941 121),(R Z7317 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z492,(R Z4847 u8 8),Z492,Z492⟩,⟨(R u85 Z1190 85),Z5417,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2106 121),(R (R Z6580 u46 46) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3233,(R Z7519 u118 118),Z3233,Z3233⟩⟩,⟨⟨Z672,Z4976,Z672,Z672⟩,⟨Z1355,Z5546,Z1355,Z1355⟩,⟨(R (R Z2458 u44 44) u46 46),Z6851,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,⟨Z3373,(R Z7795 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z805,Z5114,Z805,Z805⟩,⟨Z1518,Z5800,Z1518,Z1518⟩,⟨(R u52 Z2670 52),(R (R Z7035 u70 70) u118 118),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5162,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1543,Z5871,Z1543,Z1543⟩,⟨Z2824,(R (R Z7139 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨(R Z321 u8 8),(R Z4777 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1038 u116 116),Z5330,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1786,(R Z6310 u98 98),Z1786,Z1786⟩,⟨(R u121 Z2979 121),(R Z7389 u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4874 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1228,Z5454,Z1228,Z1228⟩,⟨(R u108 Z2252 108),(R Z6704 u118 118),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3269,(R Z7643 u98 98),Z3269,Z3269⟩⟩,⟨⟨Z726,Z5056,Z726,Z726⟩,⟨(R u91 Z1393 91),Z5677,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2548,(R (R (R Z6926 u46 46) u70 70) u110 110),Z2548,Z2548⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨Z911,Z5187,Z911,Z911⟩,⟨(R u91 Z1584 91),(R Z6020 u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2861,(R (R Z7209 u46 46) u110 110),Z2861,Z2861⟩⟩,⟨⟨Z387,(R Z4796 u8 8),Z387,Z387⟩,⟨Z1111,Z5375,Z1111,Z1111⟩,⟨(R u104 Z1851 104),(R Z6454 u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u108 Z3097 108),(R (R Z7438 u46 46) u110 110),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4895 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1248,Z5478,Z1248,Z1248⟩,⟨(R u108 Z2268 108),(R (R Z6758 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3286,(R Z7686 u118 118),Z3286,Z3286⟩⟩,⟨⟨Z763,Z5077,Z763,Z763⟩,⟨(R u91 Z1427 91),Z5737,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2639,(R (R Z6956 u70 70) u118 118),Z2639,Z2639⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z5215,Z936,Z936⟩,⟨Z1626,(R Z6082 u70 70),Z1626,Z1626⟩,⟨(R u57 Z2929 57),(R (R Z7278 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z459,(R Z4819 u8 8),Z459,Z459⟩,⟨(R u85 Z1176 85),Z5405,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 (R u102 Z2050 102) 104),(R (R (R Z6546 u46 46) u98 98) u110 110),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨(R Z3183 u46 46),(R Z7486 u118 118),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z639,Z4930,Z639,Z639⟩,⟨Z1328,Z5502,Z1328,Z1328⟩,⟨Z2401,Z6804,Z2401,Z2401⟩,⟨Z3316,(R (R (R Z7758 u46 46) u98 98) u110 110),Z3316,Z3316⟩⟩,⟨⟨Z783,Z5095,Z783,Z783⟩,⟨Z1496,Z5774,Z1496,Z1496⟩,⟨(R u52 Z2658 52),(R (R Z7000 u70 70) u98 98),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3620⟩⟩,⟨⟨⟨Z185,(R Z4756 u8 8),Z185,Z185⟩,⟨Z995,Z5294,Z995,Z995⟩,⟨Z1651,Z6164,Z1651,Z1651⟩,⟨(R u121 Z2945 121),Z7341,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z498,(R Z4853 u8 8),Z498,Z498⟩,⟨Z1201,Z5424,Z1201,Z1201⟩,⟨Z2137,Z6594,Z2137,Z2137⟩,⟨Z3240,(R Z7529 u98 98),Z3240,Z3240⟩⟩,⟨⟨Z677,Z5002,Z677,Z677⟩,⟨(R u27 Z1365 27),Z5567,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2468 108),(R (R Z6869 u46 46) u110 110),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3380,(R (R (R Z7840 u46 46) u110 110) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z813,Z5134,Z813,Z813⟩,⟨Z1527,Z5846,Z1527,Z1527⟩,⟨(R u37 Z2706 37),Z7051,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z824,Z5142,Z824,Z824⟩,⟨Z1532,Z5851,Z1532,Z1532⟩,⟨Z2764,(R (R Z7076 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨Z191,(R Z4762 u8 8),Z191,Z191⟩,⟨(R u52 Z1007 52),Z5313,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1656,(R (R Z6210 u46 46) u110 110),Z1656,Z1656⟩,⟨(R u57 Z2951 57),(R (R Z7359 u98 98) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z507,(R Z4860 u8 8),Z507,Z507⟩,⟨Z1208,Z5432,Z1208,Z1208⟩,⟨(R u108 Z2159 108),(R (R (R Z6664 u46 46) u110 110) u118 118),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3257,(R (R Z7552 u46 46) u110 110),Z3257,Z3257⟩⟩,⟨⟨Z688,Z5014,Z688,Z688⟩,⟨(R u91 Z1380 91),Z5598,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R u104 Z2479 104) 108),(R Z6885 u70 70),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,Z5174,Z883,Z883⟩,⟨Z1549,Z5974,Z1549,Z1549⟩,⟨Z2832,(R (R Z7182 u46 46) u110 110),Z2832,Z2832⟩⟩,⟨⟨Z331,(R Z4783 u8 8),Z331,Z331⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5350,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1811,Z6346,Z1811,Z1811⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7400,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4882 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1236,Z5462,Z1236,Z1236⟩,⟨(R u108 Z2257 108),(R Z6719 u70 70),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3274,(R Z7651 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z747,Z5063,Z747,Z747⟩,⟨(R u27 Z1400 27),Z5710,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2560,(R (R Z6936 u70 70) u98 98),Z2560,Z2560⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z924,Z5192,Z924,Z924⟩,⟨(R u91 Z1592 91),(R Z6044 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2870 52),(R Z7235 u118 118),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4803 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u85 Z1122 85),Z5380,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1882 37),(R Z6482 u118 118),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z3118 57),(R (R Z7450 u98 98) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z605,(R Z4902 u8 8),Z605,Z605⟩,⟨Z1253,Z5487,Z1253,Z1253⟩,⟨(R u108 Z2274 108),Z6781,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3299,(R (R Z7718 u46 46) u110 110),Z3299,Z3299⟩⟩,⟨⟨Z770,Z5083,Z770,Z770⟩,⟨Z1447,Z5749,Z1447,Z1447⟩,⟨Z2646,(R Z6977 u70 70),Z2646,Z2646⟩,Z3578⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4733 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z964 91),Z5224,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1640,(R Z6096 u70 70),Z1640,Z1640⟩,⟨(R u121 Z2934 121),(R Z7290 u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z480,(R Z4836 u8 8),Z480,Z480⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨(R u104 Z2055 104),(R (R Z6560 u98 98) u118 118),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R Z3206 u118 118),(R (R Z7506 u46 46) u110 110),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z647,Z4952,Z647,Z647⟩,⟨Z1345,Z5508,Z1345,Z1345⟩,⟨Z2427,Z6827,Z2427,Z2427⟩,⟨Z3339,(R (R (R Z7784 u46 46) u110 110) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z793,Z5101,Z793,Z793⟩,⟨Z1508,Z5780,Z1508,Z1508⟩,⟨(R u52 Z2663 52),(R Z7008 u70 70),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z828,Z5151,Z828,Z828⟩,⟨Z1536,Z5855,Z1536,Z1536⟩,⟨(R Z2774 u38 38),Z7093,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4767 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1021,Z5320,Z1021,Z1021⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6254 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2956 57),(R Z7367 u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z511,(R Z4864 u8 8),Z511,Z511⟩,⟨Z1216,Z5443,Z1216,Z1216⟩,⟨(R u108 Z2197 108),(R (R Z6669 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3262,(R Z7558 u118 118),Z3262,Z3262⟩⟩,⟨⟨Z709,Z5039,Z709,Z709⟩,⟨(R u91 Z1384 91),Z5634,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2503 57),(R Z6903 u70 70),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z904,Z5178,Z904,Z904⟩,⟨(R u27 Z1558 27),Z5994,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2850,(R Z7192 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4788 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5363,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6379 u46 46) u110 110),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7408 u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z570,(R Z4887 u8 8),Z570,Z570⟩,⟨Z1241,Z5468,Z1241,Z1241⟩,⟨(R u108 Z2261 108),Z6736,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3278,(R (R Z7673 u46 46) u110 110),Z3278,Z3278⟩⟩,⟨⟨Z754,Z5067,Z754,Z754⟩,⟨(R u27 Z1404 27),Z5714,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6944 u70 70),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z929,Z5198,Z929,Z929⟩,⟨Z1603,(R (R Z6062 u70 70) u98 98),Z1603,Z1603⟩,⟨(R u104 Z2893 104),(R Z7248 u98 98),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4807 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5398,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1970 37),(R (R Z6510 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7459,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u108 Z609 108),Z4910,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5491,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z6788,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3308,(R (R (R Z7735 u46 46) u98 98) u110 110),Z3308,Z3308⟩⟩,⟨⟨Z774,Z5087,Z774,Z774⟩,⟨(R u85 Z1475 85),Z5759,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u52 Z2651 52),(R Z6983 u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3593⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4740 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z973 91),Z5258,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1644,(R Z6130 u98 98),Z1644,Z1644⟩,⟨(R u121 Z2938 121),Z7309,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z486,(R Z4843 u8 8),Z486,Z486⟩,⟨(R u85 Z1187 85),Z5414,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2067 57),(R (R Z6577 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7512 u98 98),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4966,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1352,Z5535,Z1352,Z1352⟩,⟨(R Z2433 u103 103),(R Z6843 u98 98),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3353,Z7789,Z3353,Z3353⟩⟩,⟨⟨(R Z801 u8 8),Z5108,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,Z5785,Z1513,Z1513⟩,⟨(R u52 Z2667 52),(R (R (R Z7026 u46 46) u70 70) u110 110),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z840 1),Z5155,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1540,Z5865,Z1540,Z1540⟩,⟨Z2806,(R (R (R Z7131 u46 46) u98 98) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4773 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1032,Z5324,Z1032,Z1032⟩,⟨(R Z1735 u38 38),(R Z6284 u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2976 121),(R (R (R Z7385 u46 46) u110 110) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4869 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1225 u8 8),Z5451,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2205 108),Z6682,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3266,(R Z7633 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5052,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1389 91),Z5671,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2541,(R (R (R Z6911 u46 46) u70 70) u110 110),Z2541,Z2541⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5182,Z908,Z908⟩,⟨(R u27 Z1566 27),(R (R Z6008 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2858 u103 103) u117 117),Z7200,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨Z384,(R Z4793 u8 8),Z384,Z384⟩,⟨Z1108,Z5370,Z1108,Z1108⟩,⟨(R u52 Z1828 52),(R Z6391 u118 118),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z3075 u44 44),(R Z7431 u118 118),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z593,(R Z4891 u8 8),Z593,Z593⟩,⟨Z1245,Z5472,Z1245,Z1245⟩,⟨(R u108 Z2265 108),Z6746,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3282,(R Z7679 u118 118),Z3282,Z3282⟩⟩,⟨⟨Z759,Z5073,Z759,Z759⟩,⟨(R u91 Z1424 91),Z5734,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2600 52),(R Z6950 u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,Z5211,Z933,Z933⟩,⟨Z1621,(R (R (R Z6077 u46 46) u70 70) u110 110),Z1621,Z1621⟩,⟨(R (R Z2907 u116 116) u118 118),(R (R Z7259 u46 46) u110 110),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4811 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z5402,Z1158,Z1158⟩,⟨(R u37 Z1974 37),(R Z6534 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3180,(R (R Z7478 u46 46) u110 110),Z3180,Z3180⟩⟩,⟨⟨Z618,Z4924,Z618,Z618⟩,⟨Z1307,Z5497,Z1307,Z1307⟩,⟨Z2388,Z6797,Z2388,Z2388⟩,⟨Z3313,(R (R (R Z7754 u46 46) u98 98) u110 110),Z3313,Z3313⟩⟩,⟨⟨Z778,Z5092,Z778,Z778⟩,⟨Z1483,Z5771,Z1483,Z1483⟩,⟨(R u52 Z2655 52),(R (R Z6996 u70 70) u98 98),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3615⟩⟩,⟨⟨⟨Z181,(R Z4751 u8 8),Z181,Z181⟩,⟨(R u91 Z982 91),Z5273,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,(R (R Z6148 u46 46) u110 110),Z1648,Z1648⟩,⟨(R u121 Z2942 121),Z7318,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z495,(R Z4848 u8 8),Z495,Z495⟩,⟨Z1193,Z5418,Z1193,Z1193⟩,⟨(R (R Z2112 u97 97) u109 109),Z6582,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3234,(R Z7522 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z673,Z4978,Z673,Z673⟩,⟨Z1356,Z5547,Z1356,Z1356⟩,⟨(R (R (R Z2461 u40 40) u44 44) u46 46),(R Z6853 u118 118),(R (R (R Z2461 u40 40) u44 44) u46 46),(R (R (R Z2461 u40 40) u44 44) u46 46)⟩,⟨Z3375,(R (R (R Z7834 u46 46) u110 110) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z806,Z5120,Z806,Z806⟩,⟨Z1519,Z5839,Z1519,Z1519⟩,⟨(R u52 Z2672 52),(R Z7036 u70 70),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3799,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u65 Z866 65),Z5164,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5872,Z1544,Z1544⟩,⟨Z2827,(R (R Z7158 u46 46) u110 110),Z2827,Z2827⟩⟩,⟨⟨(R Z322 u8 8),(R Z4778 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1039 u116 116),Z5333,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1787,(R (R Z6326 u46 46) u110 110),Z1787,Z1787⟩,⟨(R u121 Z2980 121),Z7390,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4876 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,Z5457,Z1231,Z1231⟩,⟨(R u108 Z2253 108),(R Z6706 u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3270,(R (R (R Z7646 u46 46) u98 98) u110 110),Z3270,Z3270⟩⟩,⟨⟨Z728,Z5057,Z728,Z728⟩,⟨(R u27 Z1395 27),Z5693,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u52 Z2553 52),(R Z6927 u70 70),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3840,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z918,Z5188,Z918,Z918⟩,⟨(R u91 Z1585 91),Z6022,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2863,(R Z7212 u118 118),Z2863,Z2863⟩⟩,⟨⟨(R u104 Z388 104),(R Z4797 u8 8),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1112,Z5376,Z1112,Z1112⟩,⟨(R u108 Z1853 108),Z6458,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z3100 u116 116),Z7442,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4898 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1249,Z5480,Z1249,Z1249⟩,⟨(R u108 Z2269 108),(R Z6761 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3291,(R Z7688 u98 98),Z3291,Z3291⟩⟩,⟨⟨Z764,Z5078,Z764,Z764⟩,⟨(R u91 Z1428 91),Z5739,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2641 u116 116),(R Z6971 u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u27 Z941 27),Z5216,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1629,(R (R Z6089 u70 70) u118 118),Z1629,Z1629⟩,⟨(R u121 Z2930 121),(R (R (R Z7280 u46 46) u110 110) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z471,(R Z4822 u8 8),Z471,Z471⟩,⟨(R u85 Z1177 85),Z5406,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 (R u102 Z2051 102) 104),(R (R (R Z6547 u46 46) u98 98) u110 110),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R Z3184 u46 46),(R Z7487 u118 118),(R Z3184 u46 46),(R Z3184 u46 46)⟩⟩,⟨⟨Z640,Z4933,Z640,Z640⟩,⟨Z1329,Z5503,Z1329,Z1329⟩,⟨Z2404,(R Z6819 u98 98),Z2404,Z2404⟩,⟨Z3322,(R Z7761 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z784,Z5096,Z784,Z784⟩,⟨Z1500,Z5775,Z1500,Z1500⟩,⟨(R u52 Z2659 52),(R (R (R Z7003 u46 46) u70 70) u110 110),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3632⟩⟩,⟨⟨⟨Z187,(R Z4757 u8 8),Z187,Z187⟩,⟨Z1001,Z5295,Z1001,Z1001⟩,⟨Z1652,Z6166,Z1652,Z1652⟩,⟨Z2946,(R (R Z7347 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨Z499,(R Z4855 u8 8),Z499,Z499⟩,⟨Z1202,Z5425,Z1202,Z1202⟩,⟨(R (R Z2138 u44 44) u46 46),Z6598,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨Z3245,(R (R Z7533 u46 46) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z679,Z5005,Z679,Z679⟩,⟨(R u27 Z1372 27),Z5568,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u104 Z2469 104),(R (R (R Z6871 u46 46) u110 110) u118 118),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3382,(R (R (R Z7841 u46 46) u110 110) u118 118),Z3382,Z3382⟩⟩,⟨⟨Z815,Z5135,Z815,Z815⟩,⟨Z1528,Z5847,Z1528,Z1528⟩,⟨(R u37 Z2708 37),(R Z7058 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z825,Z5144,Z825,Z825⟩,⟨Z1533,Z5852,Z1533,Z1533⟩,⟨Z2766,(R Z7085 u98 98),Z2766,Z2766⟩⟩,⟨⟨Z192,(R Z4764 u8 8),Z192,Z192⟩,⟨(R u52 Z1008 52),Z5315,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1657,(R Z6222 u118 118),Z1657,Z1657⟩,⟨(R u57 Z2952 57),(R Z7360 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z508,(R Z4861 u8 8),Z508,Z508⟩,⟨Z1210,Z5436,Z1210,Z1210⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z6665 u46 46) u110 110),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3258,(R (R (R Z7554 u46 46) u110 110) u118 118),Z3258,Z3258⟩⟩,⟨⟨Z698,Z5017,Z698,Z698⟩,⟨(R u91 Z1381 91),Z5602,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2480 108),(R (R Z6891 u70 70) u98 98),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z5175,Z894,Z894⟩,⟨Z1550,Z5982,Z1550,Z1550⟩,⟨Z2837,(R Z7185 u118 118),Z2837,Z2837⟩⟩,⟨⟨Z332,(R Z4784 u8 8),Z332,Z332⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5352,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6362 u98 98),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7401 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4883 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1238,Z5463,Z1238,Z1238⟩,⟨(R u108 Z2258 108),(R (R Z6721 u70 70) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3275,(R (R Z7654 u46 46) u110 110),Z3275,Z3275⟩⟩,⟨⟨Z751,Z5064,Z751,Z751⟩,⟨(R u27 Z1401 27),Z5711,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2588 u98 98) u116 116) u118 118),(R Z6937 u70 70),(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R (R Z2588 u98 98) u116 116) u118 118)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z925,Z5193,Z925,Z925⟩,⟨(R u91 Z1596 91),(R Z6046 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2872 52),Z7236,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u104 Z399 104),(R Z4804 u8 8),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u85 Z1123 85),Z5381,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1885 37),Z6486,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z3132 121),(R Z7451 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4903 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5488,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2275 108),(R Z6783 u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3301,(R (R (R Z7720 u46 46) u110 110) u118 118),Z3301,Z3301⟩⟩,⟨⟨Z771,Z5084,Z771,Z771⟩,⟨(R Z1469 u21 21),Z5750,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 Z2648 52),(R (R Z6979 u70 70) u118 118),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4735 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z967 91),Z5231,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,(R Z6098 u70 70),Z1641,Z1641⟩,⟨(R u121 Z2935 121),Z7292,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z481,(R Z4838 u8 8),Z481,Z481⟩,⟨Z1183,Z5411,Z1183,Z1183⟩,⟨(R u104 Z2056 104),(R Z6562 u98 98),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R Z3207 u110 110),Z7507,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z665 u69 69),Z4955,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1347,Z5514,Z1347,Z1347⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6833 u46 46) u110 110),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3341,(R (R Z7785 u46 46) u110 110),Z3341,Z3341⟩⟩,⟨⟨Z796,Z5102,Z796,Z796⟩,⟨Z1509,Z5782,Z1509,Z1509⟩,⟨(R u52 Z2664 52),(R (R (R Z7022 u46 46) u70 70) u110 110),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z829,Z5152,Z829,Z829⟩,⟨Z1537,Z5856,Z1537,Z1537⟩,⟨(R Z2776 u38 38),(R (R Z7112 u46 46) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4768 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1026,Z5321,Z1026,Z1026⟩,⟨Z1726,(R (R Z6270 u46 46) u110 110),Z1726,Z1726⟩,⟨(R u121 Z2973 121),Z7368,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,(R Z4865 u8 8),Z512,Z512⟩,⟨Z1219,Z5445,Z1219,Z1219⟩,⟨(R u108 Z2198 108),(R (R Z6670 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3263,Z7560,Z3263,Z3263⟩⟩,⟨⟨(R Z718 u70 70),Z5040,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u91 Z1385 91),Z5641,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2516 121),(R Z6905 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z5179,Z905,Z905⟩,⟨(R u27 Z1559 27),(R (R Z6005 u46 46) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7196 u46 46) u110 110),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4789 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1095,Z5366,Z1095,Z1095⟩,⟨Z1818,(R (R Z6380 u46 46) u110 110),Z1818,Z1818⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7409,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z576,(R Z4888 u8 8),Z576,Z576⟩,⟨Z1242,Z5469,Z1242,Z1242⟩,⟨(R u108 Z2262 108),Z6739,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3279,(R (R (R Z7675 u46 46) u110 110) u118 118),Z3279,Z3279⟩⟩,⟨⟨Z755,Z5069,Z755,Z755⟩,⟨(R u91 Z1421 91),Z5715,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z6947 u70 70),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,Z5199,Z930,Z930⟩,⟨Z1606,(R (R Z6064 u70 70) u98 98),Z1606,Z1606⟩,⟨Z2894,(R (R (R Z7251 u46 46) u98 98) u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z434 65),(R Z4808 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1148,Z5399,Z1148,Z1148⟩,⟨(R u37 Z1971 37),(R (R Z6512 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3158,(R (R Z7474 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z610 108),Z4914,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5493,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2294 37),(R Z6790 u118 118),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3309,(R Z7736 u98 98),Z3309,Z3309⟩⟩,⟨⟨Z775,Z5088,Z775,Z775⟩,⟨Z1476,Z5760,Z1476,Z1476⟩,⟨(R u52 Z2652 52),(R (R (R Z6986 u46 46) u70 70) u110 110),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3596⟩⟩,⟨⟨⟨Z175,(R Z4745 u8 8),Z175,Z175⟩,⟨(R u91 Z977 91),Z5261,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,(R (R Z6145 u46 46) u110 110),Z1645,Z1645⟩,⟨(R u121 Z2939 121),(R Z7310 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z488,(R Z4845 u8 8),Z488,Z488⟩,⟨(R u85 Z1188 85),Z5415,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2093 121),(R (R Z6578 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z4972,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1353,Z5544,Z1353,Z1353⟩,⟨Z2435,(R (R Z6845 u98 98) u118 118),Z2435,Z2435⟩,⟨Z3359,Z7790,Z3359,Z3359⟩⟩,⟨⟨(R Z803 u8 8),Z5111,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1514,Z5786,Z1514,Z1514⟩,⟨(R u52 Z2668 52),(R (R Z7028 u70 70) u118 118),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z852 u21 21),Z5156,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1541,Z5869,Z1541,Z1541⟩,⟨Z2811,(R Z7132 u98 98),Z2811,Z2811⟩⟩,⟨⟨(R Z272 u38 38),(R Z4774 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1036,Z5325,Z1036,Z1036⟩,⟨(R Z1737 u38 38),Z6286,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7386 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4870 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1226 u8 8),Z5452,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2222,Z6683,Z2222,Z2222⟩,⟨Z3267,(R (R Z7637 u46 46) u110 110),Z3267,Z3267⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5053,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u91 Z1390 91),Z5674,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u52 Z2544 52),(R (R Z6914 u70 70) u118 118),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z5183,Z909,Z909⟩,⟨(R u27 Z1570 27),Z6010,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2859,Z7203,Z2859,Z2859⟩⟩,⟨⟨Z385,(R Z4794 u8 8),Z385,Z385⟩,⟨Z1109,Z5371,Z1109,Z1109⟩,⟨(R u52 Z1834 52),(R Z6392 u118 118),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u108 Z3090 108),Z7432,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4892 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1246,Z5473,Z1246,Z1246⟩,⟨(R u108 Z2266 108),Z6752,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3283,Z7680,Z3283,Z3283⟩⟩,⟨⟨Z760,Z5074,Z760,Z760⟩,⟨(R u91 Z1425 91),Z5735,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2632,(R (R (R Z6953 u46 46) u70 70) u110 110),Z2632,Z2632⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,Z5213,Z934,Z934⟩,⟨Z1622,(R (R (R Z6078 u46 46) u70 70) u110 110),Z1622,Z1622⟩,⟨(R u57 Z2915 57),(R Z7262 u118 118),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4812 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1174 u21 21),Z5403,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u104 (R u102 Z2048 102) 104),(R Z6536 u98 98),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R Z3181 u46 46),(R Z7480 u118 118),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨Z1319,Z5498,Z1319,Z1319⟩,⟨Z2389,(R (R Z6800 u46 46) u110 110),Z2389,Z2389⟩,⟨Z3314,(R (R (R (R Z7756 u46 46) u98 98) u110 110) u118 118),Z3314,Z3314⟩⟩,⟨⟨Z780,Z5093,Z780,Z780⟩,⟨(R u85 Z1487 85),Z5772,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u52 Z2656 52),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3616⟩⟩,⟨⟨⟨Z182,(R Z4752 u8 8),Z182,Z182⟩,⟨Z985,Z5276,Z985,Z985⟩,⟨Z1649,(R Z6158 u118 118),Z1649,Z1649⟩,⟨(R u121 Z2943 121),Z7319,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z496,(R Z4849 u8 8),Z496,Z496⟩,⟨Z1194,Z5420,Z1194,Z1194⟩,⟨Z2117,(R Z6590 u118 118),Z2117,Z2117⟩,⟨Z3236,(R (R (R Z7525 u46 46) u98 98) u110 110),Z3236,Z3236⟩⟩,⟨⟨Z674,Z4984,Z674,Z674⟩,⟨Z1357,Z5548,Z1357,Z1357⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6854,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3376,(R (R Z7835 u46 46) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z809,Z5123,Z809,Z809⟩,⟨Z1520,Z5841,Z1520,Z1520⟩,⟨(R u52 Z2673 52),(R (R Z7047 u46 46) u110 110),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u85 (R u65 Z868 65) 85),Z5165,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1546,(R Z5954 u70 70),Z1546,Z1546⟩,⟨Z2829,(R (R (R Z7160 u46 46) u110 110) u118 118),Z2829,Z2829⟩⟩,⟨⟨(R Z323 u8 8),(R Z4780 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1040 u116 116),Z5336,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1788,(R (R Z6328 u46 46) u110 110),Z1788,Z1788⟩,⟨(R u121 Z2981 121),(R Z7395 u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4877 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z5458,Z1232,Z1232⟩,⟨(R u108 Z2254 108),Z6710,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3271,(R Z7647 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z729,Z5058,Z729,Z729⟩,⟨(R u27 Z1396 27),Z5700,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2554 52),(R Z6932 u70 70),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3483⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,Z5189,Z920,Z920⟩,⟨(R u91 Z1586 91),Z6026,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2864 52),(R Z7228 u98 98),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u104 Z389 104),(R Z4798 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1113,Z5377,Z1113,Z1113⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z6470 u46 46) u110 110),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z3106 57),(R Z7444 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z602,(R Z4899 u8 8),Z602,Z602⟩,⟨Z1250,Z5481,Z1250,Z1250⟩,⟨(R u108 Z2270 108),(R (R Z6773 u46 46) u110 110),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3294,(R (R (R Z7691 u46 46) u98 98) u110 110),Z3294,Z3294⟩⟩,⟨⟨Z765,Z5080,Z765,Z765⟩,⟨(R u91 Z1429 91),Z5741,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2642 u116 116),(R (R Z6972 u70 70) u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u27 Z945 27),Z5218,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,(R (R Z6090 u70 70) u118 118),Z1634,Z1634⟩,⟨(R u121 Z2931 121),(R (R Z7281 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z472,(R Z4826 u8 8),Z472,Z472⟩,⟨(R u85 Z1178 85),Z5407,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u102 Z2052 102) 104),(R (R (R Z6548 u46 46) u98 98) u110 110),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨Z3188,Z7501,Z3188,Z3188⟩⟩,⟨⟨Z642,Z4934,Z642,Z642⟩,⟨Z1330,Z5505,Z1330,Z1330⟩,⟨Z2407,Z6820,Z2407,Z2407⟩,⟨Z3326,(R (R Z7766 u98 98) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z787,Z5098,Z787,Z787⟩,⟨Z1501,Z5776,Z1501,Z1501⟩,⟨(R u52 Z2660 52),(R Z7004 u70 70),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3633⟩⟩,⟨⟨⟨Z188,(R Z4758 u8 8),Z188,Z188⟩,⟨(R u52 Z1002 52),Z5299,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1653,Z6186,Z1653,Z1653⟩,⟨(R u57 Z2947 57),(R Z7353 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z501,(R Z4856 u8 8),Z501,Z501⟩,⟨Z1203,Z5427,Z1203,Z1203⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z6654 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨Z3246,(R Z7536 u118 118),Z3246,Z3246⟩⟩,⟨⟨Z682,Z5008,Z682,Z682⟩,⟨(R u27 Z1377 27),Z5569,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u104 Z2470 104),(R (R Z6872 u46 46) u110 110),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3384,(R (R Z7842 u46 46) u110 110),Z3384,Z3384⟩⟩,⟨⟨Z817,Z5138,Z817,Z817⟩,⟨Z1529,Z5848,Z1529,Z1529⟩,⟨(R u37 Z2712 37),(R (R Z7062 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29758 ok29758)
