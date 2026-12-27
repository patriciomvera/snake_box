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
private def s28010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 9150485872852442087464) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187741) (lf 108860778528776) (lf 106115557187741) (lf 106115557187741)) (lf 13282196226605658701896)) (node (node (lf 122891) (lf 1135001673762045996) (lf 122891) (lf 122891)) (node (lf 8486285992611741450374) (lf 8486511175887282241582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728417) (lf 96766553096206) (lf 141300197728417) (lf 141300197728417)) (lf 16980549845)) (node (node (lf 7822230220957885309074) (lf 6641611576436974796824) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688749) (lf 9372026969911710318676) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933445) (lf 999887084515262496) (lf 5704933445) (lf 5704933445)) (lf 70926889590881)) (node (node (lf 33537319477261) (lf 8265042150715703230492) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 1112497970349654048) (lf 1564857) (lf 1564857)) (lf 139653010940118) (lf 3195173))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 9371972902526925963304) (lf 1351843) (lf 1351843)) (node (lf 139100905971869) (lf 738675003700232204) (lf 139100905971869) (lf 139100905971869)) (lf 140203773452463)) (node (node (lf 86871083442310) (lf 1035933477075992640) (lf 86871083442310) (lf 86871083442310)) (node (lf 101716168319113) (lf 8412616123096857378880) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 8781370836397368541204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712114361)) (node (node (lf 14429642887) (lf 9150593950447406153752) (lf 14429642887) (lf 14429642887)) (node (lf 132503030849705) (lf 9372026979807314968678) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430036119) (lf 103365099356196) (lf 14430036119) (lf 14430036119)) (lf 141304224751809)) (node (node (lf 18144022454287) (lf 9298239962830412316700) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 16577331248) (lf 4362543145) (lf 4362543145)) (lf 2105569) (lf 3473719))) (node (node (node (lf 2617319431) (lf 774704907478728732) (lf 2617319431) (lf 2617319431)) (node (lf 99517145063587) (lf 9150368781461153497132) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575611) (lf 1153011673150554124) (lf 12953575611) (lf 12953575611)) (lf 958515)) (node (node (lf 1543675923) (lf 1135030261064368224) (lf 1543675923) (lf 1543675923)) (node (lf 26941055082509) (lf 9298185939426093072448) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 108861583835156) (lf 40136939708425) (lf 40136939708425)) (lf 1153060609606975676)) (node (node (lf 10805780629) (lf 6420223628153316507676) (lf 10805780629) (lf 10805780629)) (node (lf 8855301943827497287824) (lf 12013043724) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950489) (lf 122057602613296) (lf 16711950489) (lf 16711950489)) (lf 3383707)) (node (node (lf 105014032031887) (lf 8855301933377975222302) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 16577511494) (lf 1531963) (lf 1531963)) (lf 134155788370084) (lf 3227973))) (node (node (node (lf 1122313) (lf 774711504548495400) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8486511174787770613804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35737953509409) (lf 15972810764) (lf 35737953509409) (lf 35737953509409)) (lf 1728691)) (node (node (lf 83418980840616371656237060) (lf 8855139800492854706200) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040468655) (lf 8486529204579442917448) (lf 16040468655) (lf 16040468655)) (node (lf 1843401) (lf 122056126218266) (lf 1843401) (lf 1843401)) (lf 9445881521099734106302)) (node (node (lf 86871888846994) (lf 7084333436405832597532) (lf 86871888846994) (lf 86871888846994)) (node (lf 93091568007182266614972436) (lf 9530433550) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8389304349) (lf 122059079008326) (lf 8389304349) (lf 8389304349)) (lf 3293455)) (node (node (lf 53328528793625) (lf 6862999535715749363752) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064438813) (lf 891787497707765768) (lf 33539064438813) (lf 33539064438813)) (lf 8121098343) (lf 3178845)))) (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 9298113868637915480104) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 9529573388) (lf 139100906021045) (lf 139100906021045)) (lf 8255299691)) (node (node (lf 1206988891270258698) (lf 1008901983707070510) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 2751782921) (lf 9150666020136072118318) (lf 2751782921) (lf 2751782921)) (node (lf 141300197630113) (lf 122055320911886) (lf 141300197630113) (lf 141300197630113)) (lf 16443416757)) (node (node (lf 1237015) (lf 9371729699350954491928) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 8855473106447699329120) (lf 35737416605737) (lf 35737416605737)) (node (lf 7852433429) (lf 8191246169420499304480) (lf 7852433429) (lf 7852433429)) (lf 70926889394241)) (node (node (lf 1946329101) (lf 9298059818845317169180) (lf 1946329101) (lf 1946329101)) (node (lf 1564851) (lf 16577200160) (lf 1564851) (lf 1564851)) (lf 139652943757470) (lf 3211569))) (node (node (node (lf 1409392645) (lf 3309953) (lf 1409392645) (lf 1409392645)) (node (lf 1859747) (lf 9371981909726180720680) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401697948) (lf 891797393312530444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 139654017630382)) (node (node (lf 88520417992841) (lf 1144019868133081152) (lf 88520417992841) (lf 88520417992841)) (node (lf 792726454291169416) (lf 9298059838636526469184) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217821735768226848834) (lf 90169885884436) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8389615675)) (node (node (lf 18143619751945) (lf 9150666008041444212760) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 9372081032898448162936) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711868629) (lf 8191246171619522560036) (lf 16711868629) (lf 16711868629)) (lf 9482770506747171700960)) (node (node (lf 52231030448159) (lf 9372080982320913285148) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120639513) (lf 1071960077420576828) (lf 8120639513) (lf 8120639513)) (lf 7181475939) (lf 3440955))) (node (node (node (lf 4764852231) (lf 1026906486611935260) (lf 4764852231) (lf 4764852231)) (node (lf 95119098552453) (lf 9297969755648862617644) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325103) (lf 11811553292) (lf 12819325103) (lf 12819325103)) (lf 2007267)) (node (node (lf 14161191059) (lf 1080990364070707302) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 9372026958916594040896) (lf 12685025453) (lf 12685025453)) (node (lf 13490512009) (lf 130851816718356) (lf 13490512009) (lf 13490512009)) (lf 140754468896956)) (node (node (lf 101715631349897) (lf 8264898035527627112476) (lf 101715631349897) (lf 101715631349897)) (node (lf 483379) (lf 1466380) (lf 483379) (lf 483379)) (node (lf 1117015867253227672) (lf 12617023548) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3293449)) (node (node (lf 122608365592719) (lf 8855446048566051340318) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 16577708126) (lf 105016045559963) (lf 105016045559963)) (lf 131407143526599) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 1008898685172187176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6912548903) (lf 9150620983040286703660) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241696) (lf 81373390077966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121131093)) (node (node (lf 117108525670547) (lf 7379409281792660979736) (lf 117108525670547) (lf 117108525670547)) (node (lf 131404458762415) (lf 8855473093253559795784) (lf 131404458762415) (lf 131404458762415)) (node (lf 1843345) (lf 6493992592248802672672) (lf 1843345) (lf 1843345)) (lf 2105473)) (node (node (lf 1286173) (lf 9371729701549977747484) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 98416223354900) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567320846488993820) (lf 130856782774366) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3375385)) (node (node (lf 53330676293661) (lf 7379535391378320605224) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311925) (lf 6936642379230459625480) (lf 68723839311925) (lf 68723839311925)) (lf 8121016361) (lf 3162463)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 8264866511433774596240) (lf 8855446054063609479208) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557138605) (lf 792714901499052044) (lf 106115557138605) (lf 106115557138605)) (lf 69826438324271)) (node (node (lf 9961593097067773902854) (lf 900818891184865332) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339370061833) (lf 9371846808334429126708) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595480224) (lf 693635711039127572) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 974935)) (node (node (lf 10268893331) (lf 8265006119719660945432) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 9372026976508780085344) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134154714497172) (lf 8781650066171335786528) (lf 134154714497172) (lf 134154714497172)) (lf 70926084087873)) (node (node (lf 103914654638235) (lf 9150593952646429409308) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564823) (lf 1153057305031344160) (lf 1564823) (lf 1564823)) (lf 70925010329633) (lf 3375413))) (node (node (node (lf 4630683653) (lf 756688309945958424) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 9298275998224501112872) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 846764694902669324) (lf 1564735) (lf 1564735)) (lf 70926084202545)) (node (node (lf 10805715087) (lf 1080973871396290632) (lf 10805715087) (lf 10805715087)) (node (lf 12550791341) (lf 9371900858127027437632) (lf 12550791341) (lf 12550791341)) (node (lf 98531217821735768159698950) (lf 8781442893991406600212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139654890217658)) (node (node (lf 10330428900450345598984) (lf 9372080980121890029592) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607917) (lf 999897532694511624) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 130852890460196) (lf 16711868569) (lf 16711868569)) (lf 9482761497348356702400)) (node (node (lf 105014166282395) (lf 8264898036627138740254) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 557107) (lf 16711622837) (lf 16711622837)) (lf 126459139874978) (lf 3350935))) (node (node (node (lf 11208302727) (lf 1134992877669023772) (lf 11208302727) (lf 11208302727)) (node (lf 99517413499013) (lf 8265006130714777223212) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 108856349327372) (lf 17114325167) (lf 17114325167)) (lf 2023651)) (node (node (lf 1220629) (lf 1144046256412147824) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 8486457146985404858440) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 90170288537626) (lf 876635) (lf 876635)) (lf 141304358985967)) (node (node (lf 6789122479188201341064) (lf 9150341751067296202780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 130853897093132) (lf 1532083) (lf 1532083)) (node (lf 778331) (lf 140750105870396) (lf 778331) (lf 778331)) (lf 3244301)) (node (node (lf 8191210140627843104910) (lf 7379472340983537303592) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325083) (lf 15973376110) (lf 12819325083) (lf 12819325083)) (lf 1108016365720846502) (lf 3293511))) (node (node (node (lf 92919001391241) (lf 1134999474738790440) (lf 92919001391241) (lf 92919001391241)) (node (lf 11745435815) (lf 8855247898978539700270) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744829) (lf 6051252710184853962766) (lf 141300197744829) (lf 141300197744829)) (lf 8389566517)) (node (node (lf 117108525703317) (lf 6346436649659320827928) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226767) (lf 9298239987019668127816) (lf 12819226767) (lf 12819226767)) (node (lf 16174882961) (lf 9445471644047699640352) (lf 16174882961) (lf 16174882961)) (lf 70927023841345)) (node (node (lf 15944730714125) (lf 7379562406379015110684) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424759972) (lf 1071938082557026324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 69825498701855) (lf 3162395)) (node (node (lf 10625756967207516225564) (lf 8855301938875533361192) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570810925) (lf 87970057289736) (lf 68723570810925) (lf 68723570810925)) (lf 7584129065) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 8265006124671490523280) (lf 8486529186987256873000) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139101174472877) (lf 999880487445102604) (lf 139101174472877) (lf 139101174472877)) (lf 110621361578709332299202606)) (node (node (lf 87420906365063) (lf 864793392700719162) (lf 87420906365063) (lf 87420906365063)) (node (lf 92919941079177) (lf 8855337977568157040698) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 6936696429023057936404) (lf 581699) (lf 581699)) (lf 2023639)) (node (node (lf 10671546515) (lf 8265042148516679974936) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 8855473108646722584676) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967038163) (lf 7305703376888051138596) (lf 14967038163) (lf 14967038163)) (lf 141304359002305)) (node (node (lf 103364831715482) (lf 8855464061865049227292) (lf 103364831715482) (lf 103364831715482)) (node (lf 9076653869361316282518) (lf 16577232932) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15101321377) (lf 3522869))) (node (node (node (lf 11074183301) (lf 900803498022076440) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 7084333445201925619756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 1153009474127265804) (lf 8523358271) (lf 8523358271)) (lf 17248952497)) (node (node (lf 11879456905) (lf 1026943870007279712) (lf 11879456905) (lf 11879456905)) (node (lf 12483657890) (lf 8855446067257749012544) (lf 12483657890) (lf 12483657890)) (node (lf 126457260597382) (lf 9932668948) (lf 126457260597382) (lf 126457260597382)) (lf 14020102025499227619388)) (node (node (lf 10805780631) (lf 8264852999531353325596) (lf 10805780631) (lf 10805780631)) (node (lf 132503030800529) (lf 16577003528) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295834777) (lf 891809487940780080) (lf 14295834777) (lf 14295834777)) (lf 3326211)) (node (node (lf 105014166282383) (lf 8855220868584682405918) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416524441) (lf 130849266237491) (lf 12416524441) (lf 12416524441)) (lf 16376439010) (lf 3522881))) (node (node (node (lf 13355835527) (lf 900806796556959774) (lf 13355835527) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 8486403088396713525292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356162593) (lf 140746078846988) (lf 35738356162593) (lf 35738356162593)) (lf 2056403)) (node (node (lf 83417800140907063963435012) (lf 5829873772398985314328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 8855446071655795523656) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 10335322138) (lf 5302181903) (lf 5302181903)) (lf 141304358756543)) (node (node (lf 85232590957989897477251082) (lf 8264916049926136627228) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33538661720085) (lf 98415820701710) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087579) (lf 14898937924) (lf 6376087579) (lf 6376087579)) (lf 3162383)) (node (node (lf 18144022470681) (lf 9150359772062875484200) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026805) (lf 17181892736) (lf 35738222026805) (lf 35738222026805)) (lf 7584145509) (lf 3359063))) (node (node (node (lf 7379454317793297612932) (lf 1008900884195442732) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15503515811) (lf 8486403089496225153070) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 7305631307199385174030) (lf 106115557171361) (lf 106115557171361)) (lf 16712114405)) (node (node (lf 117110136348821) (lf 6420241640352802766872) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458745999) (lf 9372081006510169096264) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 8781442900588476366880) (lf 14430150867) (lf 14430150867)) (lf 70927023743073)) (node (node (lf 1946378253) (lf 8855301932278463594524) (lf 1946378253) (lf 1946378253)) (node (lf 466967) (lf 1071941381091909658) (lf 466967) (lf 466967)) (lf 105785658228184424395685918) (lf 3178785)) (node (node (lf 88521357631633) (lf 8265042157312772997160) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899919622172) (lf 103363220307976) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8121098313) (lf 3260783))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 106113677910161) (lf 9298059825442386935848) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472891) (lf 122054918258696) (lf 139101174472891) (lf 139101174472891)) (lf 13282160192310947151912)) (node (node (lf 221195) (lf 1144008873016803372) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 8855446057362144362542) (lf 1384489) (lf 1384489)) (node (lf 106115288670369) (lf 103363622961166) (lf 106115288670369) (lf 106115288670369)) (lf 16980549813)) (node (node (lf 7822230218758660702340) (lf 8264925054926368129048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 9372081013107238862932) (lf 35737416622121) (lf 35737416622121)) (node (lf 46734814781461) (lf 10737975328) (lf 46734814781461) (lf 46734814781461)) (lf 70926889590849)) (node (node (lf 2214830093) (lf 8412616103305648078876) (lf 2214830093) (lf 2214830093)) (node (lf 1515687) (lf 999897534305124384) (lf 1515687) (lf 1515687)) (lf 123160269340830) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 8855473075661373751336) (lf 15235063971) (lf 15235063971)) (node (lf 139100905906333) (lf 792718200033984524) (lf 139100905906333) (lf 139100905906333)) (lf 139654084813030)) (node (node (lf 95667176464518) (lf 1080969473349779520) (lf 95667176464518) (lf 95667176464518)) (node (lf 101716705222793) (lf 8486403099391829803072) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910645915652) (lf 9445453623052120358932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17249018041)) (node (node (lf 7895918115861830975622) (lf 9298167903037351002136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 9298276037806919712880) (lf 106114751783057) (lf 106114751783057)) (node (lf 9076798001593970114710) (lf 891802890871013412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224686273)) (node (node (lf 52229017165851) (lf 9372026939125384740892) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543129) (lf 12617932860) (lf 4362543129) (lf 4362543129)) (lf 1843361) (lf 3506487))) (node (node (node (lf 4764803079) (lf 864776900026302492) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499043) (lf 6862999537914772619308) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 96761587040268) (lf 12953575599) (lf 12953575599)) (lf 111830139851395718072385586)) (node (node (lf 1812111379) (lf 1144037460319125600) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350157) (lf 8855473088855513284672) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528713) (lf 8781541973183208931348) (lf 4899528713) (lf 4899528713)) (lf 1153060609606975676)) (node (node (lf 101715094446217) (lf 7084306414808068325404) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 16576446476) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711753881) (lf 130853695766576) (lf 16711753881) (lf 16711753881)) (lf 3178761)) (node (node (lf 122606218076303) (lf 8265042151815214858270) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 1071965570347876403) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 16376438948) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 783718703803252776) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113757855876) (lf 8855446056262632734764) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 17180917772) (lf 70922862469153) (lf 70922862469153)) (lf 9224480056518695862450)) (node (node (lf 86321931657363) (lf 6198817661073102192664) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 8855464086054305038408) (lf 97318524477583) (lf 97318524477583)) (node (lf 1974473) (lf 8781650062872800903194) (lf 1974473) (lf 1974473)) (lf 9445881521099733975230)) (node (node (lf 102265185861787) (lf 8264925057125391384604) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916265447589) (lf 16577052686) (lf 103916265447589) (lf 103916265447589)) (node (lf 1567305452923551772) (lf 8781650087062056714310) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3326223)) (node (node (lf 53330676293663) (lf 7084360464600666636328) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860077) (lf 9126903816) (lf 68723570860077) (lf 68723570860077)) (lf 7584145481) (lf 3195229)))) (node (node (node (node (lf 548871) (lf 3408249) (lf 548871) (lf 548871)) (node (lf 106113677893777) (lf 8855401018067335692328) (lf 106113677893777) (lf 106113677893777)) (node (lf 103916399599773) (lf 693635708220506124) (lf 103916399599773) (lf 103916399599773)) (lf 1957999)) (node (node (lf 9887652997285959254020) (lf 1080959577745129518) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26940786647049) (lf 7379562419573154644020) (lf 26940786647049) (lf 26940786647049)) (node (lf 7121298999747529801888) (lf 130851414065166) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 991351)) (node (node (lf 2080579607) (lf 8264952076524132401176) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 9371981940512506298464) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135043605) (lf 108862389141536) (lf 64327135043605) (lf 64327135043605)) (lf 70926621089889)) (node (node (lf 4093878293) (lf 9371846795140289593372) (lf 4093878293) (lf 4093878293)) (node (lf 1466535) (lf 1071944679626792992) (lf 1466535) (lf 1466535)) (lf 1843297) (lf 3244337))) (node (node (node (lf 2483134469) (lf 1144024264971190283) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9150666016837537234984) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 999883785980035084) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1974385)) (node (node (lf 97316511015049) (lf 1008916277358231624) (lf 97316511015049) (lf 97316511015049)) (node (lf 828755251310133384) (lf 9371846814931498893376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98530627489893313900199942) (lf 9445471637450629873684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17114833147)) (node (node (lf 10330320810210796666888) (lf 9298239960631389061144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97318390276241) (lf 135805658841139) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150809) (lf 108862657576996) (lf 14430150809) (lf 14430150809)) (lf 9482770506747171569856)) (node (node (lf 52228882915343) (lf 6420223629252828135454) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526453) (lf 108863664209988) (lf 12953526453) (lf 12953526453)) (lf 6913024035) (lf 3522875))) (node (node (node (lf 4764917767) (lf 1035913685866692636) (lf 4764917767) (lf 4764917767)) (node (lf 125905692598437) (lf 7084387488397454164012) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 1071953475719790604) (lf 12819325087) (lf 12819325087)) (lf 2007251)) (node (node (lf 10403111059) (lf 1117019161089736806) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 9298276011418640646208) (lf 12684992677) (lf 12684992677)) (node (lf 13490512009) (lf 140747421515796) (lf 13490512009) (lf 13490512009)) (lf 2089087)) (node (node (lf 10805780617) (lf 8412471988117571960860) (lf 10805780617) (lf 10805780617)) (node (lf 417827) (lf 974860) (lf 417827) (lf 417827)) (node (lf 1117010369560772760) (lf 108864268189756) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3326217)) (node (node (lf 7010483411371519295630) (lf 9150593953745941037086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107355) (lf 1071978764487606323) (lf 12685107355) (lf 12685107355)) (lf 127008828350631) (lf 3211591))) (node (node (node (lf 79791760605869319544422404) (lf 1026913083681701928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6912532515) (lf 9371981911925203976236) (lf 6912532515) (lf 6912532515)) (node (lf 96718788228421268288176160) (lf 6051225688587089690638) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 8121131061)) (node (node (lf 117110136283283) (lf 8264852997332330070040) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403519221903) (lf 9150620998433449492552) (lf 131403519221903) (lf 131403519221903)) (node (lf 1974417) (lf 8191093047033168429088) (lf 1974417) (lf 1974417)) (lf 70927023841401)) (node (node (lf 18143888236565) (lf 7379508363183486566428) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702859460757) (lf 999897533499818004) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826911) (lf 140752387571806) (lf 1826911) (lf 1826911)) (lf 3408153)) (node (node (lf 53330676293657) (lf 9297996775047603634216) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221912093) (lf 81372987424776) (lf 35738221912093) (lf 35738221912093)) (lf 6912811049) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 9150593959243499175976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557138589) (lf 846758097832804364) (lf 106115557138589) (lf 106115557138589)) (lf 69826438291503)) (node (node (lf 9961593105863866925062) (lf 1008905282241953844) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825606697) (lf 8855446060660679245876) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933327044768) (lf 7305604288900155785236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2040055)) (node (node (lf 10671562903) (lf 8855301930079440338968) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 9298276029010826690656) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 130852622024736) (lf 1761367) (lf 1761367)) (lf 116061638510497148122693696)) (node (node (lf 103914386186389) (lf 9298167905236374257692) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023615) (lf 11006271524) (lf 2023615) (lf 2023615)) (lf 8657838113) (lf 3391797))) (node (node (node (lf 4630814725) (lf 774702708455473176) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 9372062974519473537064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 87965493886988) (lf 4362592315) (lf 4362592315)) (lf 8657969201)) (node (node (lf 11879456911) (lf 1117002668415320136) (lf 11879456911) (lf 11879456911)) (node (lf 102266259734690) (lf 8855401031261475225664) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023060679) (lf 846758098370002964) (lf 127008023060679) (lf 127008023060679)) (lf 2072701)) (node (node (lf 10330428900450345582600) (lf 6198817663272125448220) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030833297) (lf 9127223304) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101239497) (lf 140748495257636) (lf 15101239497) (lf 15101239497)) (lf 3162371)) (node (node (lf 122606352326811) (lf 8855193846986918133790) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 1466436) (lf 12953526441) (lf 12953526441)) (lf 1876069) (lf 3375425))) (node (node (node (lf 13355786375) (lf 1144000076923781148) (lf 13355786375) (lf 13355786375)) (node (lf 125906229502117) (lf 8855301941074556616748) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 122052099473420) (lf 17114325151) (lf 17114325151)) (lf 2023635)) (node (node (lf 29139004497941) (lf 1135043455203901560) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189316623) (lf 9371900862525073948744) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175328519692063621130) (lf 9445471640749164757018) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 141304358985951)) (node (node (lf 1269787) (lf 9297915703657241051164) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 140754065293324) (lf 1466531) (lf 1466531)) (node (lf 1007707) (lf 999907975236206660) (lf 1007707) (lf 1007707)) (lf 3260685)) (node (node (lf 8191210140627843072142) (lf 8412490009113151242280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16845856923) (lf 15972884590) (lf 16845856923) (lf 16845856923)) (lf 1108012517094375590) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 1144006673993547816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766215) (lf 7379562416274619760686) (lf 11342766215) (lf 11342766215)) (node (lf 106115691323553) (lf 6493974567954688507918) (lf 106115691323553) (lf 106115691323553)) (lf 7852564533)) (node (node (lf 99516071190661) (lf 8264898033328603856920) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 9372026963314640552008) (lf 16040583343) (lf 16040583343)) (node (lf 16175079569) (lf 792721499911225376) (lf 16175079569) (lf 16175079569)) (lf 70927023808625)) (node (node (lf 33537051025429) (lf 8265006121918684200988) (lf 33537051025429) (lf 33537051025429)) (node (lf 9002857885867424759956) (lf 1071955127537877012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 105785658228184424664186958) (lf 3195163)) (node (node (lf 10625756967207516225560) (lf 9150449844055423057960) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570810909) (lf 8781370829800298774536) (lf 68723570810909) (lf 68723570810909)) (lf 8121000009) (lf 3342687)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 8855464068462118993960) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 9932275724) (lf 139101174472861) (lf 139101174472861)) (lf 140203907735783)) (node (node (lf 96216999387271) (lf 1135009370343440442) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318121824393) (lf 9371846811632964010042) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042054213) (lf 720657308803399700) (lf 55531042054213) (lf 55531042054213)) (lf 2039929)) (node (node (lf 14429642899) (lf 8855337958876459368472) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 9150621013826612281444) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134471) (lf 8191147092427720228900) (lf 14430134471) (lf 14430134471)) (lf 141304358969585)) (node (node (lf 103364630364308) (lf 9150611967044938924060) (lf 103364630364308) (lf 103364630364308)) (node (lf 4362543157) (lf 11811577904) (lf 4362543157) (lf 4362543157)) (lf 17248821471) (lf 3359031))) (node (node (node (lf 1105927) (lf 1080947483117223960) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 7379481350381815316524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341807) (lf 792723697592205324) (lf 4228341807) (lf 4228341807)) (lf 140753663541424)) (node (node (lf 11879587985) (lf 1035951069262037088) (lf 11879587985) (lf 11879587985)) (node (lf 12483674274) (lf 9150593972437638709312) (lf 12483674274) (lf 12483674274)) (node (lf 126458200121478) (lf 1071938082557165588) (lf 126458200121478) (lf 126458200121478)) (lf 141304224768189)) (node (node (lf 10268893321) (lf 8855148809891132719132) (lf 10268893321) (lf 10268893321)) (node (lf 7084346957107568115856) (lf 1071931485487259656) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711852185) (lf 999895880608284720) (lf 16711852185) (lf 16711852185)) (lf 3449251)) (node (node (lf 122606352326799) (lf 8264952079822667284510) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711622825) (lf 130853897093188) (lf 16711622825) (lf 16711622825)) (lf 134155788370084) (lf 3547567))) (node (node (node (lf 13355901063) (lf 1008893187614048286) (lf 13355901063) (lf 13355901063)) (node (lf 8412526040113757855906) (lf 8855337969871575646252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 13288128524) (lf 35738221944865) (lf 35738221944865)) (lf 2056371)) (node (node (lf 83418980732527781374738436) (lf 6198808653873847435288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 9150593976835685220424) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1153006175592677402) (lf 7449862223) (lf 7449862223)) (lf 140204578824415)) (node (node (lf 85232590957988797898440714) (lf 8855211860285916020764) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93089501971846011145191444) (lf 999897533097164814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8389402709) (lf 1071978764487606340) (lf 8389402709) (lf 8389402709)) (lf 3211535)) (node (node (lf 35736342749213) (lf 7379481348182792060968) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026797) (lf 738665108095467528) (lf 35738222026797) (lf 35738222026797)) (lf 8121016421) (lf 3408215))) (node (node (node (lf 7379454317793767399558) (lf 1035922481959714860) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745419399) (lf 8855337970971087274030) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 87970459942926) (lf 141300197728441) (lf 141300197728441)) (lf 16712114389)) (node (node (lf 117110136283269) (lf 7084324427007554584600) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715618958) (lf 9298167936022699835476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 846764695439769632) (lf 14430134419) (lf 14430134419)) (lf 70927023743041)) (node (node (lf 4093878299) (lf 9150449837458353291292) (lf 4093878299) (lf 4093878299)) (node (lf 516119) (lf 1071955127940530202) (lf 516119) (lf 516119)) (lf 123710025162911) (lf 3211553)) (node (node (lf 106113677910173) (lf 8412616109902717845544) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714816837451367415836) (lf 891787497708224520) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8121098281) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 9371846801737359360040) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399665325) (lf 130851011411976) (lf 103916399665325) (lf 103916399665325)) (lf 13282196226605658472488)) (node (node (lf 1206980094170578948) (lf 864786795630952494) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26940786663433) (lf 9150593962542034059310) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197695665) (lf 9530015758) (lf 141300197695665) (lf 141300197695665)) (lf 16443547861)) (node (node (lf 7822230220957683957892) (lf 8855220865286147522584) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 8855464099248444571744) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433477) (lf 1071944679626932256) (lf 7852433477) (lf 7852433477)) (lf 70926889525345)) (node (node (lf 4093911069) (lf 8855337961075482624028) (lf 4093911069) (lf 4093911069)) (node (lf 1515671) (lf 1112511164489383968) (lf 1515671) (lf 1515671)) (lf 139653010940062) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 9150620980841263448104) (lf 1368227) (lf 1368227)) (node (lf 7084401006900703232156) (lf 846761396367736844) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 131957436235950)) (node (node (lf 95668115996815) (lf 1116998270368809024) (lf 95668115996815) (lf 95668115996815)) (node (lf 6789194545579406164104) (lf 8855337980866691924032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (lf 1153058410315284664)) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 9372063014101892137072) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101255893) (lf 11006410788) (lf 15101255893) (lf 15101255893)) (lf 141303956250817)) (node (node (lf 52229017165847) (lf 9298275991627431346204) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120705081) (lf 16577429564) (lf 8120705081) (lf 8120705081)) (lf 17248821409) (lf 3359035))) (node (node (node (lf 1543626759) (lf 900805697045331996) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436579) (lf 7084360466799689891884) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575583) (lf 891809487940616204) (lf 12953575583) (lf 12953575583)) (lf 2023669)) (node (node (lf 10134659219) (lf 1035953268285292644) (lf 10134659219) (lf 10134659219)) (node (lf 33538124849165) (lf 9150666030031676768320) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899512329) (lf 122055723565076) (lf 4899512329) (lf 4899512329)) (lf 140754468946108)) (node (node (lf 10268876937) (lf 7379454319987958022172) (lf 10268876937) (lf 10268876937)) (node (lf 1466419) (lf 122057803939852) (lf 1466419) (lf 1466419)) (node (lf 1117015867253227720) (lf 140749300564016) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3211529)) (node (node (lf 122608365592731) (lf 8855337962174994251806) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178124558541550665754) (lf 1153030364848906310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1892455) (lf 3293509))) (node (node (node (lf 9740061028098481635332) (lf 864783497096069160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1368103) (lf 8486529189186280128556) (lf 1368103) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 5682263785514463297550) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8389599349)) (node (node (lf 99516071190675) (lf 6641539518842936737816) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 9150611991234194735176) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646737) (lf 130852219371546) (lf 1646737) (lf 1646737)) (lf 9445881518900173848766)) (node (node (lf 102265051635858) (lf 8855220867485170778140) (lf 102265051635858) (lf 102265051635858)) (node (lf 103916265447573) (lf 1071955127135223822) (lf 103916265447573) (lf 103916265447573)) (node (lf 1567320846489042972) (lf 130855172161606) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3227925)) (node (node (lf 35736342732825) (lf 9297969753449839362088) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221977645) (lf 5460875831733246869512) (lf 35738221977645) (lf 35738221977645)) (lf 7584145449) (lf 3277149)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 8412724196293774934056) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021037) (lf 720657306387382284) (lf 139100906021037) (lf 139100906021037)) (lf 62129856929839)) (node (node (lf 1171471) (lf 837768496401563700) (lf 1171471) (lf 1171471)) (node (lf 3288670245) (lf 8412580087702768582708) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933595545776) (lf 140747018862606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1040503)) (node (node (lf 5838675991) (lf 8855247886883911794712) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446957) (lf 9150666047623862812768) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916693) (lf 8781541979780278698016) (lf 14295916693) (lf 14295916693)) (lf 70926621089857)) (node (node (lf 4093878285) (lf 9298113862040845713436) (lf 4093878285) (lf 4093878285)) (node (lf 1466519) (lf 1071955128343183392) (lf 1466519) (lf 1466519)) (lf 8657838175) (lf 3260721))) (node (node (node (lf 4630618117) (lf 1144024264971190339) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 9298239969427482083368) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 10334978060) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8657969263)) (node (node (lf 9731956873) (lf 1026930675867746376) (lf 9731956873) (lf 9731956873)) (node (lf 828759099802173576) (lf 8855392024062220468288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217785703672605851654) (lf 792714902841458708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980598971)) (node (node (lf 10330428900450345598996) (lf 9372026936926361485336) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 135798812934152) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950551) (lf 8781541981979301953572) (lf 16711950551) (lf 16711950551)) (lf 9482770506746634698944)) (node (node (lf 88521357615255) (lf 7084306415907579953182) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622761) (lf 122057803939908) (lf 12416622761) (lf 12416622761)) (lf 15504023779) (lf 3277117))) (node (node (node (lf 9597689991) (lf 1080949682140479516) (lf 9597689991) (lf 9597689991)) (node (lf 125906229469349) (lf 9297996777246626889772) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325179) (lf 103358656905228) (lf 17114325179) (lf 17114325179)) (lf 2007219)) (node (node (lf 14161240211) (lf 1117024658647875696) (lf 14161240211) (lf 14161240211)) (node (lf 103915728511141) (lf 9372062987713613070400) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646729) (lf 6936696432321592819738) (lf 1646729) (lf 1646729)) (lf 70927023726687)) (node (node (lf 12416458905) (lf 8486258964412544385052) (lf 12416458905) (lf 12416458905)) (node (lf 417811) (lf 2023436) (lf 417811) (lf 417811)) (node (lf 1117015867253129368) (lf 122058407919676) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3178765)) (node (node (lf 8191075032088930599054) (lf 6420241649148895789096) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16845873339) (lf 1071978769118249054) (lf 16845873339) (lf 16845873339)) (lf 131407143297191) (lf 3227975))) (node (node (node (lf 9740205152083657170950) (lf 1080956279210246184) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 6912598055) (lf 9150666019036560490540) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268019740704) (lf 6936669404126758780942) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8389566565)) (node (node (lf 86321931657349) (lf 8855148807692109463576) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745419407) (lf 9371981927318366765128) (lf 11745419407) (lf 11745419407)) (node (lf 16175079625) (lf 90170691190816) (lf 16175079625) (lf 16175079625)) (lf 70927023841393)) (node (node (lf 18143888236557) (lf 8855247889082935050268) (lf 18143888236557) (lf 18143888236557)) (node (lf 134702322458773) (lf 12013699092) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825498701911) (lf 140753461313646) (lf 69825498701911) (lf 69825498701911)) (lf 3424537)) (node (node (lf 10625612834976808796184) (lf 7379562412976084877352) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311917) (lf 84671522357256) (lf 68723839311917) (lf 68723839311917)) (lf 8121098341) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 9298167911833444024360) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472885) (lf 81368424022028) (lf 139101174472885) (lf 139101174472885)) (lf 110621361578709332567834702)) (node (node (lf 9961593105864873598986) (lf 1035926880006225972) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288670217) (lf 9298185932829023305780) (lf 3288670217) (lf 3288670217)) (node (lf 9445602263833815416992) (lf 84672327663636) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2089207)) (node (node (lf 10268893319) (lf 9298023787849274884120) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 9372063005305799114848) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248672278) (lf 140748226822176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 116061638510494949099438144)) (node (node (lf 103914654638229) (lf 9371954881531346681884) (lf 103914654638229) (lf 103914654638229)) (node (lf 1368215) (lf 12013830180) (lf 1368215) (lf 1368215)) (lf 1843423) (lf 3424565))) (node (node (node (lf 10000343173) (lf 810731505474502680) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 9372080988917983051816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 10737680396) (lf 4362592303) (lf 4362592303)) (lf 17248952559)) (node (node (lf 97317584773257) (lf 1135017066924834888) (lf 97317584773257) (lf 97317584773257)) (node (lf 11678351522) (lf 8412724209487914467392) (lf 11678351522) (lf 11678351522)) (node (lf 126458200129735) (lf 103364025614356) (lf 126458200129735) (lf 126458200129735)) (lf 8658067579)) (node (node (lf 88520954929301) (lf 7084261378811794538524) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751733905) (lf 12013600776) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711950549) (lf 846773491532791856) (lf 16711950549) (lf 16711950549)) (lf 3227907)) (node (node (lf 88521357582479) (lf 7379472335485979164702) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 974916) (lf 12953526425) (lf 12953526425)) (lf 6778806341) (lf 3408193))) (node (node (node (lf 10134610055) (lf 756691608480841758) (lf 10134610055) (lf 10134610055)) (node (lf 125905692565637) (lf 9298023798844391161900) (lf 125905692565637) (lf 125905692565637)) (node (lf 9371810785588751483038) (lf 557068) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2023603)) (node (node (lf 46731190542357) (lf 1144050654458658936) (lf 46731190542357) (lf 46731190542357)) (node (lf 61027123601455) (lf 9371909869724328706120) (lf 61027123601455) (lf 61027123601455)) (node (lf 6375989319) (lf 96767358402586) (lf 6375989319) (lf 6375989319)) (lf 141304358887647)) (node (node (lf 32437673631771) (lf 6420241642551826022428) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466515) (lf 806232303759261710) (lf 1466515) (lf 1466515)) (node (lf 745499) (lf 13288128580) (lf 745499) (lf 745499)) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 8486276985408123666472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 16577839214) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108016365720617126) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 864785696119324716) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503532199) (lf 8265042160611307880494) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 6936696425724523053070) (lf 141300197744817) (lf 141300197744817)) (lf 7852433461)) (node (node (lf 117110136316053) (lf 8412471985918548705304) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 9298276015816687157320) (lf 16040452239) (lf 16040452239)) (node (lf 131956429357200) (lf 8191147090228696973344) (lf 131956429357200) (lf 131956429357200)) (lf 70927023808609)) (node (node (lf 1946378261) (lf 8412580074508629049372) (lf 1946378261) (lf 1946378261)) (node (lf 9002839869819446395028) (lf 1153057304226037780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 105784551419033653416149022) (lf 3277083)) (node (node (lf 10625756967207516209176) (lf 9298023796645367906344) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570745373) (lf 90169080578056) (lf 68723570745373) (lf 68723570745373)) (lf 8120999977) (lf 3514795)))) (node (node (node (node (lf 89070240841860) (lf 3441021) (lf 89070240841860) (lf 89070240841860)) (node (lf 10699552943005363372067) (lf 9150611973642008690728) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 103915996946589) (lf 1153002877057400844) (lf 103915996946589) (lf 103915996946589)) (lf 132507192058031)) (node (node (lf 96217938927759) (lf 900825488254632000) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716705222821) (lf 7822320312737077985344) (lf 101716705222821) (lf 101716705222821)) (node (lf 11953868501719538221060) (lf 8191075026037589147668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13872528070710259515448)) (node (node (lf 10671546503) (lf 9371846792941266337816) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849709) (lf 9150666049822886068324) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038151) (lf 96768029491236) (lf 14967038151) (lf 14967038151)) (lf 141304358969537)) (node (node (lf 103364831715476) (lf 9150620974244193681436) (lf 103364831715476) (lf 103364831715476)) (node (lf 3825639449) (lf 12013928496) (lf 3825639449) (lf 3825639449)) (lf 15101321377) (lf 3408183))) (node (node (node (lf 1006706695) (lf 1116976280136253464) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608580) (lf 8264925065921484406828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341791) (lf 999889283538255884) (lf 4228341791) (lf 4228341791)) (lf 1007733)) (node (node (lf 792721505079378056) (lf 1080987065535823968) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1417261) (lf 9298167925027583557696) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1153002877057794068) (lf 1646665) (lf 1646665)) (lf 141304224719037)) (node (node (lf 88520954912905) (lf 9297870667660967264284) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 1071955126732570632) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711950537) (lf 11811717168) (lf 16711950537) (lf 16711950537)) (lf 3514795)) (node (node (lf 122608365609119) (lf 7379562407478526738462) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622809) (lf 999907980940656710) (lf 16711622809) (lf 16711622809)) (lf 15369781412) (lf 3178821))) (node (node (node (lf 13356032135) (lf 1026907586123563038) (lf 13356032135) (lf 13356032135)) (node (lf 8412490009117514285188) (lf 9298059827641410191404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 1153030364848504844) (lf 70922862567473) (lf 70922862567473)) (lf 1859795)) (node (node (lf 83418980840616371656237074) (lf 7084252369413516525592) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12819243183) (lf 9298167929425630068808) (lf 12819243183) (lf 12819243183)) (node (lf 6375989263) (lf 108861986488346) (lf 6375989263) (lf 6375989263)) (lf 140203773386943)) (node (node (lf 102815008792731) (lf 9371720694350722990108) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568025198314593337380) (lf 9529876494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510256157) (lf 15972810820) (lf 6510256157) (lf 6510256157)) (lf 3244303)) (node (node (lf 53328528793629) (lf 8264925063722461151272) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 792708304429219848) (lf 68723839311931) (lf 68723839311931)) (lf 6913040457) (lf 3424599))) (node (node (node (lf 7379454317793767399556) (lf 1080958478233501740) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503581351) (lf 9150485876150976970798) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 8781370833098833657870) (lf 106115557105825) (lf 106115557105825)) (lf 16712114357)) (node (node (lf 6641530511650192507012) (lf 7379472332187444281368) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 9371954912317672259668) (lf 1450033) (lf 1450033)) (node (lf 117661972979858) (lf 103364830920736) (lf 117661972979858) (lf 117661972979858)) (lf 70927023611969)) (node (node (lf 18143888187405) (lf 9298023790048298139676) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 1112519960179884058) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202833862815) (lf 3277089)) (node (node (lf 123705863954589) (lf 8486403086197690269736) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187765) (lf 9127362568) (lf 106115557187765) (lf 106115557187765)) (lf 7583899689) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 88521223381137) (lf 8265096200508301541416) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665309) (lf 140746616209416) (lf 103916399665309) (lf 103916399665309)) (lf 7449960547)) (node (node (lf 1206988890263601156) (lf 900815592649981998) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288670247) (lf 9371954891426951331886) (lf 3288670247) (lf 3288670247)) (node (lf 141300197695649) (lf 108861181181966) (lf 141300197695649) (lf 141300197695649)) (lf 16443547829)) (node (node (lf 7822230220957885309060) (lf 9150368770466037219352) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446959) (lf 9298185957018279116896) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 1153009474127560736) (lf 5704818709) (lf 5704818709)) (lf 70926889525313)) (node (node (lf 33537050976269) (lf 9150485866255372320796) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023609) (lf 12013797408) (lf 2023609) (lf 2023609)) (lf 1144037465621446814) (lf 3178801))) (node (node (node (lf 4630585349) (lf 3178881) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 9298194933431208296488) (lf 15235080355) (lf 15235080355)) (node (lf 9298023808194401697964) (lf 84666958954508) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 139654084812974)) (node (node (lf 95668115988614) (lf 1135012668878323776) (lf 95668115988614) (lf 95668115988614)) (node (lf 828759099802173604) (lf 9150485886046581620800) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 56630687899719) (lf 738671707312914452) (lf 56630687899719) (lf 56630687899719)) (lf 8389615723)) (node (node (lf 18143619768329) (lf 9150611964845915668504) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849681) (lf 9372081028500401651824) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430150857) (lf 1153011673150816292) (lf 14430150857) (lf 14430150857)) (lf 141303956119745)) (node (node (lf 52229017165839) (lf 9372062967922403770396) (lf 52229017165839) (lf 52229017165839)) (node (lf 3825541145) (lf 1071960072789655603) (lf 3825541145) (lf 3825541145)) (lf 17248821409) (lf 3391803))) (node (node (node (lf 2617368583) (lf 1008892088102420508) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 8855247897879028072492) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 999895880608120844) (lf 17114341567) (lf 17114341567)) (lf 2056437)) (node (node (lf 10403094675) (lf 1117018061578109028) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 9298239982621621616704) (lf 11879686309) (lf 11879686309)) (node (lf 1646791) (lf 8781650059574266019860) (lf 1646791) (lf 1646791)) (lf 139105000128700)) (node (node (lf 12416393365) (lf 7822176177757792567324) (lf 12416393365) (lf 12416393365)) (node (lf 434227) (lf 417804) (lf 434227) (lf 434227)) (node (lf 1008923978503880856) (lf 891816085010546748) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3227913)) (node (node (lf 122606218043535) (lf 9371846796239801221150) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819341499) (lf 14899634270) (lf 12819341499) (lf 12819341499)) (lf 7449927751) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 900812294115098664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154452519) (lf 9150611975841031946284) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 6936642382528994508814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8121131109)) (node (node (lf 99516339626131) (lf 7084261376612771282968) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015240155279) (lf 9371972920119112007752) (lf 105015240155279) (lf 105015240155279)) (node (lf 1974497) (lf 140747824168986) (lf 1974497) (lf 1974497)) (lf 9408965512754617893054)) (node (node (lf 102265185853586) (lf 9150368772665060474908) (lf 102265185853586) (lf 102265185853586)) (node (lf 101716973625493) (lf 1153019920428040206) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567320846086340636) (lf 140750776959046) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3277077)) (node (node (lf 53328528777241) (lf 7084387486198430908456) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 78074452492296) (lf 35738221977629) (lf 35738221977629)) (lf 8121016393) (lf 3342685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7084274890716363292816) (lf 8486511172588747358248) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021021) (lf 738671705165299724) (lf 139100906021021) (lf 139100906021021)) (lf 69826572574823)) (node (node (lf 9961448981879698046982) (lf 864790094165835828) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2751766537) (lf 8855337974269622157364) (lf 2751766537) (lf 2751766537)) (node (lf 9445602264933595545760) (lf 5903651739295679725588) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 974951)) (node (node (lf 5838725143) (lf 7379562404179991855128) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446953) (lf 9298240000213807661152) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416725) (lf 122056528871456) (lf 16443416725) (lf 16443416725)) (lf 70926620958785)) (node (node (lf 88521223397525) (lf 8855446047466539712540) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564839) (lf 1112519960582537248) (lf 1564839) (lf 1564839)) (lf 6510338081) (lf 3309873))) (node (node (node (lf 2483200005) (lf 702645114417414168) (lf 2483200005) (lf 2483200005)) (node (lf 55528894308389) (lf 9372026945722454507560) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 792721498568917004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7584210993)) (node (node (lf 97317584773263) (lf 1035937875122503752) (lf 97317584773263) (lf 97317584773263)) (node (lf 828759099802157192) (lf 9298113881832055013440) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 98531217821732469624815622) (lf 96766955749396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114816699)) (node (node (lf 10330428896601853558792) (lf 9298275989428408090648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766673) (lf 806222407751811080) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101255833) (lf 122056797306916) (lf 15101255833) (lf 15101255833)) (lf 9482770504547611443392)) (node (node (lf 88521357615247) (lf 7379454321087469649950) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416622745) (lf 135804584968260) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 3309885))) (node (node (node (lf 10134560903) (lf 1116978479159509020) (lf 10134560903) (lf 10134560903)) (node (lf 125905424130181) (lf 7379562415175108132908) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 12616957964) (lf 12819226783) (lf 12819226783)) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 1135039057157390448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103365905588388) (lf 9372081002112122585152) (lf 103365905588388) (lf 103365905588388)) (node (lf 745551) (lf 87971265249306) (lf 745551) (lf 745551)) (lf 115457138711701987074490430)) (node (node (lf 12416393353) (lf 8855193845887406506012) (lf 12416393353) (lf 12416393353)) (node (lf 1482931) (lf 130849266098188) (lf 1482931) (lf 1482931)) (node (lf 1117015867118911640) (lf 130854501072956) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3195149)) (node (node (lf 8191210140627843104918) (lf 7084324435803647606824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138001394393243) (lf 1153043562411065438) (lf 138001394393243) (lf 138001394393243)) (lf 1108016365720846534) (lf 3260743))) (node (node (node (lf 9740205152083657170948) (lf 1116985076229275688) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766243) (lf 8264952088618760306734) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228420168508112928) (lf 84671925010446) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 8389566549)) (node (node (lf 99516339658901) (lf 9150296712871999160344) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 9150666034429723279432) (lf 16040452263) (lf 16040452263)) (node (lf 15101141137) (lf 8781388857392947822624) (lf 15101141137) (lf 15101141137)) (lf 70927023841377)) (node (node (lf 2214830107) (lf 7822257242551085383708) (lf 2214830107) (lf 2214830107)) (node (lf 6936804533563976614036) (lf 9933086740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332690001951) (lf 3490073)) (node (node (lf 10625756950164884652056) (lf 8265006128515753967656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311901) (lf 6493974564656153624584) (lf 68723839311901) (lf 68723839311901)) (lf 7584129097) (lf 3277151)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 9371954888128416448552) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557073053) (lf 891794094777597964) (lf 106115557073053) (lf 106115557073053)) (lf 110620845065368920025317422)) (node (node (lf 81605370723245044522893318) (lf 1135006071808557108) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318121824421) (lf 7379562422871689527354) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 6493974571253223391252) (lf 565315) (lf 565315)) (lf 2023655)) (node (node (lf 14429659287) (lf 9371810764144247308312) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678120) (lf 9372081019704308629600) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12618104419007622332438) (lf 792723698934480932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304359002361)) (node (node (lf 87971467575444) (lf 8486529180390187106332) (lf 87971467575444) (lf 87971467575444)) (node (lf 2023591) (lf 11006828580) (lf 2023591) (lf 2023591)) (lf 17248821471) (lf 3506485))) (node (node (node (lf 11074084997) (lf 864774701003046936) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 6641611587432091074604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1071944679626637324) (lf 4362592287) (lf 4362592287)) (lf 16175194289)) (node (node (lf 10805715081) (lf 1144024266179592264) (lf 10805715081) (lf 10805715081)) (node (lf 12483674284) (lf 8486511185782886891584) (lf 12483674284) (lf 12483674284)) (node (lf 117661167575174) (lf 999880487445495828) (lf 117661167575174) (lf 117661167575174)) (lf 8658067517)) (node (node (lf 10268893333) (lf 7822131141761518780444) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607913) (lf 9127780360) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711852233) (lf 103365904662576) (lf 16711852233) (lf 16711852233)) (lf 3318163)) (node (node (lf 122606352326807) (lf 7084333437505344225310) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711688377) (lf 2023492) (lf 16711688377) (lf 16711688377)) (lf 6778560549) (lf 3440961))) (node (node (node (lf 11208351879) (lf 864777999537930270) (lf 11208351879) (lf 11208351879)) (node (lf 125906229436549) (lf 8412616112101741101100) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 130849266237452) (lf 1581121) (lf 1581121)) (lf 2056419)) (node (node (lf 46732801155093) (lf 1144052853481914492) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026184060943) (lf 8486511190180933402696) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 103364428267546) (lf 7449731143) (lf 7449731143)) (lf 141304358887615)) (node (node (lf 85232590831888008332066826) (lf 7379472334386467536924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 1112477078420455438) (lf 1482805) (lf 1482805)) (node (lf 8255168603) (lf 1071965570347876420) (lf 8255168603) (lf 8255168603)) (lf 3326221)) (node (node (lf 1318945) (lf 8855211866882985787432) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 17181335680) (lf 1548349) (lf 1548349)) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 7379454313395251101828) (lf 900814493138354220) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419427) (lf 8412616113201252728878) (lf 11745419427) (lf 11745419427)) (node (lf 141300197744801) (lf 720654010268516366) (lf 141300197744801) (lf 141300197744801)) (lf 16980582645)) (node (node (lf 117108525670533) (lf 9150341748868272947224) (lf 117108525670533) (lf 117108525670533)) (node (lf 131403384938639) (lf 9372062992111659581512) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 96767761055776) (lf 5839167571) (lf 5839167571)) (lf 70927023808577)) (node (node (lf 33537051025421) (lf 8486367050803601473564) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 12013748250) (lf 516153) (lf 516153)) (lf 105785658228184424664121374) (lf 3326235)) (node (node (lf 88521357631641) (lf 9371810772940340330536) (lf 88521357631641) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 96766150443016) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6778593321) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 9298185926231953539112) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 720660604922314764) (lf 139100905971885) (lf 139100905971885)) (lf 140203907735727)) (node (node (lf 96217938911367) (lf 1008911879311720512) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318121808009) (lf 8265042170506912530496) (lf 97318121808009) (lf 97318121808009)) (node (lf 11953940559313576148996) (lf 87970862596116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17249018101)) (node (node (lf 14429708439) (lf 8855446045267516456984) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 9150666050922397696102) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 8781442902787499622436) (lf 14967038103) (lf 14967038103)) (lf 141304224751857)) (node (node (lf 1302559) (lf 9150666010240467468316) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 11812134960) (lf 8120639541) (lf 8120639541)) (lf 141302345490593) (lf 3424567))) (node (node (node (lf 1543577607) (lf 756690508969213980) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552483) (lf 8855220876281263800364) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228243487) (lf 11006148620) (lf 4228243487) (lf 4228243487)) (lf 958547)) (node (node (lf 1204243) (lf 1117015862554853472) (lf 1204243) (lf 1204243)) (node (lf 33538393350181) (lf 9371954901322555981888) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 8191246162823429537812) (lf 4899528773) (lf 4899528773)) (lf 140754468946164)) (node (node (lf 101715631349909) (lf 6346436651858344083484) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827497320592) (lf 87968916439052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101141145) (lf 108863462883376) (lf 15101141145) (lf 15101141145)) (lf 3547567)) (node (node (lf 87421577519247) (lf 8265006123018195828766) (lf 87421577519247) (lf 87421577519247)) (node (lf 9150449853405299277976) (lf 13289021510) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 134155788370084) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 1080950781652107294) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526037914533249156) (lf 9371846803936382615596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 14898937868) (lf 70922862567457) (lf 70922862567457)) (lf 1859763)) (node (node (lf 83418980840616371454885892) (lf 8264843990133075312664) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702671) (lf 9371954905720602493000) (lf 11879702671) (lf 11879702671)) (node (lf 7449731087) (lf 8781541976481743814682) (lf 7449731087) (lf 7449731087)) (lf 9445881521099734106334)) (node (node (lf 837756402579759250) (lf 6641611578635998052380) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025198314593337364) (lf 12013649934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402653) (lf 17180917828) (lf 8389402653) (lf 8389402653)) (lf 3260687)) (node (node (lf 35736342749209) (lf 8855220874082240544808) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570860085) (lf 74771354189832) (lf 68723570860085) (lf 68723570860085)) (lf 6913040425) (lf 3490135))) (node (node (node (lf 106507) (lf 1116987275252531244) (lf 106507) (lf 106507)) (node (lf 15503515783) (lf 9371846805035894243374) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 90169483231246) (lf 141300197728433) (lf 141300197728433)) (lf 16980549861)) (node (node (lf 7822122132367603810436) (lf 8855211858086892765208) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 9298239993616737894484) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 891800691847757856) (lf 1744981) (lf 1744981)) (lf 70926889590897)) (node (node (lf 2214830101) (lf 9371810766343270563868) (lf 2214830101) (lf 2214830101)) (node (lf 1515699) (lf 1112492472791433248) (lf 1515699) (lf 1515699)) (lf 140202699579551) (lf 3457315)) (node (node (lf 88521357598865) (lf 8855337967672552390696) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187757) (lf 1071931485487398920) (lf 106115557187757) (lf 106115557187757)) (lf 8120770601) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p28010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2770c2e10569098e0218e4c84b7098c00a825a85ef015c17b80a29dbf06fc1cc4773902e1dca76ec01b02053b6e1d9848a9d93070c7644c25999a30c40b78c24999b060c0bc8ccc9db30a540364ed78e8a1d3e40b874e9dab165444f4ed389fe153a768c0211d4535f61a88d7c8fcb1f943fd87c29d9f11747624ecd8d6e2682765c3b304313b260b08ec7802e0282762c021052a021c6db83189ca700847294ec39462285437a8a349d8336dc18a4ebf85e20e6275ec6d705f2189a75dc3b51d32054275cc49110850f561a8844b07a905ee0c2817a983f0bd4053417b831a05ec60f4eb78cae174c3144eb59152227c37a88a49d67029430f85849d630d441ea4eaf85ea0ad2756c59315793aae1ab81029d53052c10b4ea784420ae2752c0111d3d3a8e14a8d9a9007200c3214ea18032097274fc01904b13a2617a8e889d3b22f42728ad88db71b6c3314e9b9d3613cc276889c9d37228c2778aa480df070c6e5406d80de00040364e998722122a735c03d1cd53a5e3a9877d03e93a5606f8765900e1d923b8c771102a1ef23eec80f0fb93a4e29385829d23088412f4e8f809a02b40504e8d85ea189a734c6d51cd11af60dd86bc9d17116c0f84e89857600640534e8784be0d9c1cc4e8584520aea35ec59f0d79052601b8149054201f2741c6490cae1b1a740c6351b8139fe09280649cfb088415949eb844209624f2c9eb07b2279273dc3b5091539e62c685649cef0d9c0814e7588ee085a739c13d00e939c627f81029cdf013405680a28f5b1fec3d64e6d8586316a3abc7b10ead1df63fd877c9c8f0aec72382b68fc7205c3f14e6b852a01a2734c5970b09399e17a8dd49ccb013405480a09cc7008404345898d321a542c44e618d321a542c04e5f839211440534e5d8442007272dc5b71a6139661c5865f0ba1395e34a86a31bd1395601385b7051e1fde3fb849e9ca702143a6874f102a205c3b8874502ae001c0344e5185d6028a727c35704bd393601080689c970f2c0b14e4982da38d40618e1c8eeb1fec3ba4e4784420b3a722c22105751af636a85848d771aec35e86629c870a346de46b18cc60f343584e418d46153271fc2cd067511de23b8487073138f61aa8353003938ee22b872a9c73028c30e88b09b77008414a8dba9c6f0bd4051478f8fe21e3a70cc02d1c3138d603f802902fa0212719c1b503720e626f2c695089a3792371c6950dc538c62068e2f8d5a1b02716c3bb055938ae1a780ef075e0dca3acc759102a1d0a714c14104311d1e403874681e303c40cb4e278b5a3722712c54d0a8e1c6c411c67b0d490f161a483c49043208c41046a58d260eec3524e238ab206ac0ab4e218722124a70fce17010d1efe40b87be9c3b055c70dcd870e993866042849d1c2f1d5c3d887c69c2b1f34403875c9c27051403a4795901e1e52648c0d706bd1e9641187a48e7705e464843c38f2a0f0c39d87a89c2309d42e94e0f821e13dc28b4e0d884606626f6cded06bd382e34986a49c13052c03a4ddf8d26377a703c51d0b05381633f86be9c0711142494e018d260eec6ef479988a2189239fc73f0f310d7e1a3835e9bff1a5435586de9bcf1a5c6f3480d8f6e203c40641d18f26202a0e6c1cd072207426fec175183d37ee3a788170ef537e633f85b91bef195c35f47b98e7e1ee26fac5ad0b7137ce6f081308edb203c3b64df181a204b26f7c6930cfa0ec43524ded9bd604b2400c76902591d063a088010c8537ae3c9876a9bd30e0c1c086e10cae17426f3c5ad0ba51e4e40d87929bcb1abc371479b8e821e6c1be4d93825a0df46c987689bc709f430e85d49bc31db440787b69bbf19dc3524c8f8306323a6eec65b07311dbe35586628e7b1cf43b74371869e0dc21bac34f06e9376e0a28078887710ec6ecc6a907870d241e147d990461f626ebc6ab0dc1375611082b48ecf1f0c364c7fb0ecd0dbe1a7836e8d8b1b2432386c49ba71a0436345c3886a11b41be8d930f6516f634b82790b5e174224ac5bd0c92170a248c495070212424f9c9f713de1bd44f94dd1957e2c443868b149b9f2b1459186f1164937360d98dcb818e05826e4c6850b7112161dc82ac88eb121423a83989b8f147425b47f78f8a180c39bc7370fed1f0640387c09b8b0ecc156838f0919370e1d983b9042d370636a8626855f09d42ea42a985520e0c1574dbf84fa16b42e84dbd80560b046ddc0871b730c4c6dbc74f102e1e226dac0a1014601dc03a811f089e0ee46bf4d9b8986366a6d9c6371b630b843124daf852a0c4a6d6c3ab091d36ae3a98da98ff61f926d3c025051e01a26d2c7c50f0b1fc43c24da3879206c40af4da18092367e16b80929b0700ac6c1808780fe021a6cec033051613046cdc04300d1024e04080929b3300cc14685b7046d365e16f80a29b2b0ed424947db8a2a190c3ed881b10051f2640a87c89b27208c3cd4d91853e01da6c7c12903dd363602480929b171d346c4c8150eb1361e40a87709b0b1dcc40b875a9b0708dc3c1c751100e1e0a1bdc37906f611a26c0c43306920f6c1e140ed89ee1452071c0e301da00726bfc69704ea0e626bec44d0d5e0f526bdc43703c611b26bccd79163e17c45124d798bb2177c5154d778bb217745774d7584ea17426b9c32b059d35c61cd83d908cd2a2618682ff151135be11f82490039) (ReplayFast.packedGroup 6 0x371a6cfc4df1b3d3ffe2838f691ffb1f947a84ffb85ae36347fcc75d0f463ada7fbc7a10fc11abe3e187c70d921d2c35780da9fe700c402184c11fe51abe0038066889b1abc22686e09feb00f40188ff39f623bfe77f8f689fe3112c0b24f6980623da27f7c05d0ba212d27e3c1a70b1e3f1a7f6c0430046130c7d88feb8e861f2475b4fe99ea23efc3b187e69fcf06847074d99858202143aa87851b3102ae02680aa8277053c09d83989fcb19fc2dd4fe387a20aea7f0c4db0f3d0b8e05082e301453f7e1d783729fbb3e640454fdb82ba0aea75fc2ed1d7d3f660e381c907310b8e22782e29ea3163c7a840ab8156365a7ebc7450e9e3872122c24500393f561c081ce9fa7068c2ac81569fa305f47bb8fb09cef051c73b4fcf80aa015c1cc4edf83823b7a797c55503423cbc0ab4fcd8032097a7e5c147026e0e627e4c03906e13f1e7df81ef1f8b1df43af4ddb806a376a7e1c05d07313efe26e8fbe9f83030c06d4fbf834e024227ec51909f93ef602484d9034205b47ddc0911b1602127dcc2211df93ede1478d9a9f6b00f40334fb39f3202127d8c12900cd385670a80909f5f0ad415c827108920bea7d6ce171e153eae36487529f530b040434fa79f2e36327d2c4dd03560252120c0c701fa090400e4fa38d5a0f527d0c1bb1cc93e7e0268e369f3b00b41608f9b8b6e021c7ccce17093d3e5e3ad8f958e9e021a7c9c0fd01fe1a241b846cf818605c43674f91895a3e3e16885c50c493e362f989509f170bd415d44d389a61faa7a2c4d71e893e261e981649f0f13746f44f85850601a27c1c4c51ef5041e2568e151b190406083801302013e061458e631eff3b5c7264f7d829a08627bdc021051e3d1c77f8e4c9ef306bc78c4f759eea3b427bbced7010936761608d9d1eeb3b5c7314f738312141c3ff4f718a0e036a7b7c4ff0a26151a7b6c4bf1ed716dc24f4f698a0e12727b3c7310e5e3d9635586e69ec7113435786e69ec3010c2608eb789ae3ada7afc62f1b753d762d685d09eb7028402a83989eb31acc2b34f5784520ae278fc4df1e3d003e24b80430982003c3e3849c9eab0a5426280691dfe12727a9c55502b53d462a885629e9f1f1c7a6c75701093d2e3a680849e9312ac7a4849c9e8b16dc25f8f449e931f243de4f478b6e131424f4f45893e171c3de87c909593d0e2248eb09e831f2c3a780849e7f0c7c15a4f3d8f921d0a796cf2d1e693cee02980749e731b542c04f3787aa35f44014f35818605d40ab41198732046408e801c9e6736240484f31855220fa797c7750ebe0242796c7711e153cae00b80749e53014c00e4f278a3a12d2792c4c109393c8e0a5807a9e431f842b14daf8f1e36ba78fc03d1b3d3c7617086269e3717bc2f880689e33063c6e54f178b32160a3d3c7a70f693c5631485870b8a3c4e28984989e23087c00e4f0f8aaa0562786c1890052022a3cec18f0f393c2e28384a29e0300e47804ef58aaa3bae061815a9d6f171c2564e598c2e39563fe87d09c9300dc14f80729c4711cc7754e1d8042021270cc13f0431383e01e8090827f04d409f83989bd300f40494db580b238da6bbc059014d1e7606380fe843b08743ce4d7185ae3632414c1ab0d9e206e0038090902f0a6c1518398902b0164050480f807a1d346c48092900f014c77a47f7892e1fda402c04d1b69200e3278eb68fff01fc70c47f5810639223f8c4c51ca91fa60148e1c8fbf1a4470746cf8106388a34ec6951bd1127624b849c8943125c25044a3892e128a24fc497093d1456348851481db1a44076468d8d161a7228bc6910a2d12c634686ce89331264258415b8106056a0acc08302b112a624c84a8895f126425744ad893212b23ddc5db1aed055e0418156812b020404a435b868e0d6a1aec34706b90d861a38360811f020404740978102025a048c081012112ae24c84aa8f6310cc6b8408580fe0212044c07f0111022e03f808a8f571eec3d5477f901e1dfa007c7b1001d1dde3d887768ec71ec43b144d3902e134a3c0c8170f011f5e3fa87de843b1ffc10e47d59036200a3d3c81b0f4d1f363f888288f5f1fc43d74735900e1cd23d1c8070f991e7e40a879e8e67205439947a1902a1fa2321c8050c85134e3eb84d28f3f1f54269437d8f460df23cec7a106f91dfe3cf837c8e731e741be421d8efe0872007c739001d1cd639a800e8e671ccc0074d8d89b202046c64e118d2e38426ebc6951bad378e34b8de29b7f1a5c6df42af8d2e0aba36fc6950dbd1b9e34a86e68dc31a5437046e58d2a1b92067c355019d0dce1a783728ba71a5c2e945d78d2e175a2e7c6970b9d35d634b8d748ba31a5c2e845d58d2e1752291c6990a45195632a8e589c031c7c7004f09815e1fee02c8d968ff31fe43f7c7fb0fdd387603f8171018638740454f07858e3752782c053027a00d4781c4cb00e93c061cc813f06ce03f277fc7bf0e893bf6163825c9df70af477cc3c105713bde2d9825c9deb00dc72e4ef385460a6c0d881ad07310b8e17183988ffb1fc43fe4ef1858e096a777c2c705be3752776c2eb0c493b8e09e8ee29dcf02d47734eeb89063b92774c0810e8a1d6c0338091024a067c1084ee5809e3b92773c211043201cc0de81b709063b9602883989dc703fc00b807280fb13fc03e474b8f621d2a03ec513024a151a03dc07b0022)) (q (ReplayFast.packedGroup 6 0x451c6ac8fbf0b221b340d387610ebe1ff43f785770af2134428986150b8a12d28a3c51d0b2a12d42c185811aea114c32b86e0a28b357426f80211492068466c819f1c9a1d0c6c48fbf1ab2422c0b3801b0565422e6af83cb211635242c2845f1d353fae02184c31fd6366a8a0c58d0c72357a732cc55031a052c2c591411ab215442c68d5f099a01ec27a82830c5618d46ae9143190a41ac0268e6519b201d40cf87e9806a1fa465c514385ae36e66dc8088a2830bf462a818d07ae052c7d09001190a355402484d901121d543a687af1b121f240488d8d1b3e067c1688d5d042e3c5472384570daa0f046af913f8d6e0fe20d6cbb3176e0af462a82c1058634946a480370442052c266807502920ae41e38ee48197032c0d68160a27b0614745513b86d2096289cc2cb1ba9087e14c821f04b144de0bc8156a26b1a6c6f786050c020a0c2d9825aa2670e7c1b0513188321b12897c1a7149144b602c85c9097144ae1e582b6a25313648904ea9816e168c7544f91809236243e48f910125449e2aa816f02ad44960c0808aa24700b424e50058aa21e846c4858f1f7e069c01d9004a2431f246c480490956024488fc51321453dee262803d1ef5447611083cb0571446e02184aca23305a404251178142085c02a805708ed44562d084f4a227060c7a6c5651e9a1f9a888c1250431443e05d84f4a21b1744885c65d0c921442884c1bb1029441e70d8084a07f425c0444379873a40fa099c10f01d904ae0998379025543be1cf868c9f87016c7e14fc98202031c33e83b11f9203fa876d0ef21d9441603883b92202440e1ca82aca20301c41dc8150a1ff20a43a650fd8386059a87dc4c517f143e626681450a9d43c626390f0a1ef010c2608066a1eb01043cd4edd80723b7413050f384420982748ce91059d43c628e8544a1df117c22e8cf6a1db33f42318d36a1d705b482f50e980b212da856c4d921593f360088fcc83a307441b04f4780663d1a873c0390206006c12f50e589b212aa871c1ab1c1d4386162808a8cd319a43464a558d021afa526c4530dc9292e63f85b71909014601b801900a2014c6f3825c949300f48168068948b43346244a439486295452483d91499290e5218a4b07be2912521c3dd07d2290a86fcd7d0c4d433e07a90ce82230454088801ca1bb3b9400e50db805a021a177c2ef05e60e6286cc7bd0939435e6428d5919b220a66c38d8909ba20a2824d03d2092085a86ac6990d2615225f0c03d00922f827d9c02d1f65434e08d801ca1a3088401b825e8fe3125c3f850cf8d120dd2866d0cd1a6e0b1468e50cd85860b0469042bf857e30fa865c03d011d4326227844b0575095612a8494a18f0c0c13385c2a167012426c8096a16342cc85850c5852a0a345fa50c38e7e207a860c02d1c3e127285fc6970d2a188a85ec03d00d142ee02d84b8a17300e407e50b7818a03f27aac0271ea942d65af8d8d177d406601c810101fe0d3c80c50b3a16642d42fe85ef143942d68598a2b0bee2c72859c5f90bfe17cc50d50b1a16242cc57185f515dd42ce2f885fb15c942c64ff8a010bda27ea857c0130022048a856c4d5191142ae6aa8d3d1da22ff2854c74d010d12ce29184b30a9d429e8008dc700b202f2799c03d1e661d32852cb0509d622e2851c19f0b05428602c8dc6a13f06542408212a13b206c0ab509b82f215540ab50998312419484bcdab0ac542563df8f68a127014c25b50918a5212da847c0490959423618a87890f0e1d3c6c480870002023a845c3d107a61b82833c18303de1dec3bc874f1b12419c0425089823a044c03a50878d5a40f2842c02d205d420e03a807704e204ea840cda90ad141fe3668576a0fb0ee4155507b8b3a052c266807b09ea0cdc10b81bd036e205a255c04909553b9e0cf81bd036e025c40b82d11dce07ec19d50799dea037c1ef85669e6b155479a50778b4a120410c47778eee1f9a83acd7d057541ce24e90718fca158a837c6cd132941b60d780a0a0d706bc7474143828641a61b280fca0cf00040485065805206240425063808612aa830c17920bf00b4042505d818e0f2c0b2505b9bde096282cc61d20af09f42e8505584e20a9a096c10d073a04b43b4876b0fb21e4c28a863f06bd414e00e8e3d04ee0e62828c10b03c204c2827c01100320982826c2f9209706e4052504988823ac2823c0590145411633783a307d23242821c053096e14bc03a4439887211a2820c43708d110862108e2aa07f035c096503d82ba0f5281dd03b140227f42ed89faa07740ec2fa85e915c140ee57585df15c9203638183a50d1a203423450398d561b8a73cc5511cf140de00080849eff021c0048f7e8c07171c30187370fa140d622986e69fe33fc46e55033815e06ec10b4fb180463ec2818c021205f060c0424139829a04e41cc502d9e661d0a6e6c18f1b9940ae39a8750a05306ec050502789120862812c0431fa300847e8502383761612810cd890f0d407e26e81a7012940766c4900ca037005c03c4e4f8b66393a803c687200d40660628398a02f1ab47584da5824a040a11bcda5046d405600e80e704c1404e3a58068a023071c050500f800e0192806c04909b20242805c521096d40262c781f0a00f094c1b850058aea144c25b500385ae02527fecffd0939201602984b9100a12da800c0530996) (ReplayFast.packedGroup 6 0x417466c85551df20aea82ec19320b9444606883d700422ed45d8801b043600546c1823306ae0e6c339835f0f2243d40328125222203f42aa819319b143d601f90f4a223049407e810302d2065427f8d0303d640fa77cc457057a00841e083cb080a102c66c817902b2056c0cf800700ca04940ef81011a0613fc109858b207d39fe62a80511da234f26fcd13719b115e662a90e300a234f4030862b0af2349414582c11b7a0c646fc905d19b205e4154893e9bf300847d487510e8e1d346c3828b02d2064c0ca8cd91a06155439183c102b2056c0ef900e8e470b4415b457998aa01440108061007208843918169032606540428cd91a061d343a88d870e8e42ac77c855502b615e405f8c8500b20072391c03904420da412c828304c23154010905d19b205e42aa80850e9a1d446c387470e460f040ad80bf000e39fc07e4723884a10b43918df8a1c7014469e8c5500421e243a790e3010e021415e82c302f2352488e8cd8a1c71e243a780511a7a31540108fa91a49434629085cd0731422e707819f1c9521ee43d82baa0f713748715067a0420c4a816c4df0c6a35726c7c17f1b1d3fb622e913e9f6f0e541524f77897a098c72c4f3d99723cd466c4f2389da21a2402c0ad10093bce15e8dd4900b01640288bb3176e411c40a844f099612dc25c88050a42146c30e827d006a0e6409d807b1aea0eec31d86490b4214442a74b0b816a3c8a56bc3d105652ade0248eb68c2b0bac8234601828a01ea193d02d00cd07f60d78cd880a3139c300805117fa18dc6ae86391abe07f455b83271aaa130c26b85c700862c2c3e587d10fa61d3c3fe874b15ae3bcc31b8d5d00a22ff41938d550986171c58587d30ec6010c26b8ab70c7218ac05d80b31a0632147f68e0f1f7e068465c819f1ab23364063861495af18ac1688de30c322a8c37e8ad6864f2adc0288bfd0c6e357479e832718aa3ddc16f8c849eef008416884df1bd21d6c3a7808520ca40c40b48cb91c52340a79ec05117fa18e46af81fd1e7a0ccc16382c91a4a3524362828f0d6e21c279ec6010c6e3cf2773c6fd154d2ade30086370c7218ac0fe805117fa0c941988ab69d4300447504ab79aba3cf46aa84c30b8e2c2c55b87d10d361cdc30291351dcd3cf615a8efd803216f425c4ab789863c1c15a84950b7a40ea300c05117fa18dc6ae86391abe12f42768601098e355426b85c716161f443e987fd0e962adc7838d25004a3eda779c33b057a0b1c1648c551a4a3524010808b051e449403581692222340a55bc62b05a20c946f186190dea1bdc55b46018c6e357430085c71cb13b9e1478d248c03180462a4b0b89ae446a300c4bd00a22ff431b8d5d0c02321426f8b0b05a237a43ae87a3223639662638d54961701445fe8637098e35740108d551fd60a3c7838d248c0313c425e805117fa18dc6ae81fd0c560b7c05190470022006401d8d551d6e1f4439b86050c020a3c2d98efd1a49232e26b8e592235014605c80510c6e35740fe8bb3176e0b7c16e82db190a232c09d807a9197137c16884bd099235540248eb70fa61d8c0494051817207f462a8051099a01ea463c0371f7122862e285c71aaa2246264823180a612e2028c0b90c6e18e40fe8231099a053c4338891116617d42f488ad115e125401b82c700a201da448c8671bde382c4488679115a43441178d24846304946ae9149190a137c6af814b1a06164c0a79067034e35644508595046217fc43448a19c16150433c88b90bee21a2118c4bd1aba08c46aa85c710de17dc46588c70f9f16b42e7423180a612dc29788be83fb0a0c19c83210462340c0fe87cf1142052c5fe48a1824a130c6aa90470282321465c803d004631540c48f7700c91f3e0fe84bd0c6e357431c8d5f0462340c19b832d06420ce43e788a117fa130c6aa90470b46451c64282171ab2137c0cf91410aa21b342bb8a5d8fe61d8c04848a183fa12f431b832d0642451431b8d5d0c72357c1188d03065a0c8419c8bb3176e355415785c720f6168c6ac91410d9a0adc6f28b0a8f9f00ec0518c85007a2ff479e807483fb18dc1188d03065a0c843e78c8511422ff40a581fd007601246aa84c9211507f61188d03066e0ce40fe85a3043107f619688a117fa315414f8d25005618dc6ae86391abe08c4681816903fa06546a486c50d6e0b140458a5d0e9a13243e48eb71aa907f64508bfd0462340c19b8bb3176e3aa40fe8ef319b107f61188d0306720cdc31c88a117fa3aa40fe819f197205a431b8d5d0f9e321426f8d5f065a0c845d98bb70aaa030c79e81570eea1dcc3af87eb1dce35648a0907e9e7b005415a48a18f9e321431b8d5d0462340c19b833918aa00f41418021114201a43a2874f20ca050465c47cf8c6e357431c8d5f0462340c19083390146411c05281bb007635540cf8d591d6e135c8a085510d9a1f3c3f785769143008426f803d00d229243a2819f0e9e446410748959e7a01aa43dcde50c5115e62aa81a102b108c619b832d06420ce4141862b0c7218dc6af8d5d0af2355415785c7114221ec8a68bfd053e349424a88c5046222546f788cb0e1e17cc45d84ed115d45367f5802118a9452e6429149809a028a2bcc57917fa13248a2c053211712e42de82b48af3411c6428283007a15e48a28c548c2b422c0b34579807a357426f8d5f097a))) (q (q (ReplayFast.packedGroup 6 0x39ca8a0c13d1c913fee0248ffaa27f00dc6c84f138b8a3c4c2c151379c2e3c3209dc13b00f1382602680a91c111fde2e387f69ee7125c7b940e581ca0072892c03d1f7d44662a88564a1df02cc3fd4e6b898a39aa7e0c5df2235363e3be8d8e82d705ac7e050e389a21d0a86bc5510acd424e26e9004a117034c0364237846e127a255c4c1095529760d384dd0b1e154452e508382c6059c063819ca0d7131c816c51d0a8d404e26e80909fc3404c3e34fdf8aa23f82758c4c31d6d3a3e4018eb082930134747814922913f5e063815e9e2301747884fa985c23c1a612c17b18493e4634480f51fbd3dde1d486689be7042c1d18df320810f0e35483c306b93cce34183709ccb1c3c712c66b21dd386e14f825c878b1aa41e24e1588a21b92709c41f0d8936f67998e1c8f071e0c11d480d8cca20326d0c4512071294625e90c08c7f155489b8e1b0111145631f85149177008401e8fd700d122e61d68687049a0dd2450c4c3225122262d98fb2900b17c47d941f383e6055a3f7c045008e1dfa3d6c445091d1e061d883728e470ec433e837089a313647c842338f5a1d4a0f9c4cf012106b626384f48293113c8414051862a36dc045404180822ff40a48c85015a06b4028908b0c75052604680511a7a052468181ad1abe118c2688d59034e164462a81f319b205b40f890d70ef107ce26881491a06356462a81ad1abe16440288d3d08c607cc3918d49092208cc16184f310e91c8e0f984d10292340c6ac81a718aa06b46af8f7700a234f4231862b07961c8c7d482c1223a3492119c0511a7a052468181ad1abe118c6a48491058629420f9c4d10292340c6ac81a718aa06b46af859100a234f4231862b057a423416881f31a92124472387ef03020f4c2798973207a26fa0f9c2bd00a234f40a48d03035a357c231862b07960b2c15d8d250036086c00a802b051a0c643c4878d0e9e1e043be808b046607cc0b4817d06ae049407e8cb88fdf31540288d3d0292340c0d68d5f08c635242488e470302215c0ae88428fd3000c0ab44d19c4a01440d684eb0c76438c2ca8d55035a357c0a48d031c2a164c45d88ab117217ac43441ad89d618d46ae804117fa014469e81ad05a20b5c8a541ad80822ff42688c85099a06b46ac804117fa013405081c319b220148a48de30c6a357445081491a0631540b6884b032e1d8601a8e1289a306b46ac859b0c6a35740208bfd1142014469e862b205a40046aa8da100921d843ae87fd0f46186424c86cb0a2616020d6c1491a06163c31a8d5d00822ff445081ad190a20148a48de30b4222ea0d6cf770c6a35740208bfd11420524681862b20d6069c04a87610ebe1ff43f7861709a215d428981ad212635520d6c6351aba01045fe88a1094a16844448de3117505260208bfd016e014469e862b17662edc3f48d590b3a39940d682d10c3e38942c0858518aa047c0de814b00f60a0c1388dbd0732052469241ad80822ff426681ac9c4b01042668bfc835b39940208bfd0fd235647d08c850b3a02dc0288d3d0c5631540a5807b0506438c6aa81ad1c2a18a4712857f1d52084422b816922230c646db80889c2b012426c85c50c3616042c28513033e385424c48b98c5622e445550e3808240045fe50ab84fa0bea852c6d9037a1612835c4df00822ff40288d3d097a13246aa8da100923fe2732c04117fa1fa46ac8fa1190a014469e8d5d05ae137c05b862b099a052c800807b1aaa0a0c6d087610f1e06b418947e980822ff405b80511a7a18ac26685a3029601ec1418c55214a357483581ad0b1a39946af8d4909023aa410c819f02d21fa48a18c84a0d701045fe80b7099a168c0a590a51aba01ec02888a120d60abc45d50a580822ff403d80510c5618d46af858d115641ac45cd0a5117609d445c50a58bce177445f90a51c2319e435248b99bce384445c86490be61a9445f506b915601ec02984b900ea09d401b8495054e22e41dd85f3117d3dde0208bfd09ba13547bb47f98c321fe42b94a5d94ba15d23f9c7630fe51fa60208bfd1f4235648358cd90ab201343f48074a11701047cf8bfca043105c2484fa9812a408418a4f77990a20146aa4ecf8306022273fc03706c60a8412c4df986260e8418a4bb59a920b0c62a4bb180563ea22bcc2bd1ccd149e25d85270971142603181e1153d06a61cc8ebf078e0aca020c62b00a234f462a80411a920b0c731874d1b1206a46ae8f1f190a1d443a38061215636ec762805905a2116c05180b11a0506a60288d3d18aa01046a482c30c5618d47678d5e808331540288d3d0af232e4832874d1b1201046428f1f1aba1d443a38e7f1aaa00f4010829500ca01a409484bd1a06168c0d48d590a3a12d40fec61b0b0106a60948d03190a41943a68d89031215ac26e90d70322422a020cc5500a234f483287510e8e1d346c383d700c20a5485580591eee371c6ac8551008204a468180b11bf2028406181fc8083154431580511a7a315483287530efa1d443b287470e9a361c0c48021176a2ec40328007007e010406d80d90a1237e4681858f1b1e07d40cf81a908c2029c3cd82d10f2236f41ae4df9816202840cf81af1bf13be61e5815e8af3014469e85791df20a2c1658d249df3014469e8c5521c60af43158313063210d41688e630ea21d1c3a68d870eaa1e141658d252222) (ReplayFast.packedGroup 6 0x13743cf4fc99f92153a8fdc019002a01d28fcce6103a947de32c86be918f0a7c4635141853e3a8405a91409d3f168c7144e49807204f414f8e9f1c91432e70290f2841f00f47da8e4d024a0a0c10790cb06750c9e01e83269f27005400c801b027a01cc1518f928faf0da43eb51f580360054082433d858e0cf2780c0c71e011f5e3eb913aa3e70b1c15c41178b3a045a8f8c59d09e947be7318ed71f69431e16690c6868711f41a150d18d261a543974e4b8366064472546d78e621cb435186d71f8612dc86884b8a3db3f0c6e34117836e085c08b8582a3d718e405d91e98b4e13d21a1c2cd0685432e0cf82d12195023e168819f011d3f4e0a3850f0a9d068e0b681a3231136967e981a31b4920e648d883909e624628f3c035029146061b49180a3cb022c2d98f988ab3136c2ac51198b1e44628f1c5b321e54786141835704b513f606284fca3bf004408151dd8982098a73bc0391ced476e14a8feaa20f05b48838fd2a3b3118c0fa51d7844600728eac34f0205155e30485570f3d474e2fa8998a3a309f42ea4fd382da3f4a857c51f215d473e27c8522a39b16dc68e51cb858234aa8e4c3ab0731471e3e08f6aa38b0d441a982ba82e305b40b88c9e9e5b15547964e09806e38228e1c7c11e8d1dde8df87771e6947067b487e5237f155428381750ac539d62d28e7486cf0d9c08051bd8ab61272747cd7d1d1d46ee34c86950b0d46e617a915ea36f05040ca83690201084e23b8212a36b0aec15a82cf23670ffc2058218a29f06448a747198e32375a8d8c1b51d7d46be21782b1085146b6221848ca357456c8c6c6930a991f5e00d90b882671f5c09947db8a0a14043ed46af804e04a47b4850702fe1aba3b3cf690ece46323c6c77d0f1946a622386e48a1b019c03481250506439a064c50d0191469e02a81cea10342043e144fd818e073a064c0c909f945960cf81df22c946868d08744a2cb45946bb471388c61b3438951a5820a006c13051a386ce439a8d0c7bf1e8d0d8e11082cb06c609826d2c1ef017e3692314c6950d2e0bd4314519f869e0d4c12f519d8006449a1b7c247075a10741b74f6b80663daa8cdc34f06a6193432f85b904bd0a661508299073146660c98164a32f044c1cc519584420b2c89d51938596399a8c2c03705424612879c2cb21e5464617c8d76a31f1b54746518d82de009c09480c31ee13b1e0e18ec702cd462e1689046a313118c2c881f0a30f04942a74f218aa2163c0bf85071e4146161b382588ab3068c2ac85749ea305fc7a851838d9a2b228c0c0c7032642e27a8c5071ea145fe22581cea2fb118c18c4e3d8b26117c0f84c8f809a00dc71e4257831205e4647424584ae09128bdc34f06a609827c2c29d06ce096a666c03b1f0a3a820bdc17b199945e60ce915d033145de6d5808aa023015480851758aaa05e42b242e380ae0b8a8b9c2e7014912ee34b869900b212ea8b8c1af02c532660c68189193141c628390711ed145be0458e1709391dc67b487711e6944de89b8f68838f01540e3851f018a04dc091516d8d2e12ea8b5c1831ea13b761b48edd04b60494141806c9f6304a47d8800701b13f063a887470e9a1f2426a8fc104c545a61aa835102c90fde391884e8467022c11983f69b3300b46cc51678b2a16128b2c2d1062d458e063819300720da408240a9815239ca7a1c2b91e860ad28b0c01b02bd43ce01c836921e5457e0dd80a49197171c465515d818e059a7adce331eb5456e34c811f07314566213815d085d2c862e3862d0d9a2c82863c36904b508de01982368a13077c28443a18742431a007c027001d3cbe0b78f2e9e5b00c47964241807209026f9c1df1be518fe0bc863ea25f137489750438996410a7a2c0331e89451e01191468957136425550a58b3e4292878c59521e1050e01a8142a2af0eec82a4f6d80663db2785c0311e15087e01b821ea11f136484751338cd644ca88ec2cb22393bd60ba8ef4a19f0ebc86744218d0610828aac8d511521c0c46b507f88fa0d0a837c4df1bd140ae71182189d2b12fc75b4e1b80a613245a74d918226074a3bac7750ea6417a5e5c3ab09252f0e2a885748c2318442bb4bb98b1a41ba5d3c58d20fd2e2e2d181ac96f316dc5c94b71828e41a25a7c0371b2106c60c781b11fae11041094b3b816e39ca595c34d069600b4815905e8f331e643114735806e386a1a2cb4f069a0d245dc834520be1d346c387351ea62de239acbb9092e2d3c0168081069a0d2c1a2905f0e9a1ccc01d8049178600f459d84c91d2a368c5b84345969e2ee4016849701020d341a58b2b16e20d1439987350e9a1d748aa8b79174e067c04884dd179606cc8428b8a974f2cac5b8915516f22d3c0b48fd7031a0f2c5d35155969e2ee4016849701020d341a58b2b16e20d14399874d20c10d165a78049007a2f0c59d84c9006a0d126d1c035018e3bf400e4b2b83122d3a1a2cb2b068a05a40bc818d03062de45d38b8b018e368c05b813d02863b9403a51538b5a35d28a8c13f20d1453e0638ef8a29b132c6ed4e95805a0d341a390650a0e3a5289dc03922753eb60168fad20c93a560c48e950ea1452e24b87fea2930b446ea5147869a0d1c09480d89fff05fc7ff4da38322368a0a4c0ad029145162c785512131450e3f3875720c9364605c8d909f3f02b47cf4e73806a)) (q (ReplayFast.packedGroup 6 0x12742ae85a31156086410a84c7024a067c66084d9064d0a5e08b8f7318d108e614e8297073104fe08b8239027d0fde5f5817d17e108e66c98f7b1ee632a209fc02d18d22f9c63f8a4b051e3dac7c18fb30f8a1f1c00487850e96422c11c411787ee045c91182bd02d248fc7a14117822e0fdc01c813f005a3924042874d1b12361c3e48ee117e208847d48c0509be206c5f680c71dd200ec00e4ee989be3efc75b8091180630040cf922a95af0b7456b481b8342206c8934ee19f6616cc7744e49857a04fc1fb8117027a11260c68f92827b00b424b8369027a3ecc04287ff0b661d343a884ff209e1d1c8b18fb117da2fc47de88291802300c212c4c71b8d04f61b48039005a05a409e91850e8a1efc1b6c49f093a16cc27f91a4827b060c5f8411d844200e47dc842500723ee414b8f8504420ad416e8399023a405208bc3f700720af408b80b5053e450472492190b660db47d985b902d2194409e4117857a04fc1fb8b8b007200b424b8ee11f6602143ff85b30e9a13fc7c2917b1e7e2ce405d814104423ee43ce829717da20a460191f31e0e112418f811707313cfe7d985b300723ba690588ba9dc33b840c68bf89dc302ec0b48039005a00f40c681790282168c66b879d1b9a13fc6a6849d09ba1efc77443f7827e0fdc79f8ee10b6e0b147d98f93830633f2770c0d1057a00b424b8ced1a42060404287ff0e9a1d446c487c90e8e2e4c5fa80b9099a1d8400c803b00a63b847c98d2a972713fc5c9802d007a3ed47df8125026634bc8358d2a9e7f04fc1fb8f3f092a41fc2db9212a0ff04fc1fb8f3f005a33b483f80b9099a1d844228053032634ac7de8cd0a0ff0fdc0c18cec9e7f3cfc7bd85b724822fc279fc02d092e2fd4676803d03063ecc04287ff11761d343a884ff0bbe36243e48747211e3efc7da8d2b1a5e04948354db38b8a36ca1fbc13f057a2e2c1fb80b5167641fc2db82c51f66352c0b480491e8a3cfa83fc02d1a4234ac0c68049010a1d344b587c90c6e3e4e75b8d309e7f3e4c7708d4e87ef00b424b8f3f17ea0fdc0b4818f1f6602143ff88bb19a21d3427f85df10521f24697908f028234ac7a9c4c720590fde79f8d2117ea125c0c68fb30ffe22ec27f85f50282040405d83f69e7f3dec1628bf89d9b065474f420f8f7a1f1c6c4874b041d2e2e23e819520fd017e110803904c23ee407782970b4606b480a805f023a109679f821685b72d8c5af84250b4e480424482da884b320c64686c50c5a3b3219fcfa91916481c641802d0c72323436286b7067e063c6378555084a16cc24f87bd0f861f246d48f610ace48c48ba8c8709fe32242c5851d0282483a212c0391f720c84783433f990618e464686b70483138c4c4413f827e31ec92181831f6616cc12088c717cd090609f8c7b03063ecc2d990850ea21d1c9218039057a00b466682211f523ee464582831fd601a40368c87000e04942638dc7202a32241209106827f0af486e813f17ce02d48a08e490b660da47d9818d190504fe86e82bd005a3d4c09f8c83031a02143a68fa90f92322c7b08c8701762e2a09fc03916c62d7c0ca847d06d247842128283052e48142d98261003602ec85c833f089204fa902c02d093e3ecc3e381790e9631bc902806c9ea7437401c82bd005a125c9228c83031a3ecc04287ff0b661d343a884ff04423ee46c3874702820a0c1908e4d0f3a0acc0038c6f07823d4a922c19508fa478419c8e9ea1bb31fc52582c51f6643746415243949649060c18fb2a47f0a7c8f0523d80a6132425b523b899a13d291cc14b12d6133403d832d10ed414e829827b073148de7b99235831a32d26c9cf7317d52cee02984c9167525ae2d184cd221d0df6352854e84d30fa44b54133805a42f41d3803d09b212ac88d900d1b1a1a440868269087e099c1be8fbf0265099e1d3803d1bd202441338d92a40f06549034c758306063463a5177805a06348bb9230a467065423e8218a4631adc73c502d8b3240b2917c7230a9d48b61968321056948ae2ca8e069b27042c21f8d92a453089415d52278c121e7a70ccad90e0e2a7a16dc2dd05b63862912cd2f200234aa911c889118d488626e8326a20f441c637520788fa3a7a83fc0bb1d3d40ae0bc8cce9dc702ec83f413d827a02d401a8073205604f401a8ee30a6601ea8c2c02d240e0a0c85e50dda0ba05e46374f43858e0a7c01b9219118e088412c91850d0e16e432886571e860ad406382dd21b9479622386269f2b00b47ca42e985ca0ba28eac35523a9431e166802d23c2431c0b491e4a43f13345a7521d8326372a90dc4cd10ed48661a7835304b1485e0e180a0a42b18e488a4601899a1802909c0b9099a22b2174c2e907310cf616f833ca33f015c1a084451d0f00e48cf801900aa3a1a908c59509e941ae2ca906aa41f131c2a3520da02a255a905c2831f7147261a791c8a4130b8415d5207805a431c1b4913b0b66006c24f90b90f8e04943a58fb49f630b3476e4f3982fa04a47d845978b2e3ce28f0c03906d2431c89d801b044637240824fb180da47847d84ef186ae3bc2902c1252301480e3658eb50dee1bf445f5201891218e419f4f01831e3c02819c0190569120e057915f05ce16640dd91bb2052015c09c8f5b090640ca71fc47d1c7d385e7868e171e1547fe0d98e0696fb2dec5be8398a3fb) (ReplayFast.packedGroup 6 0x34fa3b8c169032a30840208f2d0b6e3344912877119513cb60168f4f094530860208c5b185a306c3b8c4bf0ee1303e6108f2d181d38260208a658b6e30fa52bca6514ae179c533404f829602dc266807b0b4613d4190827123f646148cc9055006e382403a82fb009e18d48d682cb223a0ae444c8401073247e41085199829602dc266807b0b4613d41908271233201d48d2c037054d466605b814b0b4608640b48ea9099a01ec27a83210c5609c48c282d1009e46648d58398a3330a0c44c82bd169236e45ce51858886113c7545067a0ce024a82ac32120a945ee0bf8fc6a2eb1d743d187470eb61efc26084ab224601f47da485b8b221b3442d8a4d1185453623c8218a28345ac0c18fe90fce0004893c757205d442615880a4a20f00ec72850e18386161286ec1412059431e0589108903f207c35c45af8042022a13cc2790b5e174a848c1df20810d861ce80d706c1422e1c185d0a0ff41fc8458abb0df62c52845c6f90e222b3283fc70d0e161bcc55f506f80720da4130411582260454050506b8dd6229a812d2031185407629b9090a02b028c22780a0a02705e40424ff982ee0b0c045411b8b264762067c4fb0236033a7f1c03d2025218e4368865060e218a1a9c35306a20b1c1594fb180b212e27cdc1791f653e4e87a87b29eff0b448e24f3f86a60d447c548258f2a209246ec6e70e5122661a983510571076644c81e103b225ca44cc91103ba2372447c88f11320f7c4534f399dc62d92794cd8b20bd3ba61a8835502ce2dda771c35306a24822770d01d0e993b761a983551e513ac601a814523a90f3e06383cf2331392615787cf0b7a097271fc0c7033136ce6d980849bbb070c052434386861d426d9c74d0f92364e0218eb0999b0b7c16483cb0565329e366895c972f0f040b34b93898240925bcc7510f823db25b7c1c322b92b5e0639198956f00941478fea92af010c7a248958986010c14788951d6d206e1e5819c8fef1cdc30247c5805643823c1c02b0052329a212c18706b21e0c045436d8b6e1fda1a1c7c109450cfe53289d30bd2299a195cbd117aa0e6218dcb8717120e6216ec113039d0b6e8e38750852f0b2415a413d8c9e3772099c5b71c2d045e1b48116823b213442186fb10a5045e01c836c80bf045c09e805f017200b404390c10ea213fc3e0849f1ed60474266887708920b6c0ce8199006a0514300876123aa0a7c151829b063600640278b991fc60e6208ec0b924710356029914c80bf017c09e8117005a021c860874d0ea21f243a387c1093e04746c9803d23de42f478d85df0bea423c06a8133033a0b6c26382dc826700b404387510f823dac14b87550e6e02ec09940d581aa48d216ecd0b1fa23302099c2c710fa21fc31c9134823b00b404387510f82127c2d9874d0f92430427f813305ba04741958bec8667424c601432b818e39dc59a8b39007208847d48fb9058e2b5c6028239156e04dc60080ff1f86405208ec133023a0b745f88449005a021c3a887c1093e054c7de81991802131c16d411d826600b404387510f82127c2d982dd0282168c5fc818d166a2ce405d82c7023a2102193c18d02f2335a16ec039005a021c3a887c1093e16cc3a3920b217904ce068802d010e1d443e08f6b093e1d1c3a687c91b1243045fa8b79172e47bc85e8b93026633b469580bb04ce168c0d684df0c6e34c216dc84512ae0ccc1958237930a17c44a2405f805a045c02f80870ea21f04193849e80bf045c89b805f18d1083e263922b1b8e07147e1405f80be04f46418c7b03023ecc52580390b66045c01680870ea21d1c3a687c917ce08847d482c7191633347b08c87098e483202fc11700be44dc634405f846e0b1c0168117027a320c0c6808b0ea21f0424f85b3017608dc5f38fa9067e322c02f82da827b045c16e82cd027a02e490d413d86860b741668117005a083c09e90c1084a1f14770442597d6206c21247c587ee03548f7420f822e44dc16e8343171611f41668beb041e1f121a1c2dd059a045c0168b6f053e431c634834318f605f404587510f82127c2d98ea1243d2dbe16e82cd022e00b45f3834318f6021c860875109fe1d1c3b287c1093e16cc76e8f3918d10d0e08b80bb226e481c63442dd822e00b41a182dd1f3602e467690c109fe44dc0c18ca9006a0514266876110ee211400b88c7883a040a1a1c117005a08dc16e808721821d343a88d890f921d1c3e08f6b17ea33b401e8fd117250b7608b802d010e1d443e08f6b17160a5e89b8ca8846f045c0168be718fe292c1478f7f046d04fe16e8238822f045c09f829716de0d0a14bc13f022e0a5c1a1cfb30b6616dc7b988c719510a5e14b813f022e3dcc05a8db3053e386c6609235009238fc1a182d10c6e36347fc8cc89b6702d424a8ca91ed616dc3de88ad0f92132466080491e8a423c6d98cc8864f16cc4638a4a827f045c15e813f052e0c9c7248ee19b26109601680850ea21d1c3a687c91b123ecc2d988bb199a177c8478f73007a327c6608fbf084a3312724c117027e0a5c1938b6f9ee6206e0c18c9e864f364c0168327010a1d443a3874d1b12125c03f803d11762cac7b9802d1f6a075c5b78fa91992137c13347c5805a02143a688bb050636247b980bb1dc638fc31b82d120de3322193cd93246e0af423e8f73041f05a401680bb041e)))) (q (q (q (ReplayFast.packedGroup 6 0x361483d47c58b3247fa16dc2db0f89335e291854c996b13143574c838a0e4512627d01302f243fa5fcd1a121792e966f282ba8d0b1a14288865d1b912e8e1d68f328ee309c43b84a95869e0eb41cc446f88a23d92235c43d1bb10dde237837708d5295e37d8b16910f0f4c15d48418ff2373c52b8ac88fef1fdc3e847ff8b4a3df23fcc6cb15290a8637b82a08f070e8c84846058d423f4a2b9c0c71fe10d8633a8360894300b43c14483844247ca041c0831ca50c5e26d87f882930c5c2718317098e352c44381491a6e02ac5fc8cd70166120c6a78ab71fd63484141833c89070c5c6a48887029234dc05580b3098e2fe46a58043097a335c5d28e5105d602946278f831ee6120c6908cb50ea21d1c3e091dd093e0a0c2d9919e8907352444381491a6e02ac5fc903120be33f40d78326862f221c0a48d3701562fe466b80b3062e33f424184f50b4235246278d51210a1d443a387c1098a127c458862d1e36441c6a74483862e33f444381491a6e02cc0558bf90c5618dc31c8d4f1aa212846a58d9319061f2a18bc887029234dc05980ab17f22e8c2d1848323d635346a8858d1a9213144554149910e15cc0a4831717f215d60278e6e894342848748fb1208e353428985c505a2136c2a886cd0b1a1fe218bc8870ae605242d18c4f1a9200b405884f50c5612846a7829523b6352c7d888150b8a06bc19383168ae712846a784cd098e35245fc8d4b004e476a18bc49720be13143aa87510ffe1cdc3a384ff0c0a01b434d9186829333f44438c4f089205240568bf920621d543a687530f1e1e846d48cd70942353c4438ba517460a548ed862f1a96428487480591a9a144c29084db0aa2163c88c85730aea1acc36586cd033e354405385a105a23afc18b86a31c750526627844919fa12846a782fd110e2e945d1814917f2335c81887530efa352442085a1098a476c4558d4b0b1e42846a6484199fa221c6a8849121da164c0f8889d033e130490241498892479c0a4819d006e0b3c86688408943221c2508f9f17f11af670c8adc8943128435e84c51a91128614a8cd705fa221c2508d4b2142131c7d88d4d0b9a35242628dc50162313c67e8cd700c211242c78ffd13f213fc71cce2d090a153a6e2c4c71f6201640d6862b1c71335e0138d488d7b0bf42d185a11aa2124487691e089430a546cd87430f921d143df874f0986010c03082fd0d7a353426a84ad20c6144c250920719f912864438ba5174602c482682f71eb604e466b84870941335e44380b1042e06bc66b9013189d12861db8dc50a9221bc27f85db0942352235ec7490f1e0a544438ba51746401467e80b10376457c82686bd05ee0b4409c8d51042e18cc22b8316a00b1d14641c74f240d221e62788871a9213345fc8027098e352c25e8c8300be3dec69b8d211da21d143a1874f1b12021c15e91f8910f221c6a59005189e352464190fb17f245d469b91d9898a017a8bacd49189e43ec5fc85a3224232d40a0803d098a0a547aa88bb09fe05a47e48326a24313147b950fb816e052c0298b3b00ea32d401b92011f59221e80285a3189e352464190fb1a6e44846a684bf1ee632d48ba8bf9016e013c27a88ab110e163416b8d510c6a353a8bac5a3005a45d4806907b033e3c6466b51218b4612fc7b9912923b21d3490c50fba426313a802cc4f1a92320c67e844920be1d346c490051a9a448402f90fb2436067c915920f1a9543ee26c8d4b200243ea890ccfd189e3524224905f0e9a40146a685952242136426f8d4b1a9e147479390a703fb07f40d651218b2a36246a4921b033e48ac6a584bf2241486e707900d17f240046a550059b1213740d39005201a352a90cd05f1a91484e6a4920f897e017a906c4ff241700f47aa52099bf6417a44ac025112940de8028a5d0e9a40da903d031189d481640a8d4aa40316dc69051f9a29236323cfc4cb0ec1041e02486d50c4e188c16885c5020d002e26e80811b121e7c0058fbea3df0bdc8268f5a9efb121c7be51e18c663a6a850c4c7214107160e283d122b9476665a84491b9a0c9a8eac025051601a28e1d1c30ea147362318d50a38f18bc16b8e42a2fb18cc8be51ad89821342801c4df20053b662628ed89e5718746df4b038166028a580c7c91d292bfe0098f2a95632bfc5808ab10e0e2c0a580c6ed0df62aba57fcaff155a1bc45804ea785963a9a8d5c5070312425c78651999abe18cc69e511fa166447c872518588a21b822e0c67f1bee17027a7c019002a01da610ca571b9e303e52b8c0e952b30846e78a571529308637986fb0dda2b2a607c7071651295e38686f714ad2a5637986eb158d295e3818b268ee3113c8ad42a18dd61bd455e40a9863e0ecc8d6404f816e052c26685a300f613d402783850776153c2a684f905423e8402680a90a4612e4288864920b10a8605b814b0b46133403d804f0766086415084f506420eec2a683850a9e13e41688283075a370c0cf84ff04e2461417d86350c3a2244291856b03661dc41678195057a05a43158a57151a36e48e68040951b01041a1c02d0685295e7048041181e00cc25187bd1b12316c8598c088ee312540b487710d8a30840208a6514ae313c5468ac107ca2a52546c3ed07e22a32610c62b184201021a1c3430115308601690cd01161d343a88d890f82128c5258db92166) (ReplayFast.packedGroup 6 0x81e33e878080e3081c0389101047e092408849d58cfa0ec41ba41218242434a458c4150e42123244dc10b03c20de22edc40f202d15ee07f810306d20662286c32b17650cb6260911a8657226c5ce82cd0cbe0e2c1c4837f071a143405d85a3035a443c2e984bd1692017c5df8eed0656010c7a2832d172914361c5838906fe0e3418d8b490bb6226c5ce82cd0a1a131c2bd91d88a1b1314013865f0c9a0d3c2dc8bbf00862e4c0c18f8316da417c8a58b950ea213fc3a3850c8bb72d242ed84c7097a226c4588bc7177e25ae0c18e2291630e2c1c4837f071a0c6a2edc89b16922e748ec82cd07160e241bf838d0166176c18d8b49098a060c7d988b10bda22ca44dc33f16692266849874c90bb131c25c457b81662054874857b09e9216612b884c867f2ecc19f860b173a02ac32a88911692483c5df45db859a19341bf91151c150cfe19f8b9d059a16fe05c8351899a484219fc2cd173a25ac5ce85db06a20cfc5ce4351913622641c68b9d01560e240e982cd0cbe193405c835116b22eac0d38e1b0992217c42c85bf0bde21721a8c38d01560e240e9835106aa059c7718b651a6e2dea44dc89b173922665ce889911373b8c5c64899973a176c5ce833f173a02ac79c80491f7e1d6c3a788991d6213fc8a04899a10a41945b446c186a20d5487e45db9dc62f322ddcd8b1fc50d4e29b85330e610cfe7718b50865b0b7c1a9432187160dfc156919a863b1fe46108ace859b0b3415e8898859b36ec4f3889b0cbe196c326838906fe18e4059865517ae1b8470582cd177e016482384b906420c742dc84bd13aa27642ed833e859b279c1bf864d0c72382c1c4865b11361b84360814917ae19546dd80ab166a323c32f84c30b8e2754198832d059a16ec5ca85e7051e13b44f98a290dee28924eaca5914d629a427686f514c11b064f38dbb13aa3bbc36049d59b7602cc4f346c187ae279c6dd80ab166a323c44d865f07160dfc52185d7177e1b041558b95051e171c4f089d5144e0cc44f14a4387ae36ec4f38351069e411c192831d14861b0632d864d0c721b024ecca6713b2177c5344dbb93ce226c6dd865511222efc5a4920f0081203e4078e629b77279c0208b3523b22d22647c89b07120e341c5837f0655279e5a4889b17a22e744f3862b1b762efc7748b351cde0b446478e4317293ba601091da9b772d245ce89e7113618ac32a88911f622cd4278918b1b752e1e2638fb093cb00844f2808693cf0e2c1c4889b05f647124f2ced723b9278e1a8834f13c60f7c4f349e186a20d3c4f28351069e0f741f489e0913718dc5ce862b1e7e18d444d8b4916be2f5c7bf8e43172a3ba45c3900505060c4c3c487870e9e362478690b516762db2802c03723353ba67bf8463211a067c0d08ee8913718ac44d8b49166a3dfc6dd489b8c6e2e7244bc89707b2226a7fec57f08a6047c37186590a453eae21f810b0f353e3645f88c10dd6230a70fc02d1c3e128a439c6eb10e537f637689a6984f111c371471d888e1c742494c0b80923a524cecf8d1339095e12b8c0a982b309c0ba8c1495f7126c57d4c0b981637f46064c0b82fe05bc6054f8d8306062464d4f7d830640aa4cdc029133530ee14f8c3a9413299462a495393ae17b44ec456192a615842af855b128d254e5048a150aba254a2b0c561129130ee01b8ea100ed0b8e1cb82e297bb2f741478c3a9ecb1c04427499d986605fc60a499b831241947d580e0932f265c4ce899a932f265c4a585db1299265e2f485f5132d32ce42888530dd6213a4a8c94b12a217b44a74b1f933e17c44cd4b1d8c4e17424ccc7010dde269a4c1c94b130617f44cc4a078bde17dc4a74987930e281c2fb8f8c940f266c2ff894a930f261c4c145e38f76178a2b0ca070ac2285258dc445039d09ee221827b239126a637a89a8932726444c986eb1329268e4d086ff0dd6268a575c7251bdd2b960c48cb295c31a4c34a8728943b1adc0a449a19342269437989a88f771eec58f8aeb0bda2ba250cc6eb142d261e4a285f5130d179e81d85e70bba17dc2f98a248bcf28642f385eb1439286650c85ff1635178e57085e3163217e458d45e38bce178c58e4ae195ca2b842f08ae2963f17bc2f98b1e933b26742ef89509af33d946bc8b1d1efa2c6a7dbc057014527f64fe8a230bba27fa4fec5df0bee2ba2239c47313fa17942fe8ae093fb11cc4fd85e3143111ce2ec85f10bde27f2079c0570141039607980e484e709cc2394071877244040388fb6853710d414d4f0380a6052c78147e7a24e1f9a7f8c17f1fd13f4e01e8a5c9f3f362485180909f33069c9104f979b163efa74bc02d1f2e3efa711d05f1f823eca083c4d9020d2e8e0138f991cc52c2e81881831d2d205e0d390028f4f091c5d146d98cce1a32239c26f00390a6e17f8d810f4e119a122c27f048908f62839098836f163484c40b582962c2c151829b016a06f40db915b231a205a05acb0b029602d48dd82171c4611cc03a90af102d08d636c844f0b09001611e800504693df62f28a1c9ecb3d947be8a1b0bb6288a7bec5f50bd22c627b2c5fb0bc217b450c4f4199da16dc6814e53898a452a71dc5951c3312fc8944dcf851e22ea6e2c0211e82423a6c2c5131a9f13740c190369a9702c48364d49a1261d348184d3782da20a43a690ea9a4311142464cfd8d9e)) (q (ReplayFast.packedGroup 6 0x2b7c555891d03d62bdc0388a9101ea204c3dc870f074a11a41bb843508660c2438f8a7e81f72b7c555891d03d62bdc0388a9101ea204c3dc88110e7a0d3c38783a5075a03ec1238a5f022611a43c18435138e29fc3b8854c82270e941eb83ed07b62be44e38683021637c41b940fb80e22a441d68adf155624740f58af701ea204c3dc88110e7a1c3c1d280fb07ae0dc4344854e81f711a41bb837b086a0bf40988a7f00c2128a07acaab15be1c3c1d2866915a603d448e81eb0d1a19943338af915ce044c50288b9075a093406880eb01f63ccc13983d705560a9c03082fd025637841bb4113874a1a343338ae70cca2be4320863d0d120d3c34585fb0bd22bcc57686971e5616b453f8fe5086a0c0c1d0825308da043452f87b315aa1e9427c8d811826198a07acaab074a2b7c387866915a63e4407a8a05191e297c2fa8ae707ae0e9434685fb0c7a19942f48af315f22bb42048f2b15360a6c53f40f595560e94387866915a603d445c86d915cd01c657b8adf15561c3c7128af715562b7c1b0891d00e219ac38783a51016204c3c987b906ba0d7c06883e7131607a44f18469138e10d42198a7f153622dc08981ff22022814116871a87cf204c3dc8af706c22474038870f074a36544018d7b06ee119c3d88a7f138e075c2188a9b02260f9a6cacaf7074a19ac038880b0f260d7c06888130f720d8448e870f05fa36540eb88b7220a281418784eb15e536568208469138e10c421a843303ee044c53f8a9b07cf05740e5809d116d0d86038866b0e1e0e9471281eb1016204440987930e7a1ee41ae837706f608ac17e813100c20a2c1548a0480e31c3c1d283d707ca0f9c1f483d914be262c57c8a9b05621ab48438a7f138e389440588130f261ee46bd82fd060622dc50282cf045644cc0688071123a0d846e98ad2991f19a42fa8ad315ce094c86743db87da0f6c57c4c138d5a2a6a1edc3db07d62a6c4c5881f82ba112c2ed47a7883e1e9a194c3b30652123240ed0070d5317d4573447f865e22da21dc47f0dd20f5c393872115be2be4338881f14be10ec2af8a7f1316100454d86a90d7220743ca835d045608b48ab8a04903f105c3d5c55f131510ee33883d70abe262c2008a9b08761aa43d5881e900710d4233471f95361c6e1588a5e8d632a6c1588a7e866b0cd445b45b19f9e029a0aac15503ba333a2bac68f04da3eaa106c20d1b291466278854e87ab0eac208848c86fb1a5c13e83988367188c13e8626830305fc0c28c12829709e400e40b78326337205ac45b03024442027c14b016e168c2668c3b00f602d46e184f5059a06cc1be8ee500ea00dc10b833723f6013c8da41b38b46133405b84f5029601ec05a8217066e370c4488f0304ea469205ac4cd016e052c03d85a3016a2d5c27a882323d60f5416691fb1876013c28c81b287ab0e548d29088836747ec03d8299236902d62d184cd016e13d4166814b23f601ec61d804f023e06cc325864907aa46d42d184cd016e13d4166814b00f602d431b85231aea22421eac11f006e0a6478181bd0a4506ce26685a3016e0f5440184f503661c9408f80b70296168c10c84cd23f6013c7ed84cd016e052c8fd804f0aea075428ccc8f057506ce05b814b0b460f5426684f510061c9410c871b0e3e1a8c31a811f059a47ec03d8c3b200206cc8528519055e0a6477284951ce616c4358819a900713341ea85a3016e13d408f82cd029647ec03d8aff1876013c2a784f91b76144429180350ec206cc852857f04e63b9423b87ff0e56176c15d43d5823e168c26680b709ea0b340a591fb00f62bfc61d804f0d4a153c27c8dbb1ffa148c28880b5036606f401a82730c762a5440180fd032a0f5415d4dbb816e3c14288437d8b460e3c1c483930722085c73a8447104636ec32584f906f936ee2c285229047151c411854c991f11042258ea898771a648c64c2185760a5c7474bab897a168c8874b9d84e227625cacb0d161e1c0c55c4231899617241184b8d918222fc381889e86db0a341b64b818baa378c13f80a296f73d6c09c914c96db13148604b698d321a5c25a4b15962a2c5c3818abe96af0ee41dd854c918f231c07f4a6b87560ecc12f49f3818615542838f690f7a1f0c6c386c91b5241e2406c38f07020ab2336c44503a5190e21a880c8b5319b435385a90c851a1e2a889f2816b166405a4259853e30ec7a7807b04b21a1c71549a78aee0b443658626894709c41524261986a05c615e82c10586052467684a314d6269c8798171006e08841308c9f1a06030c1ab802920be1d443b2850701bd29ae1618149058233b42518bf121e6327c8908d028947340c15e82c302920b0467684a3134f447466744a38946054c7be44a3805a16cc82f874d0ea2361c3e084a309fe269c64f8039232a458c66785551d4e37541e083c704e2056c05f8e770af604dc18d49a78b663eb24cad195018a0a621e6c3cd1d4d12ee5ab84bb170126464c8897b12fe1bd44b94991932a269c37e8990932b1bdc387899494c300b45304a6989ba0b5c366861894cf40540e744b980ba173425c4a6189a242a252cc03d217a1d646cf4a43824a266a28fc51f0395289602190e300d127ce04091fc93cf20fc426830f1085278e0ed904093c30edc7054119889e04624ecc44f232d1e0633883e906b909261b08deb06f1) (ReplayFast.packedGroup 6 0x4732358c30514711aa67d5810b0ed204ba0adcd87000e056a350c19f05a23c5234bc627013a1612346c14523011a261e382f1056d19f60cf909a86db374c2a742518a0e158a019c03306d900960128250863f1b5418f46759fb216c2337c45d063119ae0108027186519a63808a028ccf18842374665831e3f5a18bc5c50d9a18c42898316869b0d2c1a687328c8309d46f3463d835613740bc8fba8bfb05c486d45f58bea26b44db8305138117d62fa89ab060e26ca2fac303061e26e20ecc1d903c6077c0ed88de8be315543fa40e18de21bdc46940dd8ad6069c42d400381c2000c06e45eb8092136479780031f7917a622890528bcb0e3c25c86e681af0e8c06b88008b53073c2d8457780763eea2bac3cb0322458415d456d898e43a22abc295051e346a202c2bb080a0ad227bc3e909ed14e6082853901f915160108a24875f060c1d742538d32094a28bc2710c4914561c28e9889ef19c41ed90c30d71128e1bf83890945134e16b802d1f4d0cbe0f1904086470c8c19744a386560bf4249448f88461b12244c02d1fb9074633581d0857f052486682bf14890e7e1c2910283a30e7c0e88e24884b00bc21241f382da07ca240c02721ed108637d842088ff00b424f446d876e1c7207ac67701e9119e223871888cb05b46d24443a1a21b5a212c2c5084910ee02b8e868867130c7e04431892e2caa210c62b181d101e26d855687fb061471e43f582ca095a197c32f05690fce0d58cce87e3092c24a43ef88820eac1fe848c87db19dc35586be87d710546d643e7888647921f2c12d18290f8e340851087c30f8469a846319f50f8622e845f19e50f6e1cd8780875f069c7dd40ed876603b20b5d1bf02d6078479a43a580923a5a1d0c5fd10090de645d8dc50bbe3eca1b9c29514b105ce0b9837286ef02ec9194373806227ca1b8c67f0b7107ce00680091b0e36240f94251851e13145fc42438486094400e436f870a38821b0c6d10e5d0d7e1708c208123135402481a701223f1474541f3834207ca19ac295117504b60c4873a821b04b40c2810c863f06cc6f386228557141c8408f0a8537171c6e24289a286159a132ca2f0ada282a129c6930a89093608188c70e4509264fe8ae3143617ac58c424585ea16c2117c2f305760ad41e382ce845b3e5c71a42078046141c262907284070ee45ce41ff88ae18ac1878862830308841658e7e825b3264086818b1819044e35686c6821f05fc608410d821a060c0c0410d993230c207dc4450886029206bc10b086e1e6a069c0d701a62782076c443063e124a069c0ed01a60522076c72715be1c8457c80ed1522104c3d540ed81da24741ce843a81a70f5c06983b701f61c8457c810d15220f7c1f88a9b14be110423f848a821b03ec3928af30e422be41eb80d3076e1c8c086848b08822a6c1f1810e821b0cd407d8a05116e0c8c53f83d70e46081c3928af30e422be416885f10bca22dc5738aed065e16b452f83f51316039c1228b1c81a7035c4f080ed123a22dc10189c70216082c4c581d70e421c94240848915f22bcc0698a910e460524086810f94be094c1238ae70be22812069c39d01a619c41f98dec821b0edc1fa83e115f22a6c22088b081f7035c4f040ed8a76035c07680f58e422782076caf90a822b7c2ad8ad281af19e4573867d152219ec569867715f2191c34f86a101ea24740768aab01ae0f5c1f883df07e6297c54d898b088240f42478329138e075c50280fb045e0922076c67d152203d448e867b15a61a7c1a3867915ce19dc57c810f208a1e4439f87d901d903d633d8ad30cee2be42a0810c81af03d453f867d15220d1c33c8ae715f219bc48e80d7073a0d7c3c887970e7e1f6439e811301db03b4296810d8ab62b7a076c91d09fe20ac4168ad50a8e1a4427b810d01da145c2c585a909aa1544269857682271f6433e8a91073a0d1c324857511362bb456f852d15aa1a443ef8fab094a09942e9410f9bde2a441ce834701f6067c21b81df021e2b4c33d85350a521a9456f8ad50b0e2814348856f02262be41f487090f0637cc3db82890efd044e1ce8113025a3534069898b0846297c116830908ca1edc3ca87dd0a2a0d72089c3d707b238bc54d410f9bde2a441ce867506f21dac3c98c91208a0f941ec8af914be2a6c33b8e3081f7042c087891d0a622b5207acdef15221a4c22183b713c21934324867b0cf22b4c07a8a05063e09c42498399054e04e40eb81090456092448e40f595ce17c42ef8af320b22bb2038caf7155601c454880fb075e03d452f811307ae401c573824d15f20fbc4c580ef06de07fa126c3af07ae401c57387a703ff17d4502411381ea297c0388a9101f60ebc57b81130f4e107c40e8a04822703d452f8af700e22a445558adf0e1e2be43958d51083a1eaa07ac0fb15ee01c454880f510261ee440487a515562b7c38783a5022607fc57c872b1aa2157c4c58407153610cc6ec41ff82260ebc1a78421131607a44f1846906ee271c21a8433061229fc54d8a05116e2e7420481ff16fd044e1f683eb15f210844c540fb95ee01c454880f510261ee45558adf0e1e0e9407d8a050226093452f830907b635ec4e3424d822603ec5028adf155624740f58af700e22a4407a88130f721c3c1d2824d08da10d421986b0849b0f5c17e82cf04a61aa2089c0fb140a))) (q (q (ReplayFast.packedGroup 6 0x2dfe086819d10a108a611482b496573ea461e47d785061f5a592cfa9187d2c7e02c85210a3a226a005c55100152c7602d8840963314bc87445738ae6487256acad521c9033e40383d1019d2c562aa8179212e4182589c2c302912c3e35b8d6695ef362c8014af59cda0522576c5b31e591ea632286530a2243523bac5b71f5900ce25f80328edb2ed407546cf85de44e2340c1890eea1b3a1e7c6c5079e1afa2b3c3e30d0247da235c0df07be0e762aa80c31e6a3bd42b380db01be11ac1ce87a90eda41424dbc4b71dfa26da573d12921b12b9672a861895c716f400e4191832208522d5c4d90b55223686f8e4686d70dac4464abd831a2b9246ecabd11b92b563e9876321652576770808892b305040ca82188ae325642b8895c82770a6409d45738ae636448c040cb819611da569c17f0fc9075622781d4957f05048c0814889f3153c27c854c957b1cc4223872889f313e40904abb89ba22c255cc18f04212a6e20d815e916300844584859832e2162548ccc3018e337a436c2a910d9199e39886670e5d29fe741873094a71aec2214a3f947e0c0c5294a698aa2060c2c7903e93fb27f40ce4a678042444a52bc7f3178513ee00d84fa88e311ec2388a2488131a0c20447db8fb6295c55e4a5f89be3f9a0d1c1a31bf643aa52cc02d2225291636c816694670b0c76090da8b7716ec73148858d6e28ca361c91700c627da356c8a51bfe145a2fdd07f0bf61ab438786fd16491ab62fd907f15921bd456244098d5a10243614863954a2bbc37b8af283ff218c52281ff1109291645183031115202e552880b151d28e6552870915e11cf637286df0702191c70542f985f21cf24ccc70d15b5142e2a9850a8f5706243d544fb802613ea37cc7050df11f6e38389988edf1a543b742459e7e0912171c38b05c510c603f843082d700c40b5457b807215ea348c6910fb50de62618378816b0b0c05a4259806e0962122c6290489268e3188a6885c70e5417149838d36268a442c305110922d645a81790312324a11bc983140e08da519c18d1e9926e63858aa691a706ec78b40e781ce439a45acc1702ea30a227dc4fb024122be1d5825a8543177c457407180e2234c1508ee6911f223c45a48d395be2b743758ada82430484291413b80a61a6426584b9027522964dc88a50e0e1c3446948a5914a1bfc45349a98e0a26a2512c4b913c72da44f14a1b9d861bbc3808a3291ab3ad490190250e1e235250cc851108e1c244214a0b9bde1a9412d4a059eca21424fed11d032d233646688d10dd6233a4f9cb11161e1bc455c49e39f86402c1cc471d91461c74467439f901a0ecc1cf49c7898a2e8a4e0c843109e1bdc42945178a2e270438686fb11a9270646686f711a126e646788cd0e06228a0c5c18b1aa126b625c89ac936f033c00e49a98e161c44565496195ea1c2c5784943889e46424a0c94112f2253c1818964928325041838305128525064a0830f12c126965ca89a516261c3455e49a58e0e1c1437f8aba8df31c4437c8ace93331bb43828abe84d32624134897081c34554070906b1149264e1088d21043121ce438887310dd25467618a19142522ce016916e912f264c4cc89a91349223e45986eb116d22362878100908300e40638f111e011fe658a82a116261bc455d46998d3245b228bc8a3114a1bcc45443e9911e225c1ee83e911190e7e1cf85170559113e229844f0c4d145e6bf85168edf1a043b745fba0fe374458686f7157110864a88b1f0bf6474a0c5c18d0316307218ec7f9063a210421086ff159926ce56e86ff15b526b68ad8fc3096d1f962db87e4935713147b44759807a137485e875901252656094803d22f5161e0de86dd0b0d247648e89ee81af077c06b498b88a640e248eca150de2285a22fc19522a10ff6319886c87f31adc1fe845f033e2e5c1fc48c782f2020e2aa808291730a0c03248b1807a0eba44dca670141216e05f801c8ef71dec3bc87731b1242723cfc0530f3d20b601a847290570e9c097423b80560d0c11d84ff1d551f9678587e504a120761619176902306244084813a1fe418209ac03906d2065409a90b6902316342a8907090170fa457847d5831a05e463646b58b6e1222139c273054d0fce0d383f28a17164c35a85648a07140c28587d4900b118c2c981f09007404c8178cce8feb12fc7b9424388c6164c55c40e781ce090a3efc6590c8e1442337c7d9051a2f6a239c0c7003909262398248887713547408c5e84470a3c68e40eb8c6619ba072c223007210ec8eb825f01ca039c07583668fbb00e40818e3f06cd1f6614a8bdc8f7313043d9c0271fc2127a3d8cd691b9a33923d5c18d17d1087e0bc8bec830305048c0412386d2065485c411982d2417a088c369007208841658ea7030244e410f83c705de046477289950222048409142938526118418c4797818e39da3cad1290e863a8a3c1cd7d1c891e0684a87ca8e771cec5fa477f9a9a319c6e68c6c8b4b169481347719e2618923b5ce4b19b10b1616281488e7f1d3c81746a1831a48c22d5c0491b121f2404986a1201908762d5821c8e7b1b74313473b815631fa399c139222d0d9e1b390188e4f0a7c8ca8f428e4b0f2c763472389222a7c390c6d71a8a117c0a4471f8706414a38ec6f111a11c6e347869109511c660948f988db3004c80d46d788b6) (ReplayFast.packedGroup 6 0x161c1f28fc31a7a0a54703859716ae07e48cc894e8adf0f4c62a80410a5e15ba1e9c7590b4631540118bb700822ecc01e8d5909ba33f466c906503121d347dd8d89033e3e1c16887951aaa131c88786270aea391c1e883d306da37923cac041098613423accc55008200f468189951ab216543ac8d890a5e3554703808f033e357c83285931b1e1d4a3accc550adf1d3483244ab8a5e1d0a1b1cdcf17d10b962618794812f032c01e808d012e13141038c1b23b23dec7268caf19521d143a78e63162644748308c94812f025c06582e5098a3dcc262859d0a0e3da490587bd0f7e31243e480bb0c6e32640d68c5a85cb032c89080cb186a13147fa40978196009c01e808d012e3314262820718363dec726875919521d14168874f1de6398a103c4c5052a32bc02f8c1a812f032c1b19121004e317c262809718920a5477f90bc812f137426285a316922d3401e80bb0c6e06b42a88f6918b61ef46c487c909560cb42e286250f320b441728139012e067c2b7821102d2081a1b1d121004e317c1b18c3483fb131c28e81fc9a7718dc8874cad89821204894874286db18d42d184c7097204e451284870d460db42214719807a13147e84363898a1c62065c36301962ff25a0c39d2381032e1b180cb18022fac3fa8be286c7032c1b180411972355402784d90092340c62a802920ca0ebc3a6852f1ab12b9e3908eb894bb32b41168d3a8b0b1244362897c80fb29747e3807d1fd10d8e0658ae706c616140278c9e8b0b161466049a787c6153a394c4dd034e163c2a889a7203d1616016804909b242141d7874d1c763312267c08d241d0d8e57380cb06c61fd45a0436381962b9c1b18e3502fa1d343a98d891b52368c69f8bbf099a141c7a88d610b2a16146b38635222a1b5473485970dba067c74081b305a2456c04a86a3099e3d6439445859c6a1d4c6d4817d0eaa1df47a88d610b2a3eb47b987cd100a164c231819f0b0a1b2c2f785f30e29368e3fa8ae68a5f16542974b41809e342a1b1c08d00be18dc05c84bd06c52b9e0658c1b0062013c62d8c350092141c7f88c5f0b2a12fc57347718d46153a297c04909b236243e4900d1b1a067c168877086c70d44075d215019f0b846d88f1d04f22e92065c0eb17fa03ac06780cb17d61dd45fa433f877a0542075c0cf099248f428980eb2002013c179cd591a9e340a075d23d0a26032c26480cf01d64004027813b05e6327c6a78cc485e70a8c13082e99e82385a151c20b058204ca105cda3186103ae0298699247a132417e80b90c6e0cfc27a90010a424854821852f002a01ec15182e9174a189a067cbe31b4a3152065cfa905e6033c5fe84c716d22fdc5f58b350196300c6e380110076016c7d68f7320ca16cc2fb87550e9a1e3c6c4808f180e0d8c58980eb0291032e59a84c716d212e434085511b4606242839065047a2fc43a9858b0b1a36a460390d70c6a47a435984430416032a340c68117d9033e067923c8277013c800923d0a26132467b8d4f1a81033e29080530d3200dc0678edd02750bce1798be283fb07f479342f3806e014c91e86991b4a14845a082f29b4b1324800804f1836317c61a8da3a1263c82179c13b019f0bcc0678e449b3b0efc1cc4d95a026339a22fc011002e117c7e14d918c9647da3ebcd3f1a56472c7c0476b804234f473190130ed62c4a08cc1190f8e009c01e806911761d140b4874f022e398a3abcd611b3a34ba08cc75702321f5a08bc2bd022e2c4a3ebc0270eae1d2c73190bd1f6a0af43eb8b129933136464c8f8f0659360633f8df4937f0654834436386c61b3a49ac1711ee917e64bd89790bf225c246cc1d911b226fc49a4d7f89923cea4b1c94109e625cc4b18303129135ee6728d5d1a6e35a24dfc12503d623aa49cc633180d1b7636e84eb09d2113c2c2485f833230944214779834e424c3bc913c90af33842f58d60904b0d6c41284b090ab217c42a830f10ad09ce772827300f123ae47589bf03ca24e2083c635020d023e2cd86d51d02023c2c24d5189fe15ea69acdab1d9d348e26480531b4534860c1810e9a3716f4614471f996613cc44b41c5818e071417d83950e3d295e26f81a714ae205a67dc2d702e2203a529c40f02cd0b161628bf48faf04943eb439d82ea0e72436d0d114a51c4e030886c8ae7064c2b940dd8dd2037206bc10b01ad16462c8871285c70e0c17146518b6635e21fcc18507f1037630580dc81cb194407247138c621c4a0b5c50702d500ce317803299e743cc58947f78b8e1fda674cbeb229e0522237c72f08de1cc2661c179011532663ad87cb223d324e0138c91898a0dca615c3950ba242ea4edca7b13b60c3c539472383ae1c8a568c1a7034230aa466c62d1199109662c8c4308ba31321acc5c715a103660c38359005a000c06c849b001a1092647c1490d6e3512636c14304e5319e8008cc498634004697408996260222614d06f22a644ea610c063105d1e0e89c878290db0bf414a886c982f00ec72e4a3388b628ca57bd0eb03422bda60ac141042d222644490f286bf43241af4ad5858e120c6ea8d7d05a216042c28513033e2b52609c18f1c51303e173904a981b0a0c77845e98d2a17a25fcc03908e52fa67d48d22827f3ee409f8f0697b70fcc7f14bc380c628425cec28f19d12e5e3248df6972b1d3c3b9919d205d)) (q (ReplayFast.packedGroup 6 0x133401a804909b200b424b80d10102033c0af858b09e620e457f808f0e9a1d446c487c9069a1f046c6900d0e36439489182d301ae144c27f889d0a962bac081415f828a045e047874d0ea21f243e090e51ede448a067c04909b200b467b83af1a81023e84285fc80fb01f45d9808f00fa003c04b832b05fa057c08b8bbe811f003c03e834f06aa025c01a814501fa05a45d9905f0e9a36240b7407d811e3554067800f011e01f45fe84c304d5033e067808f1a7901f6027808f019e003c04b8d031aaa34f40c185eb19b201f4297874d20ba022203ec08d001e340c2f58cd9030634f404b8d5900fa069c589895c811f033c0078097011e057c0fc8117843a12fc7ce811704d70a542a24117805a2fd42688a610f7a2c4c0ca8116843b2fdc7bd83791a3a05e40c68abf19a9057e007809702be07e60d58c011a7e00f43eb8119852a04620afc00f012e052c297874d20be057c224414b89b2050c0a5893517e1052e02484d9005a060c1d783791805050e6a08bf7116233da05bc18306f1023e0278097006a003c067808d0286342c69f908503061d543a687530f5e36240fc877d1ac20d4436e80b715ea052422d808f0332147c5878584811f031c1fc8d670daa023c311803b029502de2ca8d3f1a16023410e8d670b2618cc402898f034202da10ed05d0a3d07e63d08d890e51050e0a1844920be1d3425f84d08287050c297874d20be057e82e8f7c8287012426c802d011a01f40af8f7d07e63eea03ec4cd028a00d406385730326050c03e90bf04e503ae0c9918118d9033e0078097011a033c0a080eb03f2168c8878377097a08745fd8d47031a0d8a10ec0cf03f2168c88784bd012e05041bb808d001e03ac5fe8149004206342688f4a83f3013c06740eb9756017a067c00f019e07e4075820f0e9a14bc6aa420f9a0640c45fe41f9801e023402f80eb099e06aa075c5bf019f003c07581f9019e136409141f9811a017c25f81ab898a3002075c4cd017203aa0b7c08d1efe42d20afc8571a1d048e6818d5911622ff2067ccff1aa62aec5fd407d8792113c0af400f812e01f4067800f020f131c6e38011002e05042d1851d0a9a07f4915859703f237bc07e400f801e01f40278107024618dc16782bf0552083c24a8e0913a5048e083800f00fa013c09182cf0552083c24a82bf1412274a091c00f00fa033c2d1804f221e12f45f18c5514ca009c24f87bd0f7e1f2464c8c5a820f025c03e81410b460ddc007804f17c63154027820f17c229940b7400f819e01f42d180970282041c31a800f098e14748168f271b8e1534411850f1bea37bc7e6400f820e18d43158fa9012e01f40678dcd0b46013c5f0800f17c6048c6218c51084a2ed414a84d920ce0c64168878704420aec6be85aa8247316c01382e4801f041c31a82cd012e01f40278141032a0dac1b48135063e003c5a181aa801f050409180bf236e13fc5f0822b0102009c62d84d90982003c24e87bd0f8e1f243a5832d04d613643e4871b1b120d2c6c6900d00ce42f421f810b074e087218fc097026a0da40ca8b2d03570f3436782cb0d7e11e421741079f52025c01c80cf00fa168c02781411cc2041c263851d205a12e47938dc70b0e15342878df50642117c8f683b107763a4475041079f52025c01c807d019e013c190831f17be310c628852f052a130c3c3810718b206ac3b68c4c863f0c7c62d80270956312218fc04f17c506ae0a0819506d60da48ca90f322720f341cf831f0d7e46ba067cc550356033c03e804f041e0aa46248be314ca30fc24a803d0ade13144fd91d5098e13c43a191ad18b506ae62a80970072033c03e804f0282317c6248be309ba009c14a84c5149206ac616920d0f39083e3378bdc82df1ee462d40cf80fa168c04b80bb0c6e06b40a0923305c23c746d880cf04f2169436882bb031e412203ecc5502de01f404b808d041e018405e856f07a630d40468061017a07f462d84c1020e15d40cc8c2515cd07f62ca81fc8aeb00f426090f3232a16cc14187b28adf01845328495055221ac03087d887a701f42ca8e6102de083c0308027012e00e4190818518b60b961728c48841f05bc03e820f17c630d46168c492002068462d900d097e1d7c083877d07a6318a28fc5970a3e39a2107c16f00fa025c5f18c350b2a40042668c5b097e44a408387bd18c63dac2c98c3f0d1a1c8a0b7c07d012e05bc1078c35011a18dc0e58595004e00f462d8c2d098a13642978cad004a3cbc3de8125187e02fc6a8849c8397165426381ad1b8e1b7402d81cb2455083e03e816f186a025c17e832b0b2a18dc7308185098a009c01e8c5b0a5e041c3a187bd18c6127c2c98f1b1d3906162ca80c9098e14741078f270b0218142e486da82df01f431b85bf17c501f661a8c5f00fa061401391250eba1d1c0b74185830a1314892875d0e8e00f46d38b24830b0094595416f9cd63122048c5a1180d01f62b78be3186a13340488ad1189230b462f8b490b1e15440b784dd10521dec3f0880503e2446463184570d6618d42d0844300fa012462d4091899a025c6248c5f0b1e41740a481850ef2024462d456f97c618dc04b84cd006a051405c91151afe033a255c4ab1d450f4e0b788048197068440240978196025c5d9804119722edc3ac85a307a615bc6aa84c70a3a1f140d68dc7221e) (ReplayFast.packedGroup 6 0x3dc2116c289030e01140148cef098e3bf41168497053e386c8008053006e33e468881710bfa1d543a687510f1e1d9400e80bf03123dcc2838fad0aa208f434385f70262037c2f7858d0d4e13dc18c429f808a08b48908bf2851301141158f41051109ce0228d02845b003c6824187830e0114007822d1a1a1fd4682422d845a061c0228d0304e6342a116c187008a08b4685429b8b8e3d044624289808a3eb4681427399ee09ae0b884d2845b061c022808d241e340a10ec4cd0439002e3d08d8909be002a10ec0b92429061e10e818704e608b400780290092136481783af0e9a356c2ca912904d6130c5ff426b817201041a8422d84e6061c1358049045a3562135c273009213642ca8e350e9a3e7c3e4826a84e7061c6aa421d830e355410e81870092137c0be802901a240bc7dd874d033e36243e48d9f14ba16542c1826b8a26171c24c421d801e35740c3c7f5030e34fc7d6821d0b6e34aa10ec08d00be12f42838fad0b66087471a87510e8e00a4600803d02520194606899a843b02e489f829f1f9a01ec1ab8a42830f141c71a87510f8200a424e8187001e12fc6b241879c6a1d346c48af71ae2471c6958cdd0c5e0b5c519911d0291036606c8f6a8017163c2a881a70016184480f408189be33ea022c1870102011401490650ea21d1c0078295217a13146ae421b801e350a0c3c21d030e168c887821b0081087669e821ba24201120fec69d23d90206022803d0102367a0e6c00f1ab9061e0c4800f030e01146ae81cb897a0a6c72c4187897a3dca098c18905110116022804f17f9041e0078c04808b0234007804f008a0bf4286805f167212f42d191eb097e30040838c03245614746e38f27037a160434e8fc2820f141c068856b0aa2041a023ce95097e1e02022c04f17ee07340278045180206240fc4045839a013c0fe81d7098e072c0228b13008e02063ad874f20c9011e0e6804f05ae137c049803b1b8e44743408c02808b131c59b8b3305ae137c24b80290102436c3aa874d0ea21e3c3fe8d890eca0c546fc8093200610dc3f7803b000e011c02287b710ba371c39c879b0b8a300c3b486170c32101c4d181310c0e10e4281818701b507f60e6804f238e2fd20fccf291ae10736007804f1809072e7b985ef1f5906de2058ec7032d012e25684a900961a420d0c3110c1a0c620c2c46308b61ae2083cbeb180e06dc60140d7909a108c46740b7824a22e203ec1a100f9025e0948463161501f6806875b0ee63ef40b687e8801f025c03e80b7020e035c05b807d001e025c0c2803d0042356426e863d19b23c64065819f029206346de4185812e02dc03e8b3b17fa035e04b80b700fa041c06b4119a00200e4190851d0b32050486e8f271b8e15348f6850f1bea117c71686a307623a4450540d7801e02dc03e80971676131c2d18d3b01ae046401e802d029618f40bc8d41098a0cd20a5ccd5022f131408b4119898e168c69d8b690282063c0d880cb22d228941c28841219a3f2427f8b6c81af025c05b807d1676003c06b8c0317da087c40940d7898e168c69d84b916d22cec0a0818f036245a45128c0317ee0e144208bf517621d4c6d480cb02921a84603863508ee0db435183608197168c0a081b1098e063c8b48b69144a0e144208d3b09722cec22f847906ca0404154901d077d02de03e808d016e035c06580bd03f9032e03e80d70196025c04684c70c6e2da40e58bb30309035e00780b70196356426e8122819702dc03e800f012e02342638119029602f4067817b039a035c7be905f0e9a1d4c6c4877d17b6032c68741cd82f600b40e68d41011e1d443a38e6a839b031c0bd84dd1a92050c68a817122ee16ec0a4819f03263be20bdcbf717e2300c44c808e8297003c0a5815f811a47620a5c09700fa02340078119016e2fc4263908506661d3208cc4c716d207f485382fd0c6e0cac0c281ca819f18d488a40b7816e01f491e851309964004681807d001e353c6ac40b7812e01f406a879f247a132c0a29001001e00b405c80cf10061d3405b819902f6046404681cd029618d42d088d907ce3b6a0a5c08d039a124439088d909e614b42fc40b7801e00b403e8097019e200c3a9877d0e9a400405b81199efa333c4148d0e816f48f428d85130462132c8008d4f030602dc5e380cb0c6a1684075c47110d9032e67080cb1ad5033e03e80970f3e003c05c923d0a2603542658053028a4004063882d043602dc06784491b3203ac4038cec81d7353c4038d2e819f031c01a80ea816f1e7c05c813a80fb01f4020807d001e025c05b8637019e013c0fc40cf80fa02dc00780970c6e18d46b38d3f1a16023c23181830b261d543a987af0efa07c40cf81a119ba457490e83c115ea3fb40a440b780fa02dc04b800f019e373431b85a3009e087425f8f9d022e41840bc874d06f2452c5fa84ff0b5608848db861f20e9033e31b804f0c6a012410e84bf019e0de47ba81791626417408b40cf9f3a00b46018c0717ea154431e858d022e221455f40b780fa18dc00780cf0232165425f80b722521d3404740b797ee02dc67b4119801e18dc0a541179f3a2fb408c8cd081af335467b8d371a81033e03e800f012e033c04b86350b2a13340a28637001e035c25f811681af00b46a28cf7097e3ef40c18593130233540c98722819f18ac31b8145097e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14004821b005a003c1608b131a6244748798ce501263ef46b2400982e233e2002c00f1a26022405b8035000a002408b800f01fe35a208bc00f000634dc1d28e971522305c69640ff801202242ca90db0e9a003c70c8d648013003c05b90011a4635ea002c089001e08ac72d80b7028a00d4044800f000603fc08b90db1c3e360c3aa874d0ea213fc00481f30f0a1f0474b800506ae040c0638ce320023db45484117801e344a07fc00f050603fc1468cf881ff02dc06a822b028a00d4044800f21b6387c3aa874d0ea213fc3c287c108fe12f46ed86d9007603fc0818e9702d208ec0f98f6d1ac6337c2ca905d245d02de0078003099a013c05b923d2002144c08b8ca11a9e331a08bc089009e02dc016800318ce002c64f40b78112003c00180b71992000c66081f9030609aa05bc003195d02260018cb9009e073405b8d031a7a35648008d55030617ac6b88cd90eb641743a78088816f34f40278d0302be003c6ae88170eb61d3c0d38ecf0586052482e8b9519b1024e06a9153112101160be8117016e024c02284df0c16048c6a08d3d19aa031c0a1817b0b4605040c781b11f121b9c82e8149219a0b3c0c685710b75048e0be8093008a137c04691d90082048c2d18b8b221e05240c681ca82fb045c0498003011a32bc0bbd1d91971045e05b8093008a045c66c8f1f0eb61d3c0af8e6320ba2ed20afc0031971045e04980451e3e1d6c3a78e630586057c08b905d0291045e0228093016e045c0afc02105fa037e00180de816f024c0108045016e05dc6a6815f1e3e362c7fc415f82ee057c6a0417782be02dc049802120f61d6c3a7817702923fe469e4177a0f61d6c3a7905f02ee05220afc09302be0084627415f82be356205bc093004200f402284df000605f43a687511b121d1c6f4907b1c1e297c168819f0302061c64e82c90b4602ec23e833b016e085a0c3c181012601140be874d1b12297c83d8b8b1a1d0606049804502fa1d346c4907b1e3e35020afc15f012505f604980212025037e6578c91197102562a88ba68127300c5fe802d008a002c5f880df180205f40a085a317fa011430584c701262fdc8f58377180e1b140a486cd0d6e16348bb8b17058a3d8c24140938b4605042638c3b005a137c3058003011a0bf416b818117ea2ec4160874d1b123e94049809517da00ec0cf818f036221743328ce921560f2c0c682cf12a9060659a8141044206046278bec830300e40d88b1d08e505f60018bea81bf2ff40228053811a483c25f8ffb17ed011600780031992003c0228ce5020e003c0298d5d02fa06040a085a301be417c0c68d3102922ec41bb8d42830300f426e8021075e344a0bec107001e014c6ae803d09ba00841d78d1302f7060406f905f031a052206fc18f0e9a36247f1819f1b95036627f91b680a7003c6b44045820e003c010803d0c7a35a200ec02120261d443a3874d1b12000c26c84810bd6099c8ee400ba05e002c3a6400380a6061c263800f003a000c71a874d0666061c263800f00060114068851d0b2a371c02d827f0cba192428890f1067e151a029c00f030e0344029851d0b2a48ac2c08453098e3c9c28e8b690caa09fc8f6910b1cae43c203cc4c71e4e2da4166863903f9014e00781d28007003c00e8187099248f42898d4f0006014c3ba8c3080a7061c8008d588007003c0c3900100c208b40c388910caa007471a87510eca1d3401b80530d32132491e852102f6000c06c812500f20a648498507030e386c264801d02fa0114014808d1dfa00dc02980d1100e3ebc4db80bf05960f4406f8e83033a35344b783df131903660c384c703a63bf41168037030e014c42d823c8007061c2638efd003a05f41448e350ea21d943e0829f00a622446ba80d9006e01e409285071e16393c00140d9803a061c2638efd05120a7c4488d7520ae03641054297935e27e40f189ec841738d43a681870546424c6a040d9830e014c71a87510f821d9426380b9169e01ec105812501b20a5c0a4429f83a600740c384c71c6a1d3419981868513074c116427f9fde12da116c187098e01145fe923d0a260bca0e9c01d0e320a7a0bdc187098e007402280d102f601840e98c2b051235d42e8838304fe054480e8dc904590a7e4ca8d58845b04a401e822d1fa10a260c384c7003a05ec27f8045096a144c179817d1ca5074e068910a82f7061c26380d102f612dc25a805d221905ee0c385210a5214ac292851b0a26131c02280d10d0a0f8c28886470c920a240e9817b17f9074e144829f0c76061c2638efd003a05f402280d1011a22442e88d7520ae0e0c1c785e50db2074c395848b05a6065c4c342d39df2105c20082b2853f061c263801d02fa0114068808d035a237405e86df053e22442fd88971aea1244336819708022912144c187098e3bf400e8289035a237436f829f064617ea144c187098e007431c86df05120a7c2c98f8c853f061c6a78d6a8513061c05c8d4f180509ce2c987f8845b08b449385f711ed08b62f985ff11e902060318a2e803b01146818081003a0114046805f098a2fc2040c22d003a02040228bef224209ca040c04501022fc200ec273051201146768037030e386c02984c71dfa011400e80bf19ee00dc0c38053045a01140b882d70c5e17f43aa87510f1e1d94189828300f2049411ec0290312) (ReplayFast.packedGroup 6 0x463e41078002322207fc00118f103f60008c8a81f300045f240df800231fa06ec00118e1036e0008c8c8187000459740bb80022d9a05bc00116c9024e0008b54811b163c2ac407d86ca3afc202407990de0c2443f40678c523cfc76f824480bf053410b821108f2066a018c0c30aaa05d4018850720ca2c54098874d0ea21d4c6c387651b5211ac775405b802e004407e4049838644245b740478a0214143a0402380323e2a001c023000500f658f90e8804b1c2456f400f898e2da2001c12901b500060008c550002000c0128c5f2002316c024800f18c2302c0238f450fa6306c61f87630e4e35c462440258002003c63084df0006013c61a81a7007a312410e80b918c602543f587ed0fc61e8c0128c5b0f3e31547a88c1a804b0004007802518c100f60008003009e30d42c7800f18c2205c52b875d0a261e8c91e8c5b004b012474a8c548007003c0008c6117c631540018c931891000e000803d18b6131c0078b49169a13140128c3f000630d47fa8c1b0072017c02d8c5e80bf00040128c3f098a00f462d84c7000630d47fa8c1b0072009c0078fd3225e144c141827f096a16b47dc40038002000c2d180bb23d6317c455858d18c500f6013803d0002003c630808d1fd6011c1038027007a00040078c611d2a2adc7f587cb187e0a0c3df8221058e00e477b801e80bb18c48c14053897a3da2022c2290cc5007e260849e800b3da43e18da90d921ef46c380310a0e05cc5a04003803e000c0008005004e0114262837318910116007800118c1007e007800118c2003c00f8005007a000c2cc8001098a316c7a28047187e306c6e68b8b15a9007e05d85990a3a06b47038581037a01e2002c04f00022f8a001cc550003014c0008045000a007c001805d05ae008478f875b0e9e137c8189013101e09846e6814b0ed50176001803d003e017469e8f831a39017600f805d0292000c02f84c51a79017e002800309be00840c680850e9a36246f482d905a21d443a387550f5e36f411080530072007c01e88bb00ce0a0c08583a71baa0af402f85b304be0d5c15d83c104660fec0ef86b7173e2e6c2e1405f831a3ecc69e405d8442014c00f80050c1602348ca82cb1f5d014e0018021000a007c06f40038002000c5f5805f000a182c000804517fa014c8e38c0117ea131c6e38f27007601747ae8d9f21e61d6c5898f9480bf000400f8bf680b7131c6e38f2700ba016c7ae813e803f007c0008045000602345f58bfd00be01f40cf80b71b9a2fc40c18092816f01f40cf808d00022ff402f821f012712f40168001008a001426f84bf035615dc6e3407d811a00045fe805f008a1654703802b897e300200fc01f000a0004022808d0b2a00ac6e68b8b064e476402081cb221d00ae04691d9000201142ca800509be340c10781830e9a36f43e4819f1c0e364c6aa401f800602340bb4005801e001200ed031001737ec4024005803a359400281d7011a000400580bd008a165400184c70a3a3c9c5b481ad059a48ac2c0845323da395c2a681471991002e000804505fa007c015800b098e147413f8657098e371c02e8b690a3a1654915858108a61b848f68fcb1c81002e046801d001647646ab402b86562eea00fc08d0006002c8ec8cba803b00040228595000a002c81888a10e99002e0008106800b00140008c04800b357404691d9000a344c0018cc9000201142638dc700ba3c9c2ca851d028215347ae8b690caa38b40058f7b1a61002e28e81410a9a43746e3805b00ba04647e681bd01f2084c6f74005800633246b28d13068a0004022856b0f622f4c00e4001800a02e402784cd001e000c000800b20021e7c91e8cc71b0a3282005c001001e35940028001001e02349078d5c8003001405c84cd000216fc00581450c0247ec916400b800a000480080030016133c65c400b80063302000c00500060004005801f196e42143a687c90006302c6338cbe803f000c002800100163564266800501721d8401d879f0e4e42143a687c9003e3a54694401f9e8a3582005c0b9009e133464e8d010e4e1d843cf8ceb00763d1468440018002013c001801f193e013c00280b900021e7c6854001800a0874001800b000200b4015807d197a1c9c693407d89be069c7df87f30129007e02484a50aa2001410e80b9099a003c00185c7003e02dc0c1800b034e01f4049895d005a00ac66d87cf057a32f4693905d04b2212a05bc21d009e328c68387271e8a33c2049c049000a087405c84cd0306002c0d38fc712ba00b40158125057a349c8fd8734803f171c25280050172003c31680b701ba060c00581a70126257400f84a1057a392206ec005009e000c046920f193502de05b862d0b8e129400280b9009e003c3938601055e024c14d40b78c5a171c25280050172013c00780030f9e024c64f87270929024e06e84e7119102267fb8094800b0014027808919ee03fc8424005822e013c00280b70112003c1608b1302e22bdc82e8cd121e63df404981f919b9045e266804f000a02dc0a280350112003c046811705ae134c86d87550e9a1e3c6c48d9f200600ec6ed828306220c4c31881231a1605bc5e08d6715ee205c0ef81e30b4233746b081c51205048e00790011a460fcc6708af71a1d045e04490db01ff1d343e48005011204ec6058d3e800b013c05b8089001e)) (q (ReplayFast.packedGroup 6 0x6460f8e3701622fc40b38e8d089e1b8c6f286590c8e391c2888ad717da00ac09d8bf71806068c6034167803213ac71b412185ea18a402e822f1d5e3e2c1678de50796102c74684e709d60bdc71b80a516f6469a072c02b05ea088443d8e2705ea088443d821b1c8a18a402e84e709d6138c17b8db51c6e02942e9801108961974885812101ca3f2c411404b908e227c20d88c0807b059c00b8e5e805700f42758177009642840158bfc838b374c037c6bb081e108c7ab404b838a30140bb8bfd214230042e384d717c6125c000813b17ee01fc59981770ad601bc047914b1f661d342da87c90096154c91340c38b36030a0e2c03d00022fc409d8bf702ee16548508bfd180212fc06184e51272301c2c98ad8807b000409d8bf717c62ce459a8177202242845fe8c01007a12fc037808f1f3a1fd48a5874d17ea2fac27f8d870f92071417b82f9073239dc00b80bf018e028433e8bec838b300409d8bf702ee301431785c71d6e232401d91d1014500f60bb800117e242846008bfd0b2a04ec5fb8be309c600f40e19217011e3acc01d874d1602301209dc1770276300c0e290a1180107160bb80b305c604ec601901116722cd40e5839900022f8c037829f0f961d3c3df8bfd037612fc7b6808b08fe3da40e282bd0b663e145f5429f8276300c0bb80b317fa0a7c6028e950076365a14fc24902ed04ee0bb80b3053e301431b86151ca2300401d84d517fa12fc09d87cb095a1714776413b97c605dc059829f180a18546008bfd097e394402a801705d6029431b82e316722cd43df8f6d1ed2448c0e28beb09fe113c09d429f853e30040bb80b317fa365c01d8f451dde071214fd0ef02ed0a6e27884f315bd0a6635b82c30531025626d80948533164c0c18d350ac903ce14782951a31000614c80f302de03cc00081171b9a1f140b98143046a09640ba400181e6046407981730002131411a400181e605cc14d811702f20a7c27f8235028200047a98174853f05cc8a58116853703cc08b80f302e6050c890823485330a640798234853303cc144c11723b205ca11ac04f02ed06ee016802117f903ce05890290032167414480f30376408c108c44d057106ee15e859d037602c4808915f00ba46ec75f8dc305e20b7c814803b0022005c14480f30426431c7d0814d00be084410b89bf02d20f5408184ff11a63a4c748851323e216cc546804118b6318426b8be3004e13047a440f380ba167c058915f046a02c42cf81bb237603cc399428da18a2fdc111c29504450a2605891b884ff19dc35f426b83f62c6a133c5b71abd099682f8ed71db1086e17a8e8d1bca39120d5c21b0e121bf451a403d84ca05dc0eb84bf007a06aa132cbed03ae2fdc5f1826502da3ecc422819923c6065a132c2a9092a43145fa85b713f5098e23c80b11d99097e31a918e84930bd40598ddd03a508ee168831684273b1c22690e0839707248b941818dc2072411d417b918622dc27688d080df05a47be806f07ed052e7678dab223104fe0a391a2827739dc1cc40939dae023a000c56b097e3e740218ed11eea3d543a282c309fe1d3c82f906100023dcc72581ca80030624000813f236e04ea02ec09300ba06045d98b49166a4284360832b098a0a545df8b7704c63b5c83040c38daa1a5a049c05d0b2a0b340bd818080bb060479f850d17a20e2c1bf82fd059a0174049817b055a19841c68655170e148c1c4865b0dce030c0a5862f04ca0a5459a414b85fa0e2c1bf82cd00ba024c0bd82ad0c5e052a0bdc0ad2475052e166865500ba2c241c4865b0dce052c32f864d0b72177c582414b9422283c3078a1681872d145988ee9177902de2dc8248812701741c4865b0dce05ec06180930b1e0bf41c4838b05f602dc16686550c5e2c2458886131505030e17e838907160bec05b865b0dce0b341bf804f01861954156862f052a02ee5178a230c26277a02ec3890cb61b9c2d185a100ba05ec05b809301761b34109814a80bb16841c4865b0dce097c5eb85a307160e241bf838d063614342d085a30b160b341c5838906fe0e341a782fd08c6124c02e8bbb0aa2099c135850716e63ac459e802716a2068c585888516fa04941038ba884d70b3432d864d0d7e2ac2133c2cd0cb614d452a831c84bf16842d183890cb61b9c166865f07162e0c5d68bcd179e0cac251863108c6097c55685250a6a14cc8748ab310c6175c5de84a71585097e2d085a3175a128c5e7832b179a18c45c1846304be13fc7588b31098a3a6a12fcbad059a1934330851116d6141c5564213859a0cac2518463042509662608f72847b40d4373823b88a20292116ca2f14561bac51641e1921e2a7c0f089bc84531304107421b93ee1bbc4fa42138c622b220adc555093e1ecc0ad87bc805f00bc1458129201e000a107c0430f65082e3d08826840f064c08041fd8aa2163c56941f98fce45aa0f9c4bd226d074e16f82e30ff6365c052801906bd07368e1905e800300043ea41cb80021dfa0e2c0010e7506f600084ba8363000463a41a78002292a0c7c00116c1061e0008b5c830300045af417d80022d8a0bdc00116b505de0008be682eb00046434173800232120b7c0011901057e0008c7a829700045ac4143800231a209fc00118c904ee0008c6a826300046394123800231da08cc00118dd045e0008c088217) (ReplayFast.packedGroup 6 0x2f40858235098a271c86080d9034d02f60b786c5162605248bb86b708ba041c000859509223ab40af40b5809e036a046c1730216045c8ec920f000a02e43cf8174809f05cc06580bd007e013c10e81170362417c3a687c90f4200fc266804f021603f40a4815f02de02343178175016a3a54141803b1bb502f606585a10216052405e804f028a133410e815f02de045c0c1908508b600b458987550e9a1e3c3e480d502ea12fc7d9914b09fe151c28980dd0506177c6ed803b095d037622d8635016a0c442ec82d10952370485640d5899a18d408b804f02be060c10e816f0b42017408580d520020a0c083831103f2052c16884ff0d66189c87c846d088502f60658123029218d42d0810b000a009c26280dd02de0a5408b818d16263e7405e905f1f66452c2728f7501be05043a885b309fe05d43a3854f097201a4716803b13a2039c11b4123819616840918635019e06b42668175000a045c8ec816f16263dd2091c5a1021600fc0278145099a087403d84f5050618ac0a4816f02be02d408b40cb8196001410e81230067045c027810b02de057c04781830e9a1e840468175006612fc444408d81fa013c0af810b200248f469181070a26023408c4123899a168402e8635024612fc0ba8231247a146c0754123822e13342d0821d02de042c0a28c3b00ba3e7408880de8197045c06e8061007e18d42d0810b098a05bc7ce80df024605d40d680bd0002050484f80cb026a0752091c4c51f3a037c14a810b23c6083a090c173241e05d208dc8d903b223ac0f381e911cd042e0a1810b0236001465a81728217042c000815e8237050c08581732002045c3fa81748217045c08d814302e6042c083411b809e045c0028173098a3dcc0a1410b9906057a07fc2e1174a3c72072c04f000903768ec8116806700cc0c181a702e63ecc25f8174806703fc09880dd024600cc0854087860627fa01fc03f02de0a24002403f822e001401f80df17621d443e08f4702e500ae15a82bb080a0f1c205802a807f088401f8117000a03f40438173098a3dcc0a1906f223a16cc7cd8118810f2c4c8a48f5e807f0b2c0b981170292001401082bd010e1d443a387550f1e063c0c380fd1ebe0a5431784c51db20b5405a83191ee639341d1803f21ea200205fc4c512d50016002817681231d343a98d870efa119203fc1af032100ae7e58100805302c474f80a3014211e48d84005800a2f8a006c0b104c647ba002c00d005604ec59a8b39000a3014018802917f900c68c982f51c6e0bdc052801900aa3abc7c5822f07960e640e7814d0b4646ca014c029180200340028c0523262fd409d8bf701622de40474029801a0014602919317ea0bd40158c0302762fdc6da8d7701621254154819f011e2fc42db828d0ea6060c2c78a0d0efa46240484005801a00145fe80d10056300c2a88b37166604ec5fb807f07ae125c0148bf10306163c52c905f0eaa1d343a987cd1fbe101c3be8da90c0e45ac02385050ed2206435c8185100a1b34318811b034a1c541d4812e805302c47bc821f032a182c0158c0302762fdc01891b70282168c4ac8bf520ee04048d482c1180e1044653400582762fdc0068beb17fa00a425e9137000a0b045f6911d17e900a60158c030c162fac5fe8c8317e2168c01485070aa2003401880bf180e163436691ab15fa0af434486e4817f30043058031016247a45c084bf06b100a60158c0301ca2fac5fe85070052154400683d700b202143a687510ea6361c3b28da904a23d441ce8bf11a962fb2006cbfd17c604840b38031005604ec5fb8c030292063440e8c070b4204ac2c78bf1001a2fac28391371c2e12f425f85f71802016442e8d4b0546066c4a3400d82ce00ac6018149031a0484016808b02762fdc40e8c070256163c5f880b10b421d346c3855116722cd40188f7902822fb488b819f036a05640ab83c1017e00347238d991d7e39dc5fa412b82762fdc0158c03103a301c2d0818d005a022c3a98da900fe125c3a68fdf0c0e1df42038d870eaa1e3c2a88b3716722ccc59a91ab0aca158c5f580470ed206845f8812b01623de40a0911717da237c0cf81fb02b20f7448841a188b63a2c0d081f5034a20aa0b3c031005604ec5f18bf7180630140a481670aa20bd410d818d1c8e2fc45fe81bb20be0f042c7845b05321d4c8d58233180e1df45f583570c6a44f40fa888d033e049406391df183d0a8e018813b04ea38e210dc2f51c8e02c46da82f7014a06bc79b412182762c4c5fb40f99d5e10347c5403180622ff2072c18317e2087c0b480f90f56352c0d780171df100c65f1817700620a8c0188be3043613fc0728b1305822fd457690f281cb00c4072802b180615440bb8be3005a2ce459a84ff11660d0c0458a6902421d343a98bf11b0e36a47bc85a30282158c5f6858d180e445c25f819f0b6e300484d8bf500b22e1c82380bf0072475c82b403181ca05dc5f184ff22162fac0c480311166048425f8c01170e415c823403197d62f8c10d8b1305822fd488e803117d903e608b818901f10a8e0c1821f1ef22fc210dc13b17ed039627f8be30436039214fc385239e2d5a10dcbfd0c6a059c0908a51222904860bb80b102422fc20b3c13b057a05dc5fb8e6705822fd2072c0e502ed04860158a691805039617a8be3005604ec5fe80e50242))) (q (q (ReplayFast.packedGroup 6 0xcc2d9808502b202bc171815f00ba2f5472d8cc9011b02347ad40d5806602ac7b08004816b00cc088808502b2168c05780ab000a00840338d5d008233640d68d5501fa1d346614071908e01c441740b39a061304685408582b601742ca8e61006602d40888067015600140598595214240440e582e309ea0e6425e80851a16355466e8f7d039a452c7d987671a5613fc2d981671981021601980b30b2a13d425e817301560014088802100ce03547be80850e9a357407ec0330f9202ac6c9800481ab00cc0b980ab000a035468989571dde33b206ac0330222019c7be8173015600140108b93010a452c7d9875109fe1d1c8ee828301aa16cc664813f1cb502d601981730222019c05580050166428480881cb05c60e640c280430082130405a8b9301aa3394664816d1f06452c7d98d3109fe16cc0ba813e81ab00cc0558005022200840338f7d1b6502d601980ab000a130408880b30396404431c90a10b2a18ac0b980671a26345405a84d712ae364c06a82bd19da1f440ba87fd0e6e03f419d913505a2480c30c4185808200cc0888067015600140278cdd02da07340beceef1a5505de314803282eb00cc19c81cb047105ce1248032822300cc03380b303a604420b7c983134237f44cf4167847204fa088c033016604446308033015600142618d930f961efc62a8027093e3bbc532415f806602cc6074159806602cc0ac415d80662c7c2b6415b806602cc03382df1b2e029400c805522fe0aea0acc06703a5055e2d48032829700cc29f8b1882870e147ea413b8d4611ba01ec0330386113401e8dd6826b26944d481350e121c04562413593522b1c3878b22826300840fc412f8fb627ca095d20903dd048e0198385072206fc2d8412180663b7c2d840fd866203f207fc845184220fa07ec03301660b8c19291c91d4a2c0a06ec3b907761522038c1eb1085019e019805d0166042c06e82e305be365c3fd80a50032070c66680710c6e18a46d8806701fe11d42e986a30b4229fa038c03305be02cc6cb8019110e333405281af0386042c06e823d00e2168407e8c630242345207ec0330b4202cc3fd82e30baa0b7c052805d01fa0e6409183b3076e139c6bc833d0929048e01985a10d8a05240598d970022005c16f80ab000a048c29e85350a820eec1d88103068204340ce8041098a09a2091c0330166038207ec6c5070e1a4c3d680e080e300cc16f80b31b2e006444380a5038608f466681af0216037409186c500e20e1c3498bd902562e22038c033016603f402080ab000a13146cb8019199a037408582df014a070c09186c50ff60b8c2ea8149035e01741cc812f00e20eec1d883bd06760b1c09886b707d2057402d810d048101c601980b30ff60b8c2ea80fd025e01040558005098a365c00c8ccd01ba042c16f80a50386048c3628887047a138c03841319ada359c4ab8d3280e300cc0598d97003200443fd82df0156001427c8071024a3c1c6b68d67112a34ca097c0330166042c171805d01ba0e646cb8019199a0b7c05281af066e0cc48e483b5076e3754159849502ba265c02d810c81fb00cc06e80b302160b7c05281c31b2e00646668123110e08f43fd82e30baa06bc02e84f5097a3c1c15d849502ba03f41cc812f07660edc6bc412f80660524055834120fa2a541dd805b0bf6062c6318d5f05b634ca07ec6c5070e1a4c5ec80fd02571eb41394123806602cc6cb801905be017417186390246191457081130575048e1cc84750d463d9a090c0330b1602ac00290310ea61df43a887c10e8e060c01080b305c62c0c05290470076067c2ea81f108ae04842768041098a127c1508068824300cc581803b0166411c055800500420d041418d9b1c9a13146aa41198066165410941178986232a088c7fb18b5042e0198055037e0282044c4db011239e207ec0fd1721041e2018a9a81fb06f45c28b21171d037e6b58c4118b207f460e40dd806602cc17381c10149036e019800104ae065c24a80db109202b405980050552252c85080de81b7039c01990a10002095c0cb80f301b6037417186390baa21642ec884a81bb00cc85080011e8203740028e6f099a474442285dd1095037603080dd1e61036e01990a10b3600047a08495015a02cc00282a901ba036c16780fd09e2253c21085d90a6e25342b085bd23a2103415d40fd806600047a08005214203741548945140e131402040db806602cc05682a9000a428449f84e5128a130c06d8a0723963822079c25f0065039e1338d3281bf0a545ce80dd852a0a3c0798ca51fe6345a06dc4c5098634e206cc92512461bc448840d58b8e342a065c83b106e0c3c41840bd80660004763881b1d9102e64da8a4f03be23f205ac0011efa00cc010808b0ea21f0405981cb05c64044000831b009e13144d586b51e4a007c64f8ced09fe16cc046c29d027d013e01980012142342a01fc80d090a0d9a019c117011a00fc019810b02de02e43cf81208067023401f804f05fa036c0b9803301790236027805d021602340b98117005a02d40be816f017a032c16080df21e641740888ea7232a16cc08c800507820a0c0bc84c502b5032e05a808d02de18cc0c7818702e6045c016810b01a2032c0af81830b26118c0458ec50eaa1d4c3c7877d22fa0a4c18a880503ea0a1c35440cb809e02340b98117016a) (ReplayFast.packedGroup 6 0xfe1248191007e052c11c905f0ea636a4262800d00c20b2417c8337098e14842e682330d5e44642c7824101aa13a47d98ad9074217b44fc825f15b503560a5800d09e618d430e861b05360cc416782a50de2064c1358a9e807f064411c84c5229613fc7d985b3001a003c03082c905f20cdc26385cd02f208cc357858f0482260401f852d01a9064611c81cd098a06fc82f874d0f42003412882c905f20cdc11985130b7a003402c82390d5e163c120855917f208720bcc1790471052e0068327029506260c482228297003419b829d098e052c11c8dbf011622b40bcc5b7037d056677e82b882970034193800d0592003414e820f00b20b14144800f00ba0be419b84c70a3614848ad85d10c92195c81a814b0646168c27a818508ee1ffc351833d00de1b1a0a5c00d05120a7410783370ba2195c81a84c70442016403082d717f244744fe910b021a3a0c0ac817902960c7427a872b030905e600684c70a9e2dfc2d0832482b3003414e8289001e018402e81ab02b203fa0afc1d5014904fe7e58d9c818b14dc2a1824c817f005c06283148117131411c400d8492064405f8001046602fc09f82370b46050400681af1571003602181410b46000411c802700ba08741178179001a086c128815f059e0b540cf8e951e8a1f2c0df874f0ee608840458efb1e1d057e374858d143a1b343628259162d003611781410b46000402e819512b2003483b91a904a22ee4167413f816209240c880bf846e08d411c80bf047240c43a887470902049c8ee82830982060c7d985b3229613fc3a98da90e9a1f24021843100ba3a541a0815f046608bc128850b027e071c1778e81059d06460c882408683417c3a687c909823ecc8a580430b6a177c2198691095d02360468e9484b3293470a80a4832308e40c882590491064611c912103210cfe02c8ae300b2149a0c3c62f030d04de0a3813702e90cf62d0872a835704c412f407f83562472033c09901c500fe033803e806701fc019423d847a00ca0c0c181006500c6019806700610cee3928032867345940194337970e00ca014c0290065003600680328187030c0194023804600ca19ac0671c8d086e0198067043503e607c80328013019c0044049809200ca03ec07d006506de0db80328667019c701433180ce1c8a195c0671a410c9e6da8032864b019c6474323963e00ca190cf8b00650c7e0338992863b019c75d431ba3de00ca18bc94300650c5644d803285fb019c39042fba32600ca17cc56d00650bde33a803285eb019c2ab42f380ce1452178c06707c10bb603383ee85d743840194245848a00ca173cc1f00650b96033836e85c7019c8da42e180ce0f5216fcb7b00650b6e2d8803281f703ec019420d80ce083216cc06708d90b5e6a5803285ab445c01942d380ce39ea167c0671a890b360339198859342840194115822a00ca163cfb100650b1680a803285872dbc01942bfa02200ca15ad21700650ace7ec8032855f43a401942ad9c6e00ca154cf5b00650a9e76f8032838f071c01942a59aee00ca151d17100650a8672f8032853b411c01941a9835200ca14cc06720410a4e03390ec851f44b4019428da09a00ca144c81500650a1e75e803284e73a3401942699d9200ca133ce890065098e719803284bf019c71641c1838200ca128c0671a85029e05380328137026c019405780ae00ca02ac055006509260338c488483019c657423980ce34f211bc0671a7d08d60338cf68467019c6a0423180ce33d2117c0671741088e0338c96843f019c658421d80ce3352109c0671845083e1768032813f027c01941fd85ea00ca0fcc067091507d6033849083df019c24941e780ce12320ecc067059d0756178803283a7019c15341cb80ce0ab20e4c067054902b60568032809b013401941c380ce0aa20dfc0671a3906f60338d1e816302c401940a5814a00ca050c0a10065028e05180328377070c01941b9839200ca0d7c1af006506d60da8032836306fc0194099813200ca0d3c1b90065027604e8032834b019c62341a180ce312a0cdc067182106460338c44831f019c617405980b200ca0c5c837113a018c4324187852a180c6c9418580ce18ea0bec2bd22b2056a06cc0d902fa24c4384891682fb1bbc37e891482eb3afc019417380ce124436b885e82db00cc8e88fb70ba9059e3fb8d9282bf019c111415b80ce0afa0acc3bd13b104c6019805704e2028a088c95313a5043e2bc803281fb019c1c1838f0925039e0988c6281ab261c2768420816b3abc01940af8ff202bc38086f50e1e2b3a057c0af0dfa1c2459440af95961bbc56640ab80ce10ac5e5842c810b019c0878c2e80cf00cc04280af05be019c15e90331b2d02362e38ae480cf00cc088808501560014010806702f2022c3a98da90ea21f043a687c901aa18e405a80af05c6057c000805d098a1ad44d588b3091213fc2d980fd1b26039c5e48d2f011a3312073c033010a039c7848cc081cf00cc0428111171605243508eef01cd019e01980d50c7202d404280010222019c055800519c2339c2629177102205245c58c9481ab00cc05a808502b2168c0578067015600140d680d519ca33744ab8eef19a103560888179006602140558005016a168c05781ad098a0444010808b116612243a6875109fe1f243e0850701fa03547a3817c81fb)) (q (ReplayFast.packedGroup 6 0x33407880b9021227b44de830b149e019c1588971152e058c0aa4109861e0c344e889af00ce0ac44a2816302aa27a2078c9f9061e2a7a05cc0b109ca033405680b9007e09ec275804f010e02740788291061e0a2c5278aa90212157c4b84109937a0ac454b9179087a0f5c20e8a8b0ce20f0a078c4e50162280c61a83671a05033627284eb009e033405640b9809e139427580ad017203360df89fe817302c405684eb09ca13a402780b9007e02b205cc087013a0a5c05c8291061e0a2c1858a9f137a293c0ee897100ce2aa41589179152e0f5c20e843d151619c41ae87910f4a0f142ad815301e22a72033c2b1084645e2027c0ad00ce09c41a7804f016202b427584e509d2019c04e80cd0e5e042401f811b0f7618bc3108d12823709ec61a8ba31a05042603384e9013a139405680b904e20ee40e440b980da078447481e3123101b609281e103d6077c4e1404f821202c405684eb09ca13a4033809d019a0a0c362811b009e02e4092806d0e8a1d3c08f8d5f18c6009c817411f869a26e454f404f82360424033828309d213ac05680b11a2a09ec61a8d030bf62794228804f2071046e08486c5015a019c13883bb04fe0f340e140b982360784211834d01720c341674109816202b427584e509d2019c04e80cd0212047c09383bb07720c14398811b03c205a41868d5f18c63b4c459412780ce09c40e480ac823f0d8435e4109816202b427584e509d2019c04e80cd05a20a0c13d8109024e2b74388811e83670eb412381c2823f0a0c08f4127816202b4272828300ce0b4427584e9013a0334084827b0e0e047e68a8c351a061cc44f2835f058e342a084c03f04f60c443c4874f1cc630d2066c2d105062b6455289c5086e078c0668af104f619ac01f83130f121d3c3df8e63237a30ca066c66b007e0b44141810904f6296c18982b10f4e1e243c58a99151e1d3c3a3834907b20e6c731806908d22cfc7c9406789d2139427580ad0162033456c8aa514f6019c08f82ff007d047e52d812703d2078c4c2811f1389049e52d87a7151e0e6c1a38a7b086a0a0c335812715de1a2c61a8e630ea21d1c03490f510123992093ca7b05060d7c1408625058e2ba457986131a1a30dc4f28d0482131c3c37e8aef05022bca033caa514f610d456c8af103662bbc1dd835f058e2ba4006868f04da0bfc52d806703b2070c117840b0abe2612033caf106c22a941158247047e2a3c405834707360f6c3c887930f361ed4084837b024e0cbc0f4891b138a2614033910083672b6453d8aa50d360c1417f8a5b036609d403a824b0bc506ce34d80750392091c1dc81b2819b13a427284eb015a033454f8a7306a22a9c3858363060a1cc455483011abe318c1b3c55b21810d8e27280cd015a0d4455385e1154636042f68aa08227044c19a435194e60d7c1638aa3001a0c0452785d907e22a82066c4e5015a0d4406682c714f2003403a830d1476092c2ec8a76819b1394274835114ea1c44056835f14fa033403a82cf061a28ec1258362819b0d4427280ad06be29f427484eb0e621cbc01f830d1476033432083638bda29da08fc81f084639146b940cd815a0d7c13a84e909ca02c402c82af054a047c2bf8453039e01d40e4823f1ade0ee45fc80cd134d0d460568307007d0d363888998860b04d439882ce8367202c5528a7b12362bc457781eb0c85021e4ed81b3010e2a920d9c305060e27b2045c4e909ca13ac056809d01320d3409a835106be06cc045836194721c443828aa883670ef42988e0b055e191c32485d30b9e0e3c37181b286bf09d41a7c3bb0391022e04c80ad09d61394274809d069a0d4409a834f08a61b8c32386571bea382c1c185d301161c443828359922a018c4fa408b89d613a409a8099203a022c1abc9f10e1228b2045c4eb09ca02b404e808a86a304d409784530dc6191c32b8df50d4a382c1c183bd0ba6407435e835106ab2f0c48f4351859a0d443838afb160d0d46488806313dd022e0458711059a1c145578ac109362aa2045ca390116018c482830312250d3e09780d900fe1be40318a38869b262c31385fb04fe377c32b908a869713c427785fa83130a7430e8336810b0624042434591fe23ec18788f0868706142fd8c62864706ec1914341809a02b4051417b898205ea101c04d006a028405181cb80ee080c00241518596346a030c06102a1072603081ca838701840e4407580c2070a002c075000901de03b800480e701cc002407b80f60012147c4cd000905160a28004829f053c0024035806a0012056c0ad000900de01b8004809b0134002402ba38a00aa018c05d006103ae14780ea82e7075c0b9402980ba00a2198c7570019023626b808c80fb0d3c03e41b7836e06720b7c71f02dd059e0df816684cb099401f4327926a00fa192c71302950c8e00090828643003c4d6431d9eaa00fa063cec5007d02fe06380be818718d406142ef9eea00fa16aced9007d0ade0df8fea853706fc6cd4123871a048a140c71707d900f601e8dfe84f7098411a426b80aa09ea12fcee9007d094605891e8849b3b4401f423780ae0a0203ac04d00e901de026807680e70134039422f841e48a2111c1fd056d071e0078bc0837f0a5401f41ab816a0ffc1904191888e05e61d981ee807f052c058803f046903568b1852b230100fe01f81830491) (ReplayFast.packedGroup 6 0x6120b1c24d04c505363748693023a09c4086413d876e020a08ec01300f201443748595036e09a412b8189108e020c1db8a04802701e408680510832108c009859504d2095c42188470dfa1c3c4298281109d004e0868079081a108c20c80510dd208ec11e80130296053408e851704ae09fc0858163038204f40b2c1bf07f904f609883bb02790536374823b047a004c2b384e709c62354078827f0cae053408a83bd00c1053607f85470322005c27d80a320b20cda009c05d009a0d0414780a1058a072c009819102ca270416e80f100f5043637486c5029a1ba402881f5021a067401181898b2a28620a6c6e900a207d4086819d03a5041e08a83b900c1014637485a30412014402fc6c502ee08ba028c2090086168c00080790dd200cc1f2805f0476108c02888530dfa211a028c05d0b46086410a81a713221a4c09c805701460b442a184f50c560534021823901ca25fc028810680bf08242d1803300020174374828d015e04d412c826d09c606240a6805f1ffa1532146c2090b4600043748693045e09c601882588413010c07285a300f2082413883ff054605b61f2816c84db000434a826c84e301e437480fb0b46079c19486c5076e05dc7c680e50b4606fc50d4177800205dc12c42098b4600040fd86e901f601e420b81e7076e02943628329008608e407282090b1a353435b81bf0c663b0c516861f04b108262d1800103f6082437480fb00f2105c0f383b705120e143628329008608e407282710a921f7c6138f8c84e31ba42918659184e0a544a8426d86360962131c71d10e20c3c453424d8e3a1c1c37688a884971ba40a5885f02e6057c178423f829608fc123c46302be340a11fc62b114a0afc02e88a70dda1c14454889f0afa138405080a5002e00442f483bd0776062a0c0c40d0d56060211ec6450c9e1afa011c2591bca008a11dcda113160292117c22f1152229c377889e845f08bc46b8709118508be37886fd1181074e42988430de221420c0c023030106460b483f4828b051401a8004820f010c000805d1686314c18d86cd18ad03d60508017020d03c6098805d0d260eec078808703a501e60c8888300f221d437d86f10dfa1bdc43e888110f221fc700854109da03d203cc191110601e4374808300d60ed41db80f510fe1bcc37a887d09da21e20c8c0790dd208bc43e84e3047621d40c88083076a03d211dc22f10fa139c43c870f0e1208ea117c22f10ea1c34383823b90fe0a04440422f80f21ba416c819101060ed443f80f50e16138443c40f59066218443b806300f501e602e86e90002010c11c80f511061a546f28259051a0c6c81c8881143a11e42138875075a0ec4381807881eb1b2c2d180f482cf02f40cb884300d6059a05ac0b500320ab204bc593012d008e01182ac836f00040db40d79146035c38488bc80a30084028422d870e0e4c0f74225837e08b2107c20f025e1c2437e8b2684371bf44f8420f825e2b243778ac683c31bbc54f41dd8c66003207ac87911061bd437e86ef10fe21d407a8880838b08e462a82c11a4906361ca839707060e3c1078156830f01ac0df883082f301ac356416d822e02c40b3c1bf107d04ee16e8143000a01ec01b9054823f244448f830f11e5037637f8920811b09c40e4408381f607ba035c0fb02f1010e07284c50b4602c4000804300ea03c41dc83bb022e05a4046914b20be13fc3a8854f01ba1d1c26384fb049a39dc7b98cc0808703940df84c5007e168c0588867098e010c0468f9d1f66417c2d987510e8e093416a8e4d038e34ac092803b00d6028466e819f0105010e07281d7001e02c407284c5037e219c26385a310d2131401f855d031a0c7486081490086472c88e91951169045e05880f107723b2a05dd059030a442c3b8408d83ae003c072406b81620b5c0d78fcd014a09ac10b404786263934168803b0145003e01f815f186a02ec168802703ba003c26281bf0c5e316c62f8b4b168e045c0218167011a364c30386090d9a1f2c3e987bf0e9612740358f77008e202205dcb4d0b4602c405180550032046c0a9805d017604e489c82e2823707540d380a48177168c058815303ba182c007805d02720e6408f80a30022006405d81850d46138c27c40bb816202940d785a30c1605b402e84f5097a0cd47d18f63023606fc317813b077602ea08fc0b102a601741cc85a303ba182c007816d038a13d425e811f04b21b140df862f02761a6c1db83bb02ce01fc62e413b8c160d0c1d98651119a061c62e411f8b4602c402e811f02750716058815300ba0e6409c85a3001e07743058185023e1a8c0e2833d047a138c32c8cd6838b077430581850d46168c00781c509c615320e2c5230c9619643634117822e316a007c1dd0c1602c402e8059001e0a2414e82c5036a168c263833705f2146c0d6905706fa09f40c286570d461ffc0a6811f047a153c0e2833c83bb31845a681dc82ef05dc0eec0b10062086a0b0cc6118b60a7419b823b05f1057e0008c3500020b240aac03f0bfa1d443a3824d1a15054e02b820f0145046e08d811f0e5e1a8c093c26302be0aa208fc0fb090e0aa208dc20f02620426112823681e304c40e440cd86fe0e240f740b993f22a7c1d981c8810f01340568341051e00dc0e580a080cf294c0b0404f89d2139427580ad0162013c01f8087013a)))) (q (q (q (ReplayFast.packedGroup 6 0x1240258083027a0ed40c380728097004c004800b02fa27540a24049821601ac0be83ad152a19141ba40298026002c0e2402380860712005c0290016004c15e805d02a6046c011869300960aa41dd825a80471ba400982bd0442012400480e10016004c15e86e90046413c1768e7d00260af40058023209e3a843748221009200a4021800904d602a45a1906f082644740968cb280471ba400982bd04420124014800b0142008c102820103f600e48798a6b063d00a60058013057a0024374802900aa005402480e1010601ac45740558052002c00982bd00121ba4110804904ba01ac07040298016004c15e86e901e237bc12d400b80260af400486e9044201240058029006e093c0a5816309ce08ba025c69307620aa2014c013057a00a400586e90442012482d81448053002c3748013057a088402480091c220382005c15300ba1ba407d800b005201ac1d98043176e0aa2014c0fb0dd2004c15e822113d60eac0f380832276104c88e802880171ba400982bd0442012401b824f0015012605a82108017054c008803900160edc004818680470284004804305ae08140fd83e5112d002e05080fb00ba1ba4041820504021ea415440098016008c61a86e900ba004c15e81530012088402a80b50016012c024405587220e4c1c081a90d89012e374804b0d8a004c15e80b50012008c37483cd067609fc35f867f0d06096c0c281788097004c15e86e908c600240118173079a012c0cb8257108601ac1f58e0504b5012e00483cd0dd2432a005c013057a008c35986e90016052c0b8804b00fa164c533819f0aa2155405080a5002e02d40ea86c51bae019c8b38ce08097004c005814b004605c423180090d661ba42c981832062299c3a985510aaa1df46d488050ad2067c27f80a1014a01540258d5900ba05d40b3879719b1012e2c48bae80170024374805d047a021a004c0230d66004c02d8009029605c4231815b038a002c0c18593033e299c02582890aa21654198400b802605c40e2808f0306002a004c05b0026008c02680510142067c03c8095001209ec12085f10439002600982bd016a008c02d80510dd20134050819f00f20254359811900120cac2c982330aa2022410f87e5037900260048231010a022204ac01302e201f60c1800b20bd01e60e2801280b7004c0e28013057a02d46308013057a02d402480230c62016c61a859300f20c9403a82951e4501e600982bd016a012402d8075052a1314433405b804606043748023051e00c400982bd016a01243598c35009a02840cf805108c63b5402d817f18321644105809480b70134050819f00a2022461e8c190b6e0aaa024c0230d6608e40a581a1031e0134028859301420cac0cd819f01121ddc0d280bd0425008e2d186e900261b14011804300ba012402d838307020b7c2ed8ea70389016e024805d02a6049a024c6e9047900a602185a302da0392011c1af01ea00ca009c6e900f2008c02481772262012403c86e901f60b8401180130282014405f819500b601f4349802880fb168c08b807c817f012403c86e901f6008c2d1801300a2079c19483b700fb06fc02fca1b12a1012600980230b461ba44ac805e804701f400980510dd2008c035814b09c60592011c0ff00fa004c03c86e9004604743628423047a012429c80bf0b2a235429b854302010126028814b00ba004401c8255014601d414a886b026e20c4432883f03ca3d02011c07d0dd2040c29e822f004601f40098051020614f4271853701fe150c080816900f2012411f80d681ff01f403c86e91bde03fc709810389c6229207fc41103e901f600980790dd201f409e810d027e02fc07f81150a8214ec1178677091e384c1e7810500220c5207fc01300a2052c03e86e9027a043409f80bf00f203fc27a8535026204040818011007202840ec8423040e054c0b18143038504c60098051029601e43748e1302c604c40d940ff802601440a5807d0dd204f4086813f00f218ac078818b08c630d407f822f0a6a37bc00980bf00a2052c080810302d200442d780a30eaa0b446d740ff8cee123c1e78f7d01fd04fe00980790dd21654117848f1c261604294853102010436374807d027a004c02880230b2a03c4086813f0a6206e42c1413f8d2601740a98fca821b052c123818a80fb1ba40868023021a1a54009807900ba1ba42ca804900fa0a6407d80fd08223f2c02d854d0afe028203ec6e900f2004c086811d0b2a01440a58b8d009213d431582bf0d2a01740a9814d0a9a15fc05080a5002e004400c82d108a205d403e813f16e20a0c0b48db90303164c61a414d828e04dc15980a48093004c02880790dd207d4024824a823b08ec0c086c4821b01e4374810d023a051646a84e70a2d047620c81f4821b004c028805d0dd2223c07080fb01fa08b40358fcb029a21ca028c28f028900c6041806b076a01ea009c11d021a1ba4009869504e1004e018801300a21ba4070808300d60ed40c4819d851e01ea0c4c0130062014437480e100d6061e43982950295053603181868063004c03c810d00a21ba4349813d006206240a681d30816065c0ce81c103aa11520cec197021601740a9839883131ba4028813d0026043412b8169079637bc2144031877a0eec3748051027a0474009810d029a08bc29e807b0296058c37486930062) (ReplayFast.packedGroup 6 0x146c09c86a30ffe02ec25980f701d20cfa008c00b00863152005cc351a06002c00884c702a9004611a800b0022005e22b84c5009d00460088d130012033c68a401182e2436c3a887470eaa1e3c26281bf0c5e011a005cd03051e30d411a8171015a0134050834100ba2e240e58203006e0ba464f400980161ba436280110596004400586e900121a0c01240098052006c008800b0dd2413c87983cd05f609fc01e8009223a0062004c01b0012002c3748011079a09fc014904f05f600f41a5825b002e13cc6ba85e2807b002c3748dff0542375a014c01100161ba433f8025879a1afa00dc0170dd2002c0088009082a1064058801b06e2413c12d80ed014d006e004800b08061064008809d1cf90046008807d03fa006c0088073001601d401280290832100c11140299282108c2078222804700a401e8a3e803700940058023081a107c0b480090162017400886e91b22005c07c8273003600543b781050321008e00484eb001202c402e801100161ba46c8801704460f2c13984090ede008a01ec30f0d6100a64eb89cd060e273a011c16904ae47d407c4011801202b400484e50dd2061400585c10046004485886e9030a005c00580090cee377c4f08383077a13a42e882c7001a012414a8a2f043601fa00cc0090162065c12b8990802f002c3748b968023002c37486ab089a4614742800900161ba46ff80011bae0e441c48381054201640068011002e1aac8c28467007a008c00c841f08463644140876f020a018412b89631282162c28c40198dd2002c6eb838f1bfe0a8434a839107120e0400c81a8804701d4039401381264772005c00901621ba4009822d01fa07d400583b305ca0334039802903850076059818300bd004e00480ad09ca002c27484eb026a0d7c163800d0dd238441dd804f0026008c231801d00be067c02a86310b26025c55a80631aba1e6412240638982126c6608b15243a337202ac009015a090c0064023801202b405880b28027002401180b1033230942748293001202b400586e912e625f4380870512f625e4708835f09e225d44bb85dd0025008e00484e90045012e0e4838f05b5008e01182eb0016002437480ad09d60c8c09a844d06be07f431240238046012c00580090dd202b402a84eb0269016e1c78381039101561dd86a50392191c1c786e28097002c00486e9015e01e434983bb0d4a192c33d80ad09e20d7c046807503920b1c091805704de148c5fc91010a8d008e058800880170024058800b004601ac01281348047008c02a804b22cd008e0128073001600243748447041a019c274802300fe016c0408063136502060058a150dfe284a02dc0dd1245008e005805b00461c2c3828a3100c624ba011c00b00b6008c3808a2b00c624a203fc35515b1015602586e903ea015417380190355015602a807d807e01ca02ac6e9235207d4005807d0c6235a46898d5d18c2068c0c1805519ca064c0b7407d8dd20614039800b0dd246a41124073815a0022025c009013a012c1a0401d803a017e62a84c118b500760c1801c809701ac0df804a80b72584382870115dd012e005805f0096016c033c4e50011016e0058a010cd227e2025c6e9088a0ccc1da82e503ea12f402581bb1bca1b8c56b87df0a9d012e25e854d0afe073a009c98912e21c244c0400b80d6002405886e900260b2402d80fd076e0b6400583330882099c025405b80260024164806b004a13940278009015a0034374829500ce016c166402589d60022009c00901621ba4009800b004a07f40398de509d6099c045862480e700242758272804b1ba400480b10026002c03580ad0dca01e403f84f1004a018c06c8531055e0a540064013801213ac009402984420b2c0d4401380d61ba4040827300fa131c2a180730052004a040cde508a6099c39e407d87021ba47058649071e01ac13985d1058e01cc03cc029041d01ce1c7804b00d713a4004406786ae2842009c009041e13bc056801300461bc457980811259016e00480ad016202cc23184c118b6164c03e8b0b0a1227ba02accc91a2635a46ae8c8318c1012e00480ad001a1ba44f085d50cf20a54024804b09e2016c02a8a1f144e1774501405b941e28342ee89f880ab1ba44f086790dde034c51485dd1441012e5178a2d0dde2842024c00903ba02b2014c62b0df204ba012c025155207845554025804a2b7437e8af8804b1bc4012402392562bc40318a2c8027002427984ef015a004c01186c30dda0d62011caa90dda2aaa009ce9b1226018c4f8400b876e07ba004c00900a2004c005804900520af405a80230dd2052c13084630b26012c02a8595113e01ac434828b187d015600982bd016a00a4024804b057e002c011814b04c2164c231800902b60174160807d1616067c5cc8cd1024a02840528175162a005c00883651ce1012e009800b0046052c130804b058234bc0d18cd0809730b42aa86e904b2004c0058023029609842c98c6118be058431886cd02f50026009800b02b6012401482bd016a002401186e9032e095c02a805b009a0b14055844d0095016e009800b00461ba40a5815f08c6059a02ac013057a02d4004800b00461ba412c804b996604f40e9404982a6004c15e80b50012002c01186e902b644ac1e5833b03aa096405581930572004c005800900461ba400c80150142)) (q (ReplayFast.packedGroup 6 0x18c0f5802f00ca0bfc544890500be03bc538406581a229b447f805f01de291a017c81f005d018e5868a8300be0bfc54987a714c5015600580550f4e018403181e915060bfc531406392ca0bfc4ad406180160c34183895503d228f202ac00b00aa0c1c028805f150a07a44b3405180a2002a02ac00b00aa017c54981e912d9015602a800a80bf00240e8822b00e9012e22b8003005600f402385a121a201740254055933e07a4586405194de07a44af403d811a011a015c0150006011c003800d08ae1684868805d001600ac397802308a200cc0f481e303d600f4028809d013e01540654051801607a40f1803d0006017422b885500a2026c02ac0e304ee3f2a024c2b1005d00f622b89e7013a24ec18789328047002c0018047000e003422d85a108ae008a017c423009100ae00a800b0006011c003800d08b6168422b803d004700bc0f481e3128217d440f80490846008c184802a8093075c0cc82c30b1e353201ec003008e001c006800b0b42115c02a804903d6077c01e40558006011c003800d0b42115c868805503aa00ca02ac09d0006011c003800d08ae1684868805d026e014600581eb03c6015200ac003008e001c0068015011a115c2d0872d08a21cc4868800300ba002c01981e903c607ac024809b013a014402ac8ed061e238a028cfcb0a7609dc07189370ab624f2024d1150a86032a023c0ad00a100ce019803d807a0c3c022c8bd013a272201ec9b1013a21a2019c00300ba002c22b81df03b6047c7e5805704ee038c4a4830f131d00562d084570e5a001c0058341001a0054229805b0bea078c017c02f061e0c1c4ee402f95060c0c5084015800e0d04006800b0b42115c868800300ba0b6c00a82ff06120c34445802b150602640e481e903d609bc00ec96501c6241200ac4570b420d043968003002a072403a805704de2fe43c14015805e168422b87310d3e1cb4868800300ba005406486d305ee198c1138236802b115c017805d0b42434400a81090241005602e84570b42434416d800b03ae000c27e800706820034011802f0e621a7c39682dd003a005401986250dce195c05b40338016075c22b83530af6031200ec5a108ae1cb40038341001a115c0ff801d009d00be02e84570b42434416d800706820034398872d06be09e40ff8033005e06c414a802b009e00740114033800e0d0400684570b421cc41af81ff04f21a7c39690d10006017406486d30376013c022801d86821e0c006800b03ae115c0ec82bb081600744a0402f88ae1684868805d05b6001c1a0800d00161cc41af81ff013209e400181d702ae2fe414a802b002e008a015c2ff061a277a00bd05d03b1001e2d0800300ba115c263833705f20b24290851b000e1a8c0098efd002e1cb47b182bb08a20df200bc45700ba000c2d084c7066e0b2417c851b000e1a8c009869f00b2407429090d1002e0e3c0ba83370ba23a0c2638efd0056000a00bc05d07320df42e586bb0225004e1438a24800f1cbc39886670d560a942299035064203ac30286c68007005c62a80070016005c0108003205e1d443a3829b1aa9000e003800b002e08e422d8013000606fc11c81d70b420be426382c9008232e40a48521005235640948d5d0b1e18bc5089101123d00a617c851b0b42017431a80ea802f004c00b80068027000c2d080030016001c0a5802903ae32d40df8c1b0306004c0e38cc10006002c003802900ba075c22b833705f2131c14e8289035a0574164905904fa146c067819f054e195c35180bb206a0494083833d02563a0c037858f223a0bd441f40298b42075c4ce8c55004238743a88747053601040d68d54800f00a400380ad009a028416283410006017400581d70b420a3c27a80cf0276042c016814f005e1a4c0ba402f8052000c0568341051e002c0eb804d058a028400385a109ea04ec085805d019e00b40a7837d20aa12542f3402d815a0a3c27a8341033a41541dd80bb0a9e0cdc14f40298006006e02e85a1051e021c32286530a22094a003c0ad009a000c00581d708ae166c15a819704ae01c405682bf0b360d0402e814f1cc205d2001c00900ba002c0088003000e01340568b53003600660048b53183a02b402680a1068201746b58fff097a072c01b80de800f00240018c1d001632d400840038012004400580191ad642143a98da90ea21d943a68d870006013405682b5199600240b58ce680070024008800b059e00646b590850ea21d943a38183005a116422d84610052141c094800700060c2480740298012332a003c009059e42143a887650e8e060c01691470a0e385c0948b93005e000c4cd8007018219cc032835d050a1e443cd82c917890096004805d16ea021a00dc087056a036a00cc011001600246418cca802300246af400b8012002c0218d5f001603940058457003200440588e9e8023115c00580b1008600442d38019182a067c609823902d2065470e8b130ea21d1c66c80410c7e094400384bd037e393200cc00b0b4e004402180b108ae006c0d78033042e2af400c401b8016169c00880430162115c1f28e1d0e9a361c00c8217033e3cf200cc00b002238743a88747004202c4092801903ee028401d81bf00c9006600580b10b4e06fc08b883e800302c414481b500b20b1414e85a700ba0004263833705f206b4067827d06fa) (ReplayFast.packedGroup 5 0x60c2c787550ea62c2c3c7877d03e2067c19c82e70c5e3572007c00b04be0bbc6ae810f0389002e00e824918aa009c0078c5b037e0adc1148c6114ca043c005400f8012000c00f8337098e318c2d08c55001e317c2c781bf13f209d405c401f898a315200ec00918aa009c63182c918b60adc0798c60801700240018c55004e318c0df829b056e1d243a18c610f1e1f2418c83110bb2002a003c003037e001c00684bd004200546aa808f1f3a32d40c187550ea234ac6608fb30f1e1d1c2d98069007633cc18882d109ca028a00ac021000e0a6c39f874480170cb4168843a800f30d41938d0a80070024001800b008e001c17e801500720da400e82f9059203546b5801f0042039c6ca8ce70b1e13fc048401f8012001c631401d8012000c005800705fa0054023801d18b23174013829b0e8a1efc8f1801e803b000c0058007008e008481787510e8e0a6c0048d66802b000c00580070012318c0048d5f0012060c69981cd008d001e003800b000618ac31a8041008e00fc22d8149002a13147ce81bf030609947d981df0b66417446390f319a10056023802718c20adc62d83370b8a1fc40a88c3e800f1684001804701a2002c22b8007001a00540a386a30e620074183802b00460eb401781eb150a017c537402f920e017c480402b8006011c003800d003a0c3c18685a108ae00543518731028e002c22d90d101a200ac01781e903c600f401988db00920d12019c3ad00be00ca01ec8ef013a20f2019c8e5013a20d2017c02b0006051c1c0804701a200cc49083ad00be242a015c3810016000c02380d103d6077c01983ad005602744e5805f137500ae45f805f112500760018015028e002c2d0801d005607ac0ef80448057002c48f883b03c60274476401d8b42115c00a86a30e62000c0a3800b008e001c00680d10046018c1d681eb121a017c49440158006011c003800d08ae1684868805d0016075c00a802b007a00bc397835f00b6072403a8057072a09bc5fc81570ad6012c00e82ff00aa01440f581e514c638344c740518016075c028891f03d2238202ac5310b0101460718199084623fa00ec00b150607a40f5801c809708ac005845908b61184068830d060e012c0f481eb00aa014403080e311f10146183822b0016116422d846101a21e9c032835b00a2038c480406580121e44410862f096101564b480e31211012e0048a87147a2a043d3860f104a29ba017c003005600f400a800b008e001c006845b0b42034438b804b00aa01941868307005e2a1451e805f0f4e29ba017c003008e034400581eb005e290447c805f01de28da032c00301a2011c02a800b08b6))) (q (q (ReplayFast.packedGroup 4 0xb1201fc0390076028201ec001068100ee00080ac8073000402640339b6e005a017c05d0395002600480da805700246b5402980120b3a013c05d02e9008e0048c3880430024651401f80123072001c00303d900760048cd2802f000c1884015801233c2009c0091881003e0048caa801b00245c8400b8006210a003c00916a500060058007094a00040218014800f0024001800f1ace002c00080431a16003404787510e8e1d543c78183038e13140df80071f3a32d41328fb3229639346958cc1024a16cc27f803b19e6031c188862b0c5e0b4488a8d65014e030c00b804e801f004c001805d00160004262803f1f3a003c31780c7057a2c4c021827b003a168426382f90592056429083cb078e3df40c689e3039e099423d806c803b00246998f730442332c614833680270024001800b007e000402c80430026345404781830ea61df416482e71ad6067c8044013801600042628012802f0f9c27e8017230215ea00bcb1305e607e458d838307660edc1d581110fba005a009c05d0c6a010c2d084c7035a00a40278449062e004c8a582d3076e3b4a007c0090016000426281bf0086344c6b6818304ca452c2d084c7066e0b2409284ff1ad2153c2c7835f13f100060048003001608e45db8d5f037e003c6aa805900020b246818d592062) (ReplayFast.packedGroup 3 0xec0038011008600a401b800d0306023c3a887530f821df40018125004a014c002400d807600f4000803f000e00440218029001a05c401081f3005d001e000828f007600f4000803f0016004c0038037005d002e000803900760044021804b0062005c01a80330046007c00c817f056a065c00540338076000400b803500520b04027812500f60a0c022802900660132027c02905820044021804f02660082027c049009a060c6fd8002802f00f401f8001007601140248011008600a40178077000a00340038283024a0b040c180170f1a000a026d0db0021012e000828e8093067c01f404585a200f2020c0390076)) (q (ReplayFast.packedGroup 2 0x40058005001a001c0164003800e000400d8002801b16840014009801200ec085400b801206ec01f400980760104000803d007e000c147804701ca445400d80090275001e0008046800b00e401d82ac800700040238049007200ec003800b0022010c0018015001e320c2f8802b056a0072001c0490002) (ReplayFast.packedGroup 1 0x12001c0018005000100263298000800f19140004005801a012c1294001807a002400080268007001c2884001800600040a740038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28010 : (runProg 6 (evenMask 217) (s28010,get4 s28010 0) p28010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h52 h54 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,Z5379,Z809,Z809⟩,⟨Z1529,(R (R Z6853 u54 54) u118 118),Z1529,Z1529⟩,(R u52 Z2668 52)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4811 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z985,Z5567,Z985,Z985⟩,⟨Z1648,(R (R Z7115 u54 54) u118 118),Z1648,Z1648⟩,(R u121 Z2978 121)⟩,⟨⟨Z508,Z4966,Z508,Z508⟩,⟨Z1205,Z5813,Z1205,Z1205⟩,⟨(R u46 Z2122 46),(R Z7448 u98 98),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3276⟩,⟨⟨Z685,Z5150,Z685,Z685⟩,⟨(R u91 Z1379 91),Z6316,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2429 u103 103) u109 109),Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5407,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1545,(R Z6918 u70 70),Z1545,Z1545⟩,Z2850⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4854 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1029,Z5711,Z1029,Z1029⟩,⟨Z1736,Z7200,Z1736,Z1736⟩,(R u108 Z3094 108)⟩,⟨⟨(R u91 Z558 91),Z5039,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1234,Z5865,Z1234,Z1234⟩,⟨(R u108 Z2205 108),(R (R Z7519 u54 54) u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3303⟩,⟨⟨Z726,Z5188,Z726,Z726⟩,⟨(R u27 Z1399 27),(R (R Z6484 u54 54) u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 (R u104 Z2478 104) 108),Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4753 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z911,Z5428,Z911,Z911⟩,⟨(R u91 Z1580 91),(R Z6958 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z408 1),(R Z4887 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1107,Z5741,Z1107,Z1107⟩,⟨Z1822,(R (R Z7262 u54 54) u118 118),Z1822,Z1822⟩,(R Z3206 u118 118)⟩,⟨⟨(R u108 Z604 108),Z5074,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1252,(R (R Z6062 u70 70) u98 98),Z1252,Z1252⟩,⟨(R u108 Z2268 108),(R (R Z7679 u54 54) u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3341⟩,⟨⟨Z764,Z5264,Z764,Z764⟩,⟨Z1447,(R (R Z6592 u54 54) u118 118),Z1447,Z1447⟩,(R (R Z2592 u98 98) u118 118),Z3635⟩⟩,⟨⟨⟨Z141,(R Z4784 u8 8),Z141,Z141⟩,⟨Z934,Z5489,Z934,Z934⟩,⟨Z1623,(R (R (R Z7034 u54 54) u70 70) u118 118),Z1623,Z1623⟩,(R u121 Z2944 121)⟩,⟨⟨Z485,Z4917,Z485,Z485⟩,⟨(R u85 Z1178 85),Z5774,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z7389 u54 54) u118 118),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,Z3259⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5104,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1331,(R (R Z6159 u54 54) u118 118),Z1331,Z1331⟩,⟨(R u46 Z2348 46),(R (R Z7788 u54 54) u118 118),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3388⟩,⟨⟨Z784,Z5340,Z784,Z784⟩,⟨Z1508,(R Z6722 u70 70),Z1508,Z1508⟩,(R u52 Z2652 52),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z815,Z5388,Z815,Z815⟩,⟨Z1533,(R (R (R Z6898 u54 54) u70 70) u118 118),Z1533,Z1533⟩,(R u37 Z2714 37)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4819 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u52 Z999 52),Z5581,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1652,(R (R Z7164 u54 54) u118 118),Z1652,Z1652⟩,(R u121 Z2982 121)⟩,⟨⟨Z512,Z4978,Z512,Z512⟩,⟨Z1212,Z5843,Z1212,Z1212⟩,⟨(R u46 Z2136 46),Z7456,(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3280⟩,⟨⟨(R u46 Z689 46),Z5155,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1383 91),(R (R Z6340 u54 54) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2434 u103 103) u109 109),Z3546⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3891,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5411,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1549,(R Z6923 u70 70),Z1549,Z1549⟩,(R (R Z2858 u103 103) u117 117)⟩,⟨⟨Z384,(R Z4858 u8 8),Z384,Z384⟩,⟨(R Z1038 u116 116),Z5715,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1786,(R (R Z7212 u54 54) u118 118),Z1786,Z1786⟩,(R u57 Z3112 57)⟩,⟨⟨Z576,Z5051,Z576,Z576⟩,⟨Z1238,Z5872,Z1238,Z1238⟩,⟨(R u108 Z2252 108),Z7534,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3311⟩,⟨⟨Z734,Z5192,Z734,Z734⟩,⟨(R u27 Z1404 27),Z6526,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u57 Z2493 57),Z3593⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4762 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z921,Z5441,Z921,Z921⟩,⟨(R u91 Z1590 91),(R (R (R Z6979 u54 54) u70 70) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z441 65),(R Z4894 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1123 85),Z5749,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z1851 104),(R (R Z7290 u54 54) u118 118),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨Z608,Z5081,Z608,Z608⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6090 u54 54) u70 70) u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2272 108),(R (R (R Z7694 u54 54) u98 98) u118 118),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3357⟩,⟨⟨Z770,Z5294,Z770,Z770⟩,⟨Z1476,(R (R Z6680 u54 54) u118 118),Z1476,Z1476⟩,Z2632,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4792 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z945 27),Z5500,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1629,(R (R Z7050 u54 54) u118 118),Z1629,Z1629⟩,(R u57 Z2949 57)⟩,⟨⟨Z492,Z4927,Z492,Z492⟩,⟨Z1183,Z5779,Z1183,Z1183⟩,⟨(R u104 (R u102 Z2052 102) 104),Z7399,(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,Z3264⟩,⟨⟨Z671,Z5114,Z671,Z671⟩,⟨Z1350,(R Z6194 u98 98),Z1350,Z1350⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z7846 u54 54) u118 118),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3432⟩,⟨⟨Z793,Z5353,Z793,Z793⟩,⟨Z1513,Z6753,Z1513,Z1513⟩,(R u52 Z2656 52),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z825,Z5399,Z825,Z825⟩,⟨Z1537,(R Z6905 u70 70),Z1537,Z1537⟩,Z2821⟩,⟨⟨(R Z322 u8 8),(R Z4828 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1006,Z5616,Z1006,Z1006⟩,⟨Z1656,(R Z7178 u98 98),Z1656,Z1656⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z541 91),Z5005,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),Z5849,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2168 u98 98) u110 110),Z7481,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,Z3284⟩,⟨⟨Z700,Z5175,Z700,Z700⟩,⟨(R u91 Z1388 91),Z6348,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2445,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4735 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z901,Z5415,Z901,Z901⟩,⟨Z1553,(R Z6935 u70 70),Z1553,Z1553⟩,Z2868⟩,⟨⟨(R u104 Z388 104),(R Z4864 u8 8),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u85 Z1070 85),Z5724,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1791,Z7236,Z1791,Z1791⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R Z590 u44 44),Z5056,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1242,Z6010,Z1242,Z1242⟩,⟨(R u108 Z2259 108),(R (R Z7564 u54 54) u118 118),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3316⟩,⟨⟨Z753,Z5201,Z753,Z753⟩,⟨(R u91 Z1424 91),(R (R (R Z6557 u54 54) u98 98) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2537 u97 97) u117 117),Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4766 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z926,Z5457,Z926,Z926⟩,⟨(R u91 Z1597 91),(R (R Z6992 u70 70) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2936 121)⟩,⟨⟨Z459,(R Z4900 u8 8),Z459,Z459⟩,⟨Z1148,Z5756,Z1148,Z1148⟩,⟨(R u37 Z1885 37),(R (R Z7317 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3239⟩,⟨⟨Z612,Z5085,Z612,Z612⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6094 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7731 u54 54) u118 118),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3375⟩,⟨⟨Z774,Z5317,Z774,Z774⟩,⟨(R u85 Z1487 85),(R (R Z6702 u54 54) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2642 u116 116),Z3649⟩⟩,⟨⟨⟨Z184,(R Z4797 u8 8),Z184,Z184⟩,⟨(R u91 Z967 91),Z5517,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1636,Z7068,Z1636,Z1636⟩,(R u57 Z2953 57)⟩,⟨⟨Z498,Z4937,Z498,Z498⟩,⟨(R u85 Z1188 85),Z5784,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 Z2056 104),Z7410,(R u104 Z2056 104),(R u104 Z2056 104)⟩,Z3268⟩,⟨⟨Z676,Z5138,Z676,Z676⟩,⟨Z1355,Z6225,Z1355,Z1355⟩,Z2392,Z3441⟩,⟨⟨(R Z801 u8 8),Z5369,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1518,(R (R Z6790 u54 54) u118 118),Z1518,Z1518⟩,(R u52 Z2660 52),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z829,Z5403,Z829,Z829⟩,⟨Z1541,(R Z6912 u70 70),Z1541,Z1541⟩,Z2831⟩,⟨⟨Z331,(R Z4838 u8 8),Z331,Z331⟩,⟨Z1018,Z5668,Z1018,Z1018⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7191,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z550 91),Z5014,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),Z5853,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2197 108),Z7503,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3294⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5179,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1393 91),(R (R Z6392 u54 54) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2468 108),Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4741 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,Z5420,Z907,Z907⟩,⟨(R u27 Z1560 27),(R Z6945 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u104 Z2905 104)⟩,⟨⟨(R u104 Z398 104),(R Z4883 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5734,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R (R Z7254 u54 54) u98 98) u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u108 Z598 108),Z5066,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1246,(R (R Z6020 u54 54) u118 118),Z1246,Z1246⟩,⟨(R u108 Z2264 108),(R Z7643 u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3327⟩,⟨⟨Z758,Z5231,Z758,Z758⟩,⟨(R u91 Z1428 91),(R Z6561 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R (R Z2588 u98 98) u116 116) u118 118),Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z930,Z5468,Z930,Z930⟩,⟨Z1614,(R (R Z7000 u70 70) u98 98),Z1614,Z1614⟩,(R u121 Z2940 121)⟩,⟨⟨Z480,Z4904,Z480,Z480⟩,⟨Z1167,Z5770,Z1167,Z1167⟩,⟨(R u37 Z1971 37),(R (R (R Z7359 u54 54) u98 98) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3247⟩,⟨⟨Z642,Z5095,Z642,Z642⟩,⟨Z1324,(R Z6130 u98 98),Z1324,Z1324⟩,⟨(R u37 Z2291 37),(R (R (R Z7760 u54 54) u98 98) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3382⟩,⟨⟨Z778,Z5324,Z778,Z778⟩,⟨Z1501,(R (R Z6708 u54 54) u118 118),Z1501,Z1501⟩,(R u52 Z2648 52),Z3716⟩⟩,⟨⟨⟨Z191,(R Z4806 u8 8),Z191,Z191⟩,⟨(R u91 Z977 91),Z5546,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,Z7073,Z1644,Z1644⟩,(R u121 Z2974 121)⟩,⟨⟨Z504,Z4952,Z504,Z504⟩,⟨Z1194,Z5788,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z7432,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3272⟩,⟨⟨(R u46 Z680 46),Z5144,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1365 27),Z6285,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2407,Z3469⟩,⟨⟨Z805,Z5375,Z805,Z805⟩,⟨Z1524,(R (R Z6836 u54 54) u118 118),Z1524,Z1524⟩,(R u52 Z2664 52),Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z5380,Z811,Z811⟩,⟨Z1530,(R (R Z6875 u54 54) u118 118),Z1530,Z1530⟩,(R u52 Z2670 52)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4812 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z989,Z5568,Z989,Z989⟩,⟨Z1649,(R (R Z7125 u54 54) u118 118),Z1649,Z1649⟩,(R u121 Z2979 121)⟩,⟨⟨Z509,Z4972,Z509,Z509⟩,⟨Z1206,Z5816,Z1206,Z1206⟩,⟨Z2126,(R (R (R Z7450 u54 54) u98 98) u118 118),Z2126,Z2126⟩,Z3277⟩,⟨⟨(R u46 Z686 46),Z5151,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1380 91),Z6330,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2430 u103 103) u109 109),Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z866 65),Z5408,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1546,(R Z6920 u70 70),Z1546,Z1546⟩,(R (R Z2853 u103 103) u117 117)⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4855 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1032,Z5712,Z1032,Z1032⟩,⟨(R Z1737 u38 38),Z7201,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u108 Z3097 108)⟩,⟨⟨Z560,Z5040,Z560,Z560⟩,⟨Z1235,Z5869,Z1235,Z1235⟩,⟨Z2222,(R Z7522 u98 98),Z2222,Z2222⟩,Z3305⟩,⟨⟨Z728,Z5189,Z728,Z728⟩,⟨(R u27 Z1400 27),(R (R Z6522 u54 54) u118 118),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 (R u104 Z2479 104) 108),Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4757 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z914,Z5431,Z914,Z914⟩,⟨(R u91 Z1584 91),(R (R Z6972 u70 70) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z411 1),(R Z4888 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1109,Z5743,Z1109,Z1109⟩,⟨(R u52 Z1828 52),Z7263,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z3207 u110 110)⟩,⟨⟨Z605,Z5077,Z605,Z605⟩,⟨Z1253,(R (R Z6064 u70 70) u98 98),Z1253,Z1253⟩,⟨(R u108 Z2269 108),(R (R Z7685 u54 54) u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3351⟩,⟨⟨Z765,Z5270,Z765,Z765⟩,⟨(R Z1469 u21 21),Z6593,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R (R (R Z2593 u98 98) u116 116) u118 118),Z3637⟩⟩,⟨⟨⟨Z161,(R Z4785 u8 8),Z161,Z161⟩,⟨Z935,Z5490,Z935,Z935⟩,⟨Z1626,(R (R (R Z7035 u54 54) u70 70) u118 118),Z1626,Z1626⟩,(R u121 Z2945 121)⟩,⟨⟨Z486,Z4921,Z486,Z486⟩,⟨Z1180,Z5775,Z1180,Z1180⟩,⟨(R u104 (R u102 Z2049 102) 104),Z7390,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,Z3260⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5108,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1344,(R (R Z6160 u54 54) u118 118),Z1344,Z1344⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7789,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3390⟩,⟨⟨Z787,Z5341,Z787,Z787⟩,⟨Z1509,(R (R (R Z6728 u54 54) u70 70) u118 118),Z1509,Z1509⟩,(R u52 Z2653 52),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z817,Z5393,Z817,Z817⟩,⟨Z1534,(R Z6901 u70 70),Z1534,Z1534⟩,Z2806⟩,⟨⟨(R Z272 u38 38),(R Z4822 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1001,Z5598,Z1001,Z1001⟩,⟨Z1653,(R (R Z7170 u54 54) u118 118),Z1653,Z1653⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z518 27),Z4984,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1214,Z5846,Z1214,Z1214⟩,⟨Z2137,(R (R Z7458 u54 54) u118 118),Z2137,Z2137⟩,Z3281⟩,⟨⟨(R u46 Z690 46),Z5156,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1384 91),Z6341,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2435,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5412,Z883,Z883⟩,⟨Z1550,(R Z6927 u70 70),Z1550,Z1550⟩,Z2859⟩,⟨⟨Z385,(R Z4861 u8 8),Z385,Z385⟩,⟨(R Z1039 u116 116),Z5716,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1787,Z7214,Z1787,Z1787⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z587 u44 44),Z5052,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1239,Z5946,Z1239,Z1239⟩,⟨(R u108 Z2253 108),(R (R Z7536 u54 54) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3313⟩,⟨⟨Z739,Z5194,Z739,Z739⟩,⟨(R u91 Z1421 91),(R Z6534 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2503 57),Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4763 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z922,Z5443,Z922,Z922⟩,⟨(R u91 Z1591 91),(R Z6980 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z443 65),(R Z4895 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1126 85),Z5750,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z1853 108),(R (R Z7291 u54 54) u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3211⟩,⟨⟨(R u108 Z609 108),Z5082,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6091 u54 54) u70 70) u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2273 108),(R (R Z7702 u54 54) u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3359⟩,⟨⟨Z771,Z5295,Z771,Z771⟩,⟨(R u85 Z1481 85),Z6681,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2636,Z3644⟩⟩,⟨⟨⟨Z165,(R Z4793 u8 8),Z165,Z165⟩,⟨(R u27 Z951 27),Z5502,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1630,Z7054,Z1630,Z1630⟩,(R u57 Z2950 57)⟩,⟨⟨Z495,Z4930,Z495,Z495⟩,⟨Z1184,Z5780,Z1184,Z1184⟩,⟨(R u104 (R u102 Z2053 102) 104),Z7406,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,Z3265⟩,⟨⟨Z672,Z5117,Z672,Z672⟩,⟨Z1352,Z6214,Z1352,Z1352⟩,⟨Z2382,(R (R Z7847 u54 54) u118 118),Z2382,Z2382⟩,Z3433⟩,⟨⟨Z796,Z5361,Z796,Z796⟩,⟨Z1514,(R (R Z6761 u54 54) u118 118),Z1514,Z1514⟩,(R u52 Z2657 52),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z826,Z5400,Z826,Z826⟩,⟨Z1538,(R Z6906 u70 70),Z1538,Z1538⟩,Z2824⟩,⟨⟨(R Z323 u8 8),(R Z4831 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u52 Z1007 52),Z5634,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1657,Z7179,Z1657,Z1657⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z544 91),Z5008,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5850,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2170,(R (R Z7486 u54 54) u118 118),Z2170,Z2170⟩,Z3288⟩,⟨⟨Z703,Z5176,Z703,Z703⟩,⟨(R u91 Z1389 91),(R (R Z6389 u54 54) u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u46 Z2451 46),Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4736 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z5416,Z904,Z904⟩,⟨(R u27 Z1554 27),(R (R Z6936 u70 70) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2877 52)⟩,⟨⟨(R u104 Z389 104),(R Z4865 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5728,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1799,(R Z7238 u98 98),Z1799,Z1799⟩,Z3158⟩,⟨⟨(R Z591 u44 44),Z5057,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1243,(R (R Z6017 u54 54) u118 118),Z1243,Z1243⟩,⟨(R u108 Z2260 108),(R (R Z7565 u54 54) u118 118),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3317⟩,⟨⟨Z754,Z5204,Z754,Z754⟩,⟨(R u91 Z1425 91),(R (R (R Z6558 u54 54) u98 98) u118 118),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2541,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4767 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z927,Z5460,Z927,Z927⟩,⟨(R u91 Z1598 91),(R (R Z6996 u70 70) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2937 121)⟩,⟨⟨Z471,(R Z4901 u8 8),Z471,Z471⟩,⟨Z1154,Z5760,Z1154,Z1154⟩,⟨(R (R u37 Z1888 37) u38 38),Z7319,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z3240⟩,⟨⟨Z618,Z5086,Z618,Z618⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6100 u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z7736 u98 98),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3376⟩,⟨⟨Z775,Z5321,Z775,Z775⟩,⟨(R u85 Z1493 85),(R (R Z6703 u54 54) u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2644 u116 116),Z3651⟩⟩,⟨⟨⟨Z188,(R Z4798 u8 8),Z188,Z188⟩,⟨(R u91 Z970 91),Z5532,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1640,Z7070,Z1640,Z1640⟩,(R u57 Z2955 57)⟩,⟨⟨Z499,Z4945,Z499,Z499⟩,⟨(R u85 Z1189 85),Z5785,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 Z2057 104),(R Z7424 u98 98),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3269⟩,⟨⟨Z677,Z5141,Z677,Z677⟩,⟨Z1356,Z6226,Z1356,Z1356⟩,Z2403,Z3443⟩,⟨⟨(R Z802 u8 8),Z5370,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1519,Z6791,Z1519,Z1519⟩,(R u52 Z2661 52),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,Z5404,Z830,Z830⟩,⟨Z1542,(R (R (R Z6914 u54 54) u70 70) u118 118),Z1542,Z1542⟩,Z2837⟩,⟨⟨Z332,(R Z4847 u8 8),Z332,Z332⟩,⟨Z1021,Z5671,Z1021,Z1021⟩,⟨Z1726,(R Z7192 u98 98),Z1726,Z1726⟩,Z3052⟩,⟨⟨(R u91 Z554 91),Z5017,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,Z5854,Z1228,Z1228⟩,⟨(R u108 Z2198 108),Z7507,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3295⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5180,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u27 Z1395 27),(R (R Z6481 u54 54) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u104 Z2469 104),Z3572⟩⟩,⟨⟨⟨Z88,(R Z4747 u8 8),Z88,Z88⟩,⟨Z908,Z5421,Z908,Z908⟩,⟨(R u27 Z1564 27),(R Z6947 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2907 u116 116) u118 118)⟩,⟨⟨(R u104 Z399 104),(R Z4884 u8 8),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5735,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7255 u98 98),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z3188⟩,⟨⟨(R u108 Z600 108),Z5069,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1248,Z6021,Z1248,Z1248⟩,⟨(R u108 Z2265 108),(R Z7647 u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3333⟩,⟨⟨Z759,Z5240,Z759,Z759⟩,⟨(R u91 Z1429 91),(R Z6562 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2589 u116 116) u118 118),Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4777 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z931,Z5469,Z931,Z931⟩,⟨Z1620,(R (R (R Z7006 u54 54) u70 70) u118 118),Z1620,Z1620⟩,(R u121 Z2941 121)⟩,⟨⟨Z481,Z4905,Z481,Z481⟩,⟨(R u85 Z1175 85),Z5771,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1972 37),(R Z7361 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3251⟩,⟨⟨Z643,Z5098,Z643,Z643⟩,⟨Z1328,Z6150,Z1328,Z1328⟩,⟨(R u46 Z2341 46),(R Z7761 u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3384⟩,⟨⟨Z780,Z5330,Z780,Z780⟩,⟨Z1502,(R Z6717 u70 70),Z1502,Z1502⟩,(R u52 Z2649 52),Z3718⟩⟩,⟨⟨⟨Z192,(R Z4808 u8 8),Z192,Z192⟩,⟨(R u91 Z979 91),Z5547,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1645,(R (R Z7079 u54 54) u118 118),Z1645,Z1645⟩,(R u121 Z2975 121)⟩,⟨⟨Z505,Z4955,Z505,Z505⟩,⟨Z1199,Z5800,Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R Z7434 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3273⟩,⟨⟨(R u46 Z681 46),Z5145,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1372 27),Z6286,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2415,Z3470⟩,⟨⟨Z806,Z5376,Z806,Z806⟩,⟨Z1525,(R Z6839 u98 98),Z1525,Z1525⟩,(R u52 Z2665 52),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z813,Z5381,Z813,Z813⟩,⟨Z1531,(R (R Z6881 u54 54) u118 118),Z1531,Z1531⟩,(R u52 Z2672 52)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4815 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z995,Z5569,Z995,Z995⟩,⟨Z1650,(R (R (R Z7134 u54 54) u98 98) u118 118),Z1650,Z1650⟩,(R u121 Z2980 121)⟩,⟨⟨Z510,Z4975,Z510,Z510⟩,⟨Z1208,Z5839,Z1208,Z1208⟩,⟨(R u46 Z2134 46),(R Z7451 u98 98),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3278⟩,⟨⟨(R u46 Z687 46),Z5153,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1381 91),Z6332,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R (R Z2432 u103 103) u109 109),Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5409,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1547,(R Z6921 u70 70),Z1547,Z1547⟩,(R (R Z2855 u103 103) u117 117)⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4856 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1036,Z5713,Z1036,Z1036⟩,⟨Z1765,Z7203,Z1765,Z1765⟩,(R Z3100 u116 116)⟩,⟨⟨Z565,Z5041,Z565,Z565⟩,⟨Z1236,Z5870,Z1236,Z1236⟩,⟨(R u108 Z2250 108),(R (R (R Z7528 u54 54) u98 98) u118 118),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3308⟩,⟨⟨Z731,Z5190,Z731,Z731⟩,⟨(R u27 Z1401 27),(R (R Z6524 u54 54) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2480 108),Z3589⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4758 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z918,Z5432,Z918,Z918⟩,⟨(R u91 Z1585 91),(R Z6973 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z434 65),(R Z4889 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1112,Z5747,Z1112,Z1112⟩,⟨(R u52 Z1834 52),(R (R Z7284 u54 54) u118 118),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R u108 Z606 108),Z5078,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1254,(R Z6082 u70 70),Z1254,Z1254⟩,⟨(R u108 Z2270 108),(R (R Z7686 u54 54) u118 118),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3352⟩,⟨⟨Z766,Z5273,Z766,Z766⟩,⟨Z1470,Z6599,Z1470,Z1470⟩,Z2594,Z3639⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4788 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z936,Z5494,Z936,Z936⟩,⟨Z1627,Z7037,Z1627,Z1627⟩,(R u57 Z2947 57)⟩,⟨⟨Z488,Z4924,Z488,Z488⟩,⟨Z1181,Z5776,Z1181,Z1181⟩,⟨(R u104 (R u102 Z2050 102) 104),(R (R Z7395 u54 54) u118 118),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,Z3262⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5111,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1345,Z6162,Z1345,Z1345⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z7794 u54 54) u118 118),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3415⟩,⟨⟨Z789,Z5350,Z789,Z789⟩,⟨Z1511,Z6731,Z1511,Z1511⟩,(R u52 Z2654 52),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z820,Z5397,Z820,Z820⟩,⟨Z1535,(R Z6902 u70 70),Z1535,Z1535⟩,Z2810⟩,⟨⟨Z300,(R Z4826 u8 8),Z300,Z300⟩,⟨(R u52 Z1002 52),Z5602,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1654,(R (R Z7171 u54 54) u118 118),Z1654,Z1654⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4987,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1216,Z5847,Z1216,Z1216⟩,⟨(R u108 Z2147 108),Z7459,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3282⟩,⟨⟨(R u46 Z691 46),Z5163,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1385 91),Z6342,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u46 Z2438 46),Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4587,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z5413,Z894,Z894⟩,⟨Z1551,(R (R (R Z6929 u54 54) u70 70) u118 118),Z1551,Z1551⟩,(R u52 Z2864 52)⟩,⟨⟨(R u104 Z386 104),(R Z4862 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1040 u116 116),Z5721,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1788,(R Z7228 u98 98),Z1788,Z1788⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z588 u44 44),Z5053,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1240,(R Z5956 u70 70),Z1240,Z1240⟩,⟨(R u108 Z2255 108),Z7537,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3314⟩,⟨⟨Z751,Z5197,Z751,Z751⟩,⟨(R u91 Z1422 91),(R Z6550 u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2516 121),Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4764 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z924,Z5452,Z924,Z924⟩,⟨(R u91 Z1592 91),(R (R Z6982 u70 70) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z450 65),(R Z4898 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1132,Z5751,Z1132,Z1132⟩,⟨(R u108 (R u104 Z1862 104) 108),Z7296,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z3219⟩,⟨⟨(R u108 Z610 108),Z5083,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z6092 u54 54) u70 70) u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2274 108),(R (R Z7724 u54 54) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3372⟩,⟨⟨Z772,Z5313,Z772,Z772⟩,⟨(R u85 Z1482 85),Z6682,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2639,Z3645⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4795 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z954 27),Z5503,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1631,Z7057,Z1631,Z1631⟩,(R u57 Z2951 57)⟩,⟨⟨Z496,Z4933,Z496,Z496⟩,⟨(R u85 Z1186 85),Z5782,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 Z2054 104),(R (R Z7408 u54 54) u118 118),(R u104 Z2054 104),(R u104 Z2054 104)⟩,Z3266⟩,⟨⟨Z673,Z5123,Z673,Z673⟩,⟨Z1353,(R (R Z6222 u54 54) u118 118),Z1353,Z1353⟩,⟨Z2388,(R (R Z7852 u54 54) u118 118),Z2388,Z2388⟩,Z3434⟩,⟨⟨(R Z798 u8 8),Z5363,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1515,(R (R Z6776 u54 54) u118 118),Z1515,Z1515⟩,(R u52 Z2658 52),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z827,Z5401,Z827,Z827⟩,⟨Z1539,(R (R Z6907 u70 70) u98 98),Z1539,Z1539⟩,Z2827⟩,⟨⟨(R Z324 u8 8),(R Z4833 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u52 Z1008 52),Z5641,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1658,(R (R Z7185 u54 54) u118 118),Z1658,Z1658⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z546 91),Z5010,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z5851,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2193 u44 44),(R (R Z7487 u54 54) u118 118),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3289⟩,⟨⟨Z709,Z5177,Z709,Z709⟩,⟨(R u91 Z1390 91),(R (R Z6390 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 (R u104 Z2466 104) 108),Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4738 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,Z5417,Z905,Z905⟩,⟨(R u27 Z1558 27),(R (R (R Z6943 u54 54) u70 70) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u104 Z2893 104)⟩,⟨⟨Z396,(R Z4866 u8 8),Z396,Z396⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5732,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7245 u54 54) u118 118),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u46 Z3161 46)⟩,⟨⟨Z592,Z5062,Z592,Z592⟩,⟨Z1244,(R (R Z6018 u54 54) u118 118),Z1244,Z1244⟩,⟨(R u108 Z2261 108),(R Z7633 u98 98),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3321⟩,⟨⟨Z755,Z5212,Z755,Z755⟩,⟨(R u91 Z1426 91),(R (R (R Z6559 u54 54) u98 98) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2544 52),Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4768 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z928,Z5462,Z928,Z928⟩,⟨Z1603,(R (R (R (R Z6998 u54 54) u70 70) u98 98) u118 118),Z1603,Z1603⟩,(R u121 Z2938 121)⟩,⟨⟨Z472,(R Z4902 u8 8),Z472,Z472⟩,⟨Z1157,Z5767,Z1157,Z1157⟩,⟨(R u37 Z1969 37),(R (R Z7340 u54 54) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3245⟩,⟨⟨Z621,Z5088,Z621,Z621⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6110,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R (R Z7738 u54 54) u98 98) u118 118),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3378⟩,⟨⟨Z776,Z5322,Z776,Z776⟩,⟨Z1496,(R (R Z6704 u54 54) u118 118),Z1496,Z1496⟩,(R Z2645 u116 116),Z3661⟩⟩,⟨⟨⟨Z189,(R Z4802 u8 8),Z189,Z189⟩,⟨(R u91 Z971 91),Z5544,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,Z7071,Z1641,Z1641⟩,(R u57 Z2956 57)⟩,⟨⟨Z501,Z4946,Z501,Z501⟩,⟨(R u85 Z1190 85),Z5786,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 (R Z2062 u103 103) 104),Z7429,(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,Z3270⟩,⟨⟨(R u46 Z678 46),Z5142,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1357,Z6232,Z1357,Z1357⟩,Z2404,Z3446⟩,⟨⟨(R Z803 u8 8),Z5371,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1520,(R (R Z6803 u54 54) u118 118),Z1520,Z1520⟩,(R u52 Z2662 52),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3876,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z852 u21 21),Z5405,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1543,(R Z6916 u70 70),Z1543,Z1543⟩,Z2839⟩,⟨⟨Z334,(R Z4849 u8 8),Z334,Z334⟩,⟨Z1026,Z5708,Z1026,Z1026⟩,⟨(R Z1734 u38 38),Z7197,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u91 Z555 91),Z5020,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1231,Z5857,Z1231,Z1231⟩,⟨(R u108 Z2201 108),(R (R Z7509 u54 54) u118 118),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3297⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5184,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R u27 Z1397 27),(R (R Z6482 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u104 Z2470 104),Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4748 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z909,Z5424,Z909,Z909⟩,⟨(R u27 Z1565 27),(R Z6954 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z400 u70 70),(R Z4885 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1095,Z5736,Z1095,Z1095⟩,⟨Z1818,(R Z7256 u98 98),Z1818,Z1818⟩,Z3197⟩,⟨⟨Z602,Z5071,Z602,Z602⟩,⟨Z1250,Z6022,Z1250,Z1250⟩,⟨(R u108 Z2266 108),(R (R (R Z7649 u54 54) u98 98) u118 118),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3337⟩,⟨⟨Z760,Z5258,Z760,Z760⟩,⟨(R u91 Z1430 91),Z6582,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2590 u98 98) u116 116) u118 118),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4778 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z932,Z5471,Z932,Z932⟩,⟨Z1621,(R Z7008 u70 70),Z1621,Z1621⟩,(R u121 Z2942 121)⟩,⟨⟨Z482,Z4910,Z482,Z482⟩,⟨(R u85 Z1176 85),Z5772,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1973 37),(R (R Z7367 u54 54) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3257⟩,⟨⟨Z647,Z5101,Z647,Z647⟩,⟨Z1329,(R (R Z6157 u54 54) u118 118),Z1329,Z1329⟩,⟨(R u46 Z2342 46),(R (R (R Z7766 u54 54) u98 98) u118 118),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3385⟩,⟨⟨Z781,Z5333,Z781,Z781⟩,⟨Z1504,(R Z6719 u70 70),Z1504,Z1504⟩,(R u52 Z2650 52),Z3719⟩⟩,⟨⟨⟨Z193,(R Z4809 u8 8),Z193,Z193⟩,⟨(R u91 Z980 91),Z5548,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z7080,Z1646,Z1646⟩,(R u121 Z2976 121)⟩,⟨⟨Z506,Z4956,Z506,Z506⟩,⟨Z1201,Z5801,Z1201,Z1201⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7441 u54 54) u118 118),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3274⟩,⟨⟨Z682,Z5146,Z682,Z682⟩,⟨(R u27 Z1377 27),Z6288,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2418,Z3472⟩,⟨⟨Z807,Z5377,Z807,Z807⟩,⟨Z1527,(R (R (R Z6845 u54 54) u98 98) u118 118),Z1527,Z1527⟩,(R u52 Z2666 52),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z5383,Z814,Z814⟩,⟨Z1532,(R (R Z6882 u54 54) u118 118),Z1532,Z1532⟩,(R u37 Z2712 37)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4816 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u52 Z996 52),Z5571,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1651,(R (R Z7142 u54 54) u118 118),Z1651,Z1651⟩,(R u121 Z2981 121)⟩,⟨⟨Z511,Z4976,Z511,Z511⟩,⟨Z1210,Z5841,Z1210,Z1210⟩,⟨(R u46 Z2135 46),(R Z7452 u98 98),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3279⟩,⟨⟨Z688,Z5154,Z688,Z688⟩,⟨(R u91 Z1382 91),(R (R Z6338 u54 54) u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2433 u103 103),Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3887,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z872 65),Z5410,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1548,(R (R Z6922 u70 70) u98 98),Z1548,Z1548⟩,(R (R Z2856 u103 103) u117 117)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4857 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1037 u116 116),Z5714,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1773,(R Z7205 u98 98),Z1773,Z1773⟩,(R u57 Z3110 57)⟩,⟨⟨Z570,Z5044,Z570,Z570⟩,⟨Z1237,Z5871,Z1237,Z1237⟩,⟨(R u108 Z2251 108),(R Z7530 u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3309⟩,⟨⟨Z733,Z5191,Z733,Z733⟩,⟨(R u27 Z1402 27),Z6525,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u104 Z2481 104),Z3591⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4761 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,Z5439,Z920,Z920⟩,⟨(R u91 Z1586 91),(R Z6977 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z437 65),(R Z4891 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1122 85),Z5748,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z7285,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u108 Z607 108),Z5079,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6089 u54 54) u70 70) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2271 108),(R Z7688 u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3353⟩,⟨⟨Z768,Z5276,Z768,Z768⟩,⟨(R u85 Z1475 85),(R (R Z6678 u54 54) u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u52 Z2600 52),Z3641⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4789 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z941 27),Z5496,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z7042,Z1628,Z1628⟩,(R u57 Z2948 57)⟩,⟨⟨Z491,Z4926,Z491,Z491⟩,⟨Z1182,Z5778,Z1182,Z1182⟩,⟨(R u104 (R u102 Z2051 102) 104),(R (R Z7396 u54 54) u118 118),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,Z3263⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5112,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1347,Z6166,Z1347,Z1347⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7795 u54 54) u118 118),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3417⟩,⟨⟨Z790,Z5352,Z790,Z790⟩,⟨Z1512,(R (R Z6745 u54 54) u118 118),Z1512,Z1512⟩,(R u52 Z2655 52),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z824,Z5398,Z824,Z824⟩,⟨Z1536,(R Z6903 u70 70),Z1536,Z1536⟩,Z2811⟩,⟨⟨(R Z321 u8 8),(R Z4827 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u52 Z1005 52),Z5613,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1655,Z7173,Z1655,Z1655⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z531 27),Z5002,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1219,Z5848,Z1219,Z1219⟩,⟨(R u108 Z2159 108),(R (R Z7480 u54 54) u118 118),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3283⟩,⟨⟨Z698,Z5174,Z698,Z698⟩,⟨(R u91 Z1387 91),Z6344,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u46 Z2439 46),Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4733 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z898,Z5414,Z898,Z898⟩,⟨Z1552,(R Z6934 u70 70),Z1552,Z1552⟩,(R u52 Z2866 52)⟩,⟨⟨Z387,(R Z4863 u8 8),Z387,Z387⟩,⟨(R Z1041 u116 116),Z5723,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1789,(R (R Z7235 u54 54) u118 118),Z1789,Z1789⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z589 u44 44),Z5054,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1241,Z5958,Z1241,Z1241⟩,⟨(R u108 Z2256 108),(R (R Z7558 u54 54) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3315⟩,⟨⟨Z752,Z5198,Z752,Z752⟩,⟨(R u91 Z1423 91),(R Z6552 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2529 121),Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4765 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z925,Z5454,Z925,Z925⟩,⟨(R u91 Z1596 91),(R (R (R Z6989 u54 54) u70 70) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2935 121)⟩,⟨⟨Z455,(R Z4899 u8 8),Z455,Z455⟩,⟨(R (R Z1147 u70 70) u118 118),Z5752,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1879 37),(R (R Z7304 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3236⟩,⟨⟨(R u108 Z611 108),Z5084,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6093 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2275 108),(R (R Z7730 u54 54) u118 118),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3373⟩,⟨⟨Z773,Z5316,Z773,Z773⟩,⟨Z1483,Z6686,Z1483,Z1483⟩,(R Z2641 u116 116),Z3647⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4796 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z964 91),Z5514,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1632,(R (R Z7065 u54 54) u118 118),Z1632,Z1632⟩,(R u57 Z2952 57)⟩,⟨⟨Z497,Z4934,Z497,Z497⟩,⟨(R u85 Z1187 85),Z5783,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 Z2055 104),Z7409,(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z3267⟩,⟨⟨(R u46 Z675 46),Z5129,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1354,(R (R Z6223 u54 54) u118 118),Z1354,Z1354⟩,Z2389,Z3437⟩,⟨⟨(R Z799 u8 8),Z5366,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1516,Z6781,Z1516,Z1516⟩,(R u52 Z2659 52),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z828,Z5402,Z828,Z828⟩,⟨Z1540,(R Z6908 u70 70),Z1540,Z1540⟩,Z2829⟩,⟨⟨Z326,(R Z4836 u8 8),Z326,Z326⟩,⟨Z1016,Z5653,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7190,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z548 91),Z5011,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1226 u8 8),Z5852,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2194 u44 44),(R Z7502 u98 98),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3291⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5178,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u91 Z1391 91),(R (R Z6391 u54 54) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2467 108),Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4740 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z5418,Z906,Z906⟩,⟨(R u27 Z1559 27),(R Z6944 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u104 Z2895 104)⟩,⟨⟨(R u104 Z397 104),(R Z4867 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5733,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7252 u98 98),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u108 Z595 108),Z5064,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1245,(R (R Z6019 u54 54) u118 118),Z1245,Z1245⟩,⟨(R u108 Z2263 108),(R (R Z7640 u54 54) u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3326⟩,⟨⟨Z757,Z5224,Z757,Z757⟩,⟨(R u91 Z1427 91),(R (R (R Z6560 u54 54) u98 98) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2557 52),Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4773 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z929,Z5467,Z929,Z929⟩,⟨Z1606,(R (R Z6999 u70 70) u98 98),Z1606,Z1606⟩,(R u121 Z2939 121)⟩,⟨⟨Z475,(R Z4903 u8 8),Z475,Z475⟩,⟨Z1158,Z5769,Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R (R Z7350 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3246⟩,⟨⟨Z640,Z5092,Z640,Z640⟩,⟨Z1307,Z6112,Z1307,Z1307⟩,⟨(R u37 Z2290 37),(R Z7739 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3380⟩,⟨⟨Z777,Z5323,Z777,Z777⟩,⟨Z1500,(R (R Z6706 u54 54) u118 118),Z1500,Z1500⟩,Z2646,Z3663⟩⟩,⟨⟨⟨Z190,(R Z4803 u8 8),Z190,Z190⟩,⟨(R u91 Z973 91),Z5545,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1642,(R Z7072 u98 98),Z1642,Z1642⟩,(R u121 Z2973 121)⟩,⟨⟨Z503,Z4949,Z503,Z503⟩,⟨Z1193,Z5787,Z1193,Z1193⟩,⟨(R u57 Z2067 57),(R (R Z7431 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3271⟩,⟨⟨Z679,Z5143,Z679,Z679⟩,⟨(R u27 Z1363 27),(R (R Z6282 u54 54) u118 118),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2406,Z3449⟩,⟨⟨Z804,Z5372,Z804,Z804⟩,⟨Z1521,(R (R Z6826 u54 54) u118 118),Z1521,Z1521⟩,(R u52 Z2663 52),Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u65 Z859 65),Z5406,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1544,(R Z6917 u70 70),Z1544,Z1544⟩,Z2841⟩,⟨⟨Z343,(R Z4852 u8 8),Z343,Z343⟩,⟨Z1027,Z5710,Z1027,Z1027⟩,⟨(R Z1735 u38 38),(R (R Z7199 u54 54) u118 118),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u91 Z557 91),Z5038,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5863,Z1232,Z1232⟩,⟨(R u108 Z2203 108),Z7510,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3301⟩,⟨⟨Z724,Z5187,Z724,Z724⟩,⟨(R u27 Z1398 27),(R (R Z6483 u54 54) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2471,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4752 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z910,Z5427,Z910,Z910⟩,⟨(R u27 Z1570 27),(R (R (R Z6956 u54 54) u70 70) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2917 57)⟩,⟨⟨Z406,(R Z4886 u8 8),Z406,Z406⟩,⟨Z1106,Z5737,Z1106,Z1106⟩,⟨(R u52 Z1821 52),Z7260,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨Z603,Z5073,Z603,Z603⟩,⟨Z1251,(R Z6043 u70 70),Z1251,Z1251⟩,⟨(R u108 Z2267 108),(R (R Z7657 u54 54) u118 118),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3339⟩,⟨⟨Z761,Z5261,Z761,Z761⟩,⟨Z1446,(R (R Z6590 u54 54) u118 118),Z1446,Z1446⟩,(R (R Z2591 u98 98) u116 116),Z3633⟩⟩,⟨⟨⟨Z139,(R Z4780 u8 8),Z139,Z139⟩,⟨Z933,Z5472,Z933,Z933⟩,⟨Z1622,(R (R (R Z7028 u54 54) u70 70) u118 118),Z1622,Z1622⟩,(R u121 Z2943 121)⟩,⟨⟨Z484,Z4914,Z484,Z484⟩,⟨(R u85 Z1177 85),Z5773,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1974 37),Z7368,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3258⟩,⟨⟨(R Z665 u69 69),Z5102,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1330,(R (R Z6158 u54 54) u118 118),Z1330,Z1330⟩,⟨(R u46 Z2345 46),(R (R (R Z7767 u54 54) u98 98) u118 118),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3386⟩,⟨⟨Z783,Z5336,Z783,Z783⟩,⟨Z1507,(R (R Z6721 u70 70) u98 98),Z1507,Z1507⟩,(R u52 Z2651 52),Z3722⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4810 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z982 91),Z5550,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1647,(R (R Z7092 u54 54) u118 118),Z1647,Z1647⟩,(R u121 Z2977 121)⟩,⟨⟨Z507,Z4962,Z507,Z507⟩,⟨Z1203,Z5812,Z1203,Z1203⟩,⟨Z2117,(R Z7444 u98 98),Z2117,Z2117⟩,Z3275⟩,⟨⟨(R u46 Z684 46),Z5147,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u91 Z1378 91),Z6308,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2427,Z3483⟩,⟨⟨Z808,Z5378,Z808,Z808⟩,⟨Z1528,(R Z6846 u98 98),Z1528,Z1528⟩,(R u52 Z2667 52),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28010 ok28010)
