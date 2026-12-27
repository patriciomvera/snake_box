import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s31666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 9150593952646429409308) (lf 3825541129) (lf 3825541129)) (node (lf 696403) (lf 1062947927746248716) (lf 696403) (lf 696403)) (node (lf 2007219) (lf 8191345238716696985614) (lf 2007219) (lf 2007219))) (node (node (lf 13490266249) (lf 878307491728326696) (lf 13490266249) (lf 13490266249)) (node (lf 1369155863667114024) (lf 9150548923247225389096) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 123709890928797) (lf 1071946878650048548) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 1153042459476590624) (lf 2072701) (lf 2072701))) (node (node (lf 14429708439) (lf 1080987068958376032) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026781) (lf 1080973873812209716) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676963) (lf 693629113432489992) (lf 15906676963) (lf 15906676963)) (lf 141304358969585)) (node (node (lf 18144022470681) (lf 7895918118056491204636) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314358828) (lf 990868890009731084) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 15772115119) (lf 7084324430306089467934) (lf 15772115119) (lf 15772115119)) (node (lf 1108007568553853078) (lf 990869991333789710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 1071941381091754010) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593097067773902854) (lf 878307492130979886) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16443187381) (lf 9150422824656682041388) (lf 16443187381) (lf 16443187381)) (node (lf 105785658228184424664121374) (lf 990900777659367494) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 8707854084876131860516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120407194837147) (lf 6198808653873847435288) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810909) (lf 1008916280579457088) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 8117306057544056471560) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171569856)) (node (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 1646729) (lf 135805658841139) (lf 1646729) (lf 1646729)) (node (lf 62129856929839) (lf 1152998479011217420) (lf 62129856929839) (lf 62129856929839)) (lf 3375425))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 1135017067864358942) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376104027) (lf 90167939727392) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 9445624763136495632410) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1728659) (lf 1135014320964337722) (lf 1728659) (lf 1728659)) (node (lf 1368215) (lf 9150539918246993887276) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161129118) (lf 1071978769118249054) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106334) (lf 1153042459476590652) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 33537319477261) (lf 8264916047727113371672) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341855) (lf 9298194946625347829824) (lf 8523341855) (lf 8523341855)) (node (lf 16712081609) (lf 8191345235418162102280) (lf 16712081609) (lf 16712081609)) (lf 3244301)) (node (node (lf 99517145063587) (lf 9297942725255005323292) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449862223) (lf 98415417982984) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485287) (lf 693632410088325134) (lf 140203773485287) (lf 140203773485287)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 878294296783290396) (lf 13356032135) (lf 13356032135)) (node (lf 16040452239) (lf 8412553059507934543912) (lf 16040452239) (lf 16040452239)) (node (lf 1810525) (lf 129754385448992) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1071946878649925664) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295670941) (lf 131954818703472) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 9298023799943902789678) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 8190984947447971807240) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590897) (lf 9445804931310846591046) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52228882915351) (lf 1080973871933161496) (lf 52228882915351) (lf 52228882915351)) (node (lf 70922862567457) (lf 1144031966519083094) (lf 70922862567457) (lf 70922862567457)) (node (lf 16040960235) (lf 8190993956846249820172) (lf 16040960235) (lf 16040960235)) (lf 3211553)) (node (node (lf 6912598055) (lf 8265006121918684200988) (lf 6912598055) (lf 6912598055)) (node (lf 1974479) (lf 806222408020246540) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723052) (lf 7305649321597894688782) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342685)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 8855464061865049227292) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443482325) (lf 1153019920293822476) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 8707863079980758712334) (lf 2023603) (lf 2023603))) (node (node (lf 122891) (lf 1026927928699289640) (lf 122891) (lf 122891)) (node (lf 417827) (lf 9371972902526925963304) (lf 417827) (lf 417827)) (node (lf 1008927827197329564) (lf 108856349261875) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889361469) (lf 1071986461069115424) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 18143619768329) (lf 1080989267981631588) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723570860085) (lf 900825491073138746) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 8707556831907562078216) (lf 15906676901) (lf 15906676901)) (lf 141304358772929)) (node (node (lf 53328528793625) (lf 9371657643955939688476) (lf 53328528793625) (lf 53328528793625)) (node (lf 1468229559387742214) (lf 9150666047623862812768) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139104396091621) (lf 1152998479010988044) (lf 139104396091621) (lf 139104396091621)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 128655344124076) (lf 7084360459103108497438) (lf 128655344124076) (lf 128655344124076)) (node (lf 5839167513) (lf 1071955127135223822) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 8117306067439661121562) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671480967) (lf 1135014320159031342) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123072213014) (lf 8265006130714777223212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195679) (lf 1071965570347876403) (lf 123710025195679) (lf 123710025195679)) (node (lf 1139548161054703836) (lf 8781650068370359042084) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 837756402579759250) (lf 900805697581842456) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714830349899919622172) (lf 1135017070146060352) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023721) (lf 9445471630853560107016) (lf 15504023721) (lf 15504023721)) (lf 3162371)) (node (node (lf 1859747) (lf 8855211860285916020764) (lf 1859747) (lf 1859747)) (node (lf 1486246157188972554) (lf 1112466082901360648) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 69826438324271) (lf 8781541968785162420236) (lf 69826438324271) (lf 69826438324271)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 3211649) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 8264916056523206393896) (lf 15906218125) (lf 15906218125)) (node (lf 6376087579) (lf 108856349188128) (lf 6376087579) (lf 6376087579)) (node (lf 974935) (lf 9445723842328297963546) (lf 974935) (lf 974935))) (node (node (lf 10537345171) (lf 1008913531800387648) (lf 10537345171) (lf 10537345171)) (node (lf 4362543157) (lf 9298167914032467279916) (lf 4362543157) (lf 4362543157)) (node (lf 6510338141) (lf 1071986465699643500) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 1071986461069115452) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020239958042) (lf 7084387477402337886232) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114341567) (lf 9372026958916594040896) (lf 17114341567) (lf 17114341567)) (node (lf 1117024664420122824) (lf 8707863076682223829000) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3162383)) (node (node (lf 95119098552453) (lf 8855247889082935050268) (lf 95119098552453) (lf 95119098552453)) (node (lf 1827023) (lf 990866690986631176) (lf 1827023) (lf 1827023)) (node (lf 140203773255855) (lf 8707556835206096961550) (lf 140203773255855) (lf 140203773255855)) (lf 3342667))) (node (node (node (lf 1188963496369373188) (lf 1080971123422527516) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362461229) (lf 8265006128515753967656) (lf 4362461229) (lf 4362461229)) (node (lf 12839492374438441861204) (lf 130853897093152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833435) (lf 122052099407904) (lf 8523833435) (lf 8523833435))) (node (node (lf 954862087250788484) (lf 963886881576763476) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416524441) (lf 1144024268192858158) (lf 12416524441) (lf 12416524441)) (node (lf 6778806307) (lf 5682236760618164142088) (lf 6778806307) (lf 6778806307)) (node (lf 70926889525313) (lf 8781713149551467921500) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 87421577519247) (lf 8265096191712208519192) (lf 87421577519247) (lf 87421577519247)) (node (lf 140750441922744) (lf 1144037464077221984) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943843) (lf 693631310576697356) (lf 16040943843) (lf 16040943843)) (lf 3359011)) (node (node (lf 15503532199) (lf 9371810766343270563868) (lf 15503532199) (lf 15503532199)) (node (lf 1974497) (lf 1112473779751305228) (lf 1974497) (lf 1974497)) (node (lf 17248952559) (lf 9445471634152094990350) (lf 17248952559) (lf 17248952559)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 828755251310133384) (lf 9150666010240467468316) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376054855) (lf 78073311789070) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 9445795893325266255886) (lf 1859795) (lf 1859795))) (node (node (lf 1206988890263601156) (lf 878300894926897196) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466531) (lf 900815594528817196) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 122057803939900) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 999889283538452516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416393353) (lf 1135033563021803622) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 8855301948771138011194) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 74770817482760) (lf 1892455) (lf 1892455)) (lf 141304224686305)) (node (node (lf 53330676293657) (lf 8412471988117571960860) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093634) (lf 9372063005305799114848) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063399416036) (lf 8191093036038052151308) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035))) (node (node (node (lf 106501) (lf 3539321) (lf 106501) (lf 106501)) (node (lf 4094009381) (lf 8265006123018195828766) (lf 4094009381) (lf 4094009381)) (node (lf 8120967253) (lf 738675004706947098) (lf 8120967253) (lf 8120967253)) (node (lf 16712114389) (lf 999883785980313626) (lf 16712114389) (lf 16712114389))) (node (node (lf 927837191354310790) (lf 1026927929504596020) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515671) (lf 9371810775139363586092) (lf 1515671) (lf 1515671)) (node (lf 140202833862863) (lf 1062970470351863900) (lf 140202833862863) (lf 140202833862863)) (node (lf 115457138711704186634747998) (lf 9445804912619148918820) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 981886983952621714) (lf 9150287705672744402968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592315) (lf 9150539929242110165056) (lf 4362592315) (lf 4362592315)) (node (lf 16711999657) (lf 1062924286098374664) (lf 16711999657) (lf 16711999657)) (lf 3383707)) (node (node (lf 55528894308389) (lf 6862972507520915324956) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 806229004821676040) (lf 1794243) (lf 1794243)) (node (lf 110621361578709332567638062) (lf 8781641047976964751372) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293509))) (node (node (node (lf 4765048839) (lf 109964250251288) (lf 4765048839) (lf 4765048839)) (node (lf 3154436111) (lf 900815594260381736) (lf 3154436111) (lf 3154436111)) (node (lf 16846135515) (lf 120952453488672) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8781713113267584204826) (lf 2023639) (lf 2023639))) (node (node (lf 14295670931) (lf 1116999922857476160) (lf 14295670931) (lf 14295670931)) (node (lf 4362543145) (lf 9150395804158429397038) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 1153052358504087662) (lf 6510338081) (lf 6510338081)) (node (lf 70927023841377) (lf 8707854103567829532742) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 121506572230797) (lf 9150422813661565763608) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 963886881912307796) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664419893416) (lf 9445795890026731372552) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3293455)) (node (node (lf 8412526040113757855906) (lf 7896044218846057807900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040714439) (lf 999897532694511624) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 78069352366094) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3277145))) (node (node (node (lf 10268778631) (lf 878307491057238046) (lf 10268778631) (lf 10268778631)) (node (lf 7583834159) (lf 954873083440300072) (lf 7583834159) (lf 7583834159)) (node (lf 12839492374438441811996) (lf 140754065293344) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 990900775847247904) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838725143) (lf 1117009268907638868) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091634) (lf 9298194936729743179822) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15772475619) (lf 7305550239107557474312) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 9445795937305731367006) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365592731) (lf 8855446045267516456984) (lf 122608365592731) (lf 122608365592731)) (node (lf 17181450424) (lf 1135039060915486832) (lf 17181450424) (lf 17181450424)) (node (lf 2056427) (lf 8117261023746805940236) (lf 2056427) (lf 2056427)) (lf 3326245)) (node (node (lf 15503581351) (lf 1135017067730141212) (lf 15503581351) (lf 15503581351)) (node (lf 12470404365078758055954) (lf 98415686418444) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1974509) (lf 1062927584633257998) (lf 1974509) (lf 1974509)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 12550774947) (lf 9372080982320913285148) (lf 12550774947) (lf 12550774947)) (node (lf 122609976533143) (lf 98415820636174) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 891797393312579610) (lf 8389599349) (lf 8389599349))) (node (node (lf 11611119757) (lf 1008913530458210348) (lf 11611119757) (lf 11611119757)) (node (lf 11363716799950966136882) (lf 8264952087519248678956) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825498701855) (lf 130853897093180) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719085) (lf 8191246171619522560036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85231410240267290920763402) (lf 1135043458626453624) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723839311917) (lf 9298167921729048674362) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007367) (lf 1062924286098145288) (lf 15504007367) (lf 15504007367)) (lf 141303956119745)) (node (node (lf 10625756967207516225560) (lf 6420241642551826022428) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8486466157489704943750) (lf 9372081028500401651824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366828) (lf 990868890009960460) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3277117))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 7315365933) (lf 963880282023968798) (lf 7315365933) (lf 7315365933)) (node (lf 1549304248956272724) (lf 1062947928685772826) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549813) (lf 8117459189826991996954) (lf 16980549813) (lf 16980549813))) (node (node (lf 9530605704) (lf 878307492936286266) (lf 9530605704) (lf 9530605704)) (node (lf 1466519) (lf 1080973873275338796) (lf 1466519) (lf 1466519)) (node (lf 140202699579551) (lf 1112519964609069148) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985951) (lf 1153030364848504892) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 51129505521691) (lf 9150296712871999160344) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341807) (lf 9150593972437638709312) (lf 4228341807) (lf 4228341807)) (node (lf 16175112361) (lf 8191246156226359771144) (lf 16175112361) (lf 16175112361)) (lf 3260681)) (node (node (lf 88255274378863047984037892) (lf 8412499009715336232988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 74774776905736) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 9445732841830971326476) (lf 140203907735783) (lf 140203907735783)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 1026927927625547800) (lf 10134610055) (lf 10134610055)) (node (lf 11745419407) (lf 6862999535715749363752) (lf 11745419407) (lf 11745419407)) (node (lf 14967070875) (lf 122052099334176) (lf 14967070875) (lf 14967070875)) (node (lf 16712114361) (lf 891802890870751264) (lf 16712114361) (lf 16712114361))) (node (node (lf 12147957893) (lf 117661167542358) (lf 12147957893) (lf 12147957893)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 70925010313249) (lf 6051162634893771505672) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 8781650087062056714310) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022454287) (lf 9150449835259330035736) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592289) (lf 1026938376207237206) (lf 4362592289) (lf 4362592289)) (node (lf 7315742819) (lf 6051171644292049518604) (lf 7315742819) (lf 7315742819)) (lf 3293467)) (node (node (lf 8412526040113757855876) (lf 9150422815860589019164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040714383) (lf 1152996279987888136) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202605) (lf 1062927584633028622) (lf 70926084202605) (lf 70926084202605)) (lf 3195229))) (node (node (node (lf 10268778629) (lf 1135014319085289502) (lf 10268778629) (lf 10268778629)) (node (lf 7583834153) (lf 7896161319033439420456) (lf 7583834153) (lf 7583834153)) (node (lf 139103053766869) (lf 891802890870874148) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816699) (lf 1153030364848504864) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429659287) (lf 1080981571400237142) (lf 14429659287) (lf 14429659287)) (node (lf 16845856923) (lf 8265006135112823734324) (lf 16845856923) (lf 16845856923)) (node (lf 7315693667) (lf 8781289765007005958152) (lf 7315693667) (lf 7315693667)) (lf 141304359002361)) (node (node (lf 999886538786652302) (lf 6420178592157042720796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 21744091220) (lf 8265105231896812109908) (lf 21744091220) (lf 21744091220)) (node (lf 13429788193594314408036) (lf 9445426597056309575692) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211569)) (node (node (lf 2751782949) (lf 9298113862040845713436) (lf 2751782949) (lf 2751782949)) (node (lf 14430134419) (lf 990868891822161932) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 8191246159524894654478) (lf 2023669) (lf 2023669)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 10920724715757726105608) (lf 9298167905236374257692) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 761941) (lf 1112518859728715788) (lf 761941) (lf 761941)) (node (lf 2056439) (lf 8707854072781503954958) (lf 2056439) (lf 2056439))) (node (node (lf 110512261243017) (lf 109964250382376) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466419) (lf 8412724196293774934056) (lf 1466419) (lf 1466419)) (node (lf 139103322218653) (lf 1071955128611618852) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 1062971565098647584) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 14429642887) (lf 1117015865977405536) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 1144024268595511348) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 7305604282303086018568) (lf 15369789605) (lf 15369789605)) (lf 141304358969569)) (node (node (lf 35736342749213) (lf 8264852999531353325596) (lf 35736342749213) (lf 35736342749213)) (node (lf 1468229559387799623) (lf 9150593984532266614870) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 139104396091627) (lf 999876089398689804) (lf 139104396091627) (lf 139104396091627)) (lf 3473717))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 15772115107) (lf 900814494077648926) (lf 15772115107) (lf 15772115107)) (node (lf 9076798001593970114710) (lf 1112510063769780238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 1153006175592382490) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105863866925062) (lf 109964250431534) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16443154597) (lf 900825490133614636) (lf 16443154597) (lf 16443154597)) (node (lf 105785658223678075989245982) (lf 1112510067527876678) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1153060609606975724) (lf 8781641061171104284708) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120409073885339) (lf 6641530511643681980440) (lf 120409073885339) (lf 120409073885339)) (node (lf 95507501207548606221221916) (lf 1035937878343729216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16175128805) (lf 8191093033839028895752) (lf 16175128805) (lf 16175128805)) (lf 9482770506746634698944)) (node (node (lf 1351843) (lf 8264916049926136627228) (lf 1351843) (lf 1351843)) (node (lf 745551) (lf 630578718045208584) (lf 745551) (lf 745551)) (node (lf 69826572574823) (lf 8117459182130410602508) (lf 69826572574823) (lf 69826572574823)) (lf 3408193))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 1144024267119116318) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 135800692178976) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8191345245313766752282) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 109964250579008) (lf 10403111059) (lf 10403111059)) (node (lf 2023591) (lf 8412724198492798189612) (lf 2023591) (lf 2023591)) (node (lf 9371954918370892693662) (lf 1153043562411065438) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106302) (lf 1062971565098647612) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51129505521677) (lf 9150359763266782461976) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953575611) (lf 9371981922920320254016) (lf 12953575611) (lf 12953575611)) (node (lf 16712081577) (lf 8707854069482969071624) (lf 16712081577) (lf 16712081577)) (lf 3260685)) (node (node (lf 99517413499043) (lf 9371729701549977747484) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989263) (lf 74774777135112) (lf 6375989263) (lf 6375989263)) (node (lf 131407411994799) (lf 693632411967373326) (lf 131407411994799) (lf 131407411994799)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 878296495806578716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 9297996775047603634216) (lf 131404458745999) (lf 131404458745999)) (node (lf 68725718605853) (lf 129750358917152) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 1153011673150554144) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733705035399300) (lf 136352865214584) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526441) (lf 9371810776238875213870) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 8707493781512778776584) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590881) (lf 8707863122861712195676) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 52228882915343) (lf 1117002668952191000) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575969) (lf 1080987069293920352) (lf 8657575969) (lf 8657575969)) (node (lf 15906726115) (lf 8707502790911056789516) (lf 15906726115) (lf 15906726115)) (lf 3244321)) (node (node (lf 11342766243) (lf 8855301932278463594524) (lf 11342766243) (lf 11342766243)) (node (lf 16175079625) (lf 639588120886624268) (lf 16175079625) (lf 16175079625)) (node (lf 16175194349) (lf 8117306060842591354894) (lf 16175194349) (lf 16175194349)) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3162479) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 9150611967044938924060) (lf 12416524453) (lf 12416524453)) (node (lf 134155184283858) (lf 1153057303689166860) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056419) (lf 8781650056275731136526) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 1080971124227833896) (lf 221195) (lf 221195)) (node (lf 417811) (lf 9372062974519473537064) (lf 417811) (lf 417811)) (node (lf 1135030266232520860) (lf 120952453562419) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366077) (lf 1153051255569743904) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910025) (lf 1135032463510175844) (lf 1677910025) (lf 1677910025)) (node (lf 33539064438813) (lf 8265006138411358617658) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 8781343808202534502408) (lf 16443547813) (lf 16443547813)) (lf 141304224751857)) (node (node (lf 53330676293663) (lf 6346436651858344083484) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736550504854511622) (lf 9298240000213807661152) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132507057823917) (lf 738667308729532428) (lf 132507057823917) (lf 132507057823917)) (lf 3424567))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 128655344107682) (lf 7084387480700872769566) (lf 128655344107682) (lf 128655344107682)) (node (lf 8120967255) (lf 1112519959374577678) (lf 8120967255) (lf 8120967255)) (node (lf 7852433461) (lf 8191093043734633545754) (lf 7852433461) (lf 7852433461))) (node (node (lf 11745222791) (lf 878304193998700596) (lf 11745222791) (lf 11745222791)) (node (lf 1515699) (lf 8412580083304722071596) (lf 1515699) (lf 1515699)) (node (lf 123710025162959) (lf 1153030364848504883) (lf 123710025162959) (lf 123710025162959)) (node (lf 1153060609204256988) (lf 9445732855025110859812) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 981871590655615122) (lf 7895909108658213191704) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 95509714816837451367415836) (lf 1144024269400817728) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16712081639) (lf 891787497708158984) (lf 16712081639) (lf 16712081639)) (lf 3227907)) (node (node (lf 1351717) (lf 9150359765465805717532) (lf 1351717) (lf 1351717)) (node (lf 1695939) (lf 806222407751811080) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 9445624755439914237964) (lf 69826438291503) (lf 69826438291503)) (lf 3195205))) (node (node (node (lf 1543626759) (lf 3277185) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584825608357357961242) (lf 108863664209952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2040055) (lf 8707863086577828479002) (lf 2040055) (lf 2040055))) (node (node (lf 12147957907) (lf 1026927930309902400) (lf 12147957907) (lf 12147957907)) (node (lf 3825639465) (lf 9371954890327439704108) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 1112519965682810988) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 1153051255569743932) (lf 2105473) (lf 2105473))) (node (node (lf 10478164998020239958028) (lf 7822257240352062128152) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325103) (lf 9298276011418640646208) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664420122792) (lf 8781650052977196253192) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3211535)) (node (node (lf 125906229502117) (lf 9297969746852769595420) (lf 125906229502117) (lf 125906229502117)) (node (lf 1958095) (lf 990890333439754248) (lf 1958095) (lf 1958095)) (node (lf 9372026984762366017742) (lf 8781343811501069385742) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162451))) (node (node (node (lf 1188972292462395396) (lf 1116999920441557020) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7583686701) (lf 9150449844055423057960) (lf 7583686701) (lf 7583686701)) (node (lf 12839366271999406669852) (lf 135805658841120) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 129749620326432) (lf 8523833403) (lf 8523833403))) (node (node (lf 954862087519223940) (lf 1008922877850550356) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711622825) (lf 8265096203806836424750) (lf 16711622825) (lf 16711622825)) (node (lf 7181492323) (lf 639585916024897544) (lf 7181492323) (lf 7181492323)) (node (lf 70926889394241) (lf 9445795936206219739228) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218076311) (lf 9150539907251877609496) (lf 122606218076311) (lf 122606218076311)) (node (lf 140750441922744) (lf 1144039663100477540) (lf 140750441922744) (lf 140750441922744)) (node (lf 16846282987) (lf 6051225687487578062860) (lf 16846282987) (lf 16846282987)) (lf 3195173)) (node (node (lf 11745419427) (lf 954873082634993692) (lf 11745419427) (lf 11745419427)) (node (lf 131956429406408) (lf 98415686189068) (lf 131956429406408) (lf 131956429406408)) (node (lf 1974511) (lf 891790796243042318) (lf 1974511) (lf 1974511)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (node (lf 11745468579) (lf 9298239962830412316700) (lf 11745468579) (lf 11745468579)) (node (lf 122609976631495) (lf 135799215751182) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 9445804900524521013262) (lf 1859763) (lf 1859763))) (node (node (lf 1206988891270258698) (lf 878304193461829676) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466515) (lf 8264925065921484406828) (lf 1466515) (lf 1466515)) (node (lf 69825498701915) (lf 135804584968252) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224768237) (lf 1062939679261163556) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 101165338640520) (lf 1117024662070427760) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 9150449853951027707962) (lf 35738221977629) (lf 35738221977629)) (node (lf 13208400242012121219110) (lf 891787497707929608) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 141304224686273)) (node (node (lf 10625612834976808796184) (lf 8855193845887406506012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 7896134315035445444742) (lf 9372081019704308629600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080994218402152620) (lf 8707601870102859120652) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3440955))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (node (lf 3020201997) (lf 8855301933377975222302) (lf 3020201997) (lf 3020201997)) (node (lf 6510256153) (lf 84666422288410) (lf 6510256153) (lf 6510256153)) (node (lf 16712114357) (lf 1062934181703024666) (lf 16712114357) (lf 16712114357))) (node (node (lf 1171597) (lf 1080971125033140276) (lf 1171597) (lf 1171597)) (node (lf 2023609) (lf 954873083708735532) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 1112518865097424988) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747966) (lf 990900775847247932) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1286173) (lf 7822131139562495524888) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8855401031261475225664) (lf 4362592303) (lf 4362592303)) (node (lf 15503794345) (lf 1071931485487333384) (lf 15503794345) (lf 15503794345)) (lf 3178761)) (node (node (lf 55528894341157) (lf 7084333436405832597532) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 1112473779482869768) (lf 1925315) (lf 1925315)) (node (lf 110621361578709332299202606) (lf 9445723834631716569100) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 7449468967) (lf 8264925063722461151272) (lf 7449468967) (lf 7449468967)) (node (lf 14832853147) (lf 120958292295712) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 9445795899922336022554) (lf 2039929) (lf 2039929))) (node (node (lf 10537345157) (lf 1135014321366990912) (lf 10537345157) (lf 10537345157)) (node (lf 4362543129) (lf 9297969756748374245422) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 5239505895649074839560) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 8781641079862801956934) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14832345229) (lf 900825488791437336) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 1080980472224153684) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664285675688) (lf 9445804897225986129928) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3326223)) (node (node (lf 8412490009117514285188) (lf 8264979100320919928860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165199) (lf 1062947927477813256) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762097385646) (lf 891790796242812942) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3359067))) (node (node (node (lf 11342520455) (lf 109964250300446) (lf 11342520455) (lf 11342520455)) (node (lf 4362444841) (lf 1008916278968844328) (lf 4362444841) (lf 4362444841)) (node (lf 123709890978005) (lf 90163980427300) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 999907975236206624) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893331) (lf 1135023667417153620) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 9298276001523035996206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 8117206978352254140424) (lf 15772442787) (lf 15772442787)) (node (lf 70926084087873) (lf 9445804944504986124382) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606218043535) (lf 9150593950447406153752) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630403) (lf 1144046260170244208) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8191048000041778364428) (lf 1941613) (lf 1941613)) (lf 3457321)) (node (node (lf 15503515783) (lf 1144024266984898588) (lf 15503515783) (lf 15503515783)) (node (lf 14430150867) (lf 891811141905858572) (lf 14430150867) (lf 14430150867)) (node (lf 17248952557) (lf 1071934784022216718) (lf 17248952557) (lf 17248952557)) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 15772000419) (lf 6346436652957855711262) (lf 15772000419) (lf 15772000419)) (node (lf 1108007568553951430) (lf 891811142040076302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 990876586591125530) (lf 8121131109) (lf 8121131109))) (node (node (lf 94568470126724) (lf 1026927928967725100) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716797751741530148) (lf 7084387488397454164012) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825364418591) (lf 140749501890620) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 8707755005684329529380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85232590831888008332066826) (lf 1144050657881211000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311901) (lf 9298185936127558189114) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1071931485487104008) (lf 16040911047) (lf 16040911047)) (lf 141303419248833)) (node (node (lf 10625756967207516209176) (lf 6641602571436743295004) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1646791) (lf 9372081032898448162936) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 999876089398919180) (lf 1957999) (lf 1957999)) (lf 3309885))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 7315234829) (lf 1008916278297755678) (lf 7315234829) (lf 7315234829)) (node (lf 1549291054145634328) (lf 1071941381091909658) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 8191246166121964421146) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 109964250529850) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 1117002670294368300) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194702) (lf 1153042462899437660) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 999920069864292412) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 33537051025421) (lf 8264898033328603856920) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 9298167925027583557696) (lf 4228341791) (lf 4228341791)) (node (lf 16711983305) (lf 8707754990291166740488) (lf 16711983305) (lf 16711983305)) (lf 3326217)) (node (node (lf 88255274414894044026257412) (lf 8486285986010308657180) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989319) (lf 135798813097992) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8781713105571002810380) (lf 132507192058031) (lf 132507192058031)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 1080971123154092056) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 7084360464600666636328) (lf 16040452263) (lf 16040452263)) (node (lf 14698569883) (lf 122057803939872) (lf 14698569883) (lf 14698569883)) (node (lf 17249018041) (lf 990882084149297184) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295441541) (lf 123158725681248) (lf 14295441541) (lf 14295441541)) (node (lf 12953526453) (lf 900825490267832366) (lf 12953526453) (lf 12953526453)) (node (lf 8657838113) (lf 630578718649188360) (lf 8657838113) (lf 8657838113)) (node (lf 70927023743073) (lf 9445732873716808532038) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52229017165851) (lf 954873082366558232) (lf 52229017165851) (lf 52229017165851)) (node (lf 8657575999) (lf 1080981571735781462) (lf 8657575999) (lf 8657575999)) (node (lf 8255283307) (lf 639588116927201292) (lf 8255283307) (lf 8255283307)) (lf 3490077)) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 1695945) (lf 1153019920025387016) (lf 1695945) (lf 1695945)) (node (lf 7584211053) (lf 1071934784021987342) (lf 7584211053) (lf 7584211053)) (lf 3244381))) (node (node (node (lf 11342520453) (lf 878296496611885096) (lf 11342520453) (lf 11342520453)) (node (lf 1369129474180087848) (lf 8265096200508301541416) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 121510733455517) (lf 891811143516471332) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 999920069864292384) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671546515) (lf 1117010368419266646) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 9150449850652492824628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 9445372551661757775880) (lf 7852630117) (lf 7852630117)) (lf 141304359002353)) (node (node (lf 999903581552459926) (lf 6862900449926877265948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 21743960068) (lf 9150548947436481200212) (lf 21743960068) (lf 21743960068)) (node (lf 13429734148749317144620) (lf 738667307118886924) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309873)) (node (node (lf 2751782921) (lf 8265105201110486532124) (lf 2751782921) (lf 2751782921)) (node (lf 14698569875) (lf 1112510063635562508) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 8707754993589701623822) (lf 2056437) (lf 2056437)) (lf 3424615))))) (node (node (node (node (node (lf 286725) (lf 3260781) (lf 286725) (lf 286725)) (node (lf 11342766245) (lf 9371954881531346681884) (lf 11342766245) (lf 11342766245)) (node (lf 958549) (lf 1071933684510515212) (lf 958549) (lf 958549)) (node (lf 2023651) (lf 8781641049076476379150) (lf 2023651) (lf 2023651))) (node (node (lf 7379454317793297612932) (lf 963877533915988008) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 434227) (lf 9150593959243499175976) (lf 434227) (lf 434227)) (node (lf 139103053717661) (lf 1153019921904435236) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 1071978764487606304) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7895918115861830975622) (lf 1135030264486920288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504365) (lf 9298167918430513791028) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681061) (lf 8117261021547782684680) (lf 130307497681061) (lf 130307497681061)) (lf 141304358969537)) (node (node (lf 53328528793629) (lf 8412426952121298173980) (lf 53328528793629) (lf 53328528793629)) (node (lf 1468220762757849094) (lf 9298167937122211463254) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 139104127639781) (lf 1062926485121400844) (lf 139104127639781) (lf 139104127639781)) (lf 3506485))) (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102266259734690) (lf 8264916051025648255006) (lf 102266259734690) (lf 102266259734690)) (node (lf 6510272597) (lf 999897533097164814) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 738675005310926874) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593105864873598986) (lf 1080971124630487086) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1098979476296319140) (lf 7822284272944942678060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195735) (lf 1062958375723958342) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606975708) (lf 9445723847825856102436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 102815008776339) (lf 6862891440528599253016) (lf 102815008776339) (lf 102815008776339)) (node (lf 95509714830349899919687724) (lf 1080973874617516096) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16711999717) (lf 8707601867903835865096) (lf 16711999717) (lf 16711999717)) (lf 9482770504547611443392)) (node (node (lf 15235063971) (lf 8412490002516081475612) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 806221308240166920) (lf 876623) (lf 876623)) (node (lf 62129856897071) (lf 8191246158425383026700) (lf 62129856897071) (lf 62129856897071)) (lf 3522881))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 11611185293) (lf 9371954882630858309662) (lf 11611185293) (lf 11611185293)) (node (lf 6376087635) (lf 4026949664) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 8707854079378573721626) (lf 1040503) (lf 1040503))) (node (node (lf 14161207443) (lf 954870336271843392) (lf 14161207443) (lf 14161207443)) (node (lf 2023575) (lf 8855446056262632734764) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 1153057309192093790) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099733975230) (lf 1071978764487606332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51131384602653) (lf 900815593186639896) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575599) (lf 9150666030031676768320) (lf 12953575599) (lf 12953575599)) (node (lf 16174882985) (lf 8781641045777941495816) (lf 16174882985) (lf 16174882985)) (lf 3293453)) (node (node (lf 125906229436579) (lf 6862999529118679597084) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 891787497708085256) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485231) (lf 7305604285601620901902) (lf 140203773485231) (lf 140203773485231)) (lf 3260747))) (node (node (node (lf 1122313) (lf 878307490923020316) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 900825489865179176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057749) (lf 135805524607008) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 108856349261856) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848893111255172) (lf 138551888470140) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953526425) (lf 1008916279371497518) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668572) (lf 8781280757807751200776) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889590849) (lf 8781650099156684619868) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52228882882575) (lf 1144024266716463128) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788228421268288241696) (lf 1117015866312949856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 8781289767206029213708) (lf 16846266603) (lf 16846266603)) (lf 3277089)) (node (node (lf 11745435815) (lf 9150449837458353291292) (lf 11745435815) (lf 11745435815)) (node (lf 1843401) (lf 1112467182681440268) (lf 1843401) (lf 1843401)) (node (lf 141303419363565) (lf 8191093037137563779086) (lf 141303419363565) (lf 141303419363565)) (lf 3211615)))) (node (node (node (node (lf 286731) (lf 3211631) (lf 286731) (lf 286731)) (node (lf 11342749833) (lf 9298185919634883772444) (lf 11342749833) (lf 11342749833)) (node (lf 1761367) (lf 78068748386318) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 9445732842930482954254) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 9372080988917983051816) (lf 1482931) (lf 1482931)) (node (lf 1135028616763703452) (lf 120958292295740) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68726792364093) (lf 1153052355081388064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214797321) (lf 1080990367493259366) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860077) (lf 8412580091001303466042) (lf 68723570860077) (lf 68723570860077)) (node (lf 134706081079461) (lf 9445426594857286320136) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841)) (node (node (lf 35736342732825) (lf 6420223628153316507676) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023060679) (lf 9372026976508780085344) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 7305649320498383061004) (lf 139104396091565) (lf 139104396091565)) (lf 3473719))) (node (node (node (lf 73733) (lf 3424633) (lf 73733) (lf 73733)) (node (lf 128655344124066) (lf 900825489194090526) (lf 128655344124066) (lf 128655344124066)) (node (lf 6510272537) (lf 1153019920428040206) (lf 6510272537) (lf 6510272537)) (node (lf 16980582645) (lf 891797393312808986) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745353871) (lf 878307492533633076) (lf 11745353871) (lf 11745353871)) (node (lf 1564857) (lf 8855301941074556616748) (lf 1564857) (lf 1564857)) (node (lf 140202833862871) (lf 1153030368271532102) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952629915) (lf 8264843990133075312664) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899516968988) (lf 8265096213702441074752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16175128745) (lf 990866690986704904) (lf 16175128745) (lf 16175128745)) (lf 3252619)) (node (node (lf 29140078370853) (lf 9297933718055750565916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794255) (lf 1112467182413004808) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567834702) (lf 8191345237617185357836) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 3309953) (lf 4764852231) (lf 4764852231)) (node (lf 129753983254668) (lf 6641611585233067819048) (lf 129753983254668) (lf 129753983254668)) (node (lf 14967087323) (lf 108859637678112) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8781650062872800903194) (lf 2089207) (lf 2089207))) (node (node (lf 14295441555) (lf 1035935129564659776) (lf 14295441555) (lf 14295441555)) (node (lf 3825639449) (lf 6862999539014284247086) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 1153051258992459884) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841401) (lf 1153052355081388092) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10537361549) (lf 7896044216647034552344) (lf 10537361549) (lf 10537361549)) (node (lf 12819325087) (lf 9372062987713613070400) (lf 12819325087) (lf 12819325087)) (node (lf 1080990369708572840) (lf 9445732839631948070920) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3244303)) (node (node (lf 125906229436549) (lf 7084387479601361141788) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695887) (lf 990866692798906376) (lf 1695887) (lf 1695887)) (node (lf 9372026984762366017710) (lf 9445426598155821203470) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211609))) (node (node (node (lf 1188972293469052934) (lf 1135014318951071772) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362461225) (lf 9298023796645367906344) (lf 4362461225) (lf 4362461225)) (node (lf 12839492374438441861148) (lf 140746078707744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 130849266171936) (lf 17114833147) (lf 17114833147))) (node (node (lf 954862087519273092) (lf 1026937276360065108) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622809) (lf 8855446057362144362542) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 6051171642093026263048) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 9445804943405474496604) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 105014032031887) (lf 8265105198911463276568) (lf 105014032031887) (lf 105014032031887)) (node (lf 17181450430) (lf 1144040762612105318) (lf 17181450430) (lf 17181450430)) (node (lf 1958123) (lf 693631312455745548) (lf 1958123) (lf 1958123)) (lf 3227941)) (node (node (lf 15503515811) (lf 1026930676673052700) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 135799081533452) (lf 5839167571) (lf 5839167571)) (node (lf 17248952559) (lf 990869989521588238) (lf 17248952559) (lf 17248952559)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 12550791341) (lf 9372026939125384740892) (lf 12550791341) (lf 12550791341)) (node (lf 122609976631447) (lf 806234502782550030) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 738675003700281370) (lf 1728691) (lf 1728691))) (node (node (lf 9887652997285959254020) (lf 878307491996762156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 135805524607036) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 1153011673150750756) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 32437673631771) (lf 1135039060579942512) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 9371810782835944980538) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400238163494748198) (lf 990866690986475528) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 141304224555201)) (node (node (lf 10625756950164884652056) (lf 9297915703657241051164) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8486430125394151096454) (lf 9298276037806919712880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399415980) (lf 8781388846397831544844) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3506491))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 7315234853) (lf 9150449838557864919070) (lf 7315234853) (lf 7315234853)) (node (lf 8120868889) (lf 98416625942554) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 1071941381091983386) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171593) (lf 1116999922052169780) (lf 1171593) (lf 1171593)) (node (lf 1564851) (lf 963880282963492908) (lf 1564851) (lf 1564851)) (node (lf 140202699612375) (lf 1071977664975962163) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457138711704186634616894) (lf 999907975236206652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18143888236557) (lf 7895918115857467949080) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592287) (lf 9371909865326282195008) (lf 4362592287) (lf 4362592287)) (node (lf 16712081637) (lf 1152996279987961864) (lf 16712081637) (lf 16712081637)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 7822203199355556839452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1925339) (lf 74770213502984) (lf 1925339) (lf 1925339)) (node (lf 132507192090855) (lf 8707863078881247084556) (lf 132507192090855) (lf 132507192090855)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 7449600047) (lf 9150368779262130241576) (lf 7449600047) (lf 7449600047)) (node (lf 14967070931) (lf 120954265763872) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 9445804907121590779930) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12147990681) (lf 1144021520621748288) (lf 12147990681) (lf 12147990681)) (node (lf 8120705081) (lf 7084387489496965791790) (lf 8120705081) (lf 8120705081)) (node (lf 8657838173) (lf 5682227753418909384712) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808625) (lf 9445723866517553774662) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 120956816408716) (lf 7822284261949826400280) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325151) (lf 1144030867007455316) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 5682236762817187397644) (lf 1925227) (lf 1925227)) (lf 3162395)) (node (node (lf 8412526037914533249156) (lf 8412553052910864777244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040845519) (lf 1071931485487259656) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 990869989521358862) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3490139))) (node (node (node (lf 13490004103) (lf 1080971123556745246) (lf 13490004103) (lf 13490004103)) (node (lf 7583670313) (lf 1080973873006903336) (lf 7583670313) (lf 7583670313)) (node (lf 139103322218715) (lf 98417297031204) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816747) (lf 1062958370958917664) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671562903) (lf 1008923977362178134) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 7084387492795500675124) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8634112179769926238370) (lf 8190993954647226564616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 116061638510497148122693696) (lf 9445804952201567518828) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 122608365592719) (lf 6198817663272125448220) (lf 122608365592719) (lf 122608365592719)) (node (lf 1728707) (lf 1144050658216755320) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 8707556834106585333772) (lf 68727060930667) (lf 68727060930667)) (lf 3522857)) (node (node (lf 8486285992611741450374) (lf 8265096193911231774748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698586323) (lf 990868890009886732) (lf 14698586323) (lf 14698586323)) (node (lf 2105585) (lf 1152999578522845198) (lf 2105585) (lf 2105585)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 15772115117) (lf 900812295054360606) (lf 15772115117) (lf 15772115117)) (node (lf 1108007568553951382) (lf 990869989521514510) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 999883785980084250) (lf 8121131093) (lf 8121131093))) (node (node (lf 1171471) (lf 1080971124496269356) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 7822257251347178405932) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424664186958) (lf 140754065293372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 9445624768634053771300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85232590957989897477251082) (lf 1144052856904466556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33538661785629) (lf 954873085050912832) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 1152996279987732488) (lf 16040911015) (lf 16040911015)) (lf 9482770506747171700960)) (node (node (lf 1335331) (lf 6862963500321660567580) (lf 1335331) (lf 1335331)) (node (lf 13490512009) (lf 16576307232) (lf 13490512009) (lf 13490512009)) (node (lf 62129856929895) (lf 1062926485121630220) (lf 62129856929895) (lf 62129856929895)) (lf 3326269))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 1080973872335814686) (lf 33538124849165) (lf 33538124849165)) (node (lf 1549304248956272664) (lf 90163376324640) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547829) (lf 8707755000186771390490) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237139) (lf 1080971125435793466) (lf 1237139) (lf 1237139)) (node (lf 1564823) (lf 1144024268058640428) (lf 1564823) (lf 1564823)) (node (lf 8265145767599913156766) (lf 1062971569863491678) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358756543) (lf 1062970465587003452) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51129237069837) (lf 6862963498122637312024) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 9371954901322555981888) (lf 8523341883) (lf 8523341883)) (node (lf 16711983273) (lf 8781541966586139164680) (lf 16711983273) (lf 16711983273)) (lf 3178765)) (node (node (lf 88255274414894044227608580) (lf 8855220867485170778140) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449731143) (lf 738665109102297096) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 9445795892225754628108) (lf 140203907735759) (lf 140203907735759)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 1116999920173121560) (lf 13355835527) (lf 13355835527)) (node (lf 12819226767) (lf 9297969753449839362088) (lf 12819226767) (lf 12819226767)) (node (lf 16846119067) (lf 135804584968224) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 999889283538255904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295670937) (lf 125357748936804) (lf 14295670937) (lf 14295670937)) (node (lf 12416622761) (lf 8265006131814288850990) (lf 12416622761) (lf 12416622761)) (node (lf 15101321437) (lf 7305541231908302716936) (lf 15101321437) (lf 15101321437)) (node (lf 70927023743041) (lf 8781713137456840015942) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52229017165847) (lf 963880281621315608) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362575905) (lf 1117010368754810966) (lf 4362575905) (lf 4362575905)) (node (lf 7449960547) (lf 7305550241306580729868) (lf 7449960547) (lf 7449960547)) (lf 3359007)) (node (node (lf 3154452519) (lf 900825489059872796) (lf 3154452519) (lf 3154452519)) (node (lf 16175079631) (lf 1153057303420731400) (lf 16175079631) (lf 16175079631)) (node (lf 8657969263) (lf 1152999578522615822) (lf 8657969263) (lf 8657969263)) (lf 3277149))) (node (node (node (lf 11342651529) (lf 878300894658461736) (lf 11342651529) (lf 11342651529)) (node (lf 1369155862459154472) (lf 9150539916047970631720) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 139103053766813) (lf 990890335318802468) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 1062970465587003424) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1135024766928781398) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 9371810779537410097204) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 693629111553441800) (lf 7315693605) (lf 7315693605)) (lf 141304359002337)) (node (node (lf 999903581552459918) (lf 7084261378811794538524) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 21744091140) (lf 8855446078252865290324) (lf 21744091140) (lf 21744091140)) (node (lf 13429788193594314407980) (lf 76969840738316) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326257)) (node (node (lf 3825541157) (lf 9371909845535072895004) (lf 3825541157) (lf 3825541157)) (node (lf 8043744303020015894674) (lf 999897532962947084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 8781541969884674048014) (lf 2007267) (lf 2007267)) (lf 3457383))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 11342766217) (lf 8486529180390187106332) (lf 11342766217) (lf 11342766217)) (node (lf 14832804051) (lf 1071955127001006092) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 9445723835731228196878) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 1008913530189774888) (lf 106507) (lf 106507)) (node (lf 483379) (lf 9150611973642008690728) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 1153057305299779620) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492541) (lf 1153043558988234784) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 9298185932829023305780) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 8191047997842755108872) (lf 16443613413) (lf 16443613413)) (lf 141304358904001)) (node (node (lf 35736342749209) (lf 8855148809891132719132) (lf 35736342749209) (lf 35736342749209)) (node (lf 1468229558850871302) (lf 9372026971011221946454) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104127639725) (lf 1071933684510359564) (lf 139104127639725) (lf 139104127639725)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 128654538801314) (lf 9297933719155262193694) (lf 128654538801314) (lf 128654538801314)) (node (lf 8120885333) (lf 1062947927880466446) (lf 8120885333) (lf 8120885333)) (node (lf 7852564565) (lf 7305649328194964455450) (lf 7852564565) (lf 7852564565))) (node (node (lf 81605370723245044522893318) (lf 1116999921649516590) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 417831) (lf 7896071249239915102252) (lf 417831) (lf 417831)) (node (lf 140202833862875) (lf 1112518863621029958) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060609606910172) (lf 8707863092075386617892) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120409073901723) (lf 7084252369413516525592) (lf 120409073901723) (lf 120409073901723)) (node (lf 95509714830349899919687708) (lf 1117002671636545600) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15504023753) (lf 8781388844198808289288) (lf 15504023753) (lf 15504023753)) (lf 9482761497348356702400)) (node (node (lf 1368227) (lf 8486276978811053899804) (lf 1368227) (lf 1368227)) (node (lf 876635) (lf 630578722608611336) (lf 876635) (lf 876635)) (node (lf 69826572574767) (lf 8707754992490189996044) (lf 69826572574767) (lf 69826572574767)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 7822194198753371848744) (lf 15906218149) (lf 15906218149)) (node (lf 8255168603) (lf 12012978208) (lf 8255168603) (lf 8255168603)) (node (lf 974951) (lf 8781641055673546145818) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 963877535526600768) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361316282518) (lf 9150593961442522431532) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 1071986461069115443) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 1153043558988234812) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 51131384569869) (lf 8264952076524132401176) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575583) (lf 9298239982621621616704) (lf 12953575583) (lf 12953575583)) (node (lf 16711753897) (lf 9445723832432693313544) (lf 16711753897) (lf 16711753897)) (lf 3326221)) (node (node (lf 99517413531813) (lf 7084360458003596869660) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695943) (lf 891811141637423112) (lf 1695943) (lf 1695943)) (node (lf 140203773452463) (lf 8117261024846317568014) (lf 140203773452463) (lf 140203773452463)) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 109964250284060) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154485289) (lf 7822284270745919422504) (lf 3154485289) (lf 3154485289)) (node (lf 68725718556701) (lf 130849266098208) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833451) (lf 120952453562400) (lf 8523833451) (lf 8523833451))) (node (node (lf 954862087519273106) (lf 139651400097918) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711688377) (lf 1080973873409556526) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 9445363544462503018504) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525345) (lf 9445732885811436437596) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 86441664369572614550765582) (lf 7896161310237346398232) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953567416) (lf 1135030264822464608) (lf 12953567416) (lf 12953567416)) (node (lf 1941739) (lf 9445372553860781031436) (lf 1941739) (lf 1941739)) (lf 3326241)) (node (node (lf 11342766215) (lf 9298023790048298139676) (lf 11342766215) (lf 11342766215)) (node (lf 1974473) (lf 806229005090111500) (lf 1974473) (lf 1974473)) (node (lf 16175194349) (lf 8781388847497343172622) (lf 16175194349) (lf 16175194349)) (lf 3244383)))) (node (node (node (node (lf 9518673074317735018500) (lf 3285391) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12416524425) (lf 9371972895929856196636) (lf 12416524425) (lf 12416524425)) (node (lf 5839151175) (lf 98415820406798) (lf 5839151175) (lf 5839151175)) (node (lf 2056371) (lf 8781713106670514438158) (lf 2056371) (lf 2056371))) (node (node (lf 1206980094170578948) (lf 1144021519011135528) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1532083) (lf 7084333445201925619756) (lf 1532083) (lf 1532083)) (node (lf 1135030266232471708) (lf 122052099407923) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 990882084149493796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893321) (lf 1117019164512288870) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 8486367067296275890234) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008066820260004) (lf 738665108095631368) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751809)) (node (node (lf 53330676293661) (lf 7084306414808068325404) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044231) (lf 9298276029010826690656) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 8117306059743079727116) (lf 139104127590573) (lf 139104127590573)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7896071241543333707806) (lf 1417261) (lf 1417261)) (node (lf 8120885273) (lf 84665818152986) (lf 8120885273) (lf 8120885273)) (node (lf 16712114405) (lf 990876586591354906) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 109964250480692) (lf 13892968591) (lf 13892968591)) (node (lf 1515687) (lf 9150449846254446313516) (lf 1515687) (lf 1515687)) (node (lf 123710025162911) (lf 1153057307581481030) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726687) (lf 9445795905419894161444) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 981886983818403986) (lf 8855139800492854706200) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 16711999689) (lf 999873890375663624) (lf 16711999689) (lf 16711999689)) (lf 3547567)) (node (node (lf 55528357437477) (lf 9371720694350722990108) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925327) (lf 693629112828510216) (lf 1925327) (lf 1925327)) (node (lf 110620845065368920025317422) (lf 8707854071681992327180) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260741))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 135802974158880) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 9445732849527552720922) (lf 2023655) (lf 2023655))) (node (node (lf 12147990675) (lf 1080971125838446656) (lf 12147990675) (lf 12147990675)) (node (lf 8120639541) (lf 7084360467899201519662) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 1153052355081388083) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 8191345269503022563398) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 14832345243) (lf 8264979098121896673304) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 9372081002112122585152) (lf 17114325179) (lf 17114325179)) (node (lf 1117019166727536808) (lf 8781713103371979554824) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 7822257242551085383708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966972615) (lf 1112510063367127048) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 738668406630514702) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227993))) (node (node (node (lf 1188972293469052932) (lf 878294296917508126) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7583686697) (lf 9371810772940340330536) (lf 7583686697) (lf 7583686697)) (node (lf 12839492372788973043740) (lf 140749501890592) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 140746078781472) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 1080980471888609364) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9150620984139798331438) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 639585917903945736) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089857) (lf 8781713150650979549278) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606218076303) (lf 9150548914451132366872) (lf 122606218076303) (lf 122606218076303)) (node (lf 140750441922744) (lf 1117024662405972080) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925347) (lf 7305604284502109274124) (lf 1925347) (lf 1925347)) (lf 3309861)) (node (node (lf 11745419399) (lf 1080973872201596956) (lf 11745419399) (lf 11745419399)) (node (lf 6107603027) (lf 806234502648332300) (lf 6107603027) (lf 6107603027)) (node (lf 17248952557) (lf 999877188910546958) (lf 17248952557) (lf 17248952557)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 15772016813) (lf 9298275991627431346204) (lf 15772016813) (lf 15772016813)) (node (lf 118211661586583) (lf 78069352521742) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 84666422132762) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11610988677) (lf 109964250415148) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337380) (lf 7084360466799689891884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001951) (lf 130849266171955) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 8117459195324550135844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 50031738740763) (lf 1144046259834699888) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221912093) (lf 1144024268998164538) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911075) (lf 999873890375434248) (lf 16040911075) (lf 16040911075)) (lf 141303956250817)) (node (node (lf 10625756967207516225564) (lf 9371702679952213475356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8486466154191170060422) (lf 9372063014101892137072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598572) (lf 891789696731414540) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3522875))) (node (node (node (lf 1122437) (lf 3375485) (lf 1122437) (lf 1122437)) (node (lf 4094009357) (lf 9371810767442782191646) (lf 4094009357) (lf 4094009357)) (node (lf 8120967193) (lf 84670381785114) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 1153006175592611866) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155209) (lf 1135014320561684532) (lf 1155209) (lf 1155209)) (node (lf 1466535) (lf 1008916279237279788) (lf 1466535) (lf 1466535)) (node (lf 140202699612319) (lf 1071977669606621276) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985967) (lf 1062958370958917692) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537319477275) (lf 8264852997332330070040) (lf 33537319477275) (lf 33537319477275)) (node (lf 8523358271) (lf 8855446067257749012544) (lf 8523358271) (lf 8523358271)) (node (lf 16175112393) (lf 8117459179931387346952) (lf 16175112393) (lf 16175112393)) (lf 3227913)) (node (node (lf 88255274414894044227608610) (lf 7895990175650529263644) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128657491869890) (lf 98415417753608) (lf 128657491869890) (lf 128657491869890)) (node (lf 140203907735787) (lf 8781650055176219508748) (lf 140203907735787) (lf 140203907735787)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 9297942731852075089960) (lf 7449468943) (lf 7449468943)) (node (lf 16846151899) (lf 135804450734112) (lf 16846151899) (lf 16846151899)) (node (lf 17249018101) (lf 90163980304416) (lf 17249018101) (lf 17249018101))) (node (node (lf 14295474329) (lf 116561655914580) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 9150422825756193669166) (lf 8120639529) (lf 8120639529)) (node (lf 6510321697) (lf 630578716770140168) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808609) (lf 8707863110767084290118) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1302559) (lf 8265006119719660945432) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1008923977697722454) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 639588115048153100) (lf 7449976939) (lf 7449976939)) (lf 3195163)) (node (node (lf 8412526040113556504708) (lf 8855274910680699322396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972559) (lf 1071955126732570632) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 999877188910317582) (lf 1974385) (lf 1974385)) (lf 3178845))) (node (node (node (lf 110511187370119) (lf 1116999920575774750) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834157) (lf 1144024267790204968) (lf 7583834157) (lf 7583834157)) (node (lf 123709890977949) (lf 90167939924004) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816731) (lf 1071965570347876384) (lf 17114816731) (lf 17114816731))) (node (node (lf 10268893319) (lf 1026938375871692886) (lf 10268893319) (lf 10268893319)) (node (lf 12819325083) (lf 8264979113515059462196) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 8707502788712033533960) (lf 1876069) (lf 1876069)) (lf 116061638501487749844697152)) (node (node (lf 855771350710796430) (lf 6346391615862070296604) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1859779) (lf 1144052857240010876) (lf 1859779) (lf 1859779)) (node (lf 68727060930661) (lf 8781343810401557757964) (lf 68727060930661) (lf 68727060930661)) (lf 3178801)) (node (node (lf 1384489) (lf 8412670146501176623132) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 990890333708189708) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 8117459183229922230286) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 15772016803) (lf 6420241643651337650206) (lf 15772016803) (lf 15772016803)) (node (lf 1108003719927611542) (lf 990890333842407438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 1062934181702795290) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961448981879698046982) (lf 1116999921515298860) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 8264979109117012951084) (lf 134702591025317) (lf 134702591025317)) (node (lf 105784551419033653416149022) (lf 990900775847247923) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 8191345250811324891172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85232590957988797898440714) (lf 5829873772398985314328) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810925) (lf 963880284305670208) (lf 68723570810925) (lf 68723570810925)) (node (lf 15503777959) (lf 738665109706276872) (lf 15503777959) (lf 15503777959)) (lf 9482770506747171700928)) (node (node (lf 10699552943005363372067) (lf 7084324429206577840156) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 13490512009) (lf 16576380979) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574827) (lf 1071933684510588940) (lf 69826572574827) (lf 69826572574827)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 1117002669354844190) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 98417296834592) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8781541976481743814682) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269907) (lf 1116999922454822970) (lf 1269907) (lf 1269907)) (node (lf 2023615) (lf 8265096202707324796972) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161194654) (lf 1071978764487606323) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140203773386943) (lf 1071977664975962172) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51131384569883) (lf 7822194189957278826520) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341871) (lf 9298185939426093072448) (lf 8523341871) (lf 8523341871)) (node (lf 15369576617) (lf 9445624753240890982408) (lf 15369576617) (lf 15369576617)) (lf 3195149)) (node (node (lf 95119098552483) (lf 9150368772665060474908) (lf 95119098552483) (lf 95119098552483)) (node (lf 5302181903) (lf 74770817638408) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735727) (lf 9445804899425009385484) (lf 140203907735727) (lf 140203907735727)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 1135014318682636312) (lf 13355901063) (lf 13355901063)) (node (lf 16040583343) (lf 7084387486198430908456) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 129749620252704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 1062939679260966944) (lf 2056315) (lf 2056315))) (node (node (lf 14295474309) (lf 126457260564582) (lf 14295474309) (lf 14295474309)) (node (lf 12416622745) (lf 8486367060699206123566) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490653) (lf 8117197971152999383048) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023611969) (lf 9445795924111591833670) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52229017165839) (lf 1008916277895102488) (lf 52229017165839) (lf 52229017165839)) (node (lf 8657575997) (lf 1135024767264325718) (lf 8657575997) (lf 8657575997)) (node (lf 8255299691) (lf 8117206980551277395980) (lf 8255299691) (lf 8255299691)) (lf 3178785)) (node (node (lf 6912548903) (lf 7896071240443822080028) (lf 6912548903) (lf 6912548903)) (node (lf 1843407) (lf 639588116323221516) (lf 1843407) (lf 1843407)) (node (lf 8657969261) (lf 738668408241160206) (lf 8657969261) (lf 8657969261)) (lf 3293533))) (node (node (node (lf 13490135177) (lf 878304193193394216) (lf 13490135177) (lf 13490135177)) (node (lf 1369155863667130412) (lf 8265105207707556298792) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 139103322218709) (lf 1062947929356861476) (lf 139103322218709) (lf 139103322218709)) (node (lf 9372081034554964132026) (lf 1071977664975962144) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671546503) (lf 1026943873429831776) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026797) (lf 1008916279774150708) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418382426148) (lf 6051225685288554807304) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304359002305)) (node (node (lf 999903581552427150) (lf 900806797361922076) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 178127595274244) (lf 9150593983432754987092) (lf 178127595274244) (lf 178127595274244)) (node (lf 13429788191944845590572) (lf 891789696731185164) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375413)) (node (node (lf 2751766537) (lf 8855446047466539712540) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 1112511163147206668) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 9445624756539425865742) (lf 2007251) (lf 2007251)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p31666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c71750859cce04f470b50838e6a1cfe41a873ea1030dd41db4f01851e3c023eec7dd101e1eba83fc44d091141f633b86c4a0f71a342be5079842e0eda83bcf3f04fd41d627b81d4a0e70974163503f891612243398637207d41c604c8aa285f70a3c1a682faa0b70124014905aa0db41b40a08137028a35c2837c2611dfd41b68368147027e35a2836cd810276386a835c681065141a626c846ca0cf0a3c17d506589b22cea831c6870d1a381a20fc651083d418630b901306ee0eda82fcfe7032541761ae827ea0b71cfc41a873520b3043403450578ae2185a82ac35f0651414e0d1822a8ff720bc3fd477d8f3e1df2828c3f30c2d413e2ff86a2a09b15b47db481d903a17da825c03b029a412605f80eaa08f02c4822c0190261403e130856d201d410e38d89a8a08310bc4ef503f880e40f680d8616a07713dc2bd5039901e1ce281bc4d708d540d626d8196a0670d8c818c3e907ca2c92817c10d00d93f2e0ad84d1021a065239bc16f1f9501be413873700db01bc000806ca05b100c7bf502b9dfa0b94814c2bd06cd409e07a8efca04b1d0c7f3819aa04717ac1f5502189761944080841ea03f068c0ea501d8f561d8280dc3770ade0eda80cc5710ade185a80bc5f507d51d563aa88330ebd3f8e1308fe2a02b04cc7a347678f3e1d9a7bec6511ef9404e2b585690c2d40461ae8196a01f08b400d80b0a01b075414e82c6a01709fc0cb824f02ae02c2804c1531fd53d862268fd71ec21302096c4590259401e0d4822ca00b17b435d85d0a00718b43544feb807a3faa800c3770c2d250e2b6824512853ffe0d182249ffb1344086819a900320d44004a638346073a52eca6305fa2972400c8010af93fee17283669ff3132c2364ff789a2065a7fac1ff1b193fce01e81a31fb93fc622c81308f33203c3cc4fef847208dc6d347478f3e1d1a7f6c295020e038a7f5c24501353fa608681929fcf203c3b24fe58ada3ee61168fb904513f8e2b685d09fc33cdc2364fdf8ada0eda7eec245039d3f6e22684c09faf113435d8fd69fb311347ebc4df09813f56130856d12853f4e31b86a29fa305142364fcf817e1aaa7e6c56d04593f2e05f8fc988b204aa7e3c02901213f16328864d09893f0e328864d09753f060ba835301613efe0d18024841308240424fbd8cb2185a7ddc02900d53ee60d1824c9f6f068c1164fb58346074a7d9cfa901213ec63468243028e15f478380929f5f15f47d6c8070fbd3eae149829100493ea6783857c9f4f07fc0da4fa5820e064404281f705013e8e340857c8ef71fac3bd4fa1841e04440424f9f83be3be2403c7eb100d130e1748112897f130c1d684be9f3b0ebc1da84bc8b6f16f42db83b69f3703f420e4f598c9a0d3c7ac46c58c9a1b127ccc6610c8a1b3c2d386b28e931d2441987328f931f241d44f9785c2038a7cac8270e6d3e4e3a58f91906a200278dc64b1e353e3e1768f1a85e70a1c08a82f29f1b0a1c1794f8b85620ab40bb47a18f4220f641f883c9f1311240b1811a9f0f0af41b74f859ef202427c1c74b0f5720d43d54f819e121cf27bfc0311ef6023a7bec3f3083d3dee1bd8f798e8e1e7c3d94f77858205da7bac7b9104e1d323c8c83f0f213dce28086169ee305f414c4f6f8a2e185a7b6c34706dd3dae1a985ce9ed3142c0ea4299850a0a627b3c64d0cda1b023b9c8190ee53d962c686a6905b20bc4164f638c6a1a927b0c66d0d4505f63c0882a82f305e415e817c9ebf06547aec73f1eb720d43b047a58c721a92397c72f0f49206e1a4836e8ffb20643fe47318e62206c2fb478190761e027acc6790d891e1e398878705511fde41f87f6902f206440b4f57851e193433c8616854b0a34152433986721994178c28705e13d5633686c29ea7159c4a1c1a3044d24fe4a18431127d1aae229812a8d4f1aac2fd86a69ea3263c52d830714bd3d3e32880f907e61072533c6370d510dc65358a67086229a21b6c371055a0db27a6ca6f14d21b5c5354f4b967a2e343778b909e932d145ca86d3172d3d1e05f812a95972aa436c8aca9e8b200c3d6c8270f592a1615d83688f9b1eac41a87cc872b0dcc1ca496d92da0af43634a818ca216dc1db83f7096a19dc20e82bd0d8929fe2fd860d081529f6174896f81f2044a4b6c64d083a1834360496b92da25ac4b7842512e529e653c8a81150a109453e4a7994f229fc2138a7a94f310ac2188a7892db259c4b6842712d1259e215843112cd3d0e017823301223d0613e8f3f8e7e20d43bc4f3d81223cee3a0872d8e5a1eb41be4f398e863cde40787dc9e6b13f4019837c9e6718d430b4f318ace0eda797c561076d3cb60d486169e5709242c94f298f621dbe3f5876e9e4f179c2b085929e4b0134791c25701453c8622c83b68447088c1db4091810e024278fc5f10b253c7601981ff009201aa78dc62d0cb9028e04480a29e330b941b74f17907620723dac8330f691dae035876b106a1cd278ac5db0af53c4e154877f107e1e1a788c0230036146c1ca4f0f809a028a786c73d1e1720cc3a44f0990661d52783c8070fd61d123b6c8270ed9119623286230d213c1606480d300493c0e32781e9058d3c061a7867905f53bfe1ec80b09dfb0b9408945c78c9a171c77dc1f10a412cc607c841c92b32564598843316713be627385129def0ecc0df81c90049) (ReplayFast.packedGroup 6 0x1d540ca518d85ee0b1a8c5cf9520b1462600d81d4a30f0ffc412513f804a114c05f812f0d560d348bb83731e6244fc0d483cf0c2e05fc203841707f944de1b99136a30b057c268917b230706548c0cfe70e9d45fe3998f0b22f545f603082c6a2f70f0c0af80a0a2f301341df8159026a0284786808ea2ef1a7c204848ca2eb15847905173821a3e628b8cf3b011d45be2b68f20a2db0d2c132496787a2259a8b5c24b007a026a8b4c2490135459e3a4806aa2cb08cc04851638aaa08b28b0c1a909e944ee319913aa2af455c787515f8786058c05241c1817e038c0e08024a2bb038c31f80e4a2b719cc17d515985ba0a928abc74b0e7e02428aac56522a7158c30b515181c603948a7c63f0549453634e8594a2970e1c12785110b9d45263dc87daa28f1d1c3e45145a12e185c2b283b6a2870af47aa514184c208b23c6c78d0fc944fe22e82f9025d3f762b083d10bc63f7289ed0d30e92019a893c3c3224d44ee170865ca27303041fe51378ac242e2841d08321413dd61c38f751e1d3eee014823303fe3f1c3a287410ede3e543d68fbb00da0dec005810707fe03b60da829501cf03b400980e6a26b091c0e9513388a2114c83350b183ee42c2898c22f012116162c283b6a25f116c30b512d84c23d4a3f5c7f90fd613fa895c59121031a7c34b90972102185a894c2331e3a420e8418fc6a24f058c05051258ace164a891c6990c2d448634e8590a23f1d2c39f8092896b0fdc25a841ca23b010c035511b8e4e1c9433686c8a2330d3c33c86c89ee7141c7b9511789fe1fd43e15115875e164a154c7fd0551444e1f9841ca1a70f148695111a1760dea887c44108d5437e22090dea21b1d1c047510b870a44261bd91078f6a1ea2882c4f706f9440e3da8386a203093c7a950ff8696419a87ec49f21f71fa43dd50f98c6e1a9287bc7b50e6543d601690f38f5a4312396c57b0e5a200a878c6bb097543be33e82faa1db03ec07f8024a1d73c2c05050e98d0a177c2c050e78c76143a872c6110a1d438e28d8390a1c30a548254f2187aa3c8286fc4c908d5437602b8024a1b71a142ef857ca1b300ac0ff806aa1af3c7485d837ca1ab104439987b50709434e0218f22a1a30ed42e54503834a140a867c80b0ff14336201837ea19711043e450c987a6017412780b0a18f00c4862c40306f5430e0d080248f2f1e5c42350c18afa0e9c236438b8a220e2a81fc4430f1140b6220878ca01f00a4047500580620dea7f1c3d11fbb146c2e74fd7808602827d0c23b1f8d3e7e1e883928a07140c28b84f49f33010c0344f8987a601740584f7f809a3d8620883849df3095c787481f82c6207c540c009014125b62ab82570b61259e28d8394909b01341c2484b80861cf478580a2907f015c1b98fbe90771fe43f9869090730f648074835851e40fa419c03d1fb920be1ea8f608b7b16f45404827810e40b2412c0871efd208e01b8fa090430f54802481f81163e2240ec6471f3d2066326896c901f10dc4b347ef8c8e3be228ac6470a29144e323851285eb0a1c17a46558c86195235ac6450d691ac632286b08d67191435941198116046208fc08b023d0476045811c8237022c08d40a58112029214bc285052d0a6e142829a813f022404f40a78112029a050c0890141023e043808e8127021c0494095810e02523e2c3d91fc51e9e1ea8fd68f2f1e9c3cb47758f4e1dd23cfc82f0f891da641787688f3b1e7c3ce47718f3e1dc23a9c79f0ea51e3641a878c8f831fbc3e0475b8fde1d6a3fac8190fe9202e41d881c8fe720ec41c47eb90761fca225c83f0895067e41f819e8ebb20fc3ae47e38fd621323cdc7eb0f351f56407884a8fa3203c3e8400f904e003a3e7c8270f9d1ee641387b887e320cc1f8478990661e22394c8330e511f4e419880a8f9720cc3f145f7904a17da3e3c8230bed1f1640f85f68f8720842fb444b8fa6112a3e0c7d508950fc63e583f087531f141d447bf8f860ea23c6c7c107511e2e3e383a88f131efc1d442a98f1a0aa23b4c78b05511cae3c482a8833f1da40cf400f8e56003a394c729001d3c3e1df80891e1d3e3e3258f8e867f0cfc7cc4f9b87f23e6a7aac64d1ea90e661b9839887230dcc1c846c18c9a1b02364c64d0d911b0e32686c287fb0dd41fe46c78c9a1b1a32ec64b0cb93bee3278efa8a43193c290439786e60e5a1c9c373072513d61bb84f49e230f447884b318ca22cc220dc6510835108e3288422883b194420e44218ca210827a9c2471ea542fe1ff84888fd3203c3f450bd803e086409750bb8f561cd285cc3d1076d425e22890969f7f00e47df50b788220ea41c287c1106a1eda85ac3ad091120463f58810a1671abc2d850b1834642be01f81d2a15b00c412084fd1e7942ae339822aa153014c02a82c6a14f155c2d850a5885201a239dc79f0e75428e346846ca14301247dd509f821a135c0cd509d8092416278bc2a90bee3c5c3c441d984160b1a0e8c1d9002a074284dc6350d5142660b482c6a12f113c30b509580623cf2107c20f058d1e3e15487a70f1d400e39190030e4940e601f901e8eaf20d43ab4765a0721d92849c2e306cd401e2b79006a1230b1c02d825901613d6e0cd87d99eb61f62847c5530aa213b4290508d880e185a845c4d508d942261f388c2a10f42146be8d6d02723662842d085026a)) (q (ReplayFast.packedGroup 6 0x5040188095256b1d0c7f3835d03354ace1b985d700e201fc74584d11de20f842268395076e0d7413f85b504ae3bd2958c0311d163b2c1bd80b506da38441ae804d077e46fc59052a78c7218dc073869f0d363a2c53e8ecb0c7218dc31a8133090611f49588eaf02a6053c6de8e5300664a8c04a873d0e821d0c7848f951fce0d749538d51006e03a400c83a101094a9e0199059008200240218049254e463c7088edf03263bc41b983d302ae02c47ef84c104ba3d52958ca7d0c7218dc31a92af807e03a4956c01f03a94a8e117823d03a23aba53ec69f0d3618e431b8a7d25454aae20692a9877e2132951c6812546354495492ab0266039a955ce8b1b7a00c404787450f361dec0fb8ecb016a384411b835d065209ec177824f04ae3f9477a52a982a6039a951c02d25461cd439f92a8a5474a9c95152a981ce04cc0a9808f1b794a9e0868e8a94fb1a7c34d86390c6e01f453e406f80de1d0253ececb14fa4a9c6de81411d154a9e9528e8a9faf058c7eb52a5826e412c7294a7d820e354495187391fce1ccc78587350e7e00b4765808f1b7a4a9474580b307b60f94708804306ba45ec0c98ef102ae113453e84bca54b3544016810725461cd439f808f1b7a1ce47f38ecb01663a2c1b68e1106ba064c4ee815902a2394a951c1f700d94a6611e809496a310445a846a188fe18dc350520789660d543634a95883e481c20e431d81b603340124317883a25aa185c317063a0c2c57a499b952a2a5c4cd82fd133d2a5e54a8301060e2a5a54dc04321d601aa54ac99d152a0c4c54d5289a5324a22950cf010ba14a7e5908b2708562c7a07bc0f701e6009294ec02d00d14a6e018809084b7096c12f82c6a53308ec9454fbf87623efa40fcf091e160f0c40f52978bca48da94ac4f722e14a4e2809096a2e300c48b8529181fa0092947c2910352425a946c1a300720752945c23704663a4a944d2851b3a08c46c952878086027a5aec351069a3f324aec95d16ba257c215896296bb10bc2168b6492bb2d5c4ae843716b94a1611d82350472362a941c23b2501475630f91d4a50300c47c2837aa4ff0ed41d6927d8c9e19342e5527b80be0e525bfc03f01c52dee1d882b900c63eaa4b5c96b101e2de65bc842d08522dfa5bccb7b08662e0a407c435101e10bc5bc51f9807e039c072828d23f149e628b9096a4ef42a404252758e7a0242939c3cb0bda0faa938c23b0bb615f2937c1570979479e8f3874295032a0408d50f3a1e61d02936cf3908d549ae0268386a4d309fc3bc87770e7e3c2c0488001013d470e12b91c2a4cf04d411d8092a4cb00c490b52639e6e11c2930c6af09413ea67d48094a4bf092492ec5670455496e3ee846e8f3b1e743f051ad877610448d652598806495e1bd87dd08d549563a28751012200040505253880611a2928c0490709493e018808ea49b1b1c36082ad0bf619720f5c0251f5607ac163524b8cde19c41db524985da044a923c39f00ae259a922c34320cd490e33086b2a4830c5414c523f8da60cdc1b2523d8bf617fc256841d057a1b1291dc5b90d8d48e62db86c2a46f15842ca52358cda1b12919c5f107d53fe62208ff8a46311341ea83b6a45f00bc916c241012148ae1aa86c8a19f433c28952298912123c21f8681244f1e243ff857ca44b0ebc7ce84bb06aa1b0a3b9c7730f05473e8e78f46a44711349075221876a122290fc4df21e1487601d81530135486e22c814d1e8d486601492178286023a878c3d521e143ae8758732a42b3cdc23451538b32164c3379152a427003c3a047718ee22022908c69d090d483e1eb84bca41b060c13f520b9e161dda104c1110411482628f82c6a40f0f3c1ca52059e1647aa901c0190109480622c817ea3ff00b486251fd8e961eac1bd51fb8ac217428eec63d23b945062b69140a3f302f416351f7801601aa78ec02d1e3947d63399066a3af100c8eb478b846a155c3c591b89e533ca40dc51f3805a478e20190370fba0dea78ed1e31e3947c62768616a38b115c8e2478b900e1e2a8f7c78f106147b601984fd06fd47ae02683bf014147a63dc87bea3cf3cdc81b51e5a06e1f5c3ed8f090f5a046c001837aa3c71cd427e87ab06f94786268815f07860134208849f0fda477e3a9917aa3bb072c1525185821a46128edc49f081a0e4a8ecc2570149475e8eb837a9e470f1479151d78fba443a8eac2cf0ca9474e24584890c6e19bc30b51d189120ffc1bd434f8cf20d3c361518ba3161d328e7c34d025d473679b83a8a3971d2c7c88f14a393443c8bd91c78ea61f828e2c571076d470e0ac83c5014a16bc8e0c8110ea146fe2128384a30b010c8c251bd88222d6a8ddc443206f100c81b51b989fa3c528dbc411093d46d621f8788a36704042104f158aae3c523e6c37b0f9a10ea107c207041d46c62268f30a35f0f043c451ad826a11240ad849f0fca1f9c3ab87b9023600241c251ab9e7602528d4c143104d469e2039154a26b068c89a507384b241ca8d2c4290329468e0b98175058d46861fc841ea21f1334887519f84da29228cec14f233702fc097500fa01e427286ad09d00920eec86a5199889a121a807c7350e7e403a8cbc41507f94656060841307f9464e0fb901e838b07140125191855a05ea8c7c15b0892046a84cc05900b60b1a0b6c16d21311d5622181590236) (ReplayFast.packedGroup 6 0xfcc20d51af888246ba3cbc2330129174e19e866b05e21e5c35945cd8ba60ebc2e6532fa65e05f48ea533b817e04a2861c37300c2430a7b0c3bb1ec117262e285c9076d4ce631086650aee1a3a843d06d210d4cde0f085a50fdd4cd616b8654a667186432a53318c4a0a62997c61f052d4cb631c82a4a6571c3c1738f1a9f1b19947c6532986a61b1a993c6d30d6b198435a52e98272027a916c3c525d13de6018922d1ef247b2992d21301214c8e1cd8966a6430b8431982a4a63f0efc8a5531d812a0cac98dc7990e851efe3d687bea6330dcc1ba92b2a62f1be478d531585ce1c1440d531385023cfc04953118ea61fb2987c0a5241609fa8dbc441236d4c360a18092a61709f4168827ea61308c482e5307805e45928b3d16721a54c0622683c926014c160ff823305014c0e02e8024a603137426052ff829a026a97ec10d00cd4bee869825725f13f5e1e18fd6a5f3482c13e509f86ba427a970c35f25c14bde1748210a5eb15b42ea52f3806e0212104c03904114ba697480a2a5e3041c0cd52ef83464bb61d98024a1d743ac03452eba2ba102c07252e98ea220442d852e7878e0e74972c05707294b8e221815902394b863448328813f05640cb87610ebe1d5c78580a5013e0e8c96fc00902354b760a29010a5b701744b352d99e72024a96bc50d0a0a185a96ac2cf05354b4e0ef84e70a2921361df884ca0a7091c82951178aae157c88b52d18a12092c793514b809a3c2c3da914b0145477e7bf804d23be1ef2967c4430272046a966c145099a110485152cb82820252937c02d06f5476e22087cb1e1613348bd815f0082476a426c7b51e16013442680a1081a49ba964c049070d4b1611d8090a57b0d8c96150bf826642fa807c0290286403a945c37b0fba11a2936c7ad219948460a1919388da443688687e0a2fb031c1fe4b5d89c217cc1f54b35827a209a58ec7db0f5a0de2588cf81011d2c3e22684df24212b2e93680928d6319843584ac796ba05fa555c05f22f928ae1af92bc92b305bc098495581ea12f2321cb27163a0dc62188b20860f04ec40f40f394fa1a7c183864301e6054c26d8d8481e72554183862d0c6a18dc34f863914fa03cc321869b0d02041c099924f0e823e543a2879b011a28ac26d80d306da0d7c11b83711a322094036843103ee2c34557437180fa4a341b88b0d1cbe3abc55549558c5a18dc34f8a7d01e6190c515869b06da0d7c4ac843708622552515c4db1cd528a61de83848c870c1c0798a7d0d3e18dc34d862d1452190c1b692bd158d28a6316869b0c6a18dc34f863914fa03cc183847d145228ac1af836d158f2ce421a8b2c957f2b1c21a8abe94570db41af89569453053c0a98a29020e190c069813306da0d7c5908acb07b628aa565c36d06be041c92787410e863e547f38b0f15962c340fb819b00da3462565cacb2516068c0eb4acb95322b1c5548acb05fa3d6454f4b0f80fa01fc58681d125162ada586d01f049928a6083864302660d7c514819b0ec21cfc92783c9145528d6016917294570db44648af916722c841f38b370daa2cf47808b0b060a2aa404c8fdf0bba36ea514c1070c860d7c099815301a6361492787411f2a36140838a29016a0db468c8237155201b48c9824c94530db405c807f1641190e0998e6b02a6367492787431fce4af40cd430781e629f431c869f0c6e1a6c0738489089a114c1838e6b1d8638cc269815b258a04d46ce836d257a28c40598178860f18e49648643060e0d7c1b68af8860f17ec189830706da2c2c8338b21057a0ab403f81128c8718e4316864314520db41af8afa94530c4c183836d162643bc7ac8a35169a061424c8e828c8718e431a85ff0de21b5c3768a29050a0c1c167836d0c862c548778a371662061459a84971d05190e32192351eb23d9c197835306aa2c445868ad51456166c2dc8185161e3a0c70f81e10fde05841544a2986da2bf491a8f5906aa2bd45148115030a387a964d2c5258f136c2678e82a58b18dc31685ff140227d4598842713f54b0e26d819aa5830d2478c52bf8ee60a6a079c6390c6e120c07980e6a57b0d8c73550b986e642e2079c3e501e54aee2738f16a57304d492752a580ba0f4c1c950e387a2438a079c0f30c5a18d495252b381f2107a953c2bd055a044a079c62d0c6a18dc31c8483254e0ba426182c101e603ac01f8210a5630f7c1c952a780fe01f4952507986da2772757c1af03620cb253ec69f0d363abc6a89079254e29f431a862d00fe4a961f485529d5f41e423a92a7020e29f434f869b0c7218dc31a80651d5e3b2c26e8e8b1de24a948c280b31c2141e634d86350c6e1a7c31c8a7d254e4ac483c52a38022462283ccd51020e3b2c95c8dbd254600a47458141012a1d0c7f38eaf089a114c7788e5302b64aca757cecb1b7a3a2c0a08d5100524a8c04a87411f2a3abc7cc8e109d5f36f40148ecb2546050404a87431fce1d047ca83cd06ba064c0ab806d00d207fc02080491d5e02c476f81d106e641e295cce8b020e3b2c952803b02a6412c24480eb1ca6113405d8ef1231e056c784875f25670d740c952b1a54e29f434f869b1d9618e431b86350c5a3a2c03f92b11b7a054c952836d06ba2772958c07f0aa63a2c0838ecb02824a8c01880950e8a1cf43a0877b0f6a1eb49588edf256e4acc05a8e10a56f))) (q (q (ReplayFast.packedGroup 6 0x3d1c41f812f22a20d3462cc0f502fd2f56018808905160a243948c670e7a06d48b28f270a1231ca08cc28b050e3e9c5ea8159249e3e0408c4bd5811231645ea8c4898b30f1c1b98cc718a2493c39e881f18b13e9e09a813b18893dae34e848a9e4b0d8c13f4c59a3623162766c34504c93ae601c820d0a1217c491980850aa613742718b3105da17fc32e4e6f8bb616ba667d16504661d143b78758998f431c3d98747249e051c9328c44997f110424f4cb586e643ba654c1431903479c9324c6781120a2c144800f0e9a3c8a61dc4f72199105e07c841725d5301611b8eb897ab01345d0c28b051200c4909924e86573dac2e541b5836a301414582871d9a493c39e8f09065630ec08c815918cd0cae0da8c050062022414582891d9a493c39e872900820134654804317aa0e741e383931cde0dcc5d08283006e02fc01281ed10460cac0ab8c6702be32fc22c8419231a04c2195c1b5180a00c4044828b05123b34927873d0e52013465483c700862f541ce8041199e32d405f87431fce1d143cd832b198e48cc2638c6725ba325a195cc810656325a667c14f073a39bc1e38ba10506333a766c1b5180a319c0a08c96999f0e4c01b8373017e114c355812f004a04041a681ed10460b1a640c241107e32023acc289050a00bc0dd4327a00a42fc92741b5836a00ec04d81b5050e0a14099814d02a6319c64b8c3b196a0d7497187590f360c9c340868d0d12331c66785671d8317cc2ca476b829e3f3a0dac1b5048a3204117876b016e2f523b5c043005607fc3b58eca836b08bc0448c05036a2f540218ec10e8a3f1a760c029045e1dbc7658c81048e3b046634ecb85120a147d341b5836a3012195c287050a051c346832a836b08bc0da8c81048e325c6638031258a1d143cd8c671d730a1c14281411d713b06145828924264b120dac08905160a2401781b51952013499241b5805e2e841418289050a0dcc02b83c7073a0e541c980910e8a1dbc0dd81b509ee13f40fb8cc70a32159c2f89233076e44ac2c88553094a1c342724eb986ba0c8a74ac049253939be1e392e49beb08d48dc4da18792137441a4d3589a210441dd849e8b5316a469a8da1016a37d26d0ce950b5234d41d0918b1b423b2c760803101221d1439e88111e163c9475c8057078e491c1ca8ecd0a220f1412b8e6f0bae17c49a285ae9cdf16a469a83a1267e39ba792d18b1b423a5401880910e7a3c2c1df8f251d9a15b41e585eb22953b2e737918b2352368274ad18b1b4216a469a822f047608cc7658e9526c700e410681a30a12074a9afc2571e854d3e2fe862f0a4215329a0c2ed0cb9462e2d480b71a6944161e38392a1eb03e41c94385a14a0e122d4c5a91cdd42c620190de9d8f0ffc9414e378196009264ec475076d29f687a87408b53462c6d0802d269e16a411780910e823e543e78a7d09ee32740869059213a01b40208eb903ee0e6c2a983eb0726194c263840d087932768c58da1005a16a411780910e7a3c2c1e683c91bea3b1c64dc04322f529f68c58da10b5208bc84a45a98b523b2c8c58da1005a29f404887410f5a3e548c58da1005a0434856837d00da3a5427b90b094fb16a49a08eca8b534d3c8c58da1005a327464d85a9045e159c53e85930b2a1ecc31a85010e8e023c90c8133026a3b0471b8697212e02fc7a3861706ea101c1db83fd078e0f248d94a7d805a159c88245a9a6be3a54016918b1b42024439e87cb1e161d143bd934f14fa021c2b3912903fe434c75c8df506e60f1c1cd805d076e0fac1c9843f098e10342528ec707821e2424e859f0b5209f29b0c44108d94d7e2b3934f231636840168c9d1936091c7a990530b261654127834b09ee18d4282867306fa45c435290970c2e419c3d4813306ea031c785812b076e055c1e692871be94d3e2f8934ea6b71cc4348c8370d214d3e765918b1b4200b49a080910e821eb48ff8ec11d96462c6d0802d2682024439e8a7d0aae021c9a7843f089a1e241e08ec6a69f462c6d08ecb26824a041ff8a7d005a02442ab85d70e8a201c2be868107d2121a9a0d18b0476368253ececd0bd63b341e5918b1b4200b464e8c9b26b63b2c2b09341269e1ecc3a3808f0122486409a822f1d8238dc91b869714fa114c9aec3b720030dd4800534fa6b63b2c2b0918b1b4200b41be84f70b2608bc9a753419d9a4d6c76585612316368401693410f660df427b8593045e4d729a0d35b1d960f2c1f5918b1b4200b43a3873b012248641178ec1246e11d489b9340a6b74d6c8c58da1005a08ec9aecfc70e823e5451a909d1bea4b6c75c535ba3163684016823b269f3f1c3a08f9507364d0684e8eb8a31700b40598df500864d04766918b21a54d069a78ec1016637d490e822f02a617ac9a08feb1d29408e1e59022a69f00b486287b30e764164021934ea6b31ecc39d909ca2ff010c8bf9058a6af48740a9803b017e114c82580e5091a18e416f824505494d561b98fdea6a7053439b5351a63e1cca9a7c0b31be94d3622083bb0f114d2e25986c4a69301247b053478ace089a8edc3c323b543be1e38f30824f049c8774f299e520df29a2c5571d954d0e05f8130a68300b40ff804300d61cd43d58f351d961ccc78590d31d9a158439f8fc71b420924882d1050b254cfe1e282571e4a029475c815f078e3b1c26e83eaa67b) (ReplayFast.packedGroup 6 0xf048f35393853a039a9c8c2390d1a16027dec2c703b23ef42a5538f8d1a04fc236538d9e023f929c5c6ff1ea94e261a28368a6cb4d941be538786fa3d142bf53858f6a4d228d7c557235d484e3469212a7071a04247538182ae1daa7adc4cd259a05147ad537f8bbe1a1c37a537d826e064a9bdd1bf03354de62ab83bd0f1147de0168f3509fa08d40ff87b31e521cec8fb5377888647ca9bac71b06d94dce11c868d23cd1b1e1a486c6a6e301a403592af820e07dc957479d8f3a0cb29b1c6af16e5498e93187aea4df4d8c937519b889a466a9b7c7ab23fd4d9627b936492df1ca407580e505be25ba8cdd21d233608bc7d1536d8cb6152a9b5c13703354da63ac9096a6cf155c2be536583ee3ed601e82451f69430611c868d028a43028cdc15309191fae0a6919a8a27139c3f58512a6c749442148e94a68b202c3fc881ca5eb0f64326864f04c24bd29a1c5570bb64c7299fc15726670d7409b9249265f10cc0c9478d81161e325bfc11116fd1e36224878d22c94b3e0018f09259d4c9e18a8caaa64b030c012531d806613f411a872ca6370a3414881d4a5d70a4c14680e8a5c7000c967417d82fa2f12970c037021e02f4072510388220e0a529c41122c909a6139826914a52dfe14e8b7ea0bb08e482e50738002440a092c025017a41ca082c10f017a041207dc0fb02494b560ad9248a59705b43b5529d8aae1cb28f2c403088604e48f2526b873e208c9048394a19309fc0ab90c8a49304dc808439987a60e62913c6bb0f8941ee11c907aa3bf110c8ef521383361f6423851e78aae176c91351df827211aa77fc26302ea3bfa8dcc36309a6065a0ecc20503b14676229848ca31b00cc27e8df50ee206e28c5c8070afd45960ad8449093d45868a582809f5f4b343468faea2973e443bc513f8d5e2d225cfc08b173d44be22c9342a21f13f411a857aa1df474c1db50cd8e5220fa85fc34706cd04961a6812502f542160a6933aa0db051426692cd0fb240427d8c141032d3e9e229919c839b13641b08196838b07340e24f7b811a41b48424cc7a686055264bc3b50b290e66327865100ba0e62647c1330282421439b8eba991739b40a38e7e98db0fcc2054c679ef60252622c64f073130ee0a1910e985f16441da8486982f0ef49284b9f88921e2208fc293051e04ba08cc11f0232303408f8119173d2e8627b912a823f047c117803101222e843a24c058ace16425d0c79b1742091c8774ba1823e08bc01880910e8a1dbc66390cd18ce02d45df411f8232047c6068b9f98ce305a145c09526360c8a141c1a3215d06d63a18f372161047e5d0811f09ee45c427b80311f4e06d485f8c44836b04cc27b81b5079a0a0c0a08b9f0ace31cc619850d08a602fc1db812f05f2400208fcba1079a0a1c1428031224a17cc617808f0e8a1e6c08f8237180a0c8c1af8c6c823f00c4047873d1e120a2c1418287173e159c2cb86970d3e40041db843f08a6047c6194c2f974244942f9836d079a3e9c61d8c2f188a31b4229823706be22547984c3b9f4e04cc5d091250be60db42f383cd028230cc2b385a9192e114c39b859706c60edc6478f670d5e23525d0c03117423ec404787410f5a30ec018808f0e8a1e6c143912f188a08dc64592e10d0231b42f98598a25f00c404787431e6e1d143cd8c050ace164c2cb85f30d0216a426c8fcea1df31cc6028c3c9f63051c7d88c44a19b02d45da50bf846e3cf2859c45d225d42be11590ff044d414e0b7876a99170a1c1428031046e051c98e4ba180622e84645503f807e075a7e7c40308e10a9631e82a49f83194408082c69f6305040a18c8a9f370f048594f81828645c220bc0fd082d3ca60198f28838300fc0e0475582721d527bfc08b207d2a5e1df91de86170c2c54b4ecb805a41624b6c5db12d9333e0438fb0998f00ac7654cab859e4cba644c6e1266531e61df8f7e96f700a4965480f820e203a144c2b716f5067e144819e9863091c9b14bd9866e4c9a5eac3bf24d52f1630f92d496bb0f245ae4bbd81f249225d7c3d71f812e762b390528eb315bc8b0456981f23df2281c5690a051ca63288f9a864b0ebc2ca423d8be216520dac031199d04666188bd5023200c4044828b051208f419281b5045e091c0488bc50e7a0dcc3948043175e114c87741b58ace02740da85091ea6068c8298f270696099410290ae836b08f4192856718622f5408c803101120a2c1448bc5046e02443a2873d0ef61dbc3948043175e2ef42298759226e13dc0da859304ae175c2f7827f06be2f62192c23d18622f5408c8031011202741458289064a08bc04887450e7a1e6c3948041180a2e746244325a6c608f42b38c3117aa04640188089013a0a2c1448c67046e02443a2873d0ede1e6c3948041064a2e7601b837305062e74617814f017e44fa192c237050e0a1463c875909ee164c2cb85ef0d0232ac1af832498cf050492787450f36301211ec23d18632f546638031174308dc04887450f363014628423d97aa0464018808905160a2402683bf0e52003c5d0873d0e9a04cc0488f0f014208f412781571f9e3d4c6184bc5806202241458289178a31e4021823d26492f565ea804318ce2efa5eac03101120a2c144872917aa1cf48984c67998e322c08c8c3308a60274020804d19120dcc1cf8f31079e053c05f80371046)) (q (ReplayFast.packedGroup 6 0x52a615c86150839529e36a86dd155d4be697c80a2a7ef4fdc3a654a58e821eb486354a380ca02e2a50c453029e1222a4fcc3b028647243f0800121f71d1c90b4d359ec243ec69a549d87fe4672a4dc249246d4aae916874d0d5a1ee495584ba998f0e741f5412d998e04b2a4cc133292f00ec8b45495889a1374a47d21d02a6523a94bc5570bb641ea8f8c16f0981179622a8457076a0f5435d85e5252e164c2e5869923e1506e8ff802d0086506c3d9506984764c343a28743100e3cdc86d83a720d1524e2709272a297452c2af549189a24b52a47d43f091552360148094a91705648f541258346049287ec3c3082243f4954548983da0092a43c2e70c5e1c6432e53278dca4c9a3b9c2970ee6080a9a2c64709ce4d124cdc6150c02102a185c99b0616521c4e282ff138d521e188830513995216a42948716721b745c854878db61bcc5a654858dde1bb436a8b3ca907158c27a51898072462404254818cd60bc2258c4b1094e0eda794c1ff1e5151fe318865c87a701741e98394a8fb180430a828d0526102c075547b85220a3401f81d4a8f307fc7a1530385220a4c1b99302a8eb093c12b9474a8ef0a441479140a8eb0a441478fcd199130d61478143026a32347d38c34824304840aa5473845e4976148828f24b951a615582b9051a0a4ca34547186ba2252a37c245274951b604c8978a74b0adc15a8291051e0894115856d04c906160c28189030227820c2c957030a249a92fcbd303fe31fa905cbd703fe320a900d20b20b93fc6148828f24bd30e61478293274904a6147829318723fc465e4035806a437208fc2b505720a3c14981292402047a902d2050e794376148829306e64372a33c15128cd51961b9805728c951ae4f38309139951a608980e2a8cf114c08f4b19851e0a34a33946916320bf45825469851e0a34181831515ed519e147828d15f22c2c1848b3aa8cb00dc7d5546381ca0b7c0755153a2a61a7c2cc51458a0e4512a30c75f0329512e0a2944aa8bf090c9f2429f853e142c0e8545d9e7211c2965d2cb19a9516e1778cc6a527141c9495459817e05523eac3ad0919088e01182228deb1a1c9f286f50faa2012a2bc16f0161483e22c816f241d30be34e8c2ea8ab0f5c8d8545385de04c2a28c7bb0fd212729acd35923fd513e22c816f025551360b7912ea3d347a49a453d98d0a4f62a25c68d08e14a6601792989eff3dfc3eb5449912206c444d4ac38c1a1a8a524ca99149206c4561544781f21082a18cb6910322d5a276c5ff09d9046e208815b22ca112409b87e50fce1d5c3dc943102352fa65f48be7058d511609a8e46a88703d48a85441890203a2a1fc6970d3e161c9ae4c659992332c1634c6198c23194163543d87ee1072647c143191d50ee257841ca7bf192c32785f90c0a4f7aa14d4291baa05046f65439880e030407253afa75e38cc0a08e1e864f4f5426e873d0f520c9aa1bc3bf21d550d61ff91fca86750cc0a081471cf950ce73581431d7911be221846ea20b015c1ce9104a86300247b041eb83d607bc1635295828e209a64bc599192e4a54245542fa15642baa16c4350ded4f561e484dd27a950ae31686a4a853050c0a38dd0a84f0bbc89754258d123fe2a11c7b5070550861da848ca52b04cc94a507f89ba41faa0fc3bf07863ad2a0ec39f0725506e39d9058a8331a4c30b5417a6de1cd287bd0f7259149861e2844902c64982a0ac01501c9504e21292a8a82344ec32e862f03a90d361a6817ea73b4e741be540f8c9e192c2a8540d851a0a440e7540b87fe4662a04cf0f0b4a2f52a03c141028634b2a02c4e11cf5500e78d865d0c621232806c03f2636006c02c900ca803104474353ff87360f1c9df53fd8e824fee7ca8a34a73f0a349cf53f98e824fde7ca8ecaa7eb114c6d053f387360faa9f8c76b02ae4fbe08690eaa7db1ed439e53eb8d9a32aa9f4c28f052208b29f3c68127854f9634393d0a70b4e148ff53e389fa4e1a9f0c3c30f114f7e287854e87530ea49eecf3708dd4f6e357922ca7b3155c2ec8578a1d7010c87553d7803e005407553d5889a2132879d0f301294f4e0188fb2a7a317649b3529d8bb24a7279ec4f71e7915fe325864d0e49118e04387b10f521ecc40387890e8e15fc2318094a79f1d343dc8c78a79b142c31c81d0a797100c94044ed8aa61544276850ea70b4e143d453c98e7e1eac19353c789c649ca834c14320d14f1609a815b237141a63429068a78700c4243848b07fe04cc63353c192c20fa44af438580920e129dfc4e3202d46760a7919c99470e646515057845a401c82b519989ba4662076c00b01d94eee7e392810e7a4eec3a053bd9e0220e29ddc7b51f2a4eda9dcc1ff00de4c1a9dbcc17009242929dac3c122c9294e2688a52a34b10948d253b3841a00e41cf883f019602129d8c14326c313349b0536d83b24db29d7c13b026a39aa9d6c01909d30044074419f89d2067c3f884fea74720243a392c4962304d458893a2a75720243a39306a7530ddc0d28024a74f134c792c3630331157e2ef8f24888f157c2238788a74b114c09853a3826a463a9d0c59f09393d067a092c4a22f15b42e7455d8aba445a9cfc2db058d4e7627b8552834306840d28520a737496c79a53998806496c8ff4b9f87822e7a9cbc0c108153ef630b850b1f794e564038f14a3cf) (ReplayFast.packedGroup 6 0x40c210478b85760ab41084195832a1e2c83d8e81144f092490e478ba2e63a1c745926b1d021e2c73180b31bba09147f5814d0b521a9c711817904721a340b18a268f171e2c0598ddc8f173a2c8b98e8724d63a04220808907863c743c58e791d1a0dcc1e385eb0a3615b46f78fdea4d740248fb8e62a2e702dc68e802d22e63a040a9844d09ba122424580b307fe10246ee837b0f524f54a648e78a2e702dc68e907ba0f6505c0598ddd22e64dbc746517381663774016911d03fe4b44731507b816e34740168e8b01663774021840323fe1ec43d487af0f66201c78587b51e6e1cec869806b00d23a342d4868d20f611a4263842d1c624aa473c507b87460e9c051826f20f51d56221868d2731065605b8d1c800704e43aa8159000606543b291728b071a5c2c1869f26b9475609a881f0e7a4ae28e9c15b026a3d7c95c51cf8052435219ec7910679470e33a94bca37313748d0c3c907d53b0e761873c8507159c1415195829a3faa8a2c1b1264d444616e932ca1730a3416e82c69eeb071c9904f718dba2e4a7a4c3cd07d53c9630f8f7123a93b2675c8f49295a2d2275ec2af0582044a75dd2850b693ae635694ae96f31b64a55480f901e2de24b6c3c512d93ade05f91ce986b050461a433d867a5202749c4552329041602981049cd718c46364c8985ae3222719c101298d37c607e91a09b430e8475c4d9d889a3682698c3b523a52bb633a83b6906b2bb49948b8c8d57135c56545b59cd63dd46ce80310d5638cc9d7924f104a1cf43a084031f2a3af441a8eb706e60f1c7498df1103e45cc02f8d3109ba11341ce92e707d60edc2eb85110aaa16d48e18ec89d2720d475b8e6b1eea367435593af104a100c75e924f0e863f9c3a08f9522e213dc1ff8e33016a34c4086902f1f964ee40fb805f1d2613748cc803f2992325631c8b0d279920d67ba8d9d1cd61aac9d7924f0e823e54719803122f242746f880b51a611aae7ba8d9d192a42e4099943308a63e9c35594a1106a0ffc1e683c7200a37c475b8f250f511aae7ba8d9d217250cc64a813308a63e9c75d8da100be1aac735803109c616a41b68a2b2062177476483cb222234c486a93551d6d444602f924707423adc8d98411163d42e67358f751b3a493c412874307fe100c7f38ebd29421dac26e84e302ae017c8dc85a89eeb3dd405b8d30a0cb056426b8403088640dc92b92cf0fad3dd67ba8ebd1cd6506c8324f75816e34c4735802d021a3dd41ff935702a602cc7198df102b243ac1e1907f00bd3dd67ba9065816637c27bac02d1cd644448b94f258f6a4f54790cc7900bd1ade35b85ca9d8b00247654ec38f6a504a75dc0bf275d3ad602686bb07aa3a462e885cb049e14447ba4e698d7643c41ea90d09b37138402f4d2f80ae49aa649c17105ee44ba648c3d50ac2179c93e81a3173a091c91b85930c6a19cca1790011e410a7e28091448187092c2c940679f263be202fc05f0bea030c2f886a70b523aec76186850b52030c75d83e91cd20db41b1906480bf3c946cd80b71a5e017ca0f8ec480bf3c946cd93f11e4a366ca1a80671d22017c75a802d1e4a366c9fe856d263e1ccc3d493652239017e0338e911e4a366c9fe8c9319220e6c4b390e300be15b428d850321723f8c2e5832b07ee096c33b81d9048a0a7c30b4def8b960cac83e40679e4a366c05b8d2f005607fc0598def008639a40618ebb021a505c033526d806637d427e926d1005507ea0f9435816637baa0fc0c31d764dbe869936f0e954ff67928d9b01863aec1e58ec5078e3ad41e68def1df21d2c3d591ff27e302dc69752c386c616a2938ca7f21f147662ab92709e4b030c7928ebaa22740c459050598806050c93284d728b93c968d48e688187030c7344e318736408a061cf2502a602dc69780c303fe3fac74840c39e4a02cc6f780b71a5e030c718815920b200b454d50599e4a054c05b80b31bde00ec1dc83c5283e3b141cd90e30a36532c4b74f259b363c946f780c31c62056409a8031249e45e439e8eb51e16416469792471d8a417e1e291d8a0b3030c7188d9b1e4a37bc09a904fa7fa493a792c3cd018638c409a8031249e1d043a18f951fce02d4697810d213a3ad41cd93bf257a16a2278c363021a4b0a1a6d05f0e9d030e0a78453069a37bc1e68c931f4e20d427185a9098e1dac0ab80b31b3600c40618eb51cd202d46978049021a416439c8fe71e490d360618eb508a602741a68d2f016e366c018876b017e053c8e7815702fe47aca1a92e0869b030ca0f8e69005a4fc2061c14f1922324c1cd837308a60f1c1db80c3025e19ec1a640c3878e030c00c80c7083a0e4a1a6c3c701860dcc22983b722260d341ca84f1209e12241f991d2a09f0f1c1b984e3209d0d3600c805d0699444e06192a5072600641a6c34d0d55413e2298f31209d030e02f80c307260404355504fa2261074827848ca9970e4493d9112a9930dcc1e3839b24964efc91986a2a98f12bc88954c59b7a176c6df54c395662aec2138ab4a98344ec07154bf8d5a1272879c03121e552f62df94bb86a61b0aa5cc23304763a82a5bc615083d52d621a8960a96752b47a494b1a95a52c2a57d4b31e9252b4a5754b38daa1b743678b4aa9631ba45cd54ad8dde1b64a5654af8daa1b345a354ad8dca2e62a55c6cd0dae2cea1b8c371164d)))) (q (q (q (ReplayFast.packedGroup 6 0xbd45a68afd169e2c545a18a6f05ae1864418c3090eeb077c3b942f5932e0bd45a08b4b07d216ac5bc8cd085eb0774147828d05ea2bec58982cb0c4a0c243b942f58c320bd4366877510624cd24cbc28f051a296c52f8a6b14da0c249f540738bd6183c30082b7056a0aac15c85430bea17c4361807318ca33441b486a319320d7c34383e9169e2de45a5454586be1a1c57040738bae17ac29685430a8a17d42f88073078e0e5402082b50c1e1b0c0fb82ab13220fa41b48995985a309c30786010d4630641af868716322d3c36b8b4a9323095c1e292f880e717ac039820d056e0ad413282b900c60a441478293274a3bdc116407b98123f1c5ed4073856a0adc13282ab05220a4c108807b00e64bb49f4498b9bea30524c3c039263526161af827e92f331d40ff8bc090cf13dc33f4863859e3c92422c28f051a2974147828d06060c5452c484380624b12094d47506c649a40ab815902be04a22e9ca8715062a2436b85d2905b51dc9d248178c1e180415a82ab051e0a3434383690d462cfc58382fd16351c6e343835f14d919fe01e931a8b031d14335880707fe4e0c2c0466b80623e141bf43fd8cfe40021c6d4b91b5e08d46c7433d8aa63c0c2a4433b8f160dba179c3b30b2d01de16f807705760d9a0e3c3c90981071619d82f282c312641a086b48107219c012407785be020c31c80770e1e197203bc08301b20b7ca6a80d5019601dc5028347273e0db438981611312044c03f807100fa4c6471b855282c30b7c996811305be01fc038807d2342017c2a9946123ba0714a09886281b31c541b6408382c23f849cf94d1140a535419e808301963bf406c824d06da17cc38e40d981ba0afc0e180d900ae0a8c0e180dd057e0a340e3822d20ae0ed41fe41c7868e4acca2383f709820ebc7db416185be0cf450282bf273e3f8406e93210386044c03880d881070b7c19e91dd01aa01dc5028347065e53449cf8fe101ba4dd41b686cb0e3219ac04189b512f2270c4df89b9137a189c416898d266a20a441e86b52486124424d85a3136e26eca23838d0aa5020e16f80dd065e4774335881713aa261450789f714161c6c0b08991038e1e2c04189ec902f0b7c06e832f23ba19ac31088171422275c4c38a1502c220b44c941618cca0a1c0b0481785be037419791dd0cd6205c416826f132d20de0328112905b071c03e878a902f15dc2d3833f0d67211440b85e08cd7276c50c89c113f228345098a170cd6189c2d386b3108620b499a89950226020c4f8433d9fc2534403b94d501aa4e7c4d2833d136220dc135898b133317d41b6498b94260c344eb4837934a03747f0807729aa03549cf94d1067a52b44d882df1332517421889a326ea26a4137898b00fa044a19ec0dd140e269c4d689a1135e26744d586650d9a16a419e883708ca4ce482149a7837a3ffc75d4999a64206ac06e89ad134226bc4cc86231412262c2988543134e26a42d181e10aee144a504c26f13521c5c1b649a581aa01dca68939f1fc2507c4d28a079ffe4c824d2c2df299a27544dc8a0f141a2694505826b04ce1b342e98a09132216ac2968a06a83f035403b94d11fc20b7ca66941ea8bb276450b830d1355410e82189a2936326c44e0830d13311c6e30e8623142d0bd616b81dd040505860ee864505ae4cd44148791107a1e1c17a81610d6908a6229848680ef28141a38fe102664ceca2e836d0e2a1c6c09994d11fc2037416f94d304520ecc03b809b002200540f34077a8ba08a41d982df140a4774a6b80770436079a03bc36d0e321c6c03b80710f16154a114c2df1fc25344a2e836d0e361c64502822923ba4a9ca1a807d0aa5535e16f91dd01ba3f849cf945d06da1c6c38a8719140a0afc0e181c70aa601dc06c54d38266421ca108fb9224247742ca545d826628141a394d11fc2037416f933b29aa421c247922129a5036615180cb01b20a340f393a907620ecc98c945ca9ab0b7c05b8112a9a73edc99654d185be533e1a28366a99b3ffc15254c7834e0892a57c1391b8552b64d089cf061a27e2a55c64b0c9a1c72a30c5090aa501de03b8112a8bb0ff433f8616a73f19341a4939ea86b01fc77e541f941a275418689a49fc30d0c502c2df06cd27f60a2823f0d1a3f824c4c98913fa27ec24d8a0493fb126424b89fc9313260c4c08495131150663399244a82f0e3420f5413846e08e46da4e37838a0a920f3c0d91c6d078e0f381e2a80342c48a48f60a7fb056440f9460a1fb057c266844121f94fc61da84c51f3a17141a984e10d8543ee87d87e0a7c710646498d2e8a1b00b486a4327889a0c9a282c567048e2e740d185930b2a1434282942f0ce6400430b845b076d4f76018814323ad48660168f3b1f8d3a4602683bf1d21409690c814320494f5656d8ae50dbe2ba29e6c15f20bd4ebe0e3911083c7078c012461b8c3619529b2c6750d814d762f383ea836f17bc0db535783ca0992797c3d91e5d455621f93788b33500473c41bd8ace08a20dbc1b722aa1a642838598836f164c2ca85070a025062002c1bd000a06da9aac67d215d441e63c91071e69046e1dd811aa653392c0af8dc8a59f1844305845ea4d74f744024b1d88062c742384fe19e6a45cc3d783a71fc145ce01993e2a0f703d4259817a965f2cdc597842516653c761b983c7076d0e3e3948025071e) (ReplayFast.packedGroup 6 0x1942cd8d6901724a0495284031c3646e49df8e1d1c46206435785dd16e5261e4c391291ad1262e28d94ca8997110487486850996485440249738bb64bea4acc9591ad247dc4b94987809207fc01580b300d6370439983bf1e161ed49648f0f21a614441278e21079617ac88b4979816e35a24b9c0b719f925664ac91f719f925664ac89731c4125669238e19005e02d41e585eb1b8202444ac873c92e700bc9d18df492b315b498f494780924d44035493b806204f4433c44324ad212e3469192908b02249f04125807e0492419c285066a3c4c312436b86861c541b548318df248d2416c0f5068e409ca328d2e902f19f409192448c4b189418a8296900318c49a0477988ae12ea1b4c6ff06d118a61ab871f296616a2081c1032521080e31481b1257e080a3bbc15501c91dd61d384c924a51dce1e38cc68e3713dc335467f88fe102a2e9c557078a1f222bdc28f052611644ac45458d76400a0e7ceb929662d3a01ac035045e49742e981cf006a08bc2bd82350a8a2fba2bdc5d3006a08bc2bd45d3839e00d411d823328e631fa0e7c035045e497401a81cf0af308ec29cc2370b69073e01a822f05220a340e78539207d073e01a822f0bae0a44147828d039e0744013803d09ee14d429b8523180220b49d282250456301c1e9824f0aaa17d45f98c09077a0df43d8880710224f642bc90a71f362fdc36686d117fa13745b2457b9802151605993a4825300a47d9409790963f1a01ac5f102521514652809718020ad415c82b70556318401a803101221d047ca80b5213a2f4a2a2c0970252300415a82b9056e0aac63080350bae4c0c01385f5073633341e983630a4614b404887450ef602d45e9930528f631fa094c5f502510b5e8aa848682530fa409485eb006a175c16b854518d215ec3a28fc7016a2eda2bdc80728be311a2a2c28d06c615143a288070ef6157c140824f03ee02d49f485550eea15eca2f84f7207225e22a2cc3501250b5e01a82d7016a2f6a16bc2d718de17ac6688557055600d42eb82b9051a01940148fa11f661d1434088071e2a416c65683d3254a4c0c295852d022652a408685451976135c8128947127645144b94545889a122c06f848685eb133465f42d78556185415c83a10736150420f811325020ffc4b541298bd60ad430786c3012e3024094824f0bd6301c2ab8035079a175c1f480ad17d6157c16b87790eee3e443e990db1f362fdc2268bfc8253025c60485eb180e0ad430786c3006a0f3415580b527d22e941d983b502520fa41f3836f17d60d8c16b80a91f560bd45f983d30a5614b47a681ff007e2fba17acc07056a183c3618613056e0e0429082f50b562c8a17acbeb1812136c59e42d7856e0ad415582b9051e0a4c09884c117d22ff40ad86af09a62912094c5eb180e155c60482b50c1e1b0c2eb82ab07d20dbc5f583630abe2b8c56e87790da2200204bc0b3006901ee36688d4806b00d403d40739f8e3c1c78a403580e60adc15a85eb0bae184c30785210a56148c2fa85f10d86025c6148c2d184e00d45d582d71852155c5f080291f8e3ecc3a2877b0e3607fc98286d30dca2a2a01ac035130e2f8460a93ab1315025e2f582b70c2614842f885f50a46144403982b504ca175c15582b9012e00d44c382f5199a30040948c6085eb17ac2eb8291051e0bd46038c83108613f43a2880722c615ea17ac257078a155c2d7880d0e7e3e444218df517dd025e2f585f10bea0adc15a8265012e2f5c12b8544812f0ad42f585f50be201cc15b85d705560ae404b8c6519a20bd460382b7056a0994148828f045a15543ba42f58bea334415a85f105720adc1558c650c1e1b0c291852b051e19fc9058c8309fa205c53083e90ba501ee2fa83e700f5025e021825713220bd413f81ff012d1c6ea3d8c1485af309c616860f0c020ad4155946f182a0da43518c1903fe1c6a04bd0d30e961d4439f8f9110223f1c04b8c8506c630fa04bc0970aae25b416b8c09207619fa16bc6d327a1025e5158ccc80f70b5c15a860f0bd601cc15b82650bae18041558291051e0a342f88097045a155403d825728ea33443b98775180e20cc90583690d4632643438a6c8eeb2f5c0148fb30d0e32623b9c36318d101ee15b82b50bd609942f8807300f615165e98bdb0c1e180415a82ab17820da4351854480f717c415a860f0bd61b0c2eb82f504fe09f41ab81ff0ee6434c3a5873f1f220fa49ea8ccd190a3c54433807a8ee7175c13f8357056a183c2f586c319a20fa49ea42f580860ad430786c3056e0aac15c87790eee3e4478590d3250e028c6328cd102ae0e941e190db19824c0465b4097856a0aac1b78097078e0e5400885eb0be22eac61682b50c1e1b0c03983e9274a0bd460a81ff051e0a341268c1901320d7c7a842f5a63614d44ca40978bd60ad415b82650572018c9f4829105264bb49d2809701710b5e16b85f1274a02dc12642d780ca01cc2f58039130e50342c581ab056e0ad4132860f0c020aac147828d0bea14d41b486a305ae0bd45278acf15aa2b7c57082cb0c4a20c217ac28f051a0bd4168877315a62b645798af105fa187c3ba477385a20a3c146884515de2b5c56881df060618943b94845851e0a3437293270b520c0c56642f5949a29549938a5685af0b5c13688451932095c60c42d7856a183c361828f051a)) (q (ReplayFast.packedGroup 6 0x8b203dc07b1aae00c41d983770756304c60782f306fa1ecc3a385f1113e164c895822f0b05227e2f883b306ee008c1ba8c13181e227c2ca86351409227e03d8d5700620bcc1be87b30e8e44c2179c5f109ee01ac1d98c13181e0bcc2c84583a852025203dc24900d6304c607807b05e727dc1b6407b85e601ea035c3731ba601ac6e780330b06227c6ab80b721ae33aa44fc58300d6373c01989f88b0701ac6e784fd1bb217c40358dcf09fa376427b85830766304c6078a090b2101ae035889f048a355c01889c0913f160c03584f7113e355c01889f986fa1ecc3a385390121227e44f80b719d5227e44f8dd9002e026c099921d029a37446ea87550749227e50382f38766304c60789f71d8101ae2c189f91aae0bcc12283731ba6008c00b81d303ee0834675802d0092225c035854707ca1cd444f88990f5610c41bd42f385e6376411c8dd0941327dc503ca071ba127e629c89f885e737441798a0786be3772179cc13181e27dc12382f293f337441af8ddd140e27e41b98dd3210633ac1d08882940f023413c85f501720e8447049f986e6374c0fb820d210633aa4dfc50f0c7618f4075458391860f9c2c14589848a373a2c1c5831bb2304c60788cf0bbe176c6ee8ddb074233ac2c48dcf0d6e232c2bb88d3137e400431b869b118a100c6ea49bf86ea17ec34a8dd50816100c46246b787660ddc1ba83ab0a16149c35b86168b1313f40ff88cb0a7e22022c1c3b30762008c00b83ab1826303c4fc88950a72355c6e889bf046227dc6e78505045616242c186730f4a075a502d0ab0c2d27e61b98dd313f226fc6ab82471b9e44a467583a1118527e61d883750756304c607943f1baa100c4628637081527de3498699200126fe03d89bf1b9e09246e88231112926fe1ba8c13181e092c0db407b93ee01ec6ee836d1ba20d7c18488b9064221943448dd50d0e37640a78f0111aa1b3c2f888ce80f727e41178dd11bba0d7c1b689f70d0e37641d98023115a01ec45c830f0492355c01880950e8a1dec123822d1b9e4c8412788d10dc226fa03dcdd11bba0d7c1b688ad13f208bc4fb86891baa1a1c6ec83b106ee0dd417782491aae00c41458133091a102489d8f5700f527e66e88ddd06be0db44fb86891baa225429c921d1aad01ee03d88d093ef37746e8836d06be234a4f8c1a704b24d1a4f6c78b2125165e12485670b2e45ac7a98b9d04ba05348fa49d583fe00ac4cb49c3a4963f4a4e0c22f1e7916ae0f085ab0fdd26fe1af823104fd26ee21f8468937308ec78a87ff10123c2c3a38f2300024b124dbc14f08a61dac75b817e873f015c1cf808492e708d40ff8972936b50bc2ca49b1829a525a0e2c665038926be1e483b6928714e41178d850b6a08c472f80b31bb200f404d8133016e346490e814d1cfa0e94221802d23fe100c3d487b324ae3c2c3da873b098e434c7cc8e89085a38c49548e748a7308ec4a185389357023405c49a998260e646274995879211541db4943928614244ca499d85c64e224cac233046e395a4a1c22f1285261e1da9177234d250e2b38f1e874b0e944c389431c29261e1d2822f12f2387c11c8e1692f3159c5ce8f530a120d2c8fa8596928708c470b48458062261a2d9c3c304ae1abc2d945138bce17421d2c9791c32265467e8049108a00b44a18d692502420c04881fb0e7a1d043da8f950f5a01a41be8627074a10a49db851307110e9670b89431ad2265467e802d012225e470c87410f5a0df427b8f950e7a1ed43a2879b21064a041ff8049108a38544ce8e1b070a4d241d28e1d26e241fc8cc829502661a0419682791f5126768638d689287250c4ce49a58d1a47fc20192629287211470a89791c32250c3a5874d0f563e543dc899519fa25e470c83bf24dd265605b899492873c3c77c824f128638824cacd69132a388401888451c2a25e470c80b50bd60f2c6e09157049e41342b692a0932b00c44bc8e1901221cf478580b51df237024bcc8451c2a25e4923839f0072083402b8e21010a02dc6b4803101221d1461881a3107e201c70f80cb20ea3c524bcc99512f226760598dc092f325e470f88451c2a26541cd803d19fa2674710851b21c6408c4d28e230bbe388c70b89a786da0d7c81849a5878e4f1c2708e1b2996100c559809912dd267602185db0aae434c4b983c504ae48b43a5875103ee3e443bd88111e2a15f413f85af09ee1b4c2888e230bea15324cac9791c3e35a494084031c3602e41e3839b277e388c67e8fa10e8a201c96d8e2128be385a4bcc8451c2a14242f889791c4226541259124932b265467e497987364b444acd2db017121164ac8e1f108a38842f18561079625e470c83731fba491c1cd851b25b63c442e580b90b9219dc12490ae92f3211471083cb12b2387c2b085e312f202dc05a8d691b8200cc4c3d31f24e925e64c38cfc908b21140ff8cfd006626746e0825712f2256470f8567108a07fc67e81f7073e015c2f891050ee63c741fb84a516624bca4d0c5ef2299267642281ff016a33f2422c99d19fa00cc05a8dc104ae21144bcce1922ae25e2422c9591c3e267467e80b51b82095c1e285f1074200cc88280b70ee610346b484c701223d0c39e85dd0f96388c2b38b5d1e3a387421f93a1108926764ac8e1f005617c44c38e19132a02cc6e089978086459a4cac3c70736) (ReplayFast.packedGroup 6 0x3b8412b905f1142055c0ac8215026239024a3c22f06e6030c6d580311cf216a40a0809506da0d741a980b90bae1d0c7f387450f361dec1d980230756251c440827b049e173c294822d041a162c177906a928f0dcc73c8017003a07dc1d090230b4b021426392f086a708bc1b980c31b5600c473c85a9028202541b6835d0e863f9c3a2877b016a34fc1a9826106e639e41ae80b51a7e030c6d58141003a0eac05881571fd10d4e1bb83731dc20d4c450826f0b4a2204466889583d214821a9c3731dc2176c76f85d707660ddc1278efb04f623340ff85a31d3a235428483531eaa16420cac8810102230a061c19506da030a139c27704e6238429f888a8187251c1d983750b5217c406189bf051e297c44a8f1f0b2a19cc7b98231190d297e1248946937f251c45c8249128e17c446780c30b520ecc44a8595060a444452f4947937e0db44a381950b5208e41228894937f0db44df433b85c60cea4dfc0b3016e251c0ca83b307560dcc4df8e631d3a34a46f4804911860f9c46785db1d964d4475849bf86ee005c010823509fa22544658099137d251e05b8d5106e63b7c0248e8b032a0db446180b307ce3844467894704de4fdc7874947805a0dcc76f83b30756251c4cb8ef4832b16a41ae8194912322b418488b8860b224444a83051159224617f82fd112106260c48187119129b698f8ef91d1929ae2d4836d06ba233a52fc2751101030e1d98509018529762c9859521563dca460c8d3116e0bf446041d38092008c00b854b0a22074c11780910e7a1d043da8f95214a0e2252dc8eb11e2295e1ba8373086e10ac42992b311d127ce201893a80a7015c029841e93b70ac47c3499180ae507249fca971b4522a6a3582fd062a276a453cab7156a10ac55d47fb8bfe2b0a289c5610796144a3f7d1812021046e268811a8f47121c070848a8f3f039c9cb80e2818f0a4c06392d68f0b125c3adc49916c11c4611b85a88d634c84074462987b20984526461b8bb608ec4c8825700023d022c6c25f0ada0934113458b980a0932261c07d09850a9e27387fb0f3e0a9c3f744ab8cda18b437c86a286cb0ab415780ad053e0994248859b0d610cbe49f8433086e2b02178c8a90dca229a14dc05326490a663cd8328847f11641eb91f083930fd420541bf8f020a6a0a5c101287505261978b7516560b5430d814902962c0c0df8b770906297c79241bf82962c0c30d8b7516560b543728f24829705241b28b748293186c1978b2b02920fa431441498c362dd459582d502922dcc377814b1e4a2c0a0a5d3af04f229da0a4c32f11ce1c442c6814916aa08fc350414993e62dd4595832f0c361e8c581861f05aa0a643c2875b0efe1e442c687110bae08bc47385a914da162c2308a57084e29dc5b0836306b605240a5808d049a07240df810305e21a8c2ff8a5b162e087464e84ab086a2cc44b24a5b822a50ec52142f18cbe19cc1788b168f47163438888e70c72297230dcb2b16ea186c4f987a316ee0c0458b821515d20c4c58193af04da29da30dcb7516560cbc3d18b7705aa120c52f8a5b01aa2c0c17e8b17042a19cc5748a6116d6295c53b8a6d16e6186c41487f7266e2db40f48a6a94db1c447b24a6b85d20b5430d882b0f022f1403e81ab042129862c7909a94b72dd4595832f12ca1e8c5bb848314b5297e36586ef0d4e16345b94a5b8f462ddc21a8b55085e18dc6368b608f470c6c18a89f316060d9606a8a6112c90cbe5ba832f16062da452f8b69086203745aa432f96ea2da4197843116a90cbe5ba8b2b16d210dc4b28a6b0c3e0b5414c87810f460cbc0c780d713e50cbe595843712ca29ac37882d506ca0cbc199833115d22c5c1478a5b05d229dc10a8273157929ae18989f3086e10c44b280d716a92986070843516a9297e21b89648b172dac31a8abd16e6162c473871114bb08fc3514a5b91ce10c421b842b16aa25945b085690ca203e41f980db019a2aac16394891529295e58181b116ea295c65586ef16e61bc452cc3e916d1295e17e8311162e2af410a826d15d12956226848a8f2b3e340a4875b0f29293e5769238949b426405842cd859a4cc2522c2e728fd28668f78654942f3e2c85f4a15a38a40f2509c5610bc6172a507c40708124182506c5f30b25282e2f786930b2128261ae81412625281e03d8f2e91370ec444d4a0588064a2a4c3c3a5028234024b7c9872841259e4b390e3002225ba4fcc451249612324e0cb8917161b9459b489f8b721c8238dc3ff0e35226e03d85908d6f425c877466f8ca2193c1c845838be20f1c9f943dda58a3c3479142f397222e4c3728b3c853f0ac4156817e847f19c433783dd076d01ee22783ad053d01ae6e8823f00f637640358c13181e0db411c85831aae0bcc44b889b113a176c6ed80b70a7e1adc675887b03fe373a44dc537047d160e03d8dd9047208fc27b909485e7162403d8dd900d6008c79a87b1100e37d46ed858305e60d9a2c1c343068a3f32179c23f00f60ddc0d5850f0c7a18ec035801700420b94074423f80f6376403580170042160c44f8dcf1ba20bcc11f889b06ce3fec12682db0132038a44fc017004601ac44f82f306cd227e16d82e303a90bce03583b300460bca2c1c07b1bb201ac1d98023002e13f46e7889f03aa0b6c2c1489f80d60ecc01182e30b070d9c179c343068a))) (q (q (ReplayFast.packedGroup 6 0x59c0e981e104a20f8c0d788e70e2252f42fd865f0cf24d042a1888311ae237442888d91176237c16881df0c4603bc32483ed050e0cc495d425183c201ac374837706e604c447789090e22171c31188e111f224342a3864907da139c445913b11660a140d885990efe1e0c39887f50d0613fa0f0c06b0dd218bc9a08535026223bc42d871114bd03c608a816700d61ba407881e103a60944164813107c6239a164c06b0dd20ecc1d58711137e481c545865f07ca0b2429285350b9d0b262cd88e11106235c46e88d9117616e431183ed050e4d1446f42518a8e150c47041e180d61bac0f040f182ce01ac37580f103c301ac0eeca870a82236a0e9c3750c620714435840a81e30fa40b3806b0dd204c445288750e2223e432480f103a6242429e826d1115074e03586e911c2151c445913b05a2077445981b1106507161ba848110d9059e035889d06ae29aa08ac06b0dca0d5c00b802102660c6c0f080c3113a2334542816710ba45740728f01031a22fc198811510ee0d54259923b03a504561ba81150f2a11842054167826601ac0f0889d119a2a141ab80c306361b941b98ab310ee060c169833501ba15a445a81c511f60a141649331117e1924078877f0cf23d643c3875d297a12440b3825105e10b4e0c1831b11e23c0423388bf066204543ca41e18266005c01081e1100244ec07541e18266005c01094c083a7074c1998647026601ac44e88cd150a0d5c061831b0dca0ddc1ba846108123d5c45f82870662071406e885d05a606343ca811510ee228471985bf11f60bc407781e10ed21e4c19c41c5863604cc00b8021116a038c16493310efe1e440e2887715670d5483d43338c8e01ac466889d06ae030c3728375081629fc31f923d297a22d447d82f1050a0b24998833303c21dfc3c380f110ee2a2e1aa934a933b267446a88d30da22322544c91311aa1b6c4674a87950e24543798904950f1ba43758900950b0ec4010812f137e04aa466c8cd0dca1b6448e4a838c6e0dd42054a778c7219cc351491394ee1bcc36e89068103244c040890092271bcc378891294ef245c36f890094df150446145bb8b76030a536c3e311851c461ba83730e2118f631e850e94d70fa4061486d8c62102a435c06b0762005c010886d091a1b9443588012981297e21488f88d9b244c48b86cd1229297636b891291630fa445849bf89663d62458c8b1137e241c3668904937f1b5c371891c9163246448d86d1120516ee46886e307d223220d7c37706e616ec77d41ada89206b40d788b0933b267448e86df1209267637586d3120d227644e89190de224124a3c017004203a2487c42711e919fe31b867e919b246c3698918915b0d547aa48a180d6227437286d3240e246a44ec6e50dd6240a44cc2af15091c46256841a8c4b193433690008b330b2431242f185e222820e9c911121e1b9446641899186238c37288e48187030c48a89130dca233a098c1310dba1ba448e4131922e1b4c48a40c38186234c37088d081871bbc374891881031bbc481406b80d6020406181d31d15030e2f88081006204c41d9859309ee3cec44c808180d604c406183b300460dd46048c0b1b7a2974061806b0be236f2035c06b010208e42d44081818602046c4406b847604c444b859900d60f9c0c4889c8b330dcc73c80c303a636aa035c0c306e601ac6d58e7903a71c44040c13103a616a2035c08100d5074e1b69470810304c41f283e9112e238413b826b04ea230c451899d110501ae0358947010101ae45681d307620dcc05a93c900d61edc19385992551251e45681d31d02431c26487a91d0e0ec41d580b5109a01aa456c1d307620eac05a808109a2135c4568e071dce213439e88998e224a6a040c8db0262226404083e7110e09d448048ad8762005c00e83ab07420fac4568543010a20047c78486915b21c498c864090e3238c427c42b11b11906428843711c5074e2d4836d03a516960169358892f14a4298864086a73dcc2c841959e161ed4a044131826216a4061836d032a36241ae81d30172339c46183e50092030c0168d8907620dd41d58373021a4354765884f1b721ce4959920f1fce12f46bc815726f9074e1d080c31b120d74461419586a60db409885a9045e074c1ae8189032a0d4c2d4822f0262074c1ae8189028207dc2eb8017003a0eac94d87431fce0e842d283ea83130db42d481d306ba030c05c88c303a60d740a0801d07560f94464818903ee4a6c94087450e861dec7f3827b049e02c40ab932e8313074c1ae83e50282220413788a1015a21c40c4884f07ca21948b884f710e2220446483b10046005c1ba83ab06e64acc06a88c7097a22b40ea849703623aaa0e9c5d70046005c01889471a3a44a484192191cc64a040fb84f703aa44ec0e94947a5361cf401885d707660eac05a806b22ae095c4df43538b52030c1b6894706a636224a3c131045e251c535803125361d047ca8a5f016a3474024928111c201a41f284331201297e94d873d1e160ecc1d58a6d00d526fe98f8e8c928f0db409885a9045e00c494d873d0e823c2c7ca928121120d744a383e7016a0fa468e88db009210cc034494780d63be42f58e8c826316a41b98e7902620db41a9c35d211229aa098c22f06e6030c6d580311cf216a40a080950e7a3c2c1d8802106da0d741a98dff128e) (ReplayFast.packedGroup 6 0x1196155836687fb192c3169000860b0c1445c875d11550dae2a585c727d10d1600b809916190cfe48a88d304f22232189c86110ca09e443442ff857e0ad44fb42d5856a03c2168c257059f00c48ab42cd8c7e246c2df891685970204392806a84e715044444215841e154a0f2c36f0185072e1bb83750c71058603e92f681070abc16e81c480ef47b47a2910e803b079401a81cb00ee007404187010c7a030a041c0770106236a00ec8c311b6239c00e808391c6190446d83730862235c2b4884e803b1b7c035870b11ca007418c83150606225c45788bb1eea220c13682151145007636f806b0e1623940b088470e5e21043f986610046005c00e802108ca235c139923f031e064404180d710a109ce1688543110505865ec81610922125443983fd11b1072e03b83ab039609cc1a486ff1e320fac01a867f0c4909ce0e5807711b6239c0f2871300d61b5c99588e283cb01dc1d583ea8397239408a807703960eac38383ea8397239408a807711b6119c43883ab0e2e0faa03bc3e9068a0dac47181cb03ca0b5416c82cf1186214445780dd00ee235c07c842711b1079647188e111ce1b5403581e511861c5417188e50c321954414883d067e533c45141e591c6238447386d500d60d5c38f861d10521fdc3c881e504e60b2c457427384e622ec33988e70766008c00b801d0756008418983110106225c241821514c2174445188dd096616ac46f42cb91c24ebc165427385fa0bfc45793af112d079619b827104ee228c44b8215290222ea0e5c3e911c20d141b588e30c561b2c37e870911ca230c30c82d50caa20ac3c081cb05ba0ba44578851062a0b320e5c34504e601f41b588e307d22384315870911861ad40e585090422079435941cb87d223841a2836b11c618ac37e88e50e12230c30c82d50d96195441587810d6a072c165c277112d072e0e59241115d09ce1b588e307d223841a2862b0e12230c38c88d70d6a0dac47183e911c20d1431586fd11ca186438488c305aa1b2c32a882b0fe60ddc1ba863b1eae22ec33283030d1e09cc2b9889703960b2a38cc851086a238a35ac8e106ee0dcc2a485c70d6709c4451462b80d61bbc46182e310350dae1b588e70e0604543c188e486d70d14175836b11ca1c3478d436b87d20d1429888e111be168c08a86cf0a7a1c6446e88c30aee0cdc3599242868b0fa44708883068a238c1b588e5022a1c64315436b868a238c1f488e10766008c386806b0f06239c36e88c305ce4e241b5822c868b0fa432983450aa518ae13c88c2868b0d141f488e100d6045437786d511ca230c473863506cb0d2431282ab06dd0d161f488e111060dd41b986cb0c56230c38a870911ca239c6448829107a0cfc451834509c2106c46c86b510e60d941b346b58682126c35a462b91060fa413c88e08c3b195430e862b11ad1e0e31686250eff0aac98b4639851a18e430b476982760e923aec31111251cc62338a8306d11b9646384251189020604088c911a21bb446742f185e2244c46446cd8472250a341c2d314b64c64218890e8cff18dc31682d28cf3231c24a88d48cbf1264447464585660afc1b3463f8c7e1b6c36a89028c7f2974480463d8c5a1892315c3750cfd188e37f92c08b7f1b543768906893316fc24c886e8b7f124424a83fd110916ee2488499092a21e41fe88fc8b730dd431f840a89ff23cc2bb88ee8397072c27f4599806246aa19ac335118115064468577111513fe1bb863c866b0cd444844e78c96193438f44b386ee0dcc44a42d394b60b4c21a843312050b4e42b82d310b90da6259885506d2214a259c4b306d210b447544b391ea10cc47443e389660f8c47a843711f512ce42b885d08562152233c3b106ea0eac1b9841b088f107c08084c087fb0dd41b9810108450f8e217842d12050da6214842510ad0ce61a58b9c8187030c08a88d281df0454077891c8597045436588e3117622bc184886284070b2c1014335862a0c0c45543339b021a346be4331876a4892078c34901e10bc62638a8885a710c452b42c98aca282a14bc37513290a1e1a48368837f1b740df42858776294a128c03106f90586368816083c30f2c9ae41dd86924e2a08ac6810229074e1df8eb4839b016c80641c5a81e423a0dfc5d7296106ce09c9064835f0f0422341ad80ae4eca0c4c2352319059e0a281cc822b0db408a4163835a222443e81b310f504560618163022a030c1f288c282c701ac06185ba8263058c1d24115919201ac3738a6f119d03c61d983b1057e0d0c1fe40ef81de01ac35680f111621b32078c6d50d9e2462077c06b01de03c40988115031244ec0d788b70c56521c0b388e4835f01ac0788131022a062431186cf01de521c47081678a8e14bc0b3418991e61b3c477416780d6059c4858915116e223448882cb0362168c40e81bf0ff1059e32286cf0cc222cc484888b121a0a1416581b109ce059c98c88f907da1cc43bf87f1052e1a1c27f416787fe251a098c1310d9e1b444804131922a1b6c48240f18a8223942a080ef00d61b449ba88da81df1ab4061806b11a626743678a6d119d030e035835701861ab44ce83e90261030e035835701de0624077806b113a0d5c1f180c281df03bc03580f1150e0f944724115802e0084400947f038a3e5a078c0ef0a822392077c06b0dd6059c0ee80f1022a)) (q (ReplayFast.packedGroup 6 0x1ee1ec85610bc649f403d467388a60dd2336c453076d19961ea844d1f860de42b58153141e488232fc64b0a8614c4195820e8cab11341db46498ada0de2320c4070c7f102480c463d86da16f459041eb855e07aa31cc44d07ae0da2319c58712dd18c63468fd08c57191c32483828c4b13047e084ba8c473be412b92008c3b0d749b545c98026480a2e3c5671e5516fe28b94828b47168c77245bd86ba4b0a2ddc1450f3a4d822dcc6991edd16de0a294ae8b57051409c8d008b47055c0ac921b1c8d165e1ea83768953193c325854e853712a425b8724802f005c14d4585802e16122a0c01713f114de00b8a1489ff005c35b44f5802e293a273c017138512ce00b8c9c8963005c4d74499802e43b20f5c01703d5040e00b810283c7005c0f140f7802e03da0f3c01703cd119e00b8f2e871f005c1c7442b802e45d2205c01728a90ff600b84b0824b005c09243fb802e172218ec01706390f8e00b91b0876f005c7ef43b3802e45ba1d8c0171f550eae00b924a86f3005c9184377802e47120e0c01703810dd600b8f3086e7005c2db436b802e16f21b4c017076d0b5600b8f04804b005c012413d827a0e9203dc0170bc6158479782d500f617f428b928f09e90d9692d837883a717a40e9434588aa3dca19fc3511eee099219ad35504550c4e2f79120815f005c01e8f53173a068c2cb80af01563cc4012867d07f64b5a182c56713690c068d18a4c85ff113490f4195832a1ea2178c14721450b5600b856107b2281c89542d388860e920c3c5670459061629c929a830706140c58187030624b2166c63b20a10b2e0a9921d08a609ce00b80bf007604ac75b817f217a43b20f9c40d2209079614f944302fd072e00b834f22de3d620b1c01703da07cc01241158df23d52078c01720fa2bb436240ef888242da070c17b149901ae09a806a8187005c1e484dd076e406c7e18d3080d7447ca45402380aa07d2010c89f0e4d007625b907c802f0dac00b81cb00d60084061801d0a8e1c9a00bc02106d60dcc1ba8017256607940e5834502c60c4c13c80ef084a23e200bc02100d6072c061836b0e4600740b180f10046195c1d981150b22139c00b837506e60e84070931b24bd038680086b908360da41bb806b0042030c011865706ea072c1b587231eae03c41d981150b220ec420587a301c216d20b1c36b00d6223408a80211102072c07880c30046195c1d9859106ee0dd43918f5710fe0c0c2da40f180d6072c1ba837301e24acc0f2827309fe00741f281630aee23e4212890084e703c40f2837306ea4acc1b5811511da23dc21288fe83cb01ac01080c30046195c1d883750816035c1b5848a81e3072c03580210186008c32b84e706ea0dcc078841b083e0ae480086b909c21c8a078c16301e2072c08a8021119e15dc46540f181e2072c08a806b04e503c60e5811502c603c413c88f9085a00741f2890082c7072c0358021067d008e0e58022822b045429b801c822b150401140ef91de09e4462402380d60084061802300390386010806b0669008e1f287268043072c035802106d6008c08a80e10e3a0d241b98ffb01023df41f140e1804201ac31882e705aa0d9a011c36b004201ac1d983b10046005c1d5890501de24641738163122a0074a3f852f0a8e1c140708911111a119c48e84bb0b9614ec45b81d50b76168c48581b11d51058e03580210c620b54173871706dd03be035836b120a0dd41b9816311fa4acc077416386d601ac215890481df10dc42f40e18762038424585b8804301ac010834901de058c3848f190e22045447e8919085e217a0b1c0ef05a600841a48ffa81e3216c2bb885881df0084035870505ce0d240f2402186d6008400e4081856240a2010c02100fe40aa010c06b01de0f9c38e82e7002e008497580e90c6603c41b3406b82c600741f2806b0c6e0dd41b9868314b60b4c4818425256623ea035c163003a0f941f3837506e601ac165862505720aac20f83a102260f8a035c163003a0e841f2806b0dfe119c81583e280d7058c00e83e507ce01ac04082cd06ca058c00e83e707ca01ac04082cd0c6e188c1694163a656058a0e5c3e70039058e178870d07561c2c1f582ff09560ec423384bb02c6151c0e5830100be0c4c33c865f060a09e448b43139202232413c8886860b126433c849504f223e2180c4b307560fac2a38a8308ce0c4c1828345060209e443f43458dca2322182c8cf060222f20e5c2f10e1a0eac38583eb0a8e058c54182ff0956119c29d84b3039603541b441cb85fe0ecc01183450455058e17f82f10e1a0eac38583eb0a7612cc32580170d2a0ff40e58547263616ac1a28163060a31d22d5c2f10e1a0eac38583eb0a761a541fe80170556151c98d83a10572008408991508a8314ec00e42f185fe12ac035836b05e10bfe17f836b87ca007217fc2ff0cda0dac3bf83fc86d70dac035801d07ce0db4040436b85fe19b432681cb06ee0dd437d86ff0df21a7434c89f71eae2a0c2a083050b1e0dac15c801709864baa1b5c3b306ee0dcc1b545418d3a0bfc32686f913ee2a0c646840314b50bfe2a0869305fe0ff41d585f307d61a741d082ab0572044c39842ff8a8217cc16582ff0b5611944fb45ab8c8a0b2a2a0c06b0a8200741f382cc8a8301ac178c01d07ce0bc2259c28f0ce60ff2178d32b05e1) (q (ReplayFast.packedGroup 6 0x25142d38960872f19441cb448d891a1f543a4909691eb051409f83a482571ca420e845b025523ce39f875725c6485a460c131118119ee33d88f285e3090c17848f38cfa0da2478cdf51f26417a477ca8f013226ca476c5db252e095c404877d20b923ae27e91ed27361ec41d3918a91d30f3c9f189908fdf051426687ee8c47176c31148e786860d1c897412d88b204b23f7c15f0fde4f32025c04b1bed239666783a705e1118e23191ec91c70fcc24340cb81961aca470d0631bd9012e76892c50e7a3c2c3a288110ef6327c0258ed0812308ec463809091bf3c3482f48dd9fde16d411d8d9691b745740e480e490ab21548af48c78e8a231c39e48d986be07e246bcef9080647f2350ca7f0d4123568918590809732840258ed28753100c1d448d3807222ea468c6ff097d233e2b692a11fc91e5e01787968d7f1afc89a48cda40a024a45bc14f116d232e016917e91930004a0043978c9e0e5a2c0c5812535231e3bd88111e16012a462c261271a1f12461c1a3093312643b548c199d6056c67447198ada1c62050c131014103ee07d9056917f134443648bd8062057c11b835d028202443a18fe71fed1266229803f029e3adc24c486d8786112409b886c917708341cf486d90da492245cc55700ed22de7a38eb725c205fa45ac3bb23d122ce15c82b700c60ec2458c403293d21be437813f0fae42c2457c403221231e2451c56d04c23f8a2e9c5d321a51f762e993cc8eeb100c8f687dd114503be044804d01de15d40268089077631e407791490ee922ae2e98ef8915310bc5ad42f1828e4b6417848a582be41b2451c44109921a3423448a1821a134421d46ab88821aaa076c10701d922562a488950aa51dc69888cbe8a5313445b14013803e004a27fc15924910aa6204840709fd00169c887710009077e294839e809708ec2ed855704ae0f144dc861b1e4625b477c905f261616bc0ef92d300960d04154489f83460e3a2e9c7530ba518a63148f71167522769e28f5d2571226e01892108c8f4d94360867706d116c61b685bd166d0d6e2678b8c83fb12cc44d41f9846e225a0b2c2570bba0f04357811904664c1c9af82cf0e8a1cf40fe81f90ef62044785827f0b6616c482f835b0c8e13ac28a81650551225e83b929a91272e343638b3691233f5c42ad31124c10cbe1978854834306840ea488f8ac614820e7d485039e223c37886df172d223e0e7948516921b5c5a2488d964a2dbc36c8b7290fb159c12385948d7f3d4c19c935684c70f6413186be8fe70eb46f7479d84721fca061c44d018502be7f880ae81070b8404143f98f3a322a009c01307f11bce1e786f28db71b9c36d46298dd221f2166c65105990cd61da83348b7f51dc31444558a0216fa143c2db050d031622a80c48eef00fc3bb42a78c8e0a9a445c237141118a697a86288b6717742d945d38112174a444c3af27e1221e2ff841e818b03148cb48858bfa182c352426996a652d45b7426784d2099c5344303860627721fcc3f90206108a42acabf12811bce20c89548ddb1b9c37646ef8dde1bcc50886f113c51bce37988548ddf28044ff86ef13c1220e5c68b8b0da62cda17ec9e313ae0bf44e44881924e41044f246ed8dda1bcc5a5487f90fe278c4c9826d137921fe43f827104de263a43fc98d04f226ca370c9c10dc22e3c3778b3a8dc31ba437386e116711b6e37986db169d21f636786e7167921ee45489c513960c0c4e3487986aa03c243bc03118cd0bce1798b79171e1b4c59c47498ca23112097c0bf216604ba383c70722461c7a184c749062a0c24585474995ee0c0c57c45d1807e1e4218fcb311f3d075e0d1824703ad0c661aa83510ba1073ea428f4b17121b6459b41bf9d72073c76481bf0dc22d32188c74906322c141888b3a86330c7c18c8af88e932a64564831515510d96201836481471d24051487580764bfa1b0d1ff217643620b3c68902ce0d840ab9453065121ce11b805e90e31034871486f827e207a17ac7431e6e3f9c39e87cb0286057c1e182f5187521b63b0875f0eae3c2c540486b806e1e1a434c09912f921960af901090c30db4510485f86ba3ec217ad1a505e91ae612786b890bb08cc11b8e8e90b7051c94c8f3921bd2166229846690af00cc8f148558dda2792232c2b508c904c60af8130908f0134423471b8b221c6c243485382061082428d4a5260d213e1b184d9032d211e9e7912690830d8c26c8b36907b0eec881483386c6402a355c1430d5520ae14a832c839b030405f845e834b2e241f28b6e81a3069401f81cd275207540f380cf01a21ad2414c03f01d2516435a47f98ff233b240ec6bb09c2130240dc56d076e068c19a47f9846233ba3fbc23713091fd60b185208fe71a1c82a47f18b9203a23cec14302823afa3cac1a300491e4e02080390f23068c3c3c0bf00491e0e2088ce08f032c3c3bfc409234d1d76221938e8e63091c89246b380264ab22b2c5650d651cbe1fb841a8e330cac07885ca8e2f13dc1284499893205fa0ddc4f7033a06ea388d3bd0f891c2e05f80e88e0f1a4c38f470583ee09e497880848e03051ca1246bf8d7e1742372c1ff153515162cb85448d730bbc0de46b7887e0da235ad39323f11ace22b83688d2b0f5ca2b426784ce2b72347c68113751a0e02c81248cff051484f46799862337a2f1c3d9076d) (ReplayFast.packedGroup 6 0x1ee43f4856713aa31e466f8da3220a3c74206843f093d244e6af82571b1e166c2f889d519be0e845ae8db306c617745738913164924466c793431b5d230e22c83748d8f24fc6d64195807a065436380b89177191c5b9422388a612641118fa691734fdc869482d9b5643546dc475381ee044a363c3a10ea620b448886c6905b22e488290cd0ea60e8445c83c7277e359c26d8363007222ec5f284dd164220b478c83491fb522e63a98d630aae35741de88b91ac21344208878d118522e61d08039117124461e3910500ae36823a9cc310ea522465738a5104f22b6a3a9c89125ce00e4882820d0742433428c8511078e19bc26e91b90826148c01a85d704ae0f141e785550b5e204c3a9905f02ae3f6c33a861711f30a8c80f48918742224245cc59b07924efc26e83c9089a068c1bb83690662040c20f8f7d0bfe1a8c8cc489184ae224445c8da71b4a176c9e687510ef641746cb48b992de36d4311805e9123095c2cd844d079213748dc8369277e175c2aa8947112236aa41ac15f106922de340940a832b065405c483582b235ca0cac03d074206545f08be5106a17c442a86c78be246e46b084d10b36357420888b71ace0d8c2ee86af164a1b1c5b948b78be246e4271869d277e2d5c1d6933d090d20d60ca8d632686356219bc5f509c62e020cac3a1066e17c48dc8195078e174e88292e70cde0dfea548668832b0cdc1d085f1237206549df837f0bba26121bfc5d3117236949e687510ef624420cac5f12372174c1d683af106a17744c285f12372138c34e8313090e122c27b83ff026606540af93cd09a21d3c7f3819706ae09e4393853d14e506566d2819506fd20d62e982570be20f142cd88b7117236946d584d10d5e0f7c41a48b984ae3c3c3a8874d0ef61ee49848f20916f0ebc1d684e30d3a26841898487045e13dc1ff88b71b4a057c987835d1b2d22de787874b0f560dfe019837e90ab0f1c97386698a3218ce2b38375252644aa19bc33704ae0f141d083c725ce4efc28886690c6636f42ee88551b6a4f348e085b290ab0f1412b83cf0aaa16bc409877d261216d2319c5570bb616bc319880c8cd3095c1e28d930aae176c2d788130efa41746c5433784ae0e842cd8337089a0f2426e93bf10aa19a46de889186c6136c590891315c919a612b82350cd236ac8a58df490ab36344aa8d92866f174c19b8da712de36d219bc2350cd2369427e83368cd3176c2ab82571e1e1d2c319cf91221d174e6c6896f1b210cde8e593cc8217114c45b40a189ba295201ec04d01423754319803d016e3454016899703ee399c47c802d0086434c3a68f9500d2042c4cb81fb04021d44408877b0e961eac12b8c5118aa39f436685570bb6174c1bd896d04fe1cb420084050cd20cdc27c8f168c67396c4ea80b71a2916266a08d211a6e441c6a140a19b020136050804d016e00ec90e815328d207f442a8ceb1bb247dc2c441fd87360f1c33785f10c6648cc0fe8f1c90ab487412283c7016e0e6c12b8153277e250416583a510aa22e47418e8b258e224245cc2570aae176c4b988b890ab347442a8d1692830e6c1e393bf123b137483f84e714a9240e36693e49173343c72e8e6300864f6a455c5db11710136050804d1ba602dc675804912060f2445549039bae4d243de921d0e7643642c448ab981e304c2268153109b240c83f404d909a02dc02681531156344c4ea8feb1cb122ae4b78ef91a2e1d2c3a6802d128101368dc803509ba0f2405b804c909b0f6c1f280b7007648740a988b3009a0b2c1d2884d12de112468985d313aa39d41258e58909b345c4ea891d1cba45ac741404d82a611347e1948f009a344c48e8e74809b1134026884d12aa1ccc68c90d92012397a2eccd0f11723462050cd57132217646c285f101420f1c9df8d890bba2672050c5f12372360c1e28d7f009a31e43de875323d64e0405045d99322355c45583c7277e36242ec8993017126766c4859b2372360c4cac64726c5264e2ab83c525ce144412b931d0b5e35ec4068813041a1eac3a98f2300020df427b81ad251922ae6bf8d5712de22ac6c1843f079213744aa4991874202e24a0c7ab1f2a1ee44a0498d8a320aa2456c8ad097926166dc8dab12df4f3c77c49558bb6155c12b8947809a4aac77c49458822133ca18491d805a434c3a587ab123a174a4a0d3b706f5247621f91d090ab133c42a491ba0fe101c06143cf879e11341b448ad915a12ea48cc44d07920dd2484c20d28c1099e1338908922f055ca134915a8da287a489d389055e3b32461c8c31aa910ee201843a9223365c12b9308921f0264192490d82ea09747c4490992122a4a002c2350009242e22c83689213467c554490787ee06da1e8c51b07a2438c93d841c8bd3417469643d587aa17a20fcc35d03f1237e95c815911bd01861248060845704d44c340618ace006c030822b22da4d1a1a5d0c9032503b60ff90d901da01b20ebc247173a3d4c89a81d713e20d2c85c45ab8b5634b468a81371a0916ae47a85ab1a21241621f844306d20f3c68148fb979e23ec69b4903880e240620485368c67054c319921c8bd31aec2f485ca91ff00fc7a981d7053a049247ec03f004923ee1e7834491f3142489a43458aca171c1a2837491ef00fc3c348a98346091c5ce8375066a0bdc89947d596de22a44b0474992ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc2bc929a80970f742cd809d0abe01d4051803111be391405f85e9107e15e4168804a8bd30f7403a809d0146237c7228031196632c42af859b071a0b4494d804b0e7a3c2c474899080eb0f7426b8403121601d46ba861b0b6901d62f4855f07ba16d420184d7006e0f7412b859b013a0d743f7861b1b6a300460181eb034621ac03a8ae515b613841b645e987ba157c2da840309ae00dc1ee82570b3602741ae87ef049a4a2497485e9274a186c6018db51aea07ae05f8c9304ca0b040f5461b828a20922f4ca9307ca2a422afc3dd012e338c8d48d4287bb02741ee808d0206157c1ee8097016e176c12b85af20be1d443bd85e88b5f055c0ac815f1a0a486c6a0455f87ba155c04b83c509ae100c48888ab11da02dc68f91951a010f762ed855704ae0f1404e83dd08c2028c0188843137208ec30d81f91f660b44406874509f61ae44b6877b25a619842af883a87bb176c12b83c50b3602742d783dd014600c411d82d1101a012c35c851125cd0f762ab83c509ae100c476891107ba421c6b68c33186e231c92743dd8b5e1f7420188ab11da176c2ab825700be21341ee8459079202fc2cd809d192620fc0d18d9710d6251c02a807507d2099457343dd80621e4c1ee484d98e6362c63b884c8fbb11043ee45af812e02744c280a3006216ba4c2c097130926ce10e83688207118408149af89c2405a4cec3a12465265e1d093be8ee30f140af87712799264e2528cb4902702dc6a1480d901a204c408873f0efa4954906809293234f34771498591da336c5df8bc30476231c986490b82b2477c8e3905e91730f2448541e58ed63e9c05f814f05ee246c0f2409791720f1404e825726de025c01e449983463e9c0a793f5093126061e48564820740240814973879214da4aac0651283027405c40978a72025a49fc10d09ae409249dca971a55090e0a082430d0e3ea2031c0630f0d247648a896107ca25c248ac5d707ce4f02489cd9b0b51029e78492df014d230e1e488c286ef0f241bb49119efe477a478d10d21bd1afe01f85090d7d216e9b78d4890ab4dbc67043a9878a02242ab868d07511fce94b868d24d51e8612b85570bb625b42be930b04fe48fc3d08bd88e6317c438fc5090e611b262b3837712160a0a35cc5571cdd03b601580ec8cf30f2448e4273829a09ca335c3bb236d0a0e12382828c0b0ed43f94463879647ea20bc3cb14250e5622d917c82cf05140b340d18c0a0342180c3d70601018e07b806286ff25ac6f880e884833d9c3608677090d05961bf8679072a059435c824108c619ac05c84c90882100c88285671e3a08cc1fb8acb006e107409984168cd700bc20188af10b63992231c5f1080614e4983866b05a21d0c27b8e730ace3cdc2314241872a0dfc33c86b902ca0f1436484030482216c2da46c984823a0a35cc1651cba110426484030a722b2c0a38e5682cb0f1472d8c5318ae39ec35c85f1260e05944ea896f0e7a3a0468a8e710ace3c2c3e5910525ce1dcc1e3836920be10341fb8519098e10fc098849d083a42cc35680810cae1c1a35cce5b005e02421cac67906fe028c6bd8d83088200cc20188af1afe0e546c2858309ca02e46c18033115e35fc2208403072a36142f88beb17da166c88292e70a32159c78e8d7d07ee21bc20e83a5057a020422e90b30d92195c34c871e872b0f140448557072919e61bf86790172215447889110be20f241d083eb098e1ae2488c3c90a7227541688d1511de39c2478c8550792396c29c936f05a2343c72c88ef8ace160c88284a506d1215642a802f0d1e02466288c55012239f242acc41187a397c426c031012119e66bd86791af600cc0518403115636143dfc3c9074248cc26385f108062fac5f6856706ee0a5c1b48f73087e1644340928a8d73100c49d88c30749090620182408d1f00c4201837b0f661d1c0c2467993aa335a231c5831e3a1644263868e848300bc2ab824109fa118a2d9cf731e3d16be6a18bcd17920242053cf0b1e12029c35c811c872b1efc8f6437fa946013442685af0be2095c1198185059e1cf47858f2320be01040ab876b026216cc1e3839b0cde0e541c991b906fd16ce48c8e728b5f0f1412b82330cf206141678d190e8a39d41d08811078e4b9c9df85111d1616cc2ee8e830b5e0f3e2aa83ce909b00c46878c43188230f461f853901220b4472f8e590be221523f4c1570ed604c233cc4fd1371188e49783e712510d361ae823104f5040e01e80a30206054422982cb0fd60f2426e8fc31b39040e05b803b02a651a43118103021a19e2081c0b70076054ca3486230076054ca34810317660d340af8d07089a0f24426434d91e2525c684410384ae487401d815328d2166c0ac88f120be1d3c7f3834d032a040c0839438869b525c2da410382b208bc1ae813724920d34216833f0426260406181030839188e45c8153007633fc0ac905f0e9e3f9c68f86232492041c26894390186348a33cc02b008607fc89e46239a3e065467f434d82b204dc48a8a1711dd06561ae8159026e0d3482f40a3807a06546af83c50fd2188c88086790086028c7654623832a357c01e8daf1172188c66f48b9808622e2311c5db04ae155c1e286231b464b9c28885af10261df482e8d988c47188c6cc47e9832a357c1e2803d1b1e24444898dad02be4f34268874d0e9e) (ReplayFast.packedGroup 6 0xbc60a9825681b304144a0824d2512027401b80d90b6a491c1788db51d4e3b5c65e8141005e46a446691790f0e079499442f1813a1ee43c3810302f220ea06cc24d2512491c42786c700be0d743b2814101261d143a1879b1fce215c26b868d01b20bc496e8329087e055ca2d48579d3e13f42cc47659b2236b426b89fc8d8f13440af86c70bd21d9442aca971d651b1e36388a50f41213e12692890796027408181791076017c1ae884f0282024c3a18fe70bd6265c053836d098e2ab427f85df1c9d213e41a83a1144520ee268815f144a138c2de88608f432a5c6cb410587960bd408285b50f42352445e8ce28f4316d441d87a10f0e1ee494a8db48f7343f446e85e91b4d1e1e2da87870af21b1a3d0c83b0b6a040c3d082150f7236d2426c15f23b61d7c96e47879dc636bc268815f0ecb217c7ae929a820b0f2c08282f5848a068c7f583b7029a0cd210ac159117d0416082894082cb08ec11c8cda820b00fc1e5809d020a118426b883b042a1e1c3b281330ada068c435801700822b1c2f58165261a1d143a182f50f363cdc02f863106ba1a3421f945b0651059626b84032392017c6d2816528951d96082883b0f0e11843b24787a3521faa3b2c3cb017e01c212fd30d05ea017a082c10502660f2c41d821504be1e1c36380930ada068c39e886b0bd63c2c020917b0cb32114767425f8796096e0538477076d041601f809d020a52a408f947d220a08543b28c350e9e04dc5f84105807e027441d81050f0e02fc5bf83a10bd60834a0781a310d6005c56390a905ee4cea038c03f076e236c0388fbe842b08e446e8a9700bd041604e810302f200fc3ae810507960e842f58503076e113c228927f119e185c12f825b0cb2142c10a483ba19a441206cc35d0d1a05144cf89ad01b2268a409cd4311963b8a406c10d119600b48fb90eb077e3a623f7c8cb23ee38aa3f5c74f106a47923ecc7d9109d1f7672588cb1a111ee601887a123aa45e476b47a19c962a5c71e47878d8e1e1c3c9d1d5152e38e23c3ce4302b23b3c90288428ee3131c0534765879602740bc83a10bd6265c3a8809d02f21d3c04983b712fe1cf4302815f0f6a14445ea8e3a8ebb106ca2394388ea305644bf474f9ae62a5c6b74003821a000a3a6c76503251d2e4cf8a1712ed1ae63ae87d909fd19b610c9084863f015c05f803708b6236c03f831e8c3703aca31932c831b24dc518818d130517a617a930c832b057c2689185032a34da2ecc4dd089a408498045af9fce4af21e2c35d24250ea626e80a6872f137433242d3805a0564a1b42d1952e36a2167c02d286d095e1cd896703f30f2c1cd898a83e724e44998427126906568c191ea82cb4c7c3eb4103879619b2053c3a12045025e7af80928123041c3bb40679e724c32025c04b013a019c01e808d02ca166c35f804b013a019c01e8097014e024429c8257020606141678e75189a312446341038742095c1e283c725ce4efc28881850e8a204435c8e8b0bba23642da409180620242053cbb517723464463818481130f241a2406180c232d41e382490be2160c1cd83450726241c272406780ce012c04b80890ace09244d88ff1016e0e945dd8d1110de345c1bb82970b65022603380b70806019c02580971a32176c2ec8feb0266053468882d30751019e025809d02ca166c35f804b013a059404b83c50112019c1d28443166a36149b98d7c80cf068c01f80bf0f0e01040538d8519ae35f441f929700ce35fa053c461078a022429c8f230e961d4439f8f910ef62044049814728661e842ab902c8097029c0f9804b0206025c1e2859b013a3fc41249497243a04cc12b86bf016e34146968d210b5e06541ae823120be027c987874d09a210b42eb87b91a824aa447d40a78806135c0f9804b0206025c1e2859b013a159c12494970266029c05b86bf1a0233fc3f780331a0e235c48291e283e7012c4d8810383e6027408180a311be012c2cd86bf128200dc0fc84d102be4f343a5874f0e7e3f9c983885f1c4907e646f81f9072e246471c885d05a10e5e43982d11c7507e646f8257078e4b9c1ce8057220a0e5c86e85e912322d747178e490bba07e22f4ce4300be0e3c0fc81a90bae18ca0f9c04b0ace027408180a30b361afc45c81f3006e17a49e6874b0e7e493c94d8c3503ca21722f4c03704ae017c439835d028207e4168929b0bae1d1439e87430ef63c2c7f3827b1e46417c02081570ed63b3c1ce8773098e1c120f9c04b012e07cc268815f279a1d2c3a7873f1fce4c1c42f8d1e83e7159c45c88731a820b442298cb51a71040e02581f309ae100c4858461210e46a41e28257020635cc1e4859b013a159c35f83691ad610fc42b458ba39a40da0f9c04b2352135c2cd809d0ace1afc45c85e90b1625bc3f7877103e6365a2c5c04b0ace22e42f484611b222ff45ff80330be2235c6d292e7196a160c28c845d08b613948598f73036e1a642c545e9812e336c3f78854814f056422191df014e1f5a1eec9932209040e0af90b1238e0292025c09d00960234081804b07ba025c40985e9016e012a2f4c04b00760f7404b84d70806242c684814d013616d43f7885b0abf11641e489b30fd5012e04e804b08c2028c46f83dd012e157c68488df04ae16d42bc81f905a2175c2ee8e3d0ee6138c729455f8ed6055c82f874b00eb)) (q (ReplayFast.packedGroup 6 0x59e02584ff1c8e1a3482c41639d7e38d426b89f2823f012c6dd8db11aee367c26b86b881ff014c031804b01fe0f2426e8037023e15e40b3835d0282058c7288159257223343a287431dba1dec7f3839d00ae1dcc27f81c10325058e0a0835d079205ac0b181708383175c7d241718282024c3a18fe70e8a1f8c1ae83c9009613fc0cb8157132e4c0472a86ad26fd05ae04987431fce012c0c992bd02b2265c72a4167809638d42da8159026a499c3a18fe7132e16f481a85a8823f00dc26e83c9009636ec6bb8d9f06ba08e408f816709b6265c6df416789fe1d7c785948b1b520e7497380570ee614b4042411f826e056460384dd089a0f2408381930ec21d7c7c88f0b2916246c6d4836901ae1dcc2aa91990bae3e8a07fc05300c6012c03880ff0af2047c1ae814101261d0c7f390110326058e2198824823f38d48ea805e81ff012c6bb8d9f042a36da04bc04b0b6a394410a8eee80a7018c025809701fe0f2422c811f006e02fc0b1857907f205ac7748ccb199216d426b930d06ba1d143a1879b1fce059c8088ef502ae138489784bd05de324c17c832906461a0414a80e907e6014c43581a3043206a47568311059a2924040820e82d7012c0b1857908b20f2404987450e861e6c7f381c106ba078c0ab817102d6065c46684c709ae3b4c7e18cb71a5d078e05f803708b20f24025912f05de1e7419483230d1a0a5477680e909c20ffc25e83f300a621ac0d184271d45070602591a91d7d058e6dd8db11b3e135c3468239028a3f3c0a2835d0fbe1f843cd87670652245c96e411f81fe02740a7811e81ff018c02580ff02c615e41fc81c103c63ba42f48eee83c7012c16880930e863f9c79b901102be3b94201944a8383012c12f8ebe82c736ec0f18db081ff025c04e8037017e053c3b589b70216038c14f80ff229e070411183db0109025e031804b013a041c0b1846109ae170404b8dbb0b6a50cc2bc92b52619025e22c83c9092202fc01b84d708c2041c1e2857907f24c3483480970e86055c7f3912f1f8a3f240cd828f03d6035c1ae8913080601f416943c589ae367c0a2840307891706031804b0b82078c6dd45c189ae1184031804b0af24c342f4874300be3f9c1ae83f90335078e6cf88a51b6d058e08380630096027401b80bf021e04442d58cb71b6232e41848ebf07f20d7404987431fce066c0c982d102ae07ac89782f7058e069c0f18163004516ae0a789b7023f047c48d4589809635dc6db881f0fae1512035cdb10612391c0358ed28a8b46ec6bb44c1898204e40a18d76898351146d844279dd23de46d843099dd208ec6d842d395d609b453d42d189a2135c772419180960b446db418d820e06440c6409f9caa4754779407182b2057c7264063813a018c038809f05e20db427086bb0bda19144738ffb06ce0abc16d82e70e3a0b4c2cb8a6685a7412c4148209a5120934197409f82061622038c4c1013e02740318065041201c41d984270b2e1a9c2de810d05a60c24186c4db0c790c26032830d0b510b4e260809f013a018c032820900e20ecc21385970d4e16f408683e705a6136c2d883090a890b4e04f809d00c6019410480710766109c2cb84c10d4e16f408685a91c620c2426b8e4905a63b52184cb3b12ae4a9c8338b0b06120c3c06a89e08983027c04e806300ca082403883b3084e165c1f286a70b7a04342609031061a15162ef85b48983027c04e806300ca082403883b3084e165c1f286a70b7a04342488913061b2ca44a992a720ce2c24186830f20e241e2104c2090171027e031809d0766027c178c3cb06da020450b85ed0d761384a4984bf09820fdca0b90d0813f01c405b8063076608242de84270b56041417889e101322aa42f585b1013e1512178c6a70b7a0f941788544813f09ac2ef809f1a110bc681882f1165115166a381b31a1912b61fe84ad0b820e42213c1530cf10bc62ef85b50d12350a104c03b0bda13842a2815328d2199206cc155210e2772038c063013a036404e80b900c60f2c04e80370cda01c41b686bb09c2524c03f83b302aa285c26084bf1be2236a038c66d00c61d942de80712512093417840718eca00dc1e583b302aa421ca3e856d00e2068c2138019017a197c1d082092821109e4f28071034600646f889df1102109c03f831d13d51d962f684e10a8919b632480628b130db450b87a685e30ecc0aa9087133d041626d84d71a8d036632480b9073a524c2de83b302aa421c83c4063820a036403283cb013a0bc42c4876500c60bd43f781591019018e01d83cb017e053404d83b711b64a9c75e8c590cda018a3b2c0d9020a01941e58765076e095c1cd8f1101320cd23b2c0650ec91626032941b10250bc6178805f06ba041406c810d00ca02740a9921d059605e42c48787048a1fbc0ac87b9826e25f4815891e8f0f04340328ed705a61f722c4c10502a60364032825685e3232c06c410592aa0366082809d01b202dc2c4805f1a92348c11c86c71a820b2c1788d071a72522c7c18f348d8f1a340a2840311d5162608280d9016e0274268815f0b1234942da803310da34241658d43028a475a2c4c15f09a2041406c80b7013a1b1c49d88a510da16241658d03220e33fa363c15f09a2041406c80b707960bc436388a510da34143b2c14d04ad1b1e6968d1f080647b43d4839b23b5) (ReplayFast.packedGroup 6 0x506c04b40618132000c03f809d016e012ca4b815300e20eb41cd866f01fe2f5c030409980e210fc1d6800300a601fc04e8179009617c44a0899d013213040a5804b249e320439e8ee5103e391a04cc3a1075a265c04c40718006014c03f804b00e2027c05b8cb500d6043416780a481ff012ca0d88cb01fe33040fe409f8006014c03f85f1009601c404e8179013e25041d081712466160c88a8191045e4a6c9408a3b09a23b0c76c4171809601fc00180530be202740bc83a102e2064404c84e30982209c04b4099809601c404c8a3d07be191c52186d50d9e1b7451f8a41265628b20b8ccb50005052e02584c10b1236c204fc00300a601fc27b809f0b060644025807100620df48b887a9026a3c2c8f58e3e823f0f841ba409f80060f7c1ba4099813e36fa03fc0030bce01fc2e3814a80ff000c08f81e1013201fc2b083cb0bce49f404e814b00760da42cb829707360a247b9411f8132000c03f83cb0bce158404e811f029600ec1b48597052e0a242e385610796179c93e8f7282bf0f2c1db411f8132000c1e585e70ac20ff428d85ca8133000c1e5856102960da401d807f0bce014c04e817f25a2047c0af80991e4d057e04e800300fe052c01d817f02be078408f83cb0ac20da42f380530a7e149c29d85cb0cee117c1fa83f714f2203c4b5902b049245a4099817100be0d745978275154e2a942128aa882e313448c293fd152e340a08fc8b3079615841b485e724fa4a4c2c88313023d02662c880990ce2117c0e683f50c35057e001814b0bce171c001814b00760274029807f02e205fc0c1858f013604cc27b83cb0ac20da427287150bce49f4459870d259e1bf438383f707ea1a041f284c71d22057c0838b1d032a3b3a0c1c5e7293505fe00183cb0ac20da41cd83d107ee438a0afc09d00a605e40bf815902be2c74721417f947e07cc2178a3882e30f2c2b083690076179c93e81530966113c228946906a5052e04e80b900ff02dc03f817f0006014c04e816b0742421c0aa82f10b7a277203fc00302fe02740298179210e055403f80370bce158405383a1248e052c79385910e1a1a642a993af00fa1e7a0a5c05302aa421c04e817909ee1d44029874f0296060a03fc4e503c201fc1b6817083071e4c721417f800615841bc83cb04b602740298179079605fc4cb83a106da16f40c68159030625f20c6c0530e9e27740a0805f152e38b20c1c137026a1e8402f417f813a05e41ce93c706da16f44ee8a2d02be20d40a0805e82c7012c0b18e4682e3060c48f818d12f905ae1e584e1133a02e20b3d105071e4b9a0a5c0531f021faa08fc69f24fa0da445992790c09014e00189b100a503fe025814a80d7012c6a58a971a79018e15c82b502fe30e2029c0530006018c07f88c300d6012c08f941b0297232c772411f8096352c4588d4481ff000c48c876b02ae014c031800300d619cc1dc83c7009600c40528a9727de352a052c04b1a7a232c76c406b809633944658db680c7014c031806b078e0f240c891a9012f012c04b406b8006230c031805300d602940a0804b05a2493c3a18fe72352219477240a580960b446d88191014a36da035c06300a601ac029804b07f2014c02580311d7e017c20188f0812f3b9454b8ed280d7012c6cf4063813a114c03180bf029e1dac01b8eb7079216ac14f8c59058a12648a8406388a60dd4001405380a626c4001405380c6000c2b083cb06d210fc2158053028a025c07f8c8100d503fe001842b0ac20f2c1b4843f00c6014c0a28c810006025c0a283cb0bce158481b87d7248e4c7c6d24097828a025a052c39d1099025e0af84d7206e025c3eb405380c6000c2b083cb06d2114c21f842b00a602946a08dad0282413a052c4d102be025c39e80a50282493a052c8cb19bd014e001842b0ac20f2c1b4843f08b6114c03185e700a636b411b92470cb1014e00184d102be014c0a080970ebe404204bc3c30bce3c2c3e580a50942093c356846280a7000c2f38053220a0e743b9841d02960d740408a2c80c7000c4d8806280d7506c67040639282000c215805f00c6000c2b083cb06d210ac87e806b1162365a035c453087e0f2c1ce91db063e1f5c099903680c72504001842b00be000c2b083cb06d2114c923885480a736b48f08da28007012c0318053023e059c0b880ff00d6025c26b816b1ca2000c6a7416b89ae012c35c8163a836342a04bc49106ba012c6a28e470b46043409b819327f61d8a035c35d0096025c168816302d61ae40358e4c82e3012c75f8e3509ae02dc0018d3282cf014c01d814d0136157c029803b029a026c07f816706ba047c031804b013a0b440b58273087e05c46a7806b1ddd05c602588a50c62352c3f087670cfd05ae0258d4500d63b920b3c11f00c6012c75f80ff283634ca08fc05301fe047c01d815328d2246a0a8c1531235047e08f80ff00a6018c025809d02f201c40a8835d02a6058c086806b0f7239320b1c04b1a1608546a541518096018c07f8d331196017a08fc053023e0544a33891a823f014c04e82ca81ff02dc029c09d00a602e2035c10d09a2057c64d91810331014e031804b00a603fc08f816300d63ba472884d702b223cc3b084fe80d7012c031805301fe047c2bc816306ba0554843809d01261d0c7f3816709ae391c03581590e96064c126810711a5))) (q (q (ReplayFast.packedGroup 6 0x3484152d22f0e8a201c88741d3815e350c13d82cf0e8a201c8ec8f150c4213dc3a18fe70e7a1ed404385570b3613e41528d37077a4de418886cb03a60c4c16880030cc634dc1de8cf3079a2f2c5e78bc9179a4a041f787c726b60b1c12e80b1008228a47b091bf1a2a10a430e87c0858f0b1c3418a4c8627000c2fa8cf3055a082c32d854b01a214820e9c0030d9634dc0d18cf3079a2f2c5e782c1055e0aec02d8259040a42440fa81570a220e0c68a9281234a104420781350282074a152c003015e350c13d82cf0e8a201c78a84f70ef61cf42ab8cf307360f4c28f82a504fe0a0412781f71f120b4418383119a8e4f9469643078bea196c2a942d180062f2c5e78cf302da468c6828b9f1a810b3e04994071a2902be13d82a5000633cc1e68bcb179e159c1b480af1a4202cc66f8d1505a21d143a1877b0f363f9c13f824f059e17c4696940705a634140aa949113c6350481584e1125e27fc219887685a7116c22e8f73180a1a0434c832921660bbc80342d19a2a501c3cb42cf8006345467980b319be0f342b3836906da501c2f889e302aa048409180b10036061a057c003179e33cc0578f5319be093c44b42a59a5a0a261ae8d1484f7000c13d80b5016e357c11b8dec84f709cc66f8275846e34b2139c003016633ca132c0b319bd088e111836884bf2cf47b38b3a84b71bac5b44247875a243c2454223866207f425d42158ace22e414b8f2d0609083e306845703fa111c25d41fd88ae19d41b441e38bba44fa063c5f30ace3d4c5ce824710fa0ce4506869320ce00fc06381e283e7024c78391d883df020c99682a5180907ae55c83e51589078e7a981a3067200940f7826483c32874539818b14c9075e2ac855b219d074e331844b0d210736268815b249e1cf43a187cb1fce45948d288248383512c7d6929683671d1c0a54197889222d20cac23716f5064620889fa82c33af40b0418d821a4ee20c1c67f203a47fa0bfc5db1f5105c694b868d06ba05c440281f70f3220ac7f941718bb64a5c1ae916082c709ec2d0828082b300fc47f805903ad05262b685e71fe2092493e85e50291052e9328184827b050c09e40ff86da16f407f41498bce3c9c7b19236827f0db435389e682630d74346832881ff21a451040238a3a008a077cd0d0d0e340204fd01900c1027631b81c880ff0f2c2f385610a5e14ec20b832b10621642035c149111a1b7436a8b2680a71be429784168097110c09f9398808717fc87240038096000c035807f00a639fc04e80ef1a36010c8ff87b30e76436435f8e6080ff000c029804b00d639fc7448403013e361c0778d1b23fe1ebc79b91f71cc239b4346807e81df012c001806b013e02dc6c3409f8006014c025806b013e39fa04bc5eb0796146c1cd83910b9649ec25a406b879601ac2f383b7087e025c12485c7246e13dc34080ef29320d92077c5e70b8e092491b8635016e3fc41e583b70ada49f402980031a2a00b41a292d10a0239ec72d90b3078604c43724097813a02e40358003012e491c3478c31000635ec6bf8033115e1efc6c1409f80061a3a04cc03724ed025e2b6809880d701ac04b809f014a0f2c1db856d00a6000c07f8043005a47fc3d487b306c21cec88e85eb03ee4c7c0778e5881ff100c1e580031a32343c2f584fd23da08d43d887a9100e43a468e931f1a26146c1cd927b07220f54a1e40ef8a360e6c71885cb0aa212b438184e4814b0f2c17a409f8796014c0018d151cfa47dc17a8e5a812f2504035c0b70ada000c04c809700d6491c3478403000635ec6bf84fd23da08d488387b11b06201c0e990e91b1101ae0018039034615b404c83a1248e1a3c2f584030ada014c0018d7f00d6000c6bf83bf1b06214c07791bc81330f2c02980031b0214e42f59247108a39c204bc0031b0a250c9e5407fa32a0e9447a846e80d7074c6c484d50d0a177c5b88b630d422d4a029c04b000601ac634805302a2012c001806b00a63a141e1921d0fd202dc68d802d153607fc1228e6080e3054c01d8397016e51a2035c64900a6289c1e5806b00ca014c001809d02a60b2c12b80711d0647dc17a8e5c80e3000c1d28053005a0f0c0988847153607fc17a8e5880d7014c001809d02a60b2c05b83a51a2e211c12b8d1280a72504035804b0006014c6c38071064e39da038cd87074246e42eb84dd079226740c28745100e14e474484dd089a4f0c34083cf0af901ae025800300a6361c7428c6918d6061439e87b518f239dc1e392e70a3201ac74485f10c6501ae029800300963a146c381850e7a1ed463c8e77078e265c74684cf220a1ca420687cb0e8a201c1e1809d0bbe20fc7308f79221e0ffc1d3810b0262127a029c05312810186229836880a7000c08183a5079601841d4924700a6179c2b08003074a14e40c288450e7a39cc1838e6480c3040c1e58003074a17ac1d083a9248e265c029809d02f2000c29c856d108a39cc73a8e790262177c51e40538006360c4238d7e800701fc029800300d6058c0d981590096351475f810d146a04dc1ae874c800702dc030807f00a6000c02583c90be20e844ce8b5d2372131c26080710096025c7238c810ace1ada04bd24f0e863f9c025815913e6065c1b18eec80e3012c2608d771b6236fc0ac87d90a8901ae001891900c301fc0018099016e525c0a9806100d6) (ReplayFast.packedGroup 6 0x528c24983a10066083423080a30932491c2f593c7036e120422b85df14e900ce31a838b00a215640198457268613f48fb82351e6a126424987b10f520f2c2f583a1100e1f2c2b682130896013c14285cb00c21682109d1b90b9643a424084e10cfd00ce31a838b006601442ac82130932028c027840309ae431422587af1e6e477c46185a0842718d42ac81b70b96013c20184d7218a112c3d7842b1e6e477c2d041b78ac20f2c2ac863500c216840c0844b0236157a0c0c3a90171059e8ff8403021a1ecc3e6873b081a3b2c020839280a302e431a838b00a2135c2308037220a0e741e392e504f611bc28d8499080622ac22b899d0be20604225872909ca110465a81670abe0fdc0a2835d04622cc40db846b11b6084c3ef81550f360b4a0c0c3c707160e74972851b0932014420188ab11de115a028c0a3248e1262027c40309921104152865708220724003837b000218d47b08d350f7606043e8843a800f10441dd8403099211043d487af0f6a1f2c3e88f371ec20e0c335849d087210ec23480070012013c02883410cc2186416c934d07e21e3c27585f68393110446492568027004c34184928027118492385590bd6100c208801316a22d6c0af83b50392027431d8b5f0b222d642bb8456802700dc248827b08de1084009933d288e106c15882bd01d249dc2ff820d22b11a0e201802d270a04342ac88710f9919fe93984808ce34a9c0898aab21e919b687d8c3a8ccb0c7404244af895e4ac2331c4db0bbe20ca001c0030ff116de00185b68cbf000c4d446598006309a32bc00317c518d60018d568c63000c61246218006373230dc00319ed18360018cf88c0b000c70145e98006371a2f2c0031bf517560018dd88b97000c6af45c1800630822dfc0031bf916ae0018df28b47000c6e145a1800635522cfc0031b95165e0018ce88b13000c6e2455f8006356a2adc0031bd915660018d5c8a8b000c60d453f800633c2294c0031bed13fe0018cf28983000c67744bd80062eb225ac0031bbd12b60018cec8943000c675449f8006377224cc0031ac9124e0018cd28903000c6b3446f80062f92231c0031b91117e0018e0688af000c6b1444b80063582223c0031c15109e0018e12881f000c6ed43f9800638121fac0031bd50fbe0018dd087b7000c6ea43d1800637e21e7c0031bad0f160018cf48787000c70043bf800638221dcc0031c190ebe0018dd2872f000c6ff43918006383a1c5c0031ab10df60018de686cb000c6e74361800637a21a6c0031bc10d160018de28673000c708432b800633ea193c0031bc90c8e0018baa863f000c611431380063042188c00318550b460018c1c859f000c60f42c780063032152c00317bd09ee0018be084e7000c61441cd87820732135c2a30d65031616283d7018a14da08bc117266504c611c814502621e6c3cc87df100a43020b6d2f528ee05b42df41598a120562071c0190022038a132c2610ada0eec20884c907b211043da87cb0cd612740ab86ad01621754020838a83e71084a23841b267a0ac42ff865d04d107be3238b86837706ec2308065032214a20e9c59b06c61abc26988928377000c05b91b908c201940c88d6103761a040e98e090aae08ec9e941d38006375c34e85b109b638320ddc00307d60eb42458133090e0ffc8dc80b7104a35820d8c23b03e5064600180af0bae176c8dc81b107d61dcc05b83b9075a06ec245848903a637647048dfb1ac616d40a0933d09a206420e9c0030bba166c34b869d0b520db43608ddd1c1a359c1ae8141010e27844f4859f0926451c92741bb815e175c0d883eb016e1dcc8dc85db0bba028c00181bb035a38246fd8dd9000604cc927873d0f960a140a78dc8835b1a740d641bb8006377470684d10c7906c600185d7237217742718e0d078206c405b80a28363000c27191b91c1a37740d881330902120c0e6919d1b9906c600184e31bba16a41b685bd028227720d6c3af075a0c94117871a818f1044a288f60815f02bc063827b02c702d400181b10072176c2ab859b183e308c05b81a31abe0e84106803125363ecc3a288070ef63c5427b81d51bda238414a81630bea09fc2a9854d2852093c32b828b035a0bbc803905701821fd20d8c0b7016a000c2ed85571bc60a946af416380060d746ea40c7800602bc063827b02c6380c00185f11baa02dc6af929b0e8a1dec0e9824f0f361dbc0188c311bc6159c6f6942906ba222c0d8832d05161a0417785910376061a0d8c0031862378c05b8d5f036245c20e9c0031862378c6f693091ba9058e05a80ae818f02d40018e03016e000c2ee8e0707422d747008dd509a200dc0018e010bba381c611859b018e000c1e08dd51abe021c1d085d70b36378c11993070e8a1d0c3a3877b1fce37b4a14835d25aa066c6e38107017e058c0f7918701d1058e02b8cb50e0a10fc0b187c8815f09cc66f80af0bba351c2ed8d4304ea4a6c3a087ad0e8a1e6c3bd82c709c235041e0826503a609aa163c00303a633cc0598cdf015e176c6a185831a6e09d494d8f3f077a099405785db1a864a6c3a287410f361eb4135c251000613dc6798d1517962f3c2b381590b22348469694070d020a24757834c84cb000c05785db1a86021c67983cd04d6168494d85670e7a46d41b441d3800633cc2eb8265015f02bc6a1855703a6)) (q (ReplayFast.packedGroup 6 0x12841e688ba82cf048408e8d17002a346c25085830be202cc66b868f1a2a138c68e86af02cd048600a8d1b023a06cc68c411d802a346c25080b319ae14e43478d150c721554018811d1a32176c7d98681003d047625080b319ae1a3c2058d14805f0f3422c816f1039008620880a2803f113426e93c2802b12842b68261002a345c410801f0bce119c289842b04c60074388401f8ada128400a8d1706f234540598cd70a72069c04987431e6e1d1440382611042347468c868521b60e9c8454015894215b41e6811d003641bc00a85eb0631005625080b319ae04740d18d0f005e006c83781570352005400f849117762edc0de83a502f611240108d19258a1cf43e585eb26461f1468986ad07761044251402181ea0ac4130856d079a179c233851310f2173c0409151024211ec23b90810d6200820dec1031a2a128405981bd19ad047625080b319ae09842b681ef20de047408182158d1e345208ec157045a0bbc25080b319ae0e9422481850e7a3c2408e813b1a2107be2b684a104c208b405481ef05ee17ac38841ef8942017468980b319ae14e40f781031a2a34440a3809304ca1cf20f7c4a1079a0edc250856d04c208b433e9066837b06f4689805d264506f65da8bb90373001c86341b3894202cc66b8539010e176c68b83c10aae00c40d988431f66345439e86810f1210fc0dc8d1d0d0e34420dcc4e3278506ce68b83c10aae021c0d990ca834f04cc39b813c833b264c952416789420f341f58d1b0bba1b2c5dd8bb7092213940a48d130cd20f4a0a4c491070210440f981ee823f0f3432340ffa8f631ea063c5dd28f1026e0018005077d02261dd80c680a30f5c2b2402b815e3512005c0b30007002c1e5856106d2000c1bc8050800700ac0018a27078500ae001802b00be0f3c05b8183078901462b281488057118400583cb0aca15840a483688017000c0058311088e09cc1e489b10b56103c2cf8137292a0fe4221800b23e60142001c00302ce000c0158089016e289c27f4089849212444d885e7079648dc90e83ab0ab60d741418065068a069c0ff80888057124400583f9243a0b2c0a9824b016e16ac20781790b3e0df4306835d026e056c0ff897d13da25d2001c00b000616ac20781450056014605b860c8007000c26489b1016e128401683ef11ea110492c4003899a014401585610796179c93e8491136205e405b8323118213041ae82490a0a48dc0018a21144a1c5407f4051936216da015c44123e5002e4d885f10492171c27b802b00160c140ce8f29049225e4028800b06820d92028c02b0ace3fc40058249016e25e451383db063e156c1a2835d03fe01442f980891d821a643498214811317a41ed83c302f2056c50d89ed144101461ed855b06ba0db422f85dd0be22ab2015c567049200ac0b38979034e26841b685bd047a25e42b389a10112177448c8681285e005404d847d09060dd402883e10462047a0d3c55b04620d120b3ca2707b502262d4823106c100ae124802b034602240058183049200ac00a809b02660b3c005411f83a6017a044c3ef04620d92005c249016e21d401581a30006092405b8875243a02bc01d84c109420d7404d8089037a002c780811f06ea205c55885f10b4e2ab208fc3c907c20c941ef83c5283213345544089849202dc43a802b034e1304250835d0b2e0c8c25e859b067e3b3451085f102b602241e2402b866a047c182400b8ace06f454794191d820db2002c00502ce08d41c5802b03fe13f478a88031f2a1db40dc800b25f90e2e05b800502ce08d401e86c7098105c60a284d71349059e002803d02ce05c48ca834082e3001401e80b702e1059e002803d016e05c4002803d02ce0d060c184b482cf001401e85b702ce0b3e9bb85a282cf00140b3803c82e313042568167847205140b8400582ce00f405b84a10bb60b3c1b288ab03fe13f41f783ff21c20012167d19502cd097e455832682cf059c01e926d06c9059e01e80b71fd604cc25083a50eaa0fba028c3610b360c9c26986af04bd00f69a180b7059e00f480484ac807b023401e82cf268602dc80485db021a01440b3834d078e4efc1b084db06c64f049538f1922250b667c887ab26ce22dc1bd42cf811a00f49a180b70aae02bc1a285db021a00b416c872d09ee0b3c29483bd0092427439a87330e721eac3da8fe7232a0dec2f4855b237e1872167c0af011a00f4086831f059e0f1c1cd855b06ba0d04338820b1f690d064b0899912a50b6611c855a85a7134426d83b8854b04cc95e42138116110c2c5405180a20e6c0b393430699059e2ed855700924d0c0168ecb21aa1cd41938f910f5647fc1bd834507fe466a028c3a1268612b2019c049021a4dea009c0510b96100c00984990066115c31a84d70382157a027c02d09ae059a009c213054a138422584c70c6a01442e5804f0ab20e6c00942a58066115c02885cb09021a142f582a505a6177c5b842d380a200cc35342a587ca084e10984930c6a00cc22b80510b9617ac1d084d70cfe09ee2ef8b62842701442e58635042616942ac4213805a18d41e580510b960e6c33f84d902cd00ce10984990bce0f2c019827b08de1412109c59b0d7e00ca051cb5b07ca2e02028c213006611840518499079601440fb827b08de140c1db90970a1623e2109c03f006506de2858c9480a3) (ReplayFast.packedGroup 6 0xf941ef84c70be20844175854903920da41fe8593087e226c0358d4683df17c402983e5029201fc01d80b900a208d20a6c03b0be2014c05c807f00a2137427083e5029a154a0e4c561111d0536a158c0482930b1415982bf05861824325940f067a1424108407f807604e402980b907ca0f7c2f8807f09c600540a6924f02921d0c5e88d4d1fce01ec4128363257a352c21485dd03e6091a0a6c6730455052600a814903de00520a4c1c91a7d01fe09c801500fe34e49ee8d3680ff014c09c84e5007602e400a84c70d96021c2f8857323523504057802b04ea0eec208846725024a6c21f872f0802101439e87410f12028c3da87cb0f5a17841c1849d04a2205433382a680a704e403f803b017201442f881a7079a00541f181490ac2119c93f842b04c60a5c077822b22e213dc2c88155042a014c0a68363020a27cc6a342158ac20d9c1b682ab0b720f520a6c9e1020a014e35d80530e4905268d4802a80ff17c40d3803b01720f3400a8139029206f434e85bd06da053403f82151a9a0c446a5407f8d3a119c03d807f08fa30d43778bda842b06f434e81ef83de072644e81c883df16a408d81c98ce603ba0a6c69d178e34e469f807b1ece078c69e4149802a05248d48d36829300540a4802b179e2f2c6a0856108ce01fc26884110e5e2e0c8d68d0508ba116c2d9822f25024a6c21a8743280e34b47f38289033505268d48014827300ec66e8139029200ec0a68cdc82cf1f5499e8268827300ec66e8149002a059c1f284e119ce0d8c09c8ce50bba0db42f88b24827300ec66f80150856335409c81a986da05544ee41678076004c028801519ba052466f84d7174a2ea42f8840302ce33942b084670856084c04e8cd5027205544fa4167807633740a48cdf00260f342019233002a135c2f881670352336c0a2835d11863354118815523ca08f44f0815711a1052601d8013002a2e942f8807b19ca052467084dd02ce1a7410a414980762e94009807b19ca00542f884d1029209240f741498076339400983cd07ca138c67385dd0d5e05220d2c03b026604e439b8cd4829b00ec66f801503923382080c43f195100ee0598015020213fc01d8597027206941e580030c36100c8dd87db0f5a47b417a84ac807702cc08084ff0006186c00a81a5098208e41ae868d007605341d980bf078a3d6c7f685ba820302cc0d2839d07ca0f9c18c810306560bfc3d386bb05e204040bb83510e4a14bc2e6432b816606941ce83e502060f142cb80151c6214fc08d84c0863302cc1ce83e707ca0054001861b06320caa1cec0b3002a0694001861b278e0cac2ef836320460e4e1b6903087170f94257437994fa052a1bac00306b746a40094353889a0f247e1907f07e634c21a0c23b27ce3eca19fc7fb11c50cde016910a864b00d4393432384c215b43e28f591f6d05661dc832506463b6c0ac8ef1066e36e40148fa10e823e5484e8e86866f02cc1dc4325816a3532191c3b9016a35340598db902b23bc47d08745100e0e6c96d92a507a63bcc6fa8eab063f00fc44f4159877202cc6dc8e871986331405a8d4d021a4ee40ac8eaa834b0694002860c860b0f341da888903fa13120d2c0030c3503be0778cd50166165a077c987249e1d0c7f387450fc606942cb83cd104a100c68293bf1a1a136c1b192bd086a0c1468485df01de1bda182c597079a4efc6868bb100f648cc2f88d0b09ba17744ca8d06834b165c0d28d05016633542018987104906962cb83051a120e6c05983e507ce33544c3924f104a08ec3a18fe7063e34041ae81a5086613440c98d0702ae007c3d386810362342a0d2c597016633544c3882507fe342418f8d0106ba493c3a18fe71f62066c0ab843508520c8c59b808103490c8e68485970bb61c4468541a5834a0cdc995919908410c7e686831986c6177c26d836d166d0c162cb83050b2e2ec44c39171104a13dc1ff807b0be2342c1f28c2f1a1a0c461b685bd0bba136c59b430581663352167c3cd0bda09ca141c5910c6e31b2139c261119d09962f6922684971f1422c84b70e21092634e8166848f0db4599416782ce069a11ac56704270a5c1a941a79e9206ca0b3c015034e02bc8d48015034e02bc2c18167016633741de84d7080606a411a823d039233849078cd523be04e422182130fae495c2ce90728393100c26b81c9028a336a11ec40309ae3374206823d19aa230c670872f236640540e4423d8806135c1de91df0272084c3eb859d284508d6057801502ce02cc20184d719ba2df411882351cd63df40408726846b2e049078782846302bc00a84d702ce02cc66a813902aa27fa0d4c01509ae339c2ee884116fa276c7be9435170225c42178a450349069e00a81a9034e06cc05981bd042b339c26d81ef802a339c2ee85b0837b325c117929b27861d041da87ad0e2e16420d9c003017106a69198f49048e02e20d3d4ab180a14ec39384650a0213dc949848b026645c40b383cd0c65059e0018492802b2edc2508bbb0242059c05983e507ce335c34785391a2a005434e928127860ffc9498c2e802b12840b383e707ca047468b80151a360f3468e86470d5e17741ad4167834e047468b80151a3606a468e86af02ce251468941a783520fa40d341a9824212841e685f301660fac66b84e30429069e00a8d1b1a3a177408e8d170d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x27c0ad81151f7202b4518811709a60f9c6a985db1465045e2de8a2c822b114422784532266049c87f82bd1f12108c5188a37092a28ba04fc0910076338402f81591a9604d434381b081130f34028803b04c2040c2f588ce800f014401d800719c5000600083ff25060144090800107fe014441281410b690006028812100760004672809119c20f04044805119c6155c00983cd174a2ea4268811519ba10443c68409080e027c66a411580760ffc0288ce3000233944558cd90122338426883c10aae004c0448407022a0e6c9524115807e024401d8ce1174a2ea4009840d0e5210743c690c305624b2a044c00107fe0244028803b005602246718ce119ca005426681c119b5022608a80890bb608ec000802b0aae005404883ff0d56333c02f4089802a0ffc028857901110456000802b07fe02440288d4f1a9608ec35581208227050c09040018002024c1ff928081270144117823b0c363f541198d24811302440288d490d56350a003c09100a2352444e8d50800300ec00983cd012233845d28ba900a2338c00385d70bbe339c0008cdf09c607e400a8cdd267a13441dd84110812101c809806100a6335423c878d0aea2e12003c03b07fe024c66f81130bda0006048803b19c213242208ba3174e004c45187c519ba1ab400390c500020222089c03b00a2338c048801319ce044c27e8cd90bd60c8a089c03b012233840288ce302ca132a049c03b0122338400a84d10076004c1e6809119c22e945d485eb03f2337499e8411170211cc507856b00a5024601d83c90122024c66f844d076e00ec048809319be11345d28ba90792044c480803b0122024c66f8407022700ec048809319be0f24089811719ca176c0098639089a46643408115023a4efc1cd816519ba4d9c3ff87b5007e092489c411d822a00ec048809319be466402887fa822b0474089803b0122024c66f91990d0211341e4811719ca176c5d28ba900a214dc66d816506ba4d9c404877d050207dc01f81b6822700ec048811719b24d0c67240938076024408b80930d1a336a049c03b01220474049835d19b5024e08e811309c2135c04881a50076004c08b809313c2280c3898265022a27fa049c113023a135c230803b0122004c08b8155005e024c08ac5db19c9044e08e84d701220694230803b022e014467383630bbe1a1409f8155012700ec0488013022e0474a268cdb05de04c202dc1a300b6081412c81f48123045c11d803b0172024c94083ff0456045c42187431fce1d143cd909509ee42b401883c904ea024422686392332155434081b11f66177c08983b71aa5044e1ff811d2332137407780510d36044c6938d1f267e20ba089c11d07fe466434084dd01de0e6c1e48051007600fc1678d3306ba4ccc1968157052a3f6c0d1901f0d7a0454105875306fd024608e827501264a041ff822b022e210c3a18fe70e8a1dec84a84f7215a46a408e839b022e0f2401d802b17962f3c69085eb0122351c27086bb05061ddc14480f9177a044c172872485131aec8788e69097e14bc813829a8507140c00c80bd018237c477f877903b209ac30b40918cc64af400c809084eb047494083ff0456045c42187450f36414ca2682ef020a00ac696802f0f3a351a115c11d0266050c115907f0e6e13fa124c40d1be228a402092ee820b050c8794093879226bc01d80b90492041408e85eb006a175c08b83c920d200ac26e844d0c72088c11c855501261d143a188070ef63f9c2be8681233229547be813300ba198a049c051012604cc33c41058492045c08e810504ea20243a3926720a603ba13ac3c9049200d422684dd0bd6088c31c8bdd1aa6045c8ec868123320fcc31f4105823a17ac2eb8117020a00ac47285a884930f241f591b90492047408b85df04c70d8c1c94249823a46a46a342478bbe3eca11ec3e70c79045e08e81170bea0fa41f38051061a354211cc2b1057a0b0427a8624822f014411e8d43089a186c11c811d09ba0f2408b82230c72353c6a885dd06c600ec6718bd327921d84424901b06a604cc41283ff23321a0426d942d257908f6028811d007646a4671411780760144671811d09c208e46a780870c3646a46a1844d0c7246e482993c90aaa0e6c684822b0ec234ec95c8825077a1d1439e83ff0f121e6c8cc86810b6a15e41ae8117065108e6028811d0076338c1e491a90caa350a11ac4c9109508c61f38a5880cf1a2411b8066820317cc080421587d22cf20dac1b5012907be31c85870141069601d8013034a0472033c4d90286019c236419d87563cca0a4c5e70203138c34e81bc80ff00ec05c4051807601441cd8959033a01fc2f88051073605241e3803b002a02e495283d3295214643198cb5020200aa0cec0510b060e6c01d819d017101fe0288583073600ec00992a5132600ec028839b00260f4c28c92a50be22e942c18149078e01fc2b38f1d03920fdc33b8f73029907261cd83d30a324a942f88f1d07ee10740a6852501021c1a0a6c2c911a904e61cd83d30a324a942f88a7f059a159c141407f80762e9431984e480a70f341b440518272014c00a807f09ba01448d48bca80a317c402983e5029201fc01d80b900a205347b98567052d0536398805300fe13841f285f1029a1e2c0f7868103920b041578f1b06790726029807f09c204e419d84dd002a) (ReplayFast.packedGroup 6 0xda4a6485551f6603ca038c5db00fd005600a803c809b46741d240159356001600980b7000200b40388067002a0b2c0268005013605e423184d121aa056c2f283c7073628ec9df83e90672177451e4071802602dc0008071022a1752038c01300e202dc0a98257000200b4052809f23ee0efc86a85e4813f0d3486a8326807b01e430281110002045c1e1809f0026046c01e409f80f2181416885c1010e08ec7d0921925021cf43a084f909f610043da8f95269214a409183f9035e202c2ad809f07b5048e03c932300823b2c1ed411780f21814088800100ce47dc1a289ab07920bd4009411180f2181403283a1011202dc2f59247002614a411d83db10864a0485690950e7a1d043a183ff068a13dc3da87cf1fce08342a9854d0ca6144441e83c3022e10a421281112312257c270913a8223019404480370222524c22f941122764af409993d6822f08341d080370712010404281070ee210f208ac117022901e609885d50b6a01e40c1800080f3048c03c41318262048c00980b723ee0002098c123002604c41e580b7000204fc17a8364827f04c40528171096904c605b802a8247048c11d93ca824746a42ea41218a6a14ac3ac411d884e22742cf411b879647dc17a8344807b000c1fc803d0c09045e1e582450206206a08ad1f706c9044e923858882130e8427185f50375027e2ed823b00524b143a2877b00761d0c7f3835d1116050482e820104aa1cac0ae8109032501561638313075e06e41e7403981e206fa011c023055e0e8410380390be215342a885070cba4efc27181ac8073081c01c83a100460154157809f006e0214083857925364a043a0874307fe1eb47f3825109ee15342a783e90bea3c6c19c82a5091d027e11d809e81df22741cb409f840e00e41d0802305760abc0ed82c100ca425494084f707fe15342a783e90bea3c6c89d836f045246640bb82d303c2080c57f4039810e008c97382af00720ebc29c83a1040e4a0494d83ff0e7a1d043d6825109ee15342a785eb07d217c42fa8f1b081e0b5c2ea403980720f6a04cc1350282168a03cc0b70025008e01180790071024604c8446807302dc3478012804701e428f81ed03e207a401183a105820194044803923721084048403983da07c40f4802300f2147c2958523075e00e4207409984be0efa048c3cf075e103c208819116b501e602a83a103d201e40f680370cc901e603c80b706b501e60f483a100aa147c0f681f100460194044809100f202642fa852b07d2226416a907f0eba16f494f409980aa07b4048886b00ca07c40f4802301120e8404c83eb05aa42d204cc3a100ca07b40f881e9004602248dc80b70026147c15d82af098e138c1b780990b7e111c8d6859e813301940c888912062024e1368a74812307a41d082bb055e0adc1618098811302bc1fc403987420ef40f481ed00aa154c2eb85f10baa00142ab934300260d940438539007202140ea83e901ba03549e5922902c501fe2ab834080cf00540d98067000a02e2033c02b0c0a02e432c81508077094c0fd827c805702e400a80050006175400081830b69005600a8001081e0fe40c185aa802b00044d5801302a6000c1c891f71fd60df2000c00100fd001e2d493c500bd00060038001015e0244028803b002a338c6708cdb0aae05942ed8faf024100560038001015e01440438089006200540158113012900ae04887450e7a201c8d7929700bd00560188089000e0004057809100a235242da81470369000600383cd00020244028803b0056338c6a48d431a9e16d4049844104c2051c7f280150062493c17784cd06ba019c3a1828b1aa23f9c14a85ed25ba066c4678157020e02fc274906e8057001c01d802b013e08bc7ea9284813f00ec028801504c23f9417780070122027c6708cdf19b61a34966835d028a0a643ef409f8076014400a82611fca15b400383cd0062501c04a87410f5a17ac46785cf05ee14740b6809f0a66149c43b8f350806348414e9038813f0244028803b04c23f942f587c5079a233c17b856d0b9e14740b682b10a2e0be47f18007002a501c97a9477000210841ca8617056202442b685eb1fc61084028803b1fca3d6432d85cf119e000404f86fd0e120edc091887f05ba125a04fc2b100a200ec453895d049a086426182df007e3da2015c091007600ac6a58d3319ca11040a38031046902260288578800f02241e6809100a200ec00a8007098e138c08f85bd06da027c0778ce319ca339c66d81650bb61abc37a40ef89c6027c0288031022a34cc6a78d53113a177c12180ef0aaa018208ac5bd098e014408a8d510d5e08540f141158bb640c204fc09100a200ec6708d4900be352c0ac80310aae176c12140078112000404880510076001c0298489090e04cc340809f19c235240d88d4a813f000424386810912005404f94a101dd027e0998555002a01440458449013e00c42bc80950e7a1d0c5cf8fe70239027e028803b19c633940b291e6800f005404483cd007610fc22980ef000e027c08a811719b6046c66e4117802a02240288031026a15e404a87431fce045c08ed4911a65045e00a8135039904561e6800707364efa04fc08b0122014401d8ce11a92352c01881350af2025439e9379277e0e6c69c4007802a0db422980ef000e114404880890d8216f41da80510076)) (q (ReplayFast.packedGroup 6 0x528202bc0030b3213f401480950e8a023402e839b25b6015c2fa8067007a39fc039ce81100e240c73340678006017422c869507d212c48e1823e80af46e472d8e7f007e176c4f7879102a90156014813d14fa025201ec49108c22464015c0130046007e00f85390d9a35f200fc01f07360014000802d00aa00ac74493bb1ce900ae0018005000200b426e844d00aa4f0c34086390aaa4e1c27b91731f8e4a049e48fb30e8a0ffc39a879b20fe04cc01e85db1cee3984841802b04f220aa02ac003000a000401686390aaa0f5c22684dd1f86361c6c28beb1afe176c16c93430e5a01241de87b71af613dc5148387081a1444911822300b605d40b985f526da468a00fc003000a000401683d7089a13747e18f49277e175c01a82230472103402a801f1b0e36146c482d9253a4d0c3db84f71af6305c0d18d7f00ba243420981d90a6e09ac47e401f8006015426e8f49006a18e42b7844d07ae4efc1118353026610342eb8005000200b42aa80950e8a1cf440387b5003e1a042be8e891d164a0460b8e7529920db4515862d06e1015600184dd1e9200d422683d7277e088c7e1833f0a6e1024366803d800618e42aa919920fe1a047368d7d0b6a04cc018823b02fd008e05980028027000c0098015089a178a00ac00300460f6413080150bce052428988790e2100560018023011a0f642f580148047000c0598d82802739ec001801301663602009c013004500ae84192af1d29008e04680218bd6005e4628002802b09cc0014013811a0554002800118a63eec6488e5a800b02d4001c0050006004c00a803d002e00841e7853907524f2c1ed4021802e001401e800300260084081842b23520f0a010c017000a005401e83a10006004c0158021078617a40b5813508be0d8c0d44021802e001400a803d07420f2c2b085f124fa000c0098181278e18c438c80210a2e2e848b84017802e10441dd8005002a00f405384c70ac20f2c01187b70fca20f41b48511087e52fc20b403d802a0e8400280170702000c009803d09220154208805707f2103c0808427023a0d8c3b591b3053e3db458f4055802a019402a808900af005c01e83bb000a000c0098119218e06e43d487b50c55015600a83a100ca11840c8803d092200541d08037000a17c400b838108222d6c3288421288e4cf40f994a905620af40b384e3185e14f493b403d800a00541d080650be200f423091b9088e0f3c084819102b20d8c1b68b24807b005403280890742001400b83810006004c01e8b5d2352015201ec01500ca02241d08037000a17c400b8381007a142410689090a9a44ec0d0403d800a000c009802b10a20d92015c3750009008e002800300261cfc3d5929b04a208bc27b8f2680430014001801301321da41f74017802e00140108561012e44da00bc021004614a400b83ae8047001400180130a8a00841e585e70ac249f4030858907ea04ec8b884f70b221a7c1db8633251e1152010c0050006004c01080230a5200ac1d0803108060ebc01e8b5d0cda0f4201ec023072e001400180130042008c29483af20b21a241fa4023800a000c2c1802301724b9c28c800507362d7488294a9006e0f1c33785f10ace32d41fb8b3103be0532011c021000a13941ee8066804300841e38005000617c42c1839b09ba174c05c4021800a000c2df83af0042042405c4021800a000c00983af0be216fc1cb85dd06c624641e881d306da22740f192070ed6162200bc0050006004c20190050f5e3cdc2f384d702860414238822f0d0248da00ac1b30009001e11d8072800b005401e809b002e0e8408180050af24f1c2f59247000e4a6c39e87cb0046015c01083bf0bbe056202bc5d50bbe127a011c4630bbe1882010c28501dd001e9e383cb07d64a6c3a18fe7000e0f3c1318158800f0f2c1f584c7278e040c01180212922001a010d24703e600841d740238226491c20881f30145005e04d8015007a001404f801700fe0e840118391081e111c213811d0bbe0292011c3a100fe005c04f8065000a01e40c880a5004617542318339113a0efa011c09f002e01fc1d0806500f2064426380050af2023401180772276015c042820d049a07aa042c037269e4d0404285c92882038a02bc037220a015c97388230a6219741cf85ff166101de03b807d2536154c3a284f7272901de2ab806500f2064413481670faa0ffc469881900ee02445b986af06c102963b5810b136e0a7c719947f021e1f5203fc017013e00141d0807f0722103c21382d304f501fe1f583ad00ca00c403c8191037601fa00bc09f00ca00142bc803100f2138c3b9899707420eb494d873d0f96005c0528109032201fe03f85d4814b103c2df859f050a111a031c2d5063a122200bc03700c626dc00b81a303c9027e00285790bea00dc04f910525ce14b41cf83e91662113c19f409f87d20e84043929b0e8a1cf4403809f250202941ff843f08a61cbc1208179016e10445ab875b147102de1df9379088d029694d87410f5a00dc04693c3250209441ff84f709121fec20d80a50a8644ec7c787f0814b00dca61895d049a01f406a901e8137005401e80050af200c41e4844d09ba19244cb809b278622b419f85d92286107a04fc5e5072e16fca2f83f4813713741e483a107d6175c226803725ce14b41cf809b2332035c050409b8d02) (ReplayFast.packedGroup 6 0x77c0c08135003e02748cc80a101be190405483b0813b113426e81e5032212aa00fc085089a13740f2801f013a0bbc087896b02c212140c884e721e21bec0b5891a8323060422684dd03ca19d40af869d066105ae1468beb17e22f9c6008c07026e176c17e416189ba25ac0c0844d03ca19d40ef856d0c820c941984065889a13740ef81810cf201943bf828d06162fc20a8c161010a0bbc0b5805b80b651fc78d919880b7246422684dd03be07b41cd852f03523df48cc931703d206ec0a8805b049905ae0428161013a064422684dd03be043c2fa81ed0e4a0e6c25c86bd035205aa0c8c919089a13740ef833f083e01740bb839b23722a5401a920882c3007c042844d09ba077c0c0809d055624642b683770c8246640be833f02c21a8c20f862d0736190a0bec181089a13740ef82ab0c82466448c865b0d3625cc2098209007e0a741bf401f810a13740da80c9106e130c00f40c9822203e409a401f810a06042b6891909ba05f40da809d05de0aac16f82ed1236032406b80d323321a040c88025008202a40558135044a08bc1268b0d09ee007c0d2c555005a3b2c9c387331b7606946d34191830215b448c84dd043e068c10d8267251207340c88ff503fe01246bd8d931d9600b42ed82d90e6906465258431148d05f604281810ada02140da84dd089a1bcc41b82ed00ba018c14881df0302027448c81a31236086c94480d723323a4c80c869b02c22aa455784311549058648c85bd003d02760da808508ca05f40b0809d05c60d9c85f8349260105861b684df089a1e8c16d828702c105f61b682e7262a058685f81e8813b02140c0836d0c8a1e040428081040a06041b684df0c8a027401f901f09de07b4285839b03e242341bf409d86da137c3229289049a1904197408986da137c83f8a55080e1c4c37f91b907360582042d08702aa021404e808106da06d410284e102fa043449684d7011236c20bec0891b0d02be08689311242248c30f81ff02fa4cd204ec1b502aa421c04e80af1b3236041ae810d124d027604e80af810a421c057820302aa421c6be83a50606012a057c3e70406361c0c8815e813b02140aa908705de36646c08db106ba277408c81db07ce01f443f408582aa421c17781c1015e36646c0810d06ba021449389dd07ce278c2ed8daf173a363c03e81ff131d02166c080af021a2fec5fb808106da138410286231252176c6d783770ace07f41cd829700a602743878084840b0b9441b41c1838208146c28d7d074a159c4c08beb17da06d4025868103f9081684381b50407060c8f984431ad9070684381c11afa0e9422184030fe507060e08d6d088647cc0da41c189ae100c0e0412d822a04b20d0c103002d01960d08678806f01941084001806e00020a6c5ef029900e6365803883fb17c410941d78aae075a0fcc05d091907d69a781c4814b193405241f3821e18920d3c4dd06a505ee048817a818b0ae406241618216176204fc681013d01f603e8160800b00140d341f1821e083a0f7c10f0d91028e15c80a2813b11e404e41ed82164efa0f5c10b246507a60878fd8823b04742e741e5821e12ea028c00500a1078608781fc83bf043c7e141db823241320ecc10f1f8907560a28ca683a7051465741cd9b7647dc6ca41c9857a044c7be8f9c837702b4a6381508373254c4b286d912c5033e80f80cf0f2904ee1cd813a832f159c0cb41b78ace014a0dac005000106ce14e8124836300b47e392810e7a1d043da8f95070906b60aa803f0e15019e002806683530ae4a5b41a58f6a092208fc44d0e5d000e08f8002834307bc001405b80b6000a09cc1390005065e0e4800280a7014c00141918496000a0c0c639000505fe191800282f70b3c00140c5818a000a0bcd44f000505de486800282eb0d2c0014173a282000a03dc07b000505c642c800282df0c04001416d847e000a0b5d091000505a6526800282cf15ec00141659e92000a0b1c3d300050576981800282a751340014125824a000a0a8d1a3000505269528002828f328c00141458732000a0a1cc8f000504fe7c48002827b2ebc001413ba5b6000a09ad223000504c639b8002825f1f1400141239072000a058c0b1000502ae055800280b30164001411d87b2000a08dc259000504661308002822f0974001411582de000a089c175000504460b98002815302a400140ad815a000a087c3d70005042e1e6800280bb01740014109832a16d2082ce9b239e3a9a080c2c5057e05ea079d48d00f301e43a140ef85e603bc37186d70de22d3a077c0ef0dbe1bac5cd40ef96961b445a640e3a70a3602070c05f1b324e146cb40d18116065a05cc0d1000502de0708002816b0ac48c840b38dc21bb405986eb0dc62d12059c6ed168e1bc45ca40a78c52220a052d119267604bc2fd922a8147000c15882bd02d2293204fc87b06360c841878af48137136c2678e7a81331a04a4e4097821a39d2048d12d000502261328002810b107c4b5407fa6a6000a037c27704f201bca464079821a16ba03bc00308b2014c0b783d7241e131418284e1069e411a033c10d0001015e8298002805f015c201802e80af0ffc033800326a6100c6c0402f80060ffc05a8001005a05bc2b980670e6e44bc733813305de3f1c3a2873d0e82015c3cd87b51f2a39c43ce93b71d0200bc73f406789ba))) (q (q (ReplayFast.packedGroup 6 0x4d0c6bd85570ae6009c6c183bb009210440688337074a0ffc01f94a1233a3e9c0a780bf09c629dc075402f805e0154081802080ab009c6c1800d01c635fa017c00d1afe009c2f385611b060eec0248091023235ec08e90d90a2243da006cbed004e0004085800d036e0e6c2f8816302921c7c28f851907ee35ec31981ff1b02107409c8403056200dc538400d827636140138d831b0e0f042ed85570736058c288802f1af607fc88781890ffe00343e991af0b5a360435781ed1b1100be1cd816302920c7c013c491005a009c26e801f030a14e43a2873d0e821dec3da8f95007a4a040178e71276e39fc1d98012805f13742708e8107ca042c02e816302920e2c25280b100a6093c2e18e7f0bba1fdc7334027803e009c29c88c3007a4a0401780571cf900d622c811502160dcc2fa84f5069e411409e4027804e0f9c01a403d94fa061201ac539007a06143a285eb0bea07ac02a8e7f00e639f2013c1650a724a0401e81850e823e5439e87b5092200b420180131cfe4edc1cd8e708003024c04e8167007a0274049844d006a00040da816500460e6c0d4813501520ec400f8027021a4f249dc8735213a00fc63d409d806a00040da8165004602742a3853b07360284051828d045e49740e89288814700b40518bfd21aa2fca051c02d021a4a6c9dc87411f2a427407f40a198b62fac62583bb013f14e40d8409d85560ad41b380350002008c0da809d056a0a4414781732235027615582b9106e00d43078601056a1854362865d06de073c637815918120c5c08684d107fe25c44ab8277250100060da80350126138c15a84dd05560ae41b786010cba0a34149810b013a31bc01c848308fe000204ec09309c60ad426e860f0d8a00b415582b9106e0dbc300865d2952043404e815921aa32b41f28148813b0f940dc40939336024c0998023036a027404f82ab057220dc412895b021a2faa04fc09d036a008c049813313360f9441282ab057220dc04f8beb021a25a204ec023036a0aac15c88370526266c14680e9007e100c04e409f97ee135c5f5409d97ee31f40c68c528127266c15582b9051a0a4c000c0e701d620dc000408b8f6a4d246b98db701164de2044c5df206502160169258810303e4036c2ed106d016e03690a1012d013e73e93431cb5011e448804701262c92023c26f04e22992022c3e707ca073a015c1b500560d7402380e080570114015804b87360522022c045036a060c070402b808a00ac0da810d008e1084a23933d00960f942018968809706d4086808112a5011e02281b502160e6c0274045836a04340158dad005a43546d1839b0292011c02283e9122a2c8407c8204808b011c0da802b17ea2fe46d6802d21aa368c09d8db10736052420680451ae2058c28c810d009604cc0cd87610ec61eac7ca87cf205e10f40fb86532739012e6d88bf7036a0294025808100ca04ac05687488097254c5928b310bb60fdc0db8dae808f0d746cc4045821a056c9da87e70fda3e543e787671d9640bc450843d03324e9c0228047040210141ac8a188057135c2688dac803f007c0a9801f0056088445c402b803e059c22c811503b2043c17b8169036e00ac17482ed026203540588011055e04fc1d98053203601dc10e85212566298c021854f07ce152a015c01f05ee00ac10e88b88057007c08a810f0162006c008816708b207640b482af014604fc05f83b3044e15bc03b8521083e3df407490b905c20a749448043065e0fa42a5401f836a00ac843801f0096016c101810d02aa421c6b88d9906ba187401687631f2a42746d1839b125201944ee405b8056007c0258155210e043c26384d709b636646d9835d00b60d0c1b382e305b6019417380ae80b73c044ee83e70cf61c9487f854710fd012e78090871b0235f41d2802d0886012c92c86810d120ccc2638d891b0a26042f992450e45007e0158155210e007c02d8925021a36041d2802d0886100c92c89cf085a10dc4e88e6b13b1016e0158155210e007c03289cd010a20dc088897b0112016c0c584e113a502260aa90871b0235f41d284030096273c06e809e810b055484382ed05be27644e280851b0235f41d283150095021602d86cb06ba218a032c0810409016e1b685bd139900ae00f844d036a13740c081df005600f4086805b01ae1024203809d0c822fc4232835d1291016e0c08567003e06d401e810d021e46641d580850056060426e844d00ca02244a7894b00b610c415880c512a21a6c78d4089830215b434084dd089a032406a84c301a6018c02e8041015202ac09a8225045e093458684f7034901960d1821b2512019202dc10f23320eac26e894f12961094218894d12a218b402d817d0d45021617d8f012601019649e8a9f153a032441b843105da2a82015c44d036a13740ef818108c2124483f8065021a2fac3bf802a80cb41fc0c0808500ca15a406680db00ba00940ae84f3034d01960c0844d09ba077c83f8409080e027400f808900c90276147901880cb41fc26e844d08c212444a78925129201940c78f6b0055021683f84070812137452a844d03be0604087813503ca06448ad84e721e21bec37f816b2031007e042844d09ba06040ef801f02a2016415882b9057a0b0420c841501fa05bc0f981f107f652ec10f89730186009434d80df2331007e042844d09ba) (ReplayFast.packedGroup 6 0x6d400283e507ce0e6c11d9219250213dc1ff854100b21224910848f2942009422780ab002e02f402b811700b61d647de85f90c8a15fc351405b8a4214cc05c4057812202c2007c05103460004007805d123600fc025c0250e52012a007c1b500a206ac0018087005a001402b804900c21cd402d806903f6041c01f857925364a0490c874107fe189c07280bb033e003a030c003000a01d202bc1b50006008c00080051cea025c48d8ed711ba16d426892b680a3000c0da800500a20e6c02b80612252025c9dc406180ae01441cd8003000206d40028e5f1236041202bc1b500a20f9c1f280030216118411d8fc7215a4a043a283ff100e41fc247868123b2015c61e8c411cc2024c057405780a20f9400181b5073608ec94083ff0912114c83f8fc70e823e548568053805a3b2c84e80091d322c44713405180a2008c000810b000a014c02b907f0a821224247844f08a602ac03080630c2e0934944862d065d018e028816500ca048403140658a32058a031c05300ae0144244811f12d501860da8005056600dc9ef405780060ffc940805100060004085891b00ae05144c6816280af06d40028539047608cc082405383da01440b285eb0002042c0da807b00c6246c323806100e60194320840901b63d3c1b4928f08f203dc102805700a501960da805100c6000448d806500e702d40394065836a000448d80510912113c5988149091e1a040b285eb03da042c3238107000600b400293b900ae397408281591d5208ec2ab824680c33e3c400848e80a3000408581b509ba138c1f480af00ca01f404c814901520184055805101070bb40e240658216137427183e9015e00040da806501520da403084730156014404180e6815f02940974051806e01440e240ab85820b0c15782bb023602da054c3e909c600040858005076a15b42b780a905860abca0180ae815315bc2b683e90002042c00280a9056602ac17580af912a439c021819d284102ae29081f50a1e1532054c56d076a0fa427181b5006e500c0e2406589c60004002814500ca15c4320942101ce1a8c150932c80cb0014011824d09ba0524394810b06d2018423994150669000e0da8023005e0434055800300c902660da800500fa2cc404084ec80cb0f942718023036a001405480650b7a09349448aa2800702ac1f484e30132068c01f817f00060f941f484e3036a008c017810d000a02a403285bd01ee2c945958837298a1b541768b26815706d401180ab005e026405681ed0c7902b626d84d103da0562055c023036a0f9c04c802f005a0014055806300ca005c1cd81b5000a02b426890d51b2e369c6d4835d0bb62cda056cdb500be35cc6db835d026e176c4f140ab804606d41f38099005e00b4002839b015613446d28049213a1cd439987ab0f6a0dec8df83ff077a528400b8db6815706d40868005123a24b405590d51b6a017c2ed81371b6e040c6b940ab800a369c2ed81a11b5102a627183e506da16f44a940a590f23d6409140998002246a02cc01900220164a31883701c902461b481271f71018ea50876b0152042c0308453000206d403d806309e60aa203dc2c5056620da026c04d002501ce07a883680af0fa403982310f0a290a029c0ef02b100162f8800480a3197401b81f4806303dc2614005800a3014018864b0a02015a002c099000a000434f805100a6163c018864b0a5e4da2029c051076a026400285930a7600c2028c0530b0e042c2c29124806300c40f5802303da46e41b68567000201ec0018051021612cc02981bf0b2a164423b847302b208bc2838501252607e400a8c0b00e3473c0e940318062042c000807109c61a74a5580910c6501c61f28070813311d40db407186da000408580310046024403880b30c6606f4605407180620004048810b00e20acc31940918a021d62038c0510002042c2b3818121020da4162860708f220dc18b40318c9e00c402bc10b000218ca018c5270a66193c30886130c16158c28c851722a606042c891210d8208bc0c0810b00a2014c03084b306da106c23e8023039e05642d480150062050409b8d7880632624056887e802b362474680911cf1004e0468013004e06d2009c10b0026005474188a91cba01442c191291ce500560188103002900c629c80130062021c0858e850bb6155c0da8fc71f6601c439e8681087e4de4739839b02c605940f6852b02b2191c1b680ee8027118427184dd02b202ac74185df00ae004c7428557014a1a1c02f405789ba138c0ac80ab1d06177c29c8031011a042c0308555036a015c04c8fb2815713740558e8502e20052055c4dd09c605642ee89a700bd029629c93d2809b06143a288070a72176c9b386810aae4a041ff873d173e0132049c1b5011a009c0c2873d0f6a024c73f80a39cf6028609d809da69239c2049c1b5011a009c0c287411f2a1cf429c928107fe42b42718093214207ec04e8e852942005204ec7b5212a4a043138087013a0eec92892c90f120fb40eb409383da0e6c271808d1cee024c72c409da5020ffc22494a10749024ea50817a80ab00bc29c805481230f040d8407380e628e424a8a3a80e7126c3c28b5680af00bc11d8055a50200be0138d83001a35fc024802f1b0a01547b087bd0e76015c86c8d7a80af042c454402f804e360c0068d7f01c600bc6c3800d1afe)) (q (ReplayFast.packedGroup 6 0x640468005002a06d2002c6cb003a006c002836d002d0016001801d00421d0c79b87411f2a1d143b78019036a0014365810b075643e43d2808d0d024ec43808ff90a7204cc00780ed1cad0076001801b036a006400e805f1cf6050403c8194803b000c00d80050d96042c35383ab0d4a18b47b1836d110a17c400e80331ece011444a40338006001436586a70be2006c08580ae803b000c00c801b000a1b2c08586a707561a943168f6306da17c409d839b1ece154c59581e303ee39fc75f888b046e01aca53401b836a006404680270006007424881b50032050c00d885d01e500c600c808d004d00860a58018803b06d400c808d2352009a00dc003000a1b2c0f786a68033000c0da8023005e004600f802a801f000c0999087007e4122002c6cb06da0012004c0230025001600780030012008c8438155036a001400a89e113ce1b8c37389e50a86278a007c023036a005400183e50012008c06c40098006003c00486cb09c9003e0018009000a1b2c0da802307ca04b41d9834f00ee008417585311cd6020489d865d02c617fc6f8841f02f20b040d680368013000c004816d0d96008c0e5812c8013003c00286cb0216002405985eb0c8d00262a3854302c900160da80030012007401086cb000a13941f283e9094e07840af94bb008d00160018009003a008436580b30216008c1f3803506ee52f40198031069e0af41568177027a401c41b80190022006c3fa8187045a072419880050a9e107c3bb804280671b2c085803507ce008c1b5802706c64a7a010c0ef07d206fa00ec6cb06d90026365810b036a44ec00e800913b60b9c9c4820528fe4eb405840098d96002400e80210066003a010cf590246493200ec0090066042c365801d10f2003a00ec2e71ed9002601986cb0042002400e800f8072003a00ec1130d9600740af810b0d9600c2004c6cb036a042c025800900620ecc780812280131b2c0198021001e0f9c004404b82160ab408b947f01620064008804a8043276c173931500423db432e84bf02ee221a004c033001100e61f38008806b0294323400f8072003a019c00307d20f94011810b0d9600d460284e500a60084028804d00661ba436e8b7680a744ec15d82ad022e044c0bb865d016207d400d92a30b1900d600186cb0c5e0fa4085865d290e13941568051009a00d40194051806215b41fe404d801e0f940198b710da62dca025c2bd227601b407440398bae1b6c053400980722ca40048b2a807300e45b386df16ed00e6369825a806b1ba413c86dd151900ce1f2903116521b3c595403181e20784361402185ce0dba00bc003002e1b2c272805f0d12100c59d92711659005e26a80030135005600186cb0b7a0d7c733801388060152007c00f014e1bac36f8b98801f029c5a486d1168d00263688b20800b00d40b64003801e06d400980030266042c2de810d000a209492783ff0e821d0c7ca8fe71d9613c47fe8193008205640ab8181233202c498083ab0b8a52ea002c00f036a004c0168023003e001405684db073620b2002c00f036a004c0868023003e0db42de8003026600140cd87610ec61d5c7ca8ecb0012005c00a8db5029e463c6ba40178026003c001813302b2053c8c78d78802b177c044823d0b61004e9ff8015001e06d4011802d000604cc0028013213a435439a873f249e007c6da4013801e005400285b506ba06d40098023000604cc000810b1b4e0754927917127721d043a184f71d363e547f3803f205e3b2c0c981f70082055c80f81b3016100560118005002a237400b8021001e06d40018133249e1d047ca8ecb008240bc0fb917109ee47dc0a78053007e033a010c00f036a000c099924f0e823e5476580410e863f9c41283ff0026138c016810b000a060422691990aaa1a047d4806f0336064c21881570162071c3d38217095607745574017802a003c0da80030266008c00f814f1b4a35bc7e587610ec61d5c7ca8ec5231d005600781b5000604cc011802d000a427486a87350e661ce439f87ab0f6a3f9c927837b003e017c0a7835d0bea00cc1d180170115004e033800f800a0054010800f02763a22007c021000a003c1d28003026606d4011802d005e023c085873d002a017402a8405080245c40098c6318be2e7c2aa8057049e15749ff80c71d1500860da8021004600ba010c015215a01340da808d004e017409d8e61007e068c0254015801e06d4016800302660014011802f011e004c39e87b5002a013401880211ced00c63da9349036900560da8005269239d2007c14f0007003c02881a30006008c000810b036a001448d803f00b6018427183e9015e01a42a0805911ee009405580bd0e52052411d8063022e01cc01880e70d6a44ec1b686a300720564038801480630fa40188083106d01ce0da810b0002014448d806900c6045c02d803f0346016401287290292030405e88f70156150403084e307d202bc2fc85fd1df63ef2031c03f0346016401280c111ee018c05882a300e6039a034c00f1d8e000a030c00f00063b1c0304063807e068c47b80250162040407d406180b605942eb8051007e000448d800f0346000c011810b036a001402c84892442528401280ab0476210c2c0874509ee1dec02b824f022e09f40fb826b017212a484b405b80a200fc000891b001e068c00180230216) (q (ReplayFast.packedGroup 5 0xd600280031d0100ce0018dac805b000c73d402b8012066a014c00904fd009e00482808043000c6d1401d800a000c76a401b800639c200cc0031d45005e0018e96802b004c00a83790006051c00b85391ce2486427b80050006160c740808d004e00ca00bc005000604340a385f1031a1c7c74b8ea5073601942c18b5d002e131c74f91d31c51005e00081b70ace42cc22d850702990056007900f007a003e1c0808d002a009c0c293ed001d00560018029213a1cd439f91cf0286493a009c003002600a400a80171cfa427439a873f0211005600180090026005473a893f1da100560ea80050012000c000801300ba00a4a198579012a16643a0874309ee3e547f380171dd639f41cd902f1ffa00540b181f71dc6147c1838177024a05ba00bc003002615e4a1990f2802b00240018013127e063475040138046004c001802b005d004e011801e8013000c0048023002206d401691a9002a12440a1924f0e823e5484e835d031a3a3c759813b002500560018009036a008c00891a9021a0d740c68e8f00be13448e791d31d660054717401180060042009c00300120d7475f8003004600241ae8d99036a004c7bd8143239e3acc00ac05d0ba1004e00180130bea008c004835d1b3206d4016810d249e20948b8806f0e7a1d0427b87b51f2a4edc8178eb303ee0e6c2a9814901022582009c5bd0011003e001809d1cf500260da8009004600bc0c287410f5a003c8ff801c801f06d400780090026000c0da8357001e002400c8023005e06143a288070e7a14e401384c7002a00841e080170362486473884f700ba00cc00d8e7d23b2155c2ed8315173e17d41cd83a516022ae40e188f6806717cc0008c050dfa065a010c003002e39fa00ec00500065014740401b8006006c7448e7f0eea398200dc003009e005e2208016803306d4004800f00261384011802f030a1d043d691ff000600bc0c2873d0f6a028a00bc02d010a0c6c50240138006001401684c71d021394013807f080623d443383a4801306d40098003000a0024740401386ae06d400b8013004600bc29c802d030a4a0439e87410f6a3e543d691ff000639fc9db85831ce1004e00181b5004600bc01381850e7a1ed400980a2802f003c2fa8023005e00f40018023005e14e47e3873d0f6a39f40138e7b002e028473f4017800614e47e38c5518a21d14408877b100e1d1c39e80870aae47642ed8007078206bc3e486810d1600ec27c84450e461f0c35687fd0b5a06c428a4015800a000c2fc86030c96193463880150afe1c842f986a8802b00140018c570cbe31c4270938518b9003e0da80031cce008c01e8d7c800b) (ReplayFast.packedGroup 4 0x36a002c0018023005e3e843a087ad23fe0002001c001009e008c0084001800a008c005800f0006006c006813b0476000401d4003800a008c00585730006012c003813b002200048fb8018800f008c0078017031a0082001c0030346002c011800f00423e843a18fe70e823e5411d9281021a3b2c8179219008207dc27b803f11ee407c01280450086079c6f8802b084a24aa001c39b02c6147c0a4813b000a008c0058003002208ec000c00b0aae176c1cd81630a3e05242fa8fa1000e04a43a284f70d021dec013802903ee093c183813f00020d541a380090e45000e0d1805d0046003c023800b0ae600f40018fa125021d0490c83ff1f2a13dc01f88f7205e00941c7804303ee032c0bb86b4800b008c007800b003a00d401c813b1f4208ec01b87450e86176c3bd8fe7000a0504086804c801f002c009801500460124007802d0065003e011800f003d00b69fc8fa0802b004c018802c8027008c1dd850d013e00ba005c013002a002c008800b005d002600490308007000c184404f801224fa026c00902e9012e001838c808f000c0a3400180023f02022c0031ef5010e0018154800b00142d4403d800636c201dc0031cfd00e600180051b6500de00280031dd9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31666 : (runProg 6 (evenMask 217) (s31666,get4 s31666 0) p31666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h36 h38 h44 h72 h74 h80 h85 h94 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),Z5175,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6090,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2934 121),Z7158,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u72 Z186 72),Z4272,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5394,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2368,Z6393,Z2368,Z2368⟩,⟨Z3158,(R Z7478 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z557 91),Z4660,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1503,(R Z5613 u36 36),Z1503,Z1503⟩,⟨(R u116 Z2568 116),(R Z6768 u94 94),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3295⟩,⟨⟨Z778,Z5065,Z778,Z778⟩,⟨Z1765,Z5819,Z1765,Z1765⟩,⟨(R Z2779 u38 38),(R Z6940 u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1083 85),Z5211,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z2221 u108 108),Z6147,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7305 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z322 u8 8),Z4380,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u74 Z1349 74),Z5451,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2406,Z6579,Z2406,Z2406⟩,⟨Z3205,Z7554,Z3205,Z3205⟩⟩,⟨⟨Z648,Z4905,Z648,Z648⟩,⟨Z1519,(R Z5710 u36 36),Z1519,Z1519⟩,⟨Z2646,Z6800,Z2646,Z2646⟩,Z3313⟩,⟨⟨(R u65 Z859 65),Z5093,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5946,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2810,(R Z6991 u94 94),Z2810,Z2810⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z1114,(R Z5275 u36 36),Z1114,Z1114⟩,⟨(R u37 Z2278 37),(R Z6295 u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,Z7369,Z2998,Z2998⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4508,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1390 91),Z5478,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2432,Z6682,Z2432,Z2432⟩,⟨Z3258,(R Z7722 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z685,Z4959,Z685,Z685⟩,⟨(R u27 Z1572 27),Z5745,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2690 116),Z6869,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3375⟩,⟨⟨Z911,Z5113,Z911,Z911⟩,⟨(R u37 Z1972 37),(R Z5986 u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2843,(R Z7053 u80 80),Z2843,Z2843⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1190 85),Z5357,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2329,(R Z6338 u80 80),Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z7409 u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4576 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1424 91),Z5540,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2469 104),Z6726,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3275,Z7796,Z3275,Z3275⟩⟩,⟨⟨Z737,(R Z5017 u36 36),Z737,Z737⟩,⟨Z1622,(R Z5767 u36 36),Z1622,Z1622⟩,⟨(R u101 Z2729 101),Z6896,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3470⟩,⟨⟨(R u27 Z954 27),Z5141,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u72 Z2047 72) 104),Z6030,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7086,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z5179,Z1029,Z1029⟩,⟨(R u74 Z2162 74),Z6098,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2938 121),Z7164,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4292,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5407,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2377 u102 102),(R Z6497 u94 94),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3174,(R Z7486 u80 80),Z3174,Z3174⟩⟩,⟨⟨Z570,Z4680,Z570,Z570⟩,⟨Z1507,(R Z5653 u36 36),Z1507,Z1507⟩,⟨(R u116 Z2580 116),Z6776,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3300⟩,⟨⟨Z784,Z5072,Z784,Z784⟩,⟨(R (R Z1789 u33 33) u36 36),Z5847,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2790,(R Z6945 u80 80),Z2790,Z2790⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5236,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2227 44),Z6162,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),Z7314,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z331 72),Z4416,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1377 27),Z5457,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2412,Z6593,Z2412,Z2412⟩,⟨(R Z3209 u94 94),Z7559,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4911 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1524,(R Z5715 u36 36),Z1524,Z1524⟩,⟨(R u116 Z2677 116),Z6805,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3317⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5098,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5956,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2821,Z7007,Z2821,Z2821⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3888,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),Z5320,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z2291 37),(R Z6313 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7387,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z486 74),Z4528,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1395 27),Z5492,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2436 44),Z6702,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3263,(R Z7730 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R Z694 u10 10),Z4991,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1586 91),Z5749,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2694 116),Z6875,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3382⟩,⟨⟨Z921,Z5123,Z921,Z921⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6005,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2852,Z7065,Z2852,Z2852⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4176,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1203 24),Z5366,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2350 u38 38),(R Z6342 u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3117 57),(R (R Z7439 u80 80) u94 94),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4592,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1428 91),(R Z5550 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2497 57),Z6732,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3279,Z7840,Z3279,Z3279⟩⟩,⟨⟨Z761,Z5022,Z761,Z761⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5773 u36 36),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u101 Z2738 101),(R Z6917 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3477⟩,⟨⟨(R u91 Z971 91),Z5147,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6040,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u116 Z2890 116),Z7094,(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u88 88),Z5187,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2175 44),(R Z6111 u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),Z7171,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4320,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5421 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,(R Z6514 u94 94),Z2382,Z2382⟩,⟨Z3181,(R Z7517 u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z605 74),Z4704,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,Z5659,Z1511,Z1511⟩,⟨Z2594,(R (R Z6782 u80 80) u94 94),Z2594,Z2594⟩,Z3304⟩,⟨⟨Z796,Z5082,Z796,Z796⟩,⟨Z1812,Z5851,Z1812,Z1812⟩,⟨(R Z2800 u102 102),Z6954,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3864,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u24 Z1106 24),Z5261,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2235 44),Z6237,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2975 121),(R Z7348 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4448,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1381 91),Z5463,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2416,Z6662,Z2416,Z2416⟩,⟨Z3232,Z7566,Z3232,Z3232⟩⟩,⟨⟨(R Z670 u69 69),Z4918,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1554 27),Z5722,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2682 116),(R Z6836 u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3341⟩,⟨⟨Z898,Z5103,Z898,Z898⟩,⟨(R u101 Z1898 101),Z5966,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2830,Z7025,Z2830,Z2830⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4084 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1154 24),(R Z5330 u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2310 101),(R Z6325 u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7395,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4544,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1399 27),Z5518,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2442 44),Z6710,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3267,Z7784,Z3267,Z3267⟩⟩,⟨⟨Z706,Z4999,Z706,Z706⟩,⟨(R u91 Z1596 91),(R Z5753 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2698 116),Z6882,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3388⟩,⟨⟨Z931,Z5130,Z931,Z931⟩,⟨(R u101 Z1996 101),Z6010,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R (R Z7071 u80 80) u94 94),Z2856,Z2856⟩,Z3729⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4212,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1210 24),(R Z5373 u36 36),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2355 u38 38),(R Z6348 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),(R Z7455 u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4612,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1469 u21 21),Z5579,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2525 121),Z6739,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,Z7847,Z3283,Z3283⟩⟩,⟨⟨Z766,Z5038,Z766,Z766⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z5784 u36 36),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6926,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3496⟩,⟨⟨(R u91 Z980 91),(R Z5155 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2086 u33 33),(R Z6058 u94 94),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z7125 u94 94),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1073 85),Z5192,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2214,(R Z6126 u94 94),Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R Z7298 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z287 72),Z4344,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1330 u10 10),Z5436,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2392,(R Z6526 u94 94),Z2392,Z2392⟩,⟨Z3195,Z7534,Z3195,Z3195⟩⟩,⟨⟨Z639,Z4724,Z639,Z639⟩,⟨Z1515,Z5691,Z1515,Z1515⟩,⟨(R u116 Z2623 116),(R Z6790 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3309⟩,⟨⟨(R Z802 u8 8),Z5088,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1817,Z5871,Z1817,Z1817⟩,⟨(R Z2805 u102 102),(R Z6986 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1110 24),(R Z5269 u36 36),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6282,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2979 121),Z7364,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4472,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1385 91),(R Z5469 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2427,Z6668,Z2427,Z2427⟩,⟨Z3240,(R Z7704 u94 94),Z3240,Z3240⟩⟩,⟨⟨Z675,Z4934,Z675,Z675⟩,⟨(R u27 Z1564 27),Z5735,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2686 116),Z6851,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3355⟩,⟨⟨Z906,Z5109,Z906,Z906⟩,⟨Z1958,(R Z5971 u80 80),Z1958,Z1958⟩,⟨Z2837,Z7030,Z2837,Z2837⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1186 85),Z5340,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2317 101),(R Z6329 u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u116 Z3093 116),(R Z7402 u80 80),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4560 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1404 27),Z5530,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2451,Z6717,Z2451,Z2451⟩,⟨Z3271,Z7789,Z3271,Z3271⟩⟩,⟨⟨Z726,Z5009,Z726,Z726⟩,⟨(R u24 Z1614 24),(R Z5762 u36 36),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u37 Z2706 37),Z6887,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3447⟩,⟨⟨Z935,Z5135,Z935,Z935⟩,⟨(R u101 Z2000 101),Z6025,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2861,(R Z7079 u80 80),Z2861,Z2861⟩,Z3743⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4248,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1219 24),Z5382,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2361,Z6365,Z2361,Z2361⟩,⟨(R u121 Z3144 121),(R Z7460 u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4636,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1493 85),Z5601,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u34 Z2547 34),Z6746,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3291⟩,⟨⟨(R Z772 u80 80),Z5059,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5789,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2774 u38 38),Z6931,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3546⟩,⟨⟨(R u24 Z990 24),Z5163,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u121 Z2106 121),Z6079,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),Z7140,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1013 u52 52),Z5176,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6092,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2935 121),Z7160,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z187,(R Z4276 u36 36),Z187,Z187⟩,⟨Z1254,Z5397,Z1254,Z1254⟩,⟨Z2371,Z6394,Z2371,Z2371⟩,⟨Z3160,(R Z7480 u80 80),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z558 91),Z4664,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,(R Z5616 u36 36),Z1504,Z1504⟩,⟨(R u116 Z2571 116),Z6770,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3296⟩,⟨⟨Z780,Z5066,Z780,Z780⟩,⟨(R (R Z1786 u33 33) u36 36),Z5820,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2781,(R Z6941 u80 80),Z2781,Z2781⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1086 85),(R Z5212 u36 36),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z2222,Z6148,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R Z7306 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4384 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1353 74),(R Z5454 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2408,Z6580,Z2408,Z2408⟩,⟨(R Z3206 u94 94),Z7555,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z654,Z4908,Z654,Z654⟩,⟨Z1521,(R Z5712 u36 36),Z1521,Z1521⟩,⟨(R u116 Z2674 116),Z6801,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3314⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5095,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 Z1879 37),Z5953,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2811,Z7003,Z2811,Z2811⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,(R Z5276 u36 36),Z1115,Z1115⟩,⟨(R u37 Z2285 37),(R Z6296 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7383,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4516 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),Z5488,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2433,Z6686,Z2433,Z2433⟩,⟨Z3259,(R Z7724 u94 94),Z3259,Z3259⟩⟩,⟨⟨Z686,Z4963,Z686,Z686⟩,⟨(R u91 Z1580 91),Z5746,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2691 116),Z6871,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3376⟩,⟨⟨Z914,Z5114,Z914,Z914⟩,⟨(R u37 Z1973 37),(R Z5987 u94 94),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2845,(R Z7057 u94 94),Z2845,Z2845⟩,Z3665⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,⟨Z1194,Z5361,Z1194,Z1194⟩,⟨Z2339,(R Z6339 u80 80),Z2339,Z2339⟩,⟨(R u57 Z3111 57),(R Z7410 u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4580 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1425 91),Z5541,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2475 104),Z6728,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3276,Z7834,Z3276,Z3276⟩⟩,⟨⟨Z739,(R Z5018 u36 36),Z739,Z739⟩,⟨(R u24 Z1626 24),(R Z5770 u36 36),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u101 Z2732 101),Z6898,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3471⟩,⟨⟨(R u91 Z964 91),Z5144,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 Z2054 104),Z6031,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u116 Z2886 116),Z7089,(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3818,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1030 116),Z5180,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6100,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),Z7165,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4300,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5416,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2379 u102 102),(R Z6509 u94 94),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3176,(R Z7487 u80 80),Z3176,Z3176⟩⟩,⟨⟨(R u44 Z574 44),Z4688,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1508,Z5656,Z1508,Z1508⟩,⟨(R u116 Z2582 116),Z6777,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3301⟩,⟨⟨Z787,Z5073,Z787,Z787⟩,⟨(R Z1791 u33 33),Z5848,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2792,(R Z6948 u94 94),Z2792,Z2792⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5247,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 Z2229 44),Z6164,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2956 57),Z7315,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z332 72),Z4424,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1378 91),Z5458,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2413,Z6597,Z2413,Z2413⟩,⟨(R Z3210 u94 94),Z7560,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z666 u69 69),Z4913,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1525,(R Z5716 u36 36),Z1525,Z1525⟩,⟨(R u116 Z2678 116),(R Z6830 u94 94),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3321⟩,⟨⟨Z883,Z5099,Z883,Z883⟩,⟨(R u101 Z1894 101),Z5958,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,Z7008,Z2824,Z2824⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3890,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5324,Z1140,Z1140⟩,⟨Z2299,(R Z6314 u80 80),Z2299,Z2299⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7389,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4532,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1396 27),Z5493,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,Z6704,Z2438,Z2438⟩,⟨Z3264,(R Z7731 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R Z697 u10 10),Z4993,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u91 Z1590 91),Z5750,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2695 116),Z6876,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3384⟩,⟨⟨Z927,Z5125,Z927,Z927⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6006,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2853,Z7066,Z2853,Z2853⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4180,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1205 24),Z5370,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2351 u38 38),(R Z6344 u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7441 u80 80) u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4596,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1429 91),Z5552,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2499 57),(R Z6733 u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3280,Z7841,Z3280,Z3280⟩⟩,⟨⟨Z763,Z5026,Z763,Z763⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5778 u36 36),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u101 Z2740 101),Z6918,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3489⟩,⟨⟨(R u91 Z973 91),(R Z5148 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6042 u80 80),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R Z7119 u94 94),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1069 85),Z5188,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2207,(R Z6112 u80 80),Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z7172,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4324,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5424,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2385,(R Z6516 u94 94),Z2385,Z2385⟩,⟨Z3186,(R Z7519 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4712,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1512,Z5660,Z1512,Z1512⟩,⟨(R Z2616 u52 52),(R Z6784 u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3305⟩,⟨⟨(R Z798 u8 8),Z5084,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1813,Z5852,Z1813,Z1813⟩,⟨(R Z2802 u102 102),Z6956,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3593⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3866,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z1107 24),Z5264,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z2236 44),(R Z6249 u94 94),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2976 121),(R Z7350 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4456,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1382 91),(R Z5464 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,Z6664,Z2418,Z2418⟩,⟨Z3233,(R Z7699 u94 94),Z3233,Z3233⟩⟩,⟨⟨Z671,Z4928,Z671,Z671⟩,⟨(R u27 Z1558 27),Z5728,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2683 116),(R Z6837 u94 94),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3351⟩,⟨⟨Z901,Z5104,Z901,Z901⟩,⟨(R u101 Z1899 101),Z5968,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2831,Z7026,Z2831,Z2831⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4088,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),Z5333,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u101 Z2311 101),(R Z6326 u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7396,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z496 74),Z4548,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1400 27),Z5519,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,Z6713,Z2445,Z2445⟩,⟨Z3268,Z7785,Z3268,Z3268⟩⟩,⟨⟨(R u74 Z715 74),(R Z5002 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1597 91),(R Z5757 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2699 116),Z6883,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3390⟩,⟨⟨Z932,Z5131,Z932,Z932⟩,⟨(R u101 Z1997 101),Z6018,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2857,(R Z7073 u80 80),Z2857,Z2857⟩,Z3733⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4216 u36 36),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1212 24),(R Z5375 u36 36),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2356,(R Z6357 u94 94),Z2356,Z2356⟩,⟨(R u121 Z3138 121),(R Z7456 u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4616,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,Z5584,Z1470,Z1470⟩,⟨(R u121 Z2532 121),Z6742,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3284,Z7848,Z3284,Z3284⟩⟩,⟨⟨Z768,Z5039,Z768,Z768⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5785 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z6927,Z2753,Z2753⟩,Z3512⟩,⟨⟨(R u91 Z982 91),(R Z5156 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2093 121),Z6066,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2899 104),(R Z7126 u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1075 85),Z5193,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z2217 u108 108),Z6134,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),(R Z7301 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4348,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1331 u10 10),Z5443,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2401,(R Z6530 u94 94),Z2401,Z2401⟩,⟨Z3196,Z7536,Z3196,Z3196⟩⟩,⟨⟨Z640,Z4728,Z640,Z640⟩,⟨Z1516,Z5696,Z1516,Z1516⟩,⟨(R u116 Z2626 116),(R Z6791 u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3310⟩,⟨⟨(R Z803 u8 8),Z5089,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5872,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z2806,(R Z6987 u94 94),Z2806,Z2806⟩,Z3603⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3875,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u24 Z1111 24),(R Z5270 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6285,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7365,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,(R Z4476 u36 36),Z406,Z406⟩,⟨(R u91 Z1387 91),(R Z5470 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2429,Z6670,Z2429,Z2429⟩,⟨Z3245,(R Z7718 u94 94),Z3245,Z3245⟩⟩,⟨⟨Z679,Z4945,Z679,Z679⟩,⟨(R u27 Z1565 27),Z5736,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2687 116),Z6853,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3359⟩,⟨⟨Z908,Z5110,Z908,Z908⟩,⟨(R u37 Z1969 37),(R Z5972 u80 80),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z7034,Z2839,Z2839⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1187 85),Z5341,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2320 101),(R Z6330 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u116 Z3096 116),(R Z7405 u80 80),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4564 u36 36),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1421 91),(R Z5532 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2454 44),(R Z6720 u94 94),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3272,Z7790,Z3272,Z3272⟩⟩,⟨⟨Z728,(R Z5012 u36 36),Z728,Z728⟩,⟨(R u24 Z1615 24),(R Z5764 u36 36),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u37 Z2708 37),(R Z6890 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3456⟩,⟨⟨Z936,Z5136,Z936,Z936⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6026,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u24 Z2863 24),(R Z7080 u80 80),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3745⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4256,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5383,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2362,Z6366,Z2362,Z2362⟩,⟨(R u121 Z3149 121),(R Z7474 u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4640,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1496 u94 94),Z5605,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u34 Z2558 34),Z6747,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3292⟩,⟨⟨(R Z773 u80 80),Z5061,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5793,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2776 u38 38),(R Z6932 u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3550⟩,⟨⟨(R u24 Z995 24),Z5165,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u121 Z2109 121),Z6080,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),Z7142,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1019 116),Z5177,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6093,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2936 121),Z7161,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z191,Z4284,Z191,Z191⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5400,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2374,Z6398,Z2374,Z2374⟩,⟨Z3172,(R Z7481 u80 80),Z3172,Z3172⟩⟩,⟨⟨Z560,Z4668,Z560,Z560⟩,⟨Z1505,Z5636,Z1505,Z1505⟩,⟨Z2574,Z6773,Z2574,Z2574⟩,Z3297⟩,⟨⟨Z781,Z5067,Z781,Z781⟩,⟨(R (R Z1787 u33 33) u36 36),Z5821,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2784,(R Z6943 u80 80),Z2784,Z2784⟩,Z3569⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5215,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2224 44),Z6150,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R Z7309 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4408,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1355 u94 94),Z5455,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2409,Z6590,Z2409,Z2409⟩,⟨(R Z3207 u94 94),Z7556,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z656,Z4909,Z656,Z656⟩,⟨Z1522,(R Z5713 u36 36),Z1522,Z1522⟩,⟨(R u116 Z2675 116),Z6803,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3315⟩,⟨⟨(R u65 Z866 65),Z5096,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),Z5954,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2813,Z7004,Z2813,Z2813⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1127 85),Z5297,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z2287 37),(R (R Z6305 u80 80) u94 94),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7385,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1392 91),Z5490,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,Z6688,Z2434,Z2434⟩,⟨Z3260,(R Z7725 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z687,(R Z4969 u36 36),Z687,Z687⟩,⟨(R u91 Z1584 91),Z5747,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2692 116),Z6872,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3378⟩,⟨⟨Z918,Z5115,Z918,Z918⟩,⟨(R u37 Z1974 37),Z5993,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2847,Z7059,Z2847,Z2847⟩,Z3666⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,⟨(R Z1199 u88 88),(R Z5363 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2341,(R Z6340 u80 80),Z2341,Z2341⟩,⟨(R u57 Z3112 57),(R (R Z7435 u80 80) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4584 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1426 91),(R Z5544 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6729,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3277,Z7835,Z3277,Z3277⟩⟩,⟨⟨Z742,(R Z5020 u36 36),Z742,Z742⟩,⟨Z1629,(R Z5771 u36 36),Z1629,Z1629⟩,⟨(R u101 Z2734 101),Z6899,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3472⟩,⟨⟨(R u91 Z967 91),Z5145,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6032,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2887,Z7090,Z2887,Z2887⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3820,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 Z1031 116),Z5181,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2170,(R Z6109 u80 80),Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7166,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5417,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2380 u102 102),(R Z6510 u94 94),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3178,(R Z7488 u80 80),Z3178,Z3178⟩⟩,⟨⟨(R u44 Z583 44),Z4696,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1509,Z5657,Z1509,Z1509⟩,⟨Z2585,Z6778,Z2585,Z2585⟩,Z3302⟩,⟨⟨Z789,Z5074,Z789,Z789⟩,⟨Z1799,Z5849,Z1799,Z1799⟩,⟨Z2794,Z6950,Z2794,Z2794⟩,Z3577⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3860,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5258 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 Z2230 44),Z6166,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2973 121),(R Z7344 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 Z334 72),Z4428,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1379 91),Z5460,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2414,Z6598,Z2414,Z2414⟩,⟨Z3211,Z7564,Z3211,Z3211⟩⟩,⟨⟨(R Z668 u69 69),Z4914,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1526,Z5718,Z1526,Z1526⟩,⟨(R u116 Z2680 116),(R Z6833 u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3322⟩,⟨⟨Z894,Z5100,Z894,Z894⟩,⟨(R u101 Z1895 101),Z5960,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2827,Z7022,Z2827,Z2827⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3891,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5327,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u101 Z2304 101),(R Z6315 u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7390,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4536,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1397 27),Z5509,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,Z6706,Z2439,Z2439⟩,⟨Z3265,(R Z7732 u94 94),Z3265,Z3265⟩⟩,⟨⟨(R u74 Z702 74),Z4994,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1591 91),Z5751,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2696 116),Z6877,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3385⟩,⟨⟨Z929,Z5127,Z929,Z929⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6007,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2854,Z7067,Z2854,Z2854⟩,Z3726⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4184,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 Z1206 24),Z5371,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2353 u38 38),(R Z6345 u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7442 u80 80) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4600,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1430 91),Z5568,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),Z6734,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,Z7842,Z3281,Z3281⟩⟩,⟨⟨Z764,Z5029,Z764,Z764⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z5782 u36 36),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6921 u94 94),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3491⟩,⟨⟨(R u91 Z977 91),(R Z5151 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u57 Z2067 57),(R Z6044 u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u104 Z2893 104),(R Z7122 u94 94),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1070 85),Z5189,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨(R u121 Z2944 121),(R Z7293 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4328,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨Z2388,(R Z6524 u94 94),Z2388,Z2388⟩,⟨Z3187,(R Z7521 u94 94),Z3187,Z3187⟩⟩,⟨⟨Z621,Z4716,Z621,Z621⟩,⟨Z1513,Z5662,Z1513,Z1513⟩,⟨(R Z2618 u52 52),(R Z6787 u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3306⟩,⟨⟨(R Z799 u8 8),Z5086,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1814,Z5869,Z1814,Z1814⟩,⟨(R Z2803 u102 102),Z6957,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1108 24),Z5265,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2239 44),(R Z6250 u94 94),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),(R Z7351 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4460,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1383 91),(R Z5465 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2420,Z6665,Z2420,Z2420⟩,⟨Z3234,(R Z7700 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z673,Z4929,Z673,Z673⟩,⟨(R u27 Z1559 27),Z5731,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2684 116),(R Z6838 u94 94),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3352⟩,⟨⟨Z904,Z5106,Z904,Z904⟩,⟨(R u101 Z1901 101),(R Z5969 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2833,Z7028,Z2833,Z2833⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1157 24),Z5337,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u101 Z2313 101),(R Z6327 u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u52 52),Z7397,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 Z497 74),Z4552,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1401 27),Z5521,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2447 44),Z6715,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3269,Z7786,Z3269,Z3269⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5003,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u91 Z1598 91),(R Z5760 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,Z6885,Z2700,Z2700⟩,Z3441⟩,⟨⟨Z933,Z5132,Z933,Z933⟩,⟨(R u101 Z1998 101),Z6021,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R Z7076 u80 80),Z2858,Z2858⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4240,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1214 24),(R Z5378 u36 36),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2358,(R Z6358 u94 94),Z2358,Z2358⟩,⟨(R u121 Z3142 121),(R Z7458 u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4624,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1473 u21 21),Z5587,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2537,Z6743,Z2537,Z2537⟩,⟨Z3288,Z7852,Z3288,Z3288⟩⟩,⟨⟨Z770,Z5057,Z770,Z770⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5787 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2755,Z6929,Z2755,Z2755⟩,Z3515⟩,⟨⟨Z985,Z5158,Z985,Z985⟩,⟨(R u121 Z2096 121),Z6077,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 (R u104 Z2902 104) 116),(R Z7127 u94 94),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1077 85),(R Z5198 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z2219 u108 108),Z6145,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),(R Z7302 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z300,Z4356,Z300,Z300⟩,⟨(R u74 Z1347 74),Z5445,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2403,(R Z6532 u94 94),Z2403,Z2403⟩,⟨Z3198,Z7538,Z3198,Z3198⟩⟩,⟨⟨Z642,Z4732,Z642,Z642⟩,⟨Z1517,(R Z5708 u36 36),Z1517,Z1517⟩,⟨(R u116 Z2627 116),(R Z6792 u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3311⟩,⟨⟨Z830,Z5090,Z830,Z830⟩,⟨(R u104 Z1851 104),(R Z5894 u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2807,(R Z6989 u94 94),Z2807,Z2807⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R Z5273 u36 36),Z1112,Z1112⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6293 u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7367,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4500,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1388 91),(R Z5472 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2430,Z6678,Z2430,Z2430⟩,⟨Z3247,(R Z7720 u94 94),Z3247,Z3247⟩⟩,⟨⟨Z680,Z4954,Z680,Z680⟩,⟨(R u27 Z1566 27),Z5737,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2688 116),Z6854,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3372⟩,⟨⟨Z909,Z5111,Z909,Z909⟩,⟨(R u37 Z1970 37),Z5973,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,Z7035,Z2840,Z2840⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1188 85),Z5350,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2322 101),(R Z6332 u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),(R Z7406 u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4568 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1422 91),Z5535,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2463 104),Z6722,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3273,Z7794,Z3273,Z3273⟩⟩,⟨⟨Z731,(R Z5013 u36 36),Z731,Z731⟩,⟨(R u24 Z1620 24),(R Z5765 u36 36),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u37 Z2712 37),Z6892,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3460⟩,⟨⟨(R u27 Z941 27),(R Z5138 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z2045 104),Z6028,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u24 Z2868 24),(R Z7081 u80 80),(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3746⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4264,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5387,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2365,Z6378,Z2365,Z2365⟩,⟨(R u121 Z3150 121),(R Z7476 u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4644,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,Z5607,Z1501,Z1501⟩,⟨(R u34 Z2560 34),(R Z6764 u80 80),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3293⟩,⟨⟨(R Z774 u80 80),Z5062,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5798,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z6935 u80 80) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3551⟩,⟨⟨(R u24 Z1000 24),Z5171,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2112,Z6082,Z2112,Z2112⟩,⟨(R u121 Z2932 121),Z7143,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1025 116),Z5178,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u74 Z2150 74),Z6094,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2937 121),Z7162,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4288,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5405,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),Z6400,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3173,(R Z7482 u80 80),Z3173,Z3173⟩⟩,⟨⟨Z565,Z4672,Z565,Z565⟩,⟨Z1506,Z5641,Z1506,Z1506⟩,⟨(R u116 Z2578 116),Z6774,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3299⟩,⟨⟨Z783,Z5069,Z783,Z783⟩,⟨(R (R Z1788 u33 33) u36 36),Z5834,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2788,(R Z6944 u80 80),Z2788,Z2788⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5220,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2226 44),Z6158,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2954 57),Z7311,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z326,Z4412,Z326,Z326⟩,⟨(R u27 Z1368 27),Z5456,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2411,Z6592,Z2411,Z2411⟩,⟨(R Z3208 u94 94),Z7558,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z660,Z4910,Z660,Z660⟩,⟨Z1523,(R Z5714 u36 36),Z1523,Z1523⟩,⟨(R u116 Z2676 116),Z6804,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3316⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5097,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u37 Z1885 37),Z5955,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2815,Z7006,Z2815,Z2815⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1128 85),Z5318,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z2290 37),(R (R Z6306 u80 80) u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7386,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1393 91),Z5491,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,Z6701,Z2435,Z2435⟩,⟨Z3262,(R Z7726 u94 94),Z3262,Z3262⟩⟩,⟨⟨Z691,Z4984,Z691,Z691⟩,⟨(R u91 Z1585 91),Z5748,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2693 116),Z6873,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3380⟩,⟨⟨Z920,Z5116,Z920,Z920⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5994,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2850,Z7062,Z2850,Z2850⟩,Z3668⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4152 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1202 24),Z5364,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2348,(R Z6341 u80 80),Z2348,Z2348⟩,⟨(R u57 Z3116 57),(R (R Z7438 u80 80) u94 94),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4588 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1427 91),(R Z5547 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),Z6730,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3278,Z7836,Z3278,Z3278⟩⟩,⟨⟨Z749,Z5021,Z749,Z749⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5772 u36 36),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6900,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3475⟩,⟨⟨(R u91 Z970 91),Z5146,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z6038,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u104 Z2888 104),Z7093,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3823,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u116 Z1035 116),Z5182,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u44 Z2172 44),(R Z6110 u80 80),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2941 121),Z7170,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4312,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5420,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2381 u102 102),(R Z6513 u94 94),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3180,(R Z7516 u94 94),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z593 74),Z4700,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1510,Z5658,Z1510,Z1510⟩,⟨(R Z2592 u98 98),(R Z6779 u80 80),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3303⟩,⟨⟨Z793,Z5077,Z793,Z793⟩,⟨Z1811,Z5850,Z1811,Z1811⟩,⟨Z2797,Z6953,Z2797,Z2797⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨(R u44 Z2233 44),(R Z6233 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2974 121),(R Z7347 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z336 72),(R Z4432 u36 36),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1380 91),Z5461,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2415,Z6600,Z2415,Z2415⟩,⟨Z3219,Z7565,Z3219,Z3219⟩⟩,⟨⟨(R Z669 u69 69),Z4917,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1553,Z5721,Z1553,Z1553⟩,⟨(R u116 Z2681 116),(R Z6834 u94 94),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3339⟩,⟨⟨Z896,Z5101,Z896,Z896⟩,⟨(R u101 Z1896 101),Z5965,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2829,Z7024,Z2829,Z2829⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5329,Z1148,Z1148⟩,⟨(R u101 Z2307 101),(R Z6316 u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7391,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4540,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1398 27),Z5510,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2441 44),Z6709,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3266,Z7782,Z3266,Z3266⟩⟩,⟨⟨(R u74 Z704 74),Z4995,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1592 91),Z5752,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2697 116),Z6881,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3386⟩,⟨⟨Z930,Z5129,Z930,Z930⟩,⟨(R u101 Z1995 101),Z6008,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R Z7068 u80 80),Z2855,Z2855⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4192,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1208 24),Z5372,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2354 u38 38),(R Z6346 u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7443 u80 80) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4608,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨(R u121 Z2519 121),(R Z6737 u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3282,Z7846,Z3282,Z3282⟩⟩,⟨⟨Z765,Z5033,Z765,Z765⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5783 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6923,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3495⟩,⟨⟨(R u91 Z979 91),(R Z5153 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2070 57),Z6046,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u116 Z2896 116),(R Z7123 u94 94),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1072 85),Z5190,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2211,(R Z6125 u94 94),Z2211,Z2211⟩,⟨(R u121 Z2945 121),(R (R Z7296 u80 80) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4332 u36 36),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1329,Z5432,Z1329,Z1329⟩,⟨Z2389,(R Z6525 u94 94),Z2389,Z2389⟩,⟨Z3192,Z7533,Z3192,Z3192⟩⟩,⟨⟨Z634,Z4720,Z634,Z634⟩,⟨Z1514,(R Z5671 u36 36),Z1514,Z1514⟩,⟨(R u116 Z2621 116),(R Z6788 u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3308⟩,⟨⟨(R Z801 u8 8),Z5087,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1815,Z5870,Z1815,Z1815⟩,⟨(R Z2804 u102 102),(R Z6983 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3596⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3873,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u24 Z1109 24),Z5267,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2242 44),(R Z6251 u94 94),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),(R Z7352 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4464,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1384 91),(R Z5466 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2424,Z6666,Z2424,Z2424⟩,⟨Z3239,(R Z7702 u94 94),Z3239,Z3239⟩⟩,⟨⟨Z674,Z4930,Z674,Z674⟩,⟨(R u27 Z1560 27),Z5734,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2685 116),Z6850,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3353⟩,⟨⟨Z905,Z5107,Z905,Z905⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z5970 u80 80),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2834,Z7029,Z2834,Z2834⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4096,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),Z5338,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2316 101),(R Z6328 u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u116 Z3089 116),(R (R Z7400 u80 80) u94 94),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4556 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),Z5529,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2448 44),(R Z6716 u80 80),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3270,Z7788,Z3270,Z3270⟩⟩,⟨⟨Z724,Z5005,Z724,Z724⟩,⟨Z1606,(R Z5761 u36 36),Z1606,Z1606⟩,⟨(R u37 Z2703 37),(R Z6886 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3443⟩,⟨⟨Z934,Z5134,Z934,Z934⟩,⟨(R u101 Z1999 101),Z6022,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2859,(R Z7077 u80 80),Z2859,Z2859⟩,Z3742⟩⟩,⟨⟨⟨Z176,Z4244,Z176,Z176⟩,⟨(R u24 Z1216 24),(R Z5381 u36 36),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2359,(R Z6359 u94 94),Z2359,Z2359⟩,⟨(R u121 Z3143 121),(R Z7459 u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4628,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1487 85),Z5591,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,Z6745,Z2541,Z2541⟩,Z3290⟩,⟨⟨(R Z771 u80 80),Z5058,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5788 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2764,Z6930,Z2764,Z2764⟩,Z3545⟩,⟨⟨Z989,Z5159,Z989,Z989⟩,⟨(R u121 Z2102 121),Z6078,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z7139,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1081 85),Z5208,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z2220 u108 108),Z6146,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7304 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z321 u8 8),Z4360,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,Z5447,Z1348,Z1348⟩,⟨Z2404,Z6577,Z2404,Z2404⟩,⟨Z3201,Z7552,Z3201,Z3201⟩⟩,⟨⟨Z643,Z4904,Z643,Z643⟩,⟨Z1518,(R Z5709 u36 36),Z1518,Z1518⟩,⟨(R u116 Z2630 116),(R Z6795 u94 94),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3312⟩,⟨⟨(R Z852 u21 21),Z5091,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u116 Z1854 116),(R Z5910 u94 94),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2808,(R Z6990 u94 94),Z2808,Z2808⟩,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3881,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1113,(R Z5274 u36 36),Z1113,Z1113⟩,⟨Z2276,(R Z6294 u80 80),Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7368,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4504,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1389 91),Z5474,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2431,Z6681,Z2431,Z2431⟩,⟨Z3257,(R Z7721 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z681,Z4957,Z681,Z681⟩,⟨(R u27 Z1571 27),Z5741,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2689 116),Z6855,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3373⟩,⟨⟨Z910,Z5112,Z910,Z910⟩,⟨(R u37 Z1971 37),(R Z5985 u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2841,Z7036,Z2841,Z2841⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1189 85),Z5352,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2325,(R Z6337 u80 80),Z2325,Z2325⟩,⟨Z3105,(R Z7408 u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z503 74),(R Z4572 u36 36),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1423 91),Z5537,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2464,Z6725,Z2464,Z2464⟩,⟨Z3274,Z7795,Z3274,Z3274⟩⟩,⟨⟨Z733,(R Z5014 u36 36),Z733,Z733⟩,⟨(R u24 Z1621 24),(R Z5766 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u37 Z2714 37),Z6895,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3469⟩,⟨⟨(R u27 Z945 27),Z5140,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6029,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u24 Z2874 24),(R Z7084 u94 94),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3747⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4268,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5390,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2367,Z6390,Z2367,Z2367⟩,⟨Z3155,(R Z7477 u80 80),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z555 91),Z4652,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1502,(R Z5610 u36 36),Z1502,Z1502⟩,⟨(R Z2563 u52 52),Z6765,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3294⟩,⟨⟨(R Z775 u80 80),(R Z5063 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5799,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2778 u38 38),(R Z6937 u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3563⟩,⟨⟨(R u24 Z1001 24),Z5174,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2117,Z6084,Z2117,Z2117⟩,⟨(R u121 Z2933 121),Z7144,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31666 ok31666)
