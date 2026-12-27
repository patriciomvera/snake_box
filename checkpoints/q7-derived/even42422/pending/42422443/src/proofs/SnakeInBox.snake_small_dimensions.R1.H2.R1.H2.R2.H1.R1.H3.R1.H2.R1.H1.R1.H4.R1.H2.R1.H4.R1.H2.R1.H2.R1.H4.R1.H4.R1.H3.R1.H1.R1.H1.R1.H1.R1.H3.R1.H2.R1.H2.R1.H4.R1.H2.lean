import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s36052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (node (lf 70922862567473) (lf 846775146974248992) (lf 70922862567473) (lf 70922862567473)) (node (lf 16712081609) (lf 8781388847497343172622) (lf 16712081609) (lf 16712081609))) (node (node (lf 1269899) (lf 3514795) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 9150422815860589019164) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 1153024870713393212) (lf 1925339) (lf 1925339)) (node (lf 132507191877809) (lf 8191345245313766752282) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349897) (lf 774706006654812190) (lf 101715631349897) (lf 101715631349897)) (node (lf 417827) (lf 1008911876358930496) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 8191075019440519381000) (lf 5839167513) (lf 5839167513)) (node (lf 17114816731) (lf 8191201142220318539824) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022421519) (lf 95668115193886) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 1112473779751305228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 7674566187574735667212) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304359002337))) (node (node (node (lf 1204363) (lf 3473719) (lf 1204363) (lf 1204363)) (node (lf 810742502000967812) (lf 8855211858086892765208) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115288670369) (lf 806241101328810020) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980517099) (lf 8117459183229922230286) (lf 16980517099) (lf 16980517099))) (node (node (lf 1216014783430647814) (lf 3482023) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7449485359) (lf 9372080982320913285148) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 1112519963803762768) (lf 14966989007) (lf 14966989007)) (node (lf 2056437) (lf 8191147090228696973344) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 837768496066019380) (lf 87421711769747) (lf 87421711769747)) (node (lf 1098981675319574692) (lf 9371909876321398472788) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832853203) (lf 8781442887394336833544) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719069) (lf 9445804919216218685488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606352326799) (lf 11543543852) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221912093) (lf 990890333708189708) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 8117360102938608271372) (lf 6510321697) (lf 6510321697)) (lf 3195139))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145828) (lf 8265006119719660945432) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1736836) (lf 1112519960850972708) (lf 1736836) (lf 1736836)) (node (lf 61030076833839) (lf 6936696432321592819738) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1946361875) (lf 3383707) (lf 1946361875) (lf 1946361875)) (node (lf 855780697969049742) (lf 9371729710346070769708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 123709085573321) (lf 7674476113383164837896) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566565) (lf 9445669802431304302624) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 1135043454868357240) (lf 33537051025421) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 9372063014101892137072) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 9445669789237164769288) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358887647) (lf 8191291226307494019142) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528793629) (lf 138550545711156) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 806241099852414990) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345474209) (lf 8191291194421656813580) (lf 141302345474209) (lf 141302345474209)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3211609) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7084324429206577840156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 1153018270220443696) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 8117360110635189665818) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 14228217940) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 9298276000423524368428) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832804051) (lf 5903651732698609958920) (lf 14832804051) (lf 14832804051)) (node (lf 2023655) (lf 7674737337554715590692) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 136349643374616) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 891811141637423112) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 8781289767206029213708) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577)) (node (node (lf 123705863938201) (lf 16644636792) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523358271) (lf 846775146571595802) (lf 8523358271) (lf 8523358271)) (node (lf 195720855199780) (lf 8191048001141289992206) (lf 195720855199780) (lf 195720855199780)) (lf 3277083)))) (node (node (node (node (lf 286727) (lf 3260715) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 6641530511643681980440) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288241712) (lf 1112497970349654048) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136355549855912) (lf 7674638246268285353998) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 147337511018500) (lf 3408231) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318390243469) (lf 8855301932278463594524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 990900775847247923) (lf 1695823) (lf 1695823)) (node (lf 17248952529) (lf 6493992592248802672672) (lf 17248952529) (lf 17248952529))) (node (node (lf 101165338640520) (lf 1008893187278503966) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466531) (lf 9371954901322555981888) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 6936714436824497684488) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 8191246178216592326704) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 95668786282536) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026805) (lf 1112477078286237708) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338141) (lf 9445453618654073847820) (lf 6510338141) (lf 6510338141)) (lf 141304224751841))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 7084333434206809341976) (lf 6912598055) (lf 6912598055)) (node (lf 7121298999747529801888) (lf 1112497970618089508) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16913400042) (lf 8117504219226196017166) (lf 16913400042) (lf 16913400042))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3154436111) (lf 8855401012569777553438) (lf 3154436111) (lf 3154436111)) (node (lf 16040714439) (lf 1071977669606621276) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 7674692299359418548256) (lf 2056439) (lf 2056439))) (node (node (lf 8043492070650799079562) (lf 109963645575226) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515687) (lf 9150593984532266614870) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 8117414143935113560072) (lf 16846151899) (lf 16846151899)) (node (lf 16980549853) (lf 8781541995173441486908) (lf 16980549853) (lf 16980549853))) (node (node (lf 122606218076303) (lf 105564793733166) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919622172) (lf 999876091076919308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838161) (lf 7305757406889440149516) (lf 8657838161) (lf 8657838161)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 1117002668952191000) (lf 11342766245) (lf 11342766245)) (node (lf 12027736546106338197510) (lf 846773494955343920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735759) (lf 8781370839695903424538) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704687641) (lf 10201686040) (lf 5704687641) (lf 5704687641)) (node (lf 1071961176664227982) (lf 7084387488397454164012) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773448) (lf 9445363544462503018504) (lf 131955422773448) (lf 131955422773448)) (node (lf 16980582645) (lf 9445732852826087604256) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093911069) (lf 94568200896536) (lf 4093911069) (lf 4093911069)) (node (lf 8120639541) (lf 806221308240166920) (lf 8120639541) (lf 8120639541)) (node (lf 121510733455517) (lf 8781650052977196253192) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445881521099734106334) (lf 8781641079862801956934) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342732825) (lf 131953878499386) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 936847138313863182) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 8781641047976964751372) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244303))) (node (node (node (lf 1188972292462395396) (lf 3178845) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1342130966160048162) (lf 7822203199355556839452) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399305) (lf 891816092325429308) (lf 14027399305) (lf 14027399305)) (node (lf 70926083956785) (lf 7305757414586021543962) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429642899) (lf 16107266160) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 1008916279371497518) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839151175) (lf 7305604282303086018568) (lf 5839151175) (lf 5839151175)) (node (lf 13872528070710259515448) (lf 9445624768634053771300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682637) (lf 92369446043676) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 936823497270362120) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 6493947545257412608012) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590897)) (node (node (lf 8265006124671624773784) (lf 131955757547606) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575611) (lf 1112503467505221658) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 6493974567954688507918) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 7822122132363240767512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744829) (lf 1112510064977739808) (lf 141300197744829) (lf 141300197744829)) (node (lf 909419) (lf 9445525677347623534606) (lf 909419) (lf 909419))) (node (node (lf 85771370446980) (lf 3211631) (lf 85771370446980) (lf 85771370446980)) (node (lf 11879686285) (lf 9150593952646429409308) (lf 11879686285) (lf 11879686285)) (node (lf 5436465167) (lf 1071965574978715718) (lf 5436465167) (lf 5436465167)) (node (lf 17248952497) (lf 8117306070738196004896) (lf 17248952497) (lf 17248952497))) (node (node (lf 32437673631771) (lf 837761898996252712) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639461) (lf 9298276011418640646208) (lf 3825639461) (lf 3825639461)) (node (lf 1549304248956256280) (lf 8191093033839028895752) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 14020102025499227619388) (lf 8191291214212866113584) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86441664369572064459407374) (lf 123156577386536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 792710508217499660) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 7674584201973245181964) (lf 6510338129) (lf 6510338129)) (lf 141303956119745))) (node (node (node (lf 106501) (lf 3309885) (lf 106501) (lf 106501)) (node (lf 15503515811) (lf 7822230218754297856024) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933327044768) (lf 1112503468176310308) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16913399980) (lf 8191345238716696985614) (lf 16913399980) (lf 16913399980))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 61027123585039) (lf 7084333443002902364200) (lf 61027123585039) (lf 61027123585039)) (node (lf 16040714383) (lf 1153052358504087662) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 7674737335355692335136) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 1008911878976176192) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 1144037459110953056) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 7674737322161552801800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 8781587031169715273788) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 131953073193006) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187741) (lf 1071933685114978316) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212113) (lf 8781496932788888633356) (lf 123710025212113) (lf 123710025212113)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 8855446045267516456984) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575865450695) (lf 936845484885434416) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 140203773452495) (lf 7305649328194964455450) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981059645284696068) (lf 11274838056) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 35737416622121) (lf 9150449846254446313516) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 6493893499862860808200) (lf 14698586323) (lf 14698586323)) (node (lf 16980549813) (lf 8117360116132747804708) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384602653) (lf 105563317338136) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825541145) (lf 806229004821676040) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 5903597691702104670220) (lf 139103322218653) (lf 139103322218653)) (node (lf 9408965512754617893054) (lf 8781641085360360095824) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756967207516225564) (lf 12885721152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 999897533097164814) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6913040483) (lf 9445804899425009385484) (lf 6913040483) (lf 6913040483)) (lf 3195157))) (node (node (node (lf 92919001325701) (lf 3293533) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7896017197248293535772) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 936852084572684348) (lf 876623) (lf 876623)) (node (lf 17248952559) (lf 8781496940485470027802) (lf 17248952559) (lf 17248952559))) (node (node (lf 1253401) (lf 17046790270) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320616) (lf 8855446060660679245876) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 8781343808202534502408) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 9445669804630327558180) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 105563585773596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094124059) (lf 999897532694511624) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 8117261023746805940236) (lf 140202833862815) (lf 140202833862815)) (lf 70926889525313)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 1112519960179884058) (lf 12819325103) (lf 12819325103)) (node (lf 16040911015) (lf 8117288046444081840142) (lf 16040911015) (lf 16040911015)) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 6641602569237720039448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557171361) (lf 1071944680231256096) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925347) (lf 8191201123528620867598) (lf 1925347) (lf 1925347))) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 9298239962830412316700) (lf 12684992653) (lf 12684992653)) (node (lf 7449862223) (lf 1112510068198965328) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 6936768493214165762080) (lf 958563) (lf 958563))) (node (node (lf 10404368998033204142098) (lf 837765197531136046) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571364) (lf 1117010368754810966) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869851) (lf 7305703361494888349704) (lf 6241869851) (lf 6241869851)) (node (lf 14020102025498824769596) (lf 8781641067768174051376) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 122606352326811) (lf 102266124582956) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860061) (lf 891811141905858572) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689952801) (lf 9445471633052583362572) (lf 53332689952801) (lf 53332689952801)) (lf 9482770506746634698944))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 9297969744653746339864) (lf 22542605918217) (lf 22542605918217)) (node (lf 1736904) (lf 999897534573559844) (lf 1736904) (lf 1736904)) (node (lf 69826572574823) (lf 9445732842930482954254) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 8855446054063609479208) (lf 131404458762415) (lf 131404458762415)) (node (lf 184725470322766) (lf 6051162634893771505672) (lf 184725470322766) (lf 184725470322766)) (node (lf 9224480056518695862450) (lf 9445624766435030515744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521691) (lf 1135030260728823904) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 9298276029010826690656) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 9445624753240890982408) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711704186634616894) (lf 8781650081564498575420) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 13423247412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 806229005224329230) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 8191246158425383026700) (lf 123710025113761) (lf 123710025113761)) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 11342749833) (lf 7084306414808068325404) (lf 11342749833) (lf 11342749833)) (node (lf 1035945575865442438) (lf 990890336124108848) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8855513644349823500462) (lf 9445471640749164757018) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910023) (lf 12080734260) (lf 1677910023) (lf 1677910023)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 8117206978352254140424) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 7674692301558441803812) (lf 974951) (lf 974951))) (node (node (lf 51131384569869) (lf 123155503644696) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 1112479277041090568) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520860) (lf 7305550241306580729868) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70927023841377) (lf 9445804936808404729936) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954589) (lf 139650862661696) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808193998979228) (lf 1112477079225761818) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128658297348258) (lf 6936669404126758780942) (lf 128658297348258) (lf 128658297348258)) (lf 3326229))) (node (node (node (lf 900812294652502150) (lf 3244383) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094009381) (lf 9371756723147742019612) (lf 4094009381) (lf 4094009381)) (node (lf 1486246157188972610) (lf 999902483382517820) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16175194321) (lf 8117504225823265783834) (lf 16175194321) (lf 16175194321))) (node (node (lf 204809) (lf 774704907143184412) (lf 204809) (lf 204809)) (node (lf 1080969475564863656) (lf 9371954898024021098554) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1108007568553853078) (lf 6936696422425988169736) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 9445732855025110859812) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282853224588) (lf 131951865233436) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 94905178124558541550665754) (lf 1153057303420731400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 6051252709085342334988) (lf 140202699579551) (lf 140202699579551)) (lf 70926620958785)) (node (node (lf 11208532131) (lf 17046683748) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 738678307805233184) (lf 17114325167) (lf 17114325167)) (node (lf 16175128777) (lf 7305649321597894688782) (lf 16175128777) (lf 16175128777)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 139654620758136) (lf 29139809902627) (lf 29139809902627)) (node (lf 70922862567457) (lf 891800691847618592) (lf 70922862567457) (lf 70922862567457)) (node (lf 16174882985) (lf 9445471634152094990350) (lf 16174882985) (lf 16174882985))) (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 9297996768450533867548) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794187) (lf 1153057306910392380) (lf 1794187) (lf 1794187)) (node (lf 2105585) (lf 8781641055673546145818) (lf 2105585) (lf 2105585))) (node (node (lf 828750302635278472) (lf 783713205909569566) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417811) (lf 8855446067257749012544) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 8781370829800298774536) (lf 8120967255) (lf 8120967255)) (node (lf 17114816699) (lf 9445579739234849751088) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636831121423) (lf 102265185058846) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126003273486450842) (lf 720652909616037900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918370892693662) (lf 8117288045344570212364) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304359002305))) (node (node (node (lf 1335435) (lf 3522871) (lf 1335435) (lf 1335435)) (node (lf 810742502202318980) (lf 9297933715856727310360) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 141300197695665) (lf 846775147242684452) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175161517) (lf 8191246159524894654478) (lf 16175161517) (lf 16175161517))) (node (node (lf 1216014783430770703) (lf 3391859) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 26941189316623) (lf 6862963501421172195358) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730831) (lf 1153035865829670992) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 8781442900588476366880) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 963869285632622644) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 8855446078252865290324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 9445525674049088651272) (lf 16846135515) (lf 16846135515)) (node (lf 17249050845) (lf 7674737350748855124028) (lf 17249050845) (lf 17249050845))) (node (node (lf 122608365609119) (lf 131952938975276) (lf 122608365609119) (lf 122608365609119)) (node (lf 33538661785629) (lf 1112510063635562508) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 8191147079233580695564) (lf 70925010313297) (lf 70925010313297)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145800) (lf 9298023787849274884120) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 1153019921904435236) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 7305631313796454940698) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3556974611) (lf 3408255) (lf 3556974611) (lf 3556974611)) (node (lf 1071961176731410598) (lf 6862999537914772619308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 132506252353737) (lf 8117197971152999383048) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 8191345248612301635616) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 85772107743256) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 9372081028500401651824) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8191345235418162102280) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358756543) (lf 8781587036667273412678) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 35736342749209) (lf 105565599039546) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 1112485874513608718) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345375905) (lf 8781587004781436207116) (lf 141302345375905) (lf 141302345375905)) (lf 3326221))) (node (node (node (lf 22541666164743) (lf 3227993) (lf 22541666164743) (lf 22541666164743)) (node (lf 3959808045) (lf 9371720694350722990108) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614601) (lf 1153019922709741616) (lf 114912455614601) (lf 114912455614601)) (node (lf 70926084202577) (lf 8191147086930162090010) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893319) (lf 14362435670) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 9372062976718496792620) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443482325) (lf 6051225685288554807304) (lf 16443482325) (lf 16443482325)) (node (lf 2023639) (lf 8117459195324550135844) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 138548666662936) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 1112497968739041288) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 9445372553860781031436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023743073)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 891811142845382682) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 8781343811501069385742) (lf 1892455) (lf 1892455)) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 6862891440528599253016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241696) (lf 936847139521822752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131956832010408) (lf 8117360104038119899150) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 147337511141389) (lf 3424615) (lf 147337511141389) (lf 147337511141389)) (node (lf 11879686309) (lf 9298023790048298139676) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 990900781685899334) (lf 5436465223) (lf 5436465223)) (node (lf 17248952497) (lf 6936714450018637217824) (lf 17248952497) (lf 17248952497))) (node (node (lf 828750302635278472) (lf 1116979578335592478) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466515) (lf 9150666030031676768320) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 7305649318299359805448) (lf 6510256153) (lf 6510256153)) (node (lf 68727731888189) (lf 8781541988576371720240) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 52228882915343) (lf 98967321215016) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026797) (lf 806234502648332300) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051153) (lf 6493992581253686394892) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751809))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 11745435815) (lf 6862999526919656341528) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545776) (lf 936838887815667748) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16108044460) (lf 8191291195521168441358) (lf 16108044460) (lf 16108044460))) (node (node (lf 927837190347636870) (lf 3408249) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4228243471) (lf 9371909846634584522782) (lf 4228243471) (lf 4228243471)) (node (lf 13893165199) (lf 1153042462899437660) (lf 13893165199) (lf 13893165199)) (node (lf 2023651) (lf 8117414157129253093408) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 1008908580441292858) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515671) (lf 9298167937122211463254) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 8191201120230085984264) (lf 14967070875) (lf 14967070875)) (node (lf 16980549821) (lf 9445624781828193304636) (lf 16980549821) (lf 16980549821))) (node (node (lf 122606218043535) (lf 13423198254) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714816837451367415836) (lf 1112511163147206668) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510223393) (lf 7674692288364302270476) (lf 6510223393) (lf 6510223393)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 11879653543) (lf 8265096191712208519192) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 1112492473865175088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735727) (lf 9445453626350655242266) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182836931263069306884) (lf 10470121500) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1450033) (lf 8264979109117012951084) (lf 1450033) (lf 1450033)) (node (lf 131956429430990) (lf 5682236760618164142088) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712114389) (lf 9445804910420125663264) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241394717) (lf 95667712540696) (lf 6241394717) (lf 6241394717)) (node (lf 4362543145) (lf 1112466082901360648) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766813) (lf 9445732839631948070920) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099734106302) (lf 8781650087062056714310) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293657) (lf 138550948364346) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 1112503466699915278) (lf 139100905971869) (lf 139100905971869)) (node (lf 9445746397716005126304) (lf 9445723834631716569100) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260687))) (node (node (node (lf 9740061028098481635332) (lf 3195229) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966965370924) (lf 8855220867485170778140) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1646729) (lf 1112497972228702268) (lf 1646729) (lf 1646729)) (node (lf 1657395039200722992) (lf 7674692296060883664922) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10671546503) (lf 16107044931) (lf 10671546503) (lf 10671546503)) (node (lf 106114751766697) (lf 9371954891426951331886) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376054855) (lf 7674539163777948139528) (lf 6376054855) (lf 6376054855)) (node (lf 17249018101) (lf 8117504231320823922724) (lf 17249018101) (lf 17249018101))) (node (node (lf 121508719763613) (lf 94568469331996) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405299277976) (lf 1112503466297262088) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862871) (lf 6936669403027247153164) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590881)) (node (node (lf 1008911880453079196) (lf 139652339056726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575599) (lf 990890334647713818) (lf 12953575599) (lf 12953575599)) (node (lf 16040911075) (lf 6936696425724523053070) (lf 16040911075) (lf 16040911075)) (lf 3178785)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 8264843990133075312664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691323553) (lf 999897534305124384) (lf 106115691323553) (lf 106115691323553)) (node (lf 876643) (lf 7305757407988951777294) (lf 876643) (lf 876643))) (node (node (lf 94567463469188) (lf 3260783) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915460010125) (lf 9371954881531346681884) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 1112519963132674118) (lf 6375989319) (lf 6375989319)) (node (lf 16174948529) (lf 8191093047033168429088) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738740763) (lf 783720902490964012) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074917) (lf 9372062987713613070400) (lf 4094074917) (lf 4094074917)) (node (lf 1794139) (lf 8781388844198808289288) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 8781587024572645507120) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357615255) (lf 131952670539816) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 1112485874379390988) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8117306059743079727116) (lf 8657838175) (lf 8657838175)) (lf 141303419248833))) (node (node (node (lf 2483134469) (lf 3326269) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 8264952076524132401176) (lf 11745419399) (lf 11745419399)) (node (lf 9445602263833815416992) (lf 990890335318802468) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1957999) (lf 8781641049076476379150) (lf 1957999) (lf 1957999))) (node (node (lf 188435) (lf 3219847) (lf 188435) (lf 188435)) (node (lf 97318524477583) (lf 9297942731852075089960) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8117459193125526880288) (lf 1859795) (lf 1859795))) (node (node (lf 2214830107) (lf 1080969473014235200) (lf 2214830107) (lf 2214830107)) (node (lf 1466519) (lf 9150666047623862812768) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 8117459179931387346952) (lf 1810525) (lf 1810525)) (node (lf 70927023726687) (lf 8191345264005464424508) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140627843104918) (lf 138550143057966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472891) (lf 1112519959240359948) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 9445579719443640451084) (lf 141302345490653) (lf 141302345490653)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 11879653541) (lf 9371954879332323426328) (lf 11879653541) (lf 11879653541)) (node (lf 963883583378350214) (lf 936847140595564592) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 140203773255855) (lf 7674584209669826576410) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645553131524) (lf 11543863340) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 62125695688745) (lf 9298023798844391161900) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 6936615357632695353352) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8191147092427720228900) (lf 16443416757) (lf 16443416757))) (node (node (lf 4093878285) (lf 13423018008) (lf 4093878285) (lf 4093878285)) (node (lf 8120639529) (lf 806232303356608520) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 6051171644292049518604) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 9445723872015111913552) (lf 2105473) (lf 2105473))) (node (node (lf 10625756967207516209176) (lf 131954281152576) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697948) (lf 1071955127135223822) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7181492323) (lf 5903651735997144842254) (lf 7181492323) (lf 7181492323)) (lf 3227925))) (node (node (node (lf 756688309476966532) (lf 3342685) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288703013) (lf 8264952078723155656732) (lf 3288703013) (lf 3288703013)) (node (lf 745539) (lf 1112503469786923068) (lf 745539) (lf 745539)) (node (lf 16175194321) (lf 7674737332057157451802) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214797321) (lf 17046683715) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328744) (lf 9150593965840568942644) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951430) (lf 9445426594857286320136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523849851) (lf 8191345250811324891172) (lf 8523849851) (lf 8523849851))) (node (node (lf 990895282853224602) (lf 13423050780) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8254890043) (lf 1071955126732570632) (lf 8254890043) (lf 8254890043)) (node (lf 140202699612375) (lf 8191048000041778364428) (lf 140202699612375) (lf 140202699612375)) (lf 70926889394241)) (node (node (lf 2617548835) (lf 138553498501216) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 1153019921233346586) (lf 12819325087) (lf 12819325087)) (node (lf 15503777959) (lf 8781370833098833657870) (lf 15503777959) (lf 15503777959)) (lf 3293473)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 810742502202319010) (lf 6862963498122637312024) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 106115557105825) (lf 1112519960582537248) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056427) (lf 8781496933888400261134) (lf 2056427) (lf 2056427))) (node (node (lf 43433863667727) (lf 3375473) (lf 43433863667727) (lf 43433863667727)) (node (lf 846773498580074636) (lf 9372026939125384740892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989263) (lf 999913478498795600) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 7305703374689027883040) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426501156891) (lf 864786795295408174) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9002857885867424759972) (lf 1080987069293920352) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087579) (lf 7674638242969750470664) (lf 6376087579) (lf 6376087579)) (node (lf 17249050875) (lf 9445723854422925869104) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521357582479) (lf 105564659515436) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977645) (lf 1112497969007476748) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 6936768482219049484300) (lf 70925010329633) (lf 70925010329633)) (lf 9482770504547611443392))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 7084387477402337886232) (lf 26940786663433) (lf 26940786663433)) (node (lf 14228717700) (lf 999889285216452644) (lf 14228717700) (lf 14228717700)) (node (lf 62129856897071) (lf 9445804900524521013262) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 9371954888128416448552) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513271053890756686) (lf 6493884492663606050824) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599349) (lf 8117504229121800667168) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378253) (lf 1144037459110920259) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 9372063005305799114848) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 8117504215927661133832) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711701987074490430) (lf 9445732868219250393148) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 806232303759261710) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490593) (lf 8781541968785162420236) (lf 141302345490593) (lf 141302345490593)) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3260753) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 8855193845887406506012) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 999897535378866224) (lf 14027399367) (lf 14027399367)) (node (lf 9372026984762365821102) (lf 6936768489915630878746) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838675991) (lf 12483387450) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 9371954890327439704108) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820755) (lf 8190993954647226564616) (lf 6241820755) (lf 6241820755)) (node (lf 974935) (lf 8117414159328276348964) (lf 974935) (lf 974935))) (node (node (lf 88521223397517) (lf 10201366552) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 806241099449761800) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 7674485122781442850828) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023841345) (lf 8781650099156684619868) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954585) (lf 15034024032) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 806234503587856410) (lf 4362592315) (lf 4362592315)) (node (lf 195720855199842) (lf 7305604285601620901902) (lf 195720855199842) (lf 195720855199842)) (lf 3162395))) (node (node (node (lf 900812294652502148) (lf 3277151) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3020201997) (lf 7084387479601361141788) (lf 3020201997) (lf 3020201997)) (node (lf 1794255) (lf 999902479355985980) (lf 1794255) (lf 1794255)) (node (lf 16175194289) (lf 8191291202118238208026) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214797321) (lf 837755301926486044) (lf 2214797321) (lf 2214797321)) (node (lf 1466419) (lf 9372026955618059157562) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 7305631303900850290696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7305757426680649449520) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 806222408020246540) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194702) (lf 6493974566855176880140) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926084087873)) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 1112479278651703328) (lf 17114325151) (lf 17114325151)) (node (lf 16175128745) (lf 7674584203072756809742) (lf 16175128745) (lf 16175128745)) (lf 3260709))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (node (lf 70922862534689) (lf 891811143248035872) (lf 70922862534689) (lf 70922862534689)) (node (lf 16711753897) (lf 6936768483318561112078) (lf 16711753897) (lf 16711753897))) (node (node (lf 24740957888517) (lf 3424613) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538124849165) (lf 9371783744745506291740) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 936857586157355078) (lf 1925259) (lf 1925259)) (node (lf 1974481) (lf 9445723842328297963546) (lf 1974481) (lf 1974481))) (node (node (lf 87971199107208) (lf 837756401438113822) (lf 87971199107208) (lf 87971199107208)) (node (lf 1482931) (lf 9150593972437638709312) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 9445453616455050592264) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 7674737344151785357360) (lf 16846250171) (lf 16846250171))) (node (node (lf 52229017165839) (lf 123155906297886) (lf 52229017165839) (lf 52229017165839)) (node (lf 1126004372998078618) (lf 806232303625043980) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371950412022486253726) (lf 8191075021639542636556) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358904033))) (node (node (node (lf 1335443) (lf 3309881) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 9371720692151699734552) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 1112492473059868708) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980467885) (lf 8781541969884674048014) (lf 16980467885) (lf 16980467885))) (node (node (lf 9961593105864873598982) (lf 3473779) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 34637904994319) (lf 963880282023968798) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448463) (lf 1153057308252569680) (lf 14027448463) (lf 14027448463)) (node (lf 2007251) (lf 9445525687243228184608) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 1008905281906409524) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515699) (lf 9371954912317672259668) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 7305757404690416893960) (lf 14832853147) (lf 14832853147)) (node (lf 17249050813) (lf 8117459208518689669180) (lf 17249050813) (lf 17249050813))) (node (node (lf 87421577519247) (lf 139649520484396) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 999876089398845452) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 8781442889593360089100) (lf 53332555735073) (lf 53332555735073)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 963880281621315608) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504854511682) (lf 846773490995847216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110621361578709332567638062) (lf 7674566195271317061658) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5704687635) (lf 3441023) (lf 5704687635) (lf 5704687635)) (node (lf 1071953480082833550) (lf 7084360466799689891884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1080987069898670280) (lf 8190984947447971807240) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7852564565) (lf 8781641058972081029152) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569883) (lf 86871619387416) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543157) (lf 98415418466312) (lf 4362543157) (lf 4362543157)) (node (lf 123709890977949) (lf 8781641045777941495816) (lf 123709890977949) (lf 123709890977949)) (node (lf 140204578824415) (lf 9445669823322025230406) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528793625) (lf 13423296570) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 846775145766289422) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942032) (lf 9445669791436188024844) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162383))) (node (node (node (lf 9740061028098481635332) (lf 3277145) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7181131823) (lf 6641611578635998052380) (lf 7181131823) (lf 7181131823)) (node (lf 13490512009) (lf 1153018270221000752) (lf 13490512009) (lf 13490512009)) (node (lf 70926084202545) (lf 8781442897289941483546) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429659287) (lf 15033524320) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 9372080991117006307372) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134155184283858) (lf 6493947543058389352456) (lf 134155184283858) (lf 134155184283858)) (node (lf 2039929) (lf 8191246171619522560036) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 139648178307096) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 936823494652878856) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023743041)) (node (node (lf 123708011454617) (lf 136353669906516) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 1112497969947000858) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 9445426598155821203470) (lf 61029808365639) (lf 61029808365639)) (lf 3326235)))) (node (node (node (node (lf 548883) (lf 3326251) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608610) (lf 7084252369413516525592) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268019740704) (lf 1112503467907874848) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136355549610152) (lf 8191147080333092323342) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1206988891270258692) (lf 3457383) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103915728511117) (lf 8265096193911231774748) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 990900777659367494) (lf 6376005711) (lf 6376005711)) (node (lf 16174948529) (lf 7305649331493499338784) (lf 16174948529) (lf 16174948529))) (node (node (lf 101165808427144) (lf 1134993976845107230) (lf 101165808427144) (lf 101165808427144)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 7674584199774221926408) (lf 8120967193) (lf 8120967193)) (node (lf 70926889361469) (lf 9445624775231123537968) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52228882882575) (lf 105564391079976) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026781) (lf 792710503654096908) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 6936714439023520940044) (lf 70925010329693) (lf 70925010329693)) (lf 141304224686273))) (node (node (node (lf 73733) (lf 3195197) (lf 73733) (lf 73733)) (node (lf 15503532199) (lf 7084360455804573614104) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545760) (lf 936847139790258212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 138554573144236) (lf 8781587005880947834894) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 927837191354310794) (lf 3424633) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7449468943) (lf 6420241649148895789096) (lf 7449468943) (lf 7449468943)) (node (lf 16040845519) (lf 1071978769118249054) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 8191201133424225517600) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 1080966174479351866) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023609) (lf 9371954913417183887446) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 8781496930589865377800) (lf 14698569883) (lf 14698569883)) (node (lf 16980353213) (lf 8117504244514963456060) (lf 16980353213) (lf 16980353213))) (node (node (lf 122608365592719) (lf 123156980039726) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 1071933684510515212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838113) (lf 8117414146134136815628) (lf 8657838113) (lf 8657838113)) (lf 3178761))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (node (lf 11342766217) (lf 8265105198911463276568) (lf 11342766217) (lf 11342766217)) (node (lf 127008023060679) (lf 891811144321777712) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773485287) (lf 6493992588950267789338) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182981046451145162756) (lf 10469531676) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 26941189365801) (lf 8855274919476792344620) (lf 26941189365801) (lf 26941189365801)) (node (lf 131956429430984) (lf 5903597689503081414664) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712114357) (lf 7305703376888051138596) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 98966247473176) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543129) (lf 806222407751811080) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 9445804897225986129928) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099733975230) (lf 9445732873716808532038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625612834976808796184) (lf 13423345728) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 990890333842407438) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 8781650055176219508748) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326223))) (node (node (node (lf 1188972293469052932) (lf 3244381) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1342130966965354530) (lf 6862999529118679597084) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027399305) (lf 936852081955274803) (lf 14027399305) (lf 14027399305)) (node (lf 1657395039200477232) (lf 8117414153830718210074) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 14429708439) (lf 16644137080) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607917) (lf 7084387492795500675124) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839052823) (lf 8117261021547782684680) (lf 5839052823) (lf 5839052823)) (node (lf 17249018041) (lf 8191291207615796346916) (lf 17249018041) (lf 17249018041))) (node (node (lf 121508719730829) (lf 98966515908636) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 990890333439754248) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7305604284502109274124) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590849)) (node (node (lf 1008911880453079192) (lf 15033204832) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575583) (lf 999897533902471194) (lf 12953575583) (lf 12953575583)) (node (lf 15504007367) (lf 7305631307199385174030) (lf 15504007367) (lf 15504007367)) (lf 3211553)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 95119098552483) (lf 6862900447727854010392) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197744817) (lf 1071944679626792992) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007723) (lf 7674692289463813898254) (lf 1007723) (lf 1007723))) (node (node (lf 94568470126730) (lf 3285391) (lf 94568470126730) (lf 94568470126730)) (node (lf 12684992677) (lf 1080949679992897564) (lf 12684992677) (lf 12684992677)) (node (lf 7449731143) (lf 1153030368271532102) (lf 7449731143) (lf 7449731143)) (node (lf 141303419117745) (lf 8781388857392947822624) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738707987) (lf 837764098019508268) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025198314593337380) (lf 1008923977697722454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376104027) (lf 9445471630853560107016) (lf 6376104027) (lf 6376104027)) (node (lf 14020102025499227422780) (lf 9445669811227397324848) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 88521357615247) (lf 95669054717996) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 846775145632071692) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 8191093036038052151308) (lf 6510338081) (lf 6510338081)) (lf 9482770506747171700960))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 810731502521712664) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 1112510065246175268) (lf 581699) (lf 581699)) (node (lf 62129856929895) (lf 9445723835731228196878) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221203) (lf 3375485) (lf 221203) (lf 221203)) (node (lf 131403519221927) (lf 9371729708147047514152) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513271053890756686) (lf 5682227753418909384712) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859763) (lf 8191246169420499304480) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 9298240000213807661152) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 8191246156226359771144) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747998) (lf 8781641074365243818044) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140627843104910) (lf 102266661453876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 1153019920293822476) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 7674737324360576057356) (lf 123710025212065) (lf 123710025212065)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 9150666008041444212760) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035941177416278150) (lf 936845487502917680) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9372026984762366017742) (lf 8117306067439661121562) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645553180676) (lf 11543273516) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 62126769446959) (lf 9371810775139363586092) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 7305550239107557474312) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 8781442902787499622436) (lf 991351) (lf 991351))) (node (node (lf 6241361933) (lf 116558433779736) (lf 6241361933) (lf 6241361933)) (node (lf 94300641436780481642561560) (lf 1112477078017802248) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1135030266232520916) (lf 6493893502061884063756) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023841401) (lf 8781650092559614853200) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357631641) (lf 136352327729216) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401632412) (lf 1153019920428040206) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772475619) (lf 6051225688587089690638) (lf 15772475619) (lf 15772475619)) (lf 3277077))) (node (node (node (lf 900803497552822404) (lf 3162463) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094042157) (lf 8855247889082935050268) (lf 4094042157) (lf 4094042157)) (node (lf 876611) (lf 990895284127760444) (lf 876611) (lf 876611)) (node (lf 16175194289) (lf 8117459189826991996954) (lf 16175194289) (lf 16175194289))) (node (node (lf 270361) (lf 109961363873816) (lf 270361) (lf 270361)) (node (lf 1080969475564880044) (lf 9371954894725486215220) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553951382) (lf 6051252706886319079432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 8781641061171104284708) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939724) (lf 117658213859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341787) (lf 1112519958971924488) (lf 4228341787) (lf 4228341787)) (node (lf 122610245099679) (lf 8781343810401557757964) (lf 122610245099679) (lf 122610245099679)) (lf 70926621089889)) (node (node (lf 303139) (lf 139653010145376) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 738678303241830432) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 6493992582353198022670) (lf 131407143526599) (lf 131407143526599)) (lf 3326241)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 7084324427007554584600) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197728433) (lf 1153019921635999776) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040943843) (lf 9445579720543152078862) (lf 16040943843) (lf 16040943843))) (node (node (lf 1215997190170861574) (lf 3408241) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 1112511167710609488) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 7674638256163890004000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426366930962) (lf 1080959577409585198) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1098981675520925874) (lf 1117015866312949856) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 104576584825608357357961242) (lf 8117360100739585015816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599005) (lf 8781650074967428808752) (lf 16980599005) (lf 16980599005))) (node (node (lf 122606352326807) (lf 13423181868) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977629) (lf 936847138179645452) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 7305703363693911605260) (lf 6510321745) (lf 6510321745)) (lf 9482761497348356702400))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 8264979098121896673304) (lf 26940786647049) (lf 26940786647049)) (node (lf 1638532) (lf 1112511164757819428) (lf 1638532) (lf 1638532)) (node (lf 69826572574767) (lf 6051252716781923729434) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756686) (lf 6936606350433440595976) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121131109) (lf 8191291205416773091360) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093878299) (lf 1117024658312331376) (lf 4093878299) (lf 4093878299)) (node (lf 2023591) (lf 9372081019704308629600) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 8191291192222633558024) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358985951) (lf 9445804925813288452156) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 18144022470681) (lf 123157382692916) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 806234502782550030) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345474257) (lf 9445624755439914237964) (lf 141302345474257) (lf 141302345474257)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3293521) (lf 13355901063) (lf 13355901063)) (node (lf 11879653513) (lf 6641602571436743295004) (lf 11879653513) (lf 11879653513)) (node (lf 1646791) (lf 1071955129416925232) (lf 1646791) (lf 1646791)) (node (lf 9372026984762097385646) (lf 7305703371390492999706) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838725143) (lf 12886040640) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 9150666019036560490540) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 761941) (lf 8781289765007005958152) (lf 761941) (lf 761941)) (node (lf 2040055) (lf 8191201135623248773156) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638235) (lf 126454038577176) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 1112485874110955528) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 8117206980551277395980) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023808625) (lf 9445732885811436437596) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 123708011454623) (lf 1638500) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 1112479278249050138) (lf 4362592303) (lf 4362592303)) (node (lf 1603345245797105700) (lf 7674539167076483022862) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3195163))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 4094009357) (lf 7822257242551085383708) (lf 4094009357) (lf 4094009357)) (node (lf 1925327) (lf 1112511166368432188) (lf 1925327) (lf 1925327)) (node (lf 141303419363537) (lf 8781587012478017601562) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410057) (lf 864776899690758172) (lf 3825410057) (lf 3825410057)) (node (lf 434227) (lf 1008916280579457088) (lf 434227) (lf 434227)) (node (lf 6510272597) (lf 7674566185375712411656) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 7674692308155511570480) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454287) (lf 138548935098396) (lf 18144022454287) (lf 18144022454287)) (node (lf 855787295844221082) (lf 1112467182681440268) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265145767599913156766) (lf 6936696424625011425292) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304359002361)) (node (node (lf 15235080355) (lf 138554572243056) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 806241101060374560) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 8117306060842591354894) (lf 16711999689) (lf 16711999689)) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 6346382606463792283672) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 891800695136108576) (lf 70922862469153) (lf 70922862469153)) (node (lf 136355549855944) (lf 7305703364793423233038) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 147336437276676) (lf 3457381) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915728511141) (lf 8265006121918684200988) (lf 103915728511141) (lf 103915728511141)) (node (lf 128657491869834) (lf 1112503470458011718) (lf 128657491869834) (lf 128657491869834)) (node (lf 1974449) (lf 8781650062872800903194) (lf 1974449) (lf 1974449))) (node (node (lf 101165808427158) (lf 864777999202385950) (lf 101165808427158) (lf 101165808427158)) (node (lf 1532083) (lf 9298167925027583557696) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 6493992579054663139336) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 8117459201921619902512) (lf 16846119099) (lf 16846119099))) (node (node (lf 17044242358287) (lf 94569274638376) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 720652914179440652) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 8781370831999322030092) (lf 1843297) (lf 1843297)) (lf 141304358772929))) (node (node (node (lf 729663413244969092) (lf 3359035) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154452519) (lf 6641611576436974796824) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 891811143516471332) (lf 141300197630113) (lf 141300197630113)) (node (lf 16980517037) (lf 9445624756539425865742) (lf 16980517037) (lf 16980517037))) (node (node (lf 783713206178758790) (lf 3506547) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 8486466131094915432478) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 999920075568562268) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7305757417884556427296) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 864793392365174842) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 8855446079352376918102) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 7674692286165279014920) (lf 14967070931) (lf 14967070931)) (node (lf 141304224522429) (lf 8191246184813662093372) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014032031887) (lf 98967723868206) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 999897532962947084) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010313249) (lf 9445525676248111906828) (lf 70925010313249) (lf 70925010313249)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 1008916277895102488) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512300269574) (lf 846775148047990832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203907735787) (lf 8117288053041151606810) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704491033) (lf 1138755) (lf 5704491033) (lf 5704491033)) (node (lf 1071961176731410574) (lf 8264952087519248678956) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 123159329751240) (lf 8781280757807751200776) (lf 123159329751240) (lf 123159329751240)) (node (lf 7852564533) (lf 8781650066171335786528) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830093) (lf 92369177608216) (lf 2214830093) (lf 2214830093)) (node (lf 3825639465) (lf 98417029079072) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766869) (lf 9445723832432693313544) (lf 139103053766869) (lf 139103053766869)) (node (lf 140203773386943) (lf 8191345269503022563398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 891811142040076302) (lf 103915996946589) (lf 103915996946589)) (node (lf 1013431976714698912) (lf 8191345237617185357836) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211535))) (node (node (node (lf 1188963496369373188) (lf 3490139) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1342104577880981538) (lf 7084333436405832597532) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712329) (lf 1153057306105086000) (lf 1712329) (lf 1712329)) (node (lf 62129856716849) (lf 9445525683944693301274) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 1138788) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783085) (lf 8855301942174068244526) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 6936669400828223897608) (lf 1761367) (lf 1761367)) (node (lf 8658034745) (lf 8781541981979301953572) (lf 8658034745) (lf 8658034745))) (node (node (lf 103914654638221) (lf 86871887822876) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622825) (lf 936847137911209992) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 6051225687487578062860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023611969)) (node (node (lf 1008894837821505688) (lf 123159664394326) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341855) (lf 936847139119169562) (lf 8523341855) (lf 8523341855)) (node (lf 61029808136231) (lf 6051252710184853962766) (lf 61029808136231) (lf 61029808136231)) (lf 3359007)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 900805697581842456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421857) (lf 990890335050367008) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925227) (lf 8781442890692871716878) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 3539303) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12685025453) (lf 8855446047466539712540) (lf 12685025453) (lf 12685025453)) (node (lf 7449747535) (lf 999907980940656710) (lf 7449747535) (lf 7449747535)) (node (lf 17248952529) (lf 7674584212968361459744) (lf 17248952529) (lf 17248952529))) (node (node (lf 1269787) (lf 1144001176099864606) (lf 1269787) (lf 1269787)) (node (lf 33538930286629) (lf 9372026958916594040896) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549291054145634328) (lf 8117306057544056471560) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 14020102025499227619420) (lf 8117504237917893689392) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614550798358) (lf 13423149096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311931) (lf 806241099718197260) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 7305649320498383061004) (lf 53332690051105) (lf 53332690051105)) (lf 141304224555201))) (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 900818891721572376) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595480224) (lf 936838890433151012) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16913350828) (lf 9445669792535699652622) (lf 16913350828) (lf 16913350828))) (node (node (lf 7600842271574514024582) (lf 3449251) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049777679) (lf 6641602578033813061672) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 1153043562411065438) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 9445579730438756728864) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 1135009370007896122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564851) (lf 9372026971011221946454) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 9445579717244617195528) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345000124) (lf 8191291220809935880252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 11677761582) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187757) (lf 1071955127001006092) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010214945) (lf 8191201122429109239820) (lf 70925010214945) (lf 70925010214945)) (lf 3211529))) (node (node (node (lf 4764852231) (lf 3260747) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 1008889886126374936) (lf 101716705222821) (lf 101716705222821)) (node (lf 118210990497927) (lf 1112497971423395888) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773485231) (lf 6936714446720102334490) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645553180690) (lf 10604339230) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 62125695688749) (lf 9297996777246626889772) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 6051171642093026263048) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 7674638258362913259556) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521677) (lf 102264782405656) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120705081) (lf 1112467182413004808) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 5682236762817187397644) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445881518900173848766) (lf 8191345275000580702288) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625756950164884652056) (lf 123158187999296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7084401006900703232156) (lf 1112510063769780238) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214430625952) (lf 9445732841830971326476) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178773))) (node (node (node (lf 92919001325703) (lf 3277149) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130966965370914) (lf 7084360458003596869660) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 745551) (lf 936852088599216188) (lf 745551) (lf 745551)) (node (lf 1974511) (lf 8191201130125690634266) (lf 1974511) (lf 1974511))) (node (node (lf 14429642887) (lf 16912572540) (lf 14429642887) (lf 14429642887)) (node (lf 132504104607913) (lf 8265006135112823734324) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 8191047997842755108872) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 8781587017975575740452) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 846764701413228684) (lf 102265050841116) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228358203) (lf 1112510063367127048) (lf 4228358203) (lf 4228358203)) (node (lf 140202833862863) (lf 7674539165976971395084) (lf 140202833862863) (lf 140202833862863)) (lf 70926889525345)) (node (node (lf 1008911880453062808) (lf 131956428636256) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114341567) (lf 1071955127940530202) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 7674566188674247294990) (lf 16040911047) (lf 16040911047)) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 900806797093486616) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744801) (lf 1071955128343183392) (lf 141300197744801) (lf 141300197744801)) (node (lf 1958123) (lf 8117414147233648443406) (lf 1958123) (lf 1958123))) (node (node (lf 774704907278172292) (lf 3309935) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611185293) (lf 9150666010240467468316) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 990906279244038224) (lf 5302181903) (lf 5302181903)) (node (lf 1007733) (lf 9445471644047699640352) (lf 1007733) (lf 1007733))) (node (node (lf 10404224882845128286226) (lf 810743599766863918) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 117661166764118) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 6936768480020026228744) (lf 8255152219) (lf 8255152219)) (node (lf 14020088513050675216444) (lf 8191345257408394657840) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 105014166282395) (lf 98967589650476) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064438813) (lf 1112492471449255948) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329681) (lf 8781388846397831544844) (lf 70925010329681) (lf 70925010329681)) (lf 9482770506747171700928))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 8855247886883911794712) (lf 1384489) (lf 1384489)) (node (lf 14295834757) (lf 999889283538378788) (lf 14295834757) (lf 14295834757)) (node (lf 69826572574827) (lf 8781650056275731136526) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 679955) (lf 3391869) (lf 679955) (lf 679955)) (node (lf 105015240155279) (lf 8265006128515753967656) (lf 105015240155279) (lf 105015240155279)) (node (lf 184724396580942) (lf 5903588682303826657288) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 8781541979780278698016) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 1135012668542779456) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 9372026976508780085344) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 8781541966586139164680) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634747966) (lf 9445723861019995635772) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140627843072142) (lf 105565196386356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 1153057303689166860) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345490641) (lf 8117459182130410602508) (lf 141302345490641) (lf 141302345490641)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3211601) (lf 10134610055) (lf 10134610055)) (node (lf 12416524453) (lf 6420223628153316507676) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575462789254) (lf 1112503468981616688) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9372026984762366017710) (lf 8781388854094412939290) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 11678081070) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 8855446056262632734764) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 7674485120582419595272) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 7305757420083579682852) (lf 1040503) (lf 1040503))) (node (node (lf 6241624093) (lf 117657945423896) (lf 6241624093) (lf 6241624093)) (node (lf 12953526453) (lf 806234502379896840) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 6936615359831718608908) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023841393) (lf 9445732879214366670928) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 106113677910173) (lf 138551351017536) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 806232304564568090) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504007331) (lf 6493947546356924235790) (lf 15504007331) (lf 15504007331)) (lf 3293461))) (node (node (node (lf 900812293645844612) (lf 3211615) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288702989) (lf 9297969746852769595420) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 999902477677985843) (lf 876635) (lf 876635)) (node (lf 17248952559) (lf 8781541976481743814682) (lf 17248952559) (lf 17248952559))) (node (node (lf 3825410057) (lf 1134990678310223896) (lf 3825410057) (lf 3825410057)) (node (lf 1080969475564880040) (lf 9372026952319524274228) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1108003719927611542) (lf 6493974564656153624584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114833147) (lf 8781650068370359042084) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873420) (lf 123155772080156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8254873627) (lf 1153019920025387016) (lf 8254873627) (lf 8254873627)) (node (lf 140202699612319) (lf 9445426597056309575692) (lf 140202699612319) (lf 140202699612319)) (lf 70926621089857)) (node (node (lf 6644080675) (lf 16107044964) (lf 6644080675) (lf 6644080675)) (node (lf 12819226783) (lf 806234503990509600) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 6936714440123032567822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 8264916047727113371672) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 141300197728417) (lf 1153057305031344160) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846282987) (lf 7674737325460087685134) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014782356905990) (lf 3441009) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3288719375) (lf 9372062967922403770396) (lf 3288719375) (lf 3288719375)) (node (lf 14027448519) (lf 1071971072536854608) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 8117360113933724549152) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501148690) (lf 1135002772938129454) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1098979476296319140) (lf 1144037464077221984) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967087323) (lf 8191147077034557440008) (lf 14967087323) (lf 14967087323)) (node (lf 17249050869) (lf 9445732861622180626480) (lf 17249050869) (lf 17249050869))) (node (node (lf 105014166282383) (lf 123156845821996) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1112503466565697548) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 7674638245168773726220) (lf 8657838173) (lf 8657838173)) (lf 3162371))) (node (node (node (lf 1155205) (lf 3162439) (lf 1155205) (lf 1155205)) (node (lf 31338833158153) (lf 9297996766251510611992) (lf 31338833158153) (lf 31338833158153)) (node (lf 14228717700) (lf 1071955128611618852) (lf 14228717700) (lf 14228717700)) (node (lf 69826438324327) (lf 6493974574551758274586) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 945853788618670227) (lf 3359103) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 131404458745999) (lf 8855220876281263800364) (lf 131404458745999) (lf 131404458745999)) (node (lf 184725470445649) (lf 7305541231908302716936) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131061) (lf 8781587015776552484896) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241361947) (lf 1135039056821846128) (lf 6241361947) (lf 6241361947)) (node (lf 2023575) (lf 9298276037806919712880) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 8781587002582412951560) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985919) (lf 8117504250012521594950) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 35736342749213) (lf 131953475846196) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472885) (lf 1112479277443743758) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890896033) (lf 8117504218126684389388) (lf 123709890896033) (lf 123709890896033)) (lf 3260685))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 6862963500321660567580) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 1112519961656279088) (lf 13490512009) (lf 13490512009)) (node (lf 9372022478413690945710) (lf 7674638252865355120666) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10268893331) (lf 1638539) (lf 10268893331) (lf 10268893331)) (node (lf 91882494649641645491191848) (lf 9372026947921477763116) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 958549) (lf 9445372551661757775880) (lf 958549) (lf 958549)) (node (lf 2089207) (lf 8781496945983028166692) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682651) (lf 131951596797976) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 846775145363636232) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 8190993956846249820172) (lf 1826911) (lf 1826911)) (node (lf 70927023808609) (lf 9445804943405474496604) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893785) (lf 16107765872) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592287) (lf 806241100657721370) (lf 4362592287) (lf 4362592287)) (node (lf 195719848542244) (lf 8117261024846317568014) (lf 195719848542244) (lf 195719848542244)) (lf 3244315))) (node (node (node (lf 1171595) (lf 3342687) (lf 1171595) (lf 1171595)) (node (lf 33538393350181) (lf 8264979100320919928860) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695883) (lf 1071960077420576828) (lf 1695883) (lf 1695883)) (node (lf 141303419363505) (lf 9445669799132769419290) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 1134992877333479452) (lf 88520954929289) (lf 88520954929289)) (node (lf 483379) (lf 8265105220901695832128) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 8117288043145546956808) (lf 8120885333) (lf 8120885333)) (node (lf 17114816747) (lf 8117414165925346115632) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165851) (lf 94568603549726) (lf 52229017165851) (lf 52229017165851)) (node (lf 1126004373065261234) (lf 806229005090111500) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194654) (lf 7305631306099873546252) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304359002353)) (node (node (lf 1017911383462019235) (lf 139654083887216) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221944865) (lf 1112485875721568288) (lf 35738221944865) (lf 35738221944865)) (node (lf 15503794345) (lf 8191093037137563779086) (lf 15503794345) (lf 15503794345)) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p36052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239446e900d0396231c46480e1020d077e0ef834d11b9077e20682ff069a06ec2b588c303be3f6c46541df885e077c46583bd0a9e236406488e0918706f4464456b85fe06ec2b588bf88620cdc083482991da1d5447841df83be232a2b5c2ff01360d8c1b0840d0cbe23b4464875511e215ac39cc50711c5103680988ce87cf01fc1f58ff285ff0d3417f88dc86f3020403e8c651ad2053c73042ff8f221e1c3a990130376020403e88cf11e223b4206865f0dae0f9c37986bb0b661ce445f88c3118222e445a8829203605d47ef88cb11b60e6417f811106f1406e1c38710a02b0bfc1bc5013869a06ec040807f036215b480988e311ba0fb43c881af11da038428388c8a02706ec1a683c711b9231e040807f0e6b0cac19381ae878f020403f8734869b06ec1a6809b0eb60f1c2b888f0878f231c467434d8ea6231c1e381bb010201f403f88cf0ae206c42af88f10dae1bcc79083e10e72232445f81c9069a2304465883702ea0e1c2044f21810206ec03f80e1035e0c9c0834c65826a04e46d04c61918222fa463c3c707fa06ec040807d02f605c47fb48398986237a1e3c3c70b66026c3b8876d11d223b430088de878f0f1c39dc8cf0cbf020403f840d1cc605f4706440d810201fc0bf81851bad0f1e0dd808100fe15c40d885b301361d6c47842258a36062c08c41df82d62374464836103be0cdc21841d58f7222c43ed8113816a046204dc09b119e075403f901b11960764708811311ae0ab4790848508fe15c432f865b0bf2237a089c09b119e07540408e6700fa369c03f83f705820cec0d781b903b216d480988ca81370204733807f1c22062c78f817d1d4a061c0c48c6500fa369c630809b0b6a3c6c0a188cb03c2078c46488dd069a103441c8837115e230440f88bf0646089415488d7058a0b0431983f90e7623c204dc8c70102399c03f8e1103163c7c0be8ea502f601f46d3848308fe406c810858111ca206446d83711e0605ac78d8031010e1f0c41a88530136235c7f684cb078d026e04d811320290f1e2ce8f1483ab01fc04081d5078e237439ac3ed08620cac0d743c7a03601fc70881d51d4a232c04081b10abe3194733848308fe403c478857b07c203b40d783f307ee236c46b837706e20ab413187351e06234c45f83c71182236441b8f6283ab40840ea9024a0530464813cf7b0f71409663388e51192141428588e311c203b426784f708ba237a811c0ed203d408680d88caa03f133c27b501d8062021a80dc0811cce01f409d8da6a0330fdc160833b035d405e42188a90f9140561328478a027050c78d501190ea22c442a4fed80fe3fb241dc83b107a22f2807c1bb0102008c00a801b08fe01fc80681b10af20fec0d78fbd11ca072c464500d919e071c47241c3919e070c46448279182209a47bc939039623da805c3f7058140262a88ff791963fdc467500791ba23b43b088f0a00b0fac17450038bd61ae2174c22b05d20b02800c22b05913ffe357872e9ffb0fe432c4f9384820c8c7c987fe9f8b0c8c7e287e89fe3055c6b8481987ea3fc23d4c7a910313fee46e877711d13fe636f86f70e913fde0df88dc9fbb15440f18fdc9feb0c141df83570da20c727eec08100fa3f7249fc27b1c7924ce49f876d0ed224ca49fc93f0eee24da7f9c43106520b022b8c08100fe15c40d84ff181020c1c381838485db01f4011801505da087c14d4fef907222b645788ac86430c141904fed8c960b127efc081060e3f7a7f5c30506ae0c7240ac815115506d607083fb035d06c60d8833703693fa609f8d649fcf073c7f2c7bb1fc722cc3f64fe18da21cba7efc3e906f92236450888c902b22e440a481b8e061d323d5c7ab10360c8a7eec3c502e93f6e040807d02e10c6e182831a863f0c1418f42c78dee1d2a162c2c5066a0b1a7ecc0df02111f5644a87d49faf14940944319860a0c627eac3070dfa0e0a7e9c30706f93f461ee840d08670c8c7c98836821b1a8435784e4820b04341958104885f10cc193842e9f9f2c2459b877716752cfe5858b3f0eb62d027e6c169007e02427e5c78707de1d32211c10b03460d0220ac423082a0d02049c07d052e00f40494fc9866a10aa7e3c03f08793f16457881e9f8701f401f80929f7f3efc19b874e9f830a240494fbf8dbe13d435787489f7b038406f857d0906009a7ddc07f01553ee6019828101120b843dd88b310213ede03f80a9015601dc03a80ed07ee0d947b74fb580fa024a7d9c8b1100521be3df880b912a21ba3d3c7a710153ec634684ca8ffb21f43fe4faf8a4e1ae2402c8b310093eb615380a09eef3ddc4024fab894a13227d4c52b090d3e9e342862a9f4b08f47d1c04b00d13e8630882a104d13e7e36486ee9f3b097403b4f9b86c210c27ccc8b911453e5e458883e9f2b1fdc45987ae9f27230440d4f9187d60b227c7c0f3039d3e3640188b10f713e2e02780a09f13096403b4f878ce63e1625184c89ee70fec37b8f729f0702847c0c47104d13dfe3dc8f7d91621f1207fc0ff06813dee45887da9ef31f747bbc8b30f8d3dd63de87f991521fe27b9c6df0ae21e043a64f71895a19727b7c6e1045a0d027b6c3f50e060e027b5c4b1015d077e1b081df020d3da611a85f69ecf0d1417e820907360c527b2c25b04960d027b1c345071210227b0c5d10bd1085e10a8217004d) (ReplayFast.packedGroup 6 0x1312812c031005a32fa810c8a90fa528ee05a811c945b28b41ca8a3aa03f119c263501b84560b0a80cc0f900db00b403644f780fe23942be80a9099e13da1bfc30706fd404e3ed88b10fd514d628f8534a01f12fc0e9885f0feb20d43fa500da00e121a804c6e3203d401e30f861d0d7140160d08424815b01fc0564ffb87fe07427fbc0b506e204727f9c17b03a13fb67ee8f4309323d027eec48f091a3d2a7edc0f3005a3f3605a80ca9f9702042434fbd8b7e131a7cfc07d1f9910962dd84248e8f1d1c2c04f5d88d2131a790c29f132937a63a0865a98cb1b3c35c49418dfa0dfa49ec037012120b6459882c900701ac2b8c571100524e62c6853c8cfb170c33e493789ba14fa417c895105d24d61b883a8926720d43e1493188de044a487c0511f75243644a87f09217200c458880e921322cc4354907829614f227bc05709ed241629389038dc613da480c5ab097d23fe28f858091fb147c3a085b30b0123ee2d784be91e301f447848f780fe23c602880a891df01fc0b4809091db00ac04442e5897e0b94474c81310b9239637186df0b09238e37186df0af52386186821e91a700ac03441d5826a075440d47e1912a1f82212c7410b01105e20b84250681233e1858309004d231e2ce85ab1d8522fe080807490a717bc22e8454902721f44094839834215f2414c85f10e612dc237853a812f025c41485910b3a3d72414c0971ea616247ab40978b2616a42cf8f4e8043008400b8096903700c40a380868f8b01dc03a8365020d1e4e0cd819f06811e3e01d843c8f0b169425f458386ca042a2bfc58308f615fa324c47d090215f2323c6490c8e121a3c0c0e909e91dae36f83f510351d3636f874c8eb31bcc36b87570c7a1cda39dc30506b60c720e1c081060e070a33ec67d09951ce60b584e48ddf24cc49a89410ee224f2354c0670cbf1f142b8c8b10f5914d62da8558890701141e3c0890f7622cc3d780668733214c23c437d81120de625b82e98f8620d442f41c387e60df20dec6dd0ddd04460de808105d2026c1cc88ef0cbe0f1c2c381e303ca07740e188cb119e106420784830b6a0de4330811111b60c1c40c838511e21aa435087550dde23b2088c8c9010201f400a801b022235a472f84910976215c45987bb01f200c4672808900e6098c2b888d68907232c040807d090614dc470853511b604440aa8d688a6b0204183810d0709120e465808100fa1cea1e3c8ef05d2026c241808100fa23941e387590ede0d8c47888e910320fbc7f688db0856235c39c8559119614d439dcda10276398239cc3c104c6234a32fc8ef07320ba404d81bd090601fc704865f11ca0f1c3ac85a306c623c470583ef0ab205ac215465f80fa01fc6aa80811bae078c09d88ca8c030dc40a088fa83830704481457180fe40122b5c0890f7a103603483e791521ec21ccc47f0732131c26588ef05d2026c30083c791da1dac4724399837a0ba447785b910720de604d81c311d210643ab876911e223b436f8fcb0d421bba1a6c37111b50ba624281df8d0618a20e1cfdf11b602040f181dd1196233c1cc81111cb506f6242847f00fe070c0ef82e90f2606f416283eb05ff0b0411a8654837b06d403f8de9090a11fc32d81bc85d306d40408e3f01360f1c21783e705d210c41f488cf11ae236c088826311960f0446942e98386077c1b1882911dd077e40c83ef0ae20ba446741c3836a01fc6f480811c7e077c0c58ea1038620641f782e9836a020471f807d1af6008c00a807f11b60dc40888e9911960f041de88d304c609ec46b8e8905d208620efc1b500fe37a404088cf03620f1c17f81c30e8206f646b82ad1d4506d60ef88ef037a06d40dd83c506f210ba0dec1bd036a06ec206834d06f30de40da81bb0f06070c39d440d86f2077c241840d11fd0de60ef88ef037a06d40dd878f069b0f1c46741c19202098c48241bd836a06ec32f834d119607040de837911ca23242d98361117d0d3632f81b503be0d340dd81c311de0f143c1842e869b06d40ef8fdd11dd070e241847f0b020d342bd41b5836a070c2b581bb010201fc24181b108fe15ec07688c711ca23740e58107119115ae0ef88ef0ad6070c04081bb00fe06c42b688c7036a1e0404d878911da1ce446447818ea6401c3bfc6dd1f3d15ae79081c285ff020403f9018838706d40ef81bb010201f417f856b038624dc3bf89068387026c0ef848308fe1e0432f858511e21d8437181c311da230c4774781921e24343b0890b0dba230c0e1456b85fe026c0da848308fe160432f8909120e1d9c48742ff836a120c23f856b0376020403e873b1fee16cc0b841b598ca077c0dd82ff0ae206d44778781126106d60dd82ff0ae2077c0da87810b6e197c48641b583be23bc04d86df118606d47fd88ec8eff197c49885b106f205c447e41b583be06ec040807f11c61dfc3c289371272071c47b81b51219319617f81bb0ae2070c46e48e38376238c2b881df11de20e4498c1bb2012173a471c09b0b5a403c49848c386d23e7a2b5c5810e750d36040807f07da03b40d742ffa01e23720efc1df11ca0bfc1a6856b11910d3639d82ff03be06ec1a6473b8376020403f81b10e7515ae03f81bb0102071446783ed035e03b428288e2869b0d841a68106881b15641bc434d8046005400d847f01ca3ef217fc1df0376)) (q (ReplayFast.packedGroup 6 0x1f2c04f5121808a349a88fc13102b6044c735511d803a01d288dc1f504d144662f78450a22f11747e351158b1214ea7d4c4ad1f51444e2898515090e44462568f2ea21f1e7c3d68068a21b0154013510b8f5a3e5c22351098a32145473588831e5d441e00980a8a207440c134510582624402881c80d0731440601f8090a1ff09c47e150fd808a3eb287dc499093a3cbc0d08e14a1f3120432a50f78ea21e5a863c1fb218d43d602284ad09523cbc7918561088d43ce02a8852a1e31abc48150ef809e3e5c7be80a10c760c52876c2ad04d111262f184e7089122e625784ab1e5e3c8c28a88b8a1d70adc1bf50e9884e19fc17b50b980aa42e2871cf7b0a32438c08c50e782aa022a872c4d90a75438e006881ea1c3146451d50df808a019a86ecd2721b700ac04350d985763eea86bc8531e6143562758f62a1a712a4868c5ef0cb1433e28d88a4a19b349c865c045013d432615d80aca18f17ac2ec50c58576430e25880aca183011485fc2ad014120ee02280a08e2720ec38950738956016c0575029a102401601880889fdb1c0c1fa837e9fbb0a9c7c54fc1831608947dfc007013d3ede02d88529ec7013c2234f618956016c0544941855a3cc247ec0450f723df405048c18082087245cc435103d22de050800904d122ce7be88b1853e3e2a457c04511530a7c05044f7895e13da211c0e10845229e0288fb6914b00c481447c389161f0a451c48b097119f6251867c884b12b421248a1896240123a3c4ad0e8d1cde36f8fbe8dd301f47e046d78db23d822f4c6d90bd11b5636a86e888971b5c39b4449886a112a222c43508890c5621a844885fb0bf418a4447886a111a44ac3db1ec5221e1838940910b22047f64883895e41ca440c48b1fb9214e254885290fb12b447e481d915e207241ac8af110920ce41a8832901b20d440647e5906a1f923ecc8350fb11f3641a87cc904b22cc4124011916600423fbc8b30fed1476440851c90eb228444348679172228a432c8b9116d218e45c88828fcf23043f3435590fa0d52418c87d1061214644a88648f4722a43d1484f9152218a421c8a91085207e458881e8f3f22c43cf484d916221d234ec8a70d39212e452869c8a3b219c28e4479909e11e2424c84d08f1209642584789043214423c481f909211e21aac82506a90c8e4108322903b207c19147a1903a0c8a008c7a100211e963d280108f471e8c008479f8f3e004285ec15b01213e2e24b8f8a91871b74461475987ca1d623c0c4d70f010b1e36f82c69faf02047eb412b810204aa093c081024d04b6040812c825f020409740a780fe029a7b5c07f1ed502be03f80ae8e931b7c3a44385860e0e121c1c30707051d4636f87508e971b7c3a54129810204a204ac07d0129023e03e808e8e9f1b7c3a740bf861602fa18ec30506393da63708f688bef1b842fb4f678d8e3d9a0ffc30903fd02a603f80a8812301f404844f38dc613ca27dc6e309f513d637184f489f31b8c27c40ab896202aa85dc4a511ed224e3228567112621ee44a887aa05304ec05a9029011942e622f8076a16f17b435c50b58082138c22050b38952121a845c523211542c6235878e8fa722a43e980cca15f01fc0ca8fd703d6007405d84130842029c856c2b30681225e43e8896a1571ccc32250a789ce13ac7978839895e147c2da88388407080c06540db809e10d43d787c71082019c034809f0142111c06d83e3044e429a854c7af0f8e019c04f80f102f6079a41fc83f116242463d69090a14f234c03390a586a23e4a851c4ad0a3e16d42be50a1805a424249ec07d02d224f284fc50100cd1f0e01587c2a13b03e442f909b80ce1ede41a87b6a13316a46d547c3810e1f0c41a885f0971425e2d48d26a12b00ac849c0870f771eec45987af212303e4033407b84ba01e603c801300f5423e02588d2a11b03ec2d081d29f33012c83542bd86461a747cc881c8447095c1a0421b8446006410d40ab80fe016415e80aaa117148435c5057801604727f6cfed092612547aa425f84be0d02828d051029a415a828cd81028239127f1c7a70fc520f61898eee90470c8c41e88228fbb22cc3ee47f1a0a21fc2435cfe310d5422611b82dca10f1bac3ce507380fe14ac0d49072a10b42146be8d6b027236b2842d085026a053c73650859d56050c72050838f5e420645987baa0ff00b47d1507d809641ee016906aa0f3010421e4f6d860e3db283bc51f0aad41d6285853ea0e704a400e80a8a0e31c043a6506f89ba0332833c3ed20ce06da1c0c30707e60e02836c7bb11661ebc835c0fb00cd41a6834814d026e05446b85069a0d205640a28d64a0d3360c0a08e46a0cf0cac21450658a3e41923edc7db019a22c43e7506582de1562445c8af1115418e0a981571b7d418637683409147228c34e5059a0b2047282fc37119d541761b88e7ea0b703ec4a85059801609b282bc1371add415614e905382f602b249ac1371269414644a87b2a09f137429d504d81c21f12825c9d309862732824c0fb00d9411e0bf85951f1d41164848856a0871364220504182a6022a81fc467099140f61b0842920770cdc0845039819a40de3d787d191661f423d8c8a90f6201b281ac68f099540ce19b8428a00f138c2709006a06303d4817c7bf121a074a816c0410881408e3719022a05703d406646798cf2) (q (ReplayFast.packedGroup 6 0x9dc04447bb8f7623b28c8c71d0d71463e0ca80aea31b20243f08112a31709ec47651118a5a1ae2874c0450056127488848fd9b5623f48748e14a313431415d80ab033e066c3c98f6508420bda2eec88910c617728c2c6290e52422c24350e980fe349c791804b005631bc63991851db246047988617096219bc314848704f61bec8748efd047a15aa874c4b1218a0aec0cf81a10336196c7b290e90e9920fe41f851f09263cba884c27b22121ee4873518787e2221a884c1152212184440f41138276044a8c2c07f18de31cc0208441230a3cc430b84b10cde431c632c4870c52134463251859a4e460e7919181892a20fc8be8f2ca2ff09dc476517d8096429e0158155212520fe025802b214e20fc223509ba136211a89dc28b227545ee8418086a2ab185c145915491fb23f46d55179a10623b28b4cfd71cd54446156883b01f21aa247ecf23092e349c02588fd22ea3cc430b866f04f623b43dc8f7d1f2e3e2c223829d09d644448b451778316027a8bacd2722e709ec47691718f7245be7be90c091fb3c8c6938ed911fa3cc430b866f0c5609c414588ed1dfa457e45987b8a27318a438e90c70d7123f6791849722723cb4156815511f944e66938f23009600ac07c80670f5e1eb48408f7d11da4544138913922663bf289fc7a70fad44c625888f0a2574204046511f807644aa08ad0b1022943f638f86b8916f1c8c31448678f821ee43d38f7d116d184e01981f5011a16367c68fa089b7117c3c7437791621f1c840808a86eb02d41a1c79f22d9045608a90fd01263b64693802d02d23cb40ad8e6b0a3202d4898813118de31b46388c7303ea44fc79184ab00b63d847dd817b03420a7488f8f2f0fc61f7c7bd87fd0f4e21a4133826906ea0ddc23a86110c261e8c7988047009202ac86c87931dfa0d0c11e87a1041e082c43286c710ce136c29f853b0b1a1c4289fc11501263b640fa8d27005a056c73580b5086a012c3cf87ad01263b640168fa31dfa444e11e80f900d543f670a90fd1e46445c08a50fd9a4e04540ad8e6b016a43f47988617086a0114016803f1f463bf445887c7002207c40fa8ed9052e0874110913f06b20c7287ec497086a349c0228115005a056c73580b5007e3e8c77e90fd0f8e00440f881f51db20a5c10e8221088243361ac86d306393e8e1488fc298cb1bec63244138cde444c8af8628822b104c6938115219a016c86b8dab005618448b584ab00b63eec14e913102620a2c76c81f51f4545b63dc808ca19b04542098d271b5600ac89881311c2a45940468f310f821ee43d38f7d219a45ae14d914b808243d622e843ca19b185c14586751db207d48a590d2822b04547988f23219a38542098d2700fe185c25884870a2636ac0159131026202343df880b21ea0a6c02084410cde13642a4862922be3cb287ac7b91f2e12c430b804b0cea431415d81a10cb23cbc2f184930629433630b8d271b5600ac8988131092e02343dc87bf1efa3e5c4058f8b1162433414e8efd0cea18a438490f522d3125c693804b0cb2459e2f18314a1eb3e5c30b813108fe12b4797818b1cd6057c796911321ea14f208ac6111e46104c6938dab005644c409881151dfa0a6c1508041011a11043e087bd09b21e9c1f39021211e09a411b800b03e2087c45cc30d01a5045609891311a4e36ac8b28e151e461254308804b086a104c015828b1db207d404687c10f7222e43d3879f103e09b41348115053a39ac0ca80ac917344c43e087b90f4e1e7c13688b9103e3cb408a815f1cd5459601590c11efe02328adc6f70ea145661fa87030ea1212e43a884aa2970a747c0cf8110751df63be872ea1831274860488d88fa18aa191c88d0645104e6938dab005644c4098915b1db207d42098efd011a1f043d38fa1229e3cc2209cdab0826456c76c81f51a4e00ac8988131229611f430786171e62456470a805b1ec23eec0bd81a1032a0a747978e6b04d2146c05a88090fc204628a5d14b22aa3cc28a5cdab0826456c76c81f51a4e00ac89881310c5e456470a807f0956016c24380a90a96452a8acc611055a3e8e0468f8d04d1104e8ad8ed91a4e00ac89881311e46104c77e823d1f460232209c13122623c8c8ac8e1518de31cc899847d0d0e104c12d824b0f2602a40568057056e0d02209c2f905e6104c0eb84210566458e05480570681456e020843d08ba456a8b0c7bd07ce40628afc7090a7d457626784f4a2b7349c015913102623c8c02587bb01194566693802b011a1ee47be8f8b055a0a7c7988efd22af185c8aac6750c55454e01b8fb4a2a3127487e5131a1fe44c28a7c6170cde18aa8a6c4af0b01452e0ca8176a2771a1c129863105f2086c3948feaa26336ac89d8dab2262452a39dc6d30e75452e138827722963bf2871d0e310d1452e899861b0d0e094c31882f904361b44213872ea293146408e51478a2a14ea07fc10101fd445628a9114a28b24cc04351438f72021a7d1c7bd07ce3e8a898c271227244c247ecd2711fa43728a0c56510f6211289fc62f0d9e110289ec6cf0e5d44ee13d8ed8a27331bc639861b0c3209ec76c8041216a1ae489bc4e1088144d67cb87aca2671a1c3155131808244be3178553088144b626980bea257117c02a8074a1f319dc212874121f144a63a0857aa24f02d409f8118a24b3df404f51238fc2) (ReplayFast.packedGroup 6 0x45685881148867214442242bd886610220c1c4cf09c904566d591171a4e04540c14191835214ac05480ad090e007415b9203025d045604c8f230096045475480f3005a48747968c6d18e241ac3d787ad0f661f447cb890d10a20af479884952466111c18a85e709ba1684846851109da03340e783df069e02d47e28190857b0454754802d1e46012c15e91d723f50af608a8ea9005a41ac3d787d101e648747968e6b016a41ba0c1d21d1a4e3c8c4a08e15022a3aa4796804b092e48bc73580f3005a31b4638906b0f5e1eb43d987d112123df47cb890d10a202848ec90cb088e0c54797817b0302060c27382290a5615f42c2858703a647bc79885e509ba13a428880d50a761afc1a78517057947be08a91ee92833c8c6939235128111e64058478a46b12bc7979233805a04549038ea892833c8c4a08e14a4631f34439522f816a448a4a0cd27022a3aa4244804b005a41ac3d68f7d0142476479784ad128148766d5921d1f8d48b60228930a43b117490e522b805a011483587af0f5a1f747be8930a43b48ac90e504da09a01d2915cdab245311ac7e3522389fa111a90ecdab243a349c08a8ea91e4603cc0168dab007e02d47cc87af0fa2488a913c17d21954896079802d0d51488e82180cca4434794051521f808a47a290ece6b2437058c88051fba40e3cba374c2911f69175e01f86e8846308c42eb81fe914f114c453845484bf08dc105424d849a097a6d5cdab23f61e3a90cd2110a75485e28d92158932207a856c0a9215a3eea909c53b019a48463ec8872a41f0fc41bf520d83e23e82905c1ab035a0d02856c3f72159135e26b8902a41305ec05451478b1e451a89bd137236947f614e8fbaa3f711ac6d5502b82f63d826d5c1151d52349c07d8dab205638540a391fb1e4647f486d87bf121a3d8408a8ea902f606a40e785951e5d47f68fe8dab022a3aa40a381051a4e03ec0b78a0ea3f747ec6d551ffa3fe3e62903cf990096442e24984eb22154816243812d24071c141bf52018a3e15528ffc7af2102436a8fecdab23f6117479151fb822a3aa469391cf8056473c7cc41d582fe146c0ea51f982fe47de28d81188407080c3cf517b828e45ec83551f58c2209a28f9c05700b20d028f8c51902fa046480981cea24714640be912302311ffe00f821e84871eac3ff8242a3df1d042e751eda1063e628f5cf77014547a60c2859523cf47640e791e5921a1f2a8efc0f523bd476624d91d8a3c704144a1493182fa24c404f506d816a0332815d06d205636aa8ecc185013d40ae01881151d52051c40d87bd204240ac1f3906b23b140ae08a8ea9000e0114693803b2055478607991df820a254a8eec04f092e05f409a91db813e3dfc043502b8876136481551d98f1e349a8ebc6171f5302047d451d587e6221a8e9c10523a303cc4a1506d9b56045475491d11e46051c836512181f6437a836c45f22420454754845f20da349a8e8d1d100620454754846b1f32349a8e8c1151d52473e3d790dda102206a836c02b20da43727c1c3e720d5104e14f81f51f05045608a91010825473601b8090818707d4139820b01861e8a8e5c297007a023a859c617216547261488094a38f033404391c58faa1efa8e1d0210fbd47061408088a37f1c8c3bf51a58d9a4692209c4130f1e11ac20951bd8936062c05151bb834212bc47b51b9896202ac3c988f6a36f17042ac50d9896243628dac61b2367186435c5195853e46547c551b1816a04ec11251af8d161c8c31651ad861a03428d3c315053a468e2f18658a1f70a7c7c587c7210209dc87350ed8e1214e277ec84310d93b6613d90e698df13ac22348fd84f620fe30881f521d9104e6d58d2711fa104c87d8efd107e3cb46378f230956016c76c519b84ee1844476893307313b6622a85ef1e6241e476c8c73850205543094c6f907e3cb487d8efd20f23b64140823d21ce1ef41f3908e907f01fc6378c73107e12ac02d919788aa17b421c84e109c6463684586b90c36121a41fc83f1e45460e03f9181896245d63378617233520fe03f91811e6220fc884c6170962121a87dc11522ea3cb48848f231ec243ec0ca8e6b02862332884d1751e5a31cc637868723123cc424a843520f2442476c517598e631bc34391891e6245d4255805b234e3d847dd8ed902f606840ca829d0c2207d413d8f2f1cd609a428d918ca2eb31cc63786872312460c79850d78c222092209c8fd1b56385486b8f2d20f23b646939175087a10e413d8f31002a136447686170f7e05544058412a1af36ac70a88fd232e468c86b8ed8a357185c254866f21a145de32f8064a2d3126c8bb50d79a4e45a421e849d0026435a8d4c6b90bda17628d3c6870516094c318860d04361ca439191a586ba06f28d1c8fd20f14686012821ca32f36ac70a88fd2342465c77e5179850208f48bc908ea32f3c8c693829f232e3e2a8d0cf2323423b6424b8d2722d301140158115087a09ec00b80f900ce1ebc3d690811efa023404f813b02f645a28d0c68704a60a2c318860d04361ca48cfc35d0639467618a90171f1523f622e88fca337431c8c250fb80b612ac6378c730d0e43647b08fbb1e62067c0d0819b032a0a7415990fb0c223d947978e6b0f26146c210882105f21e9c138828b04d207d476c519991da420c4695197805646563e390812327)))) (q (q (ReplayFast.packedGroup 6 0x44943dc52d782f615f296ac155256621bc29d52d390ae4b2a968c515091a2092967c04f06294b361fb82c2a597167425b522b826648aa964c0eb01c201d2963c0370dd14b1625284c6a58705b4960c28d01294afe20d82f4a57b057c7eb52bb8a5606642be48a78076117c45351278a32449a88ac4dd22294ae625888f6906720cc43952b78fca21ca174c2e909754ad625b885721024ace01892b182aa021a957c04b088d48b60798133016a03343e78f7d1ef648b2956c52b025508be01388cf045e0d0237dc6f90df6121a1f2c3e508954aae009801f04414aa615f819f01594a9e150826aa54b05a42ab52a38b7e132a950c05b253f12ac7dd46478c8e1d2a808d0110ac54a7624884b90f9a028294dc6170c594a6637b874ca52f1a1426249398a2a24e294ac51f252712b424352918cea12c432c4f718e823dc2947c3fb0ea112d62d1866309694a26138808ca50f183c384862ca4f311f4324857b07f61d2a8c4c67b231142be0af90aea48f147c9234801890218aa285c15f0a4a155a1efc86310010c3608a850b24f2349468b848b0b564a1c65e92891a5213740a580f50b56345c25b882910ae21643ec87f51212213c18681cf03a6150428880d507be1b0c1a7876d251b1b547f78408a51716cc8945289891616ac943926f19790c3601f8003006a342414482530882023c10d84d902620c340675287896e437686e8856a4df1a1c01f829124dd49e693c850b250e3e8c77d5287a4ee0452942c5ab1e0641aa941d27f25030ba49295279822a142c93c92771df524ce4998828a4ff00ac93ec14f010d49ee1f38f98a4cb00ac9325279805a49dc6d4814701ea206c2d587bd0f7e42041f3890d10ae41ac0e784b7008601140bd8489091e384c79482bb015d49de0169275891649ce2d58f991e07494425b450b8a163c0c7d18d16a4e305a48e4526f811e1104909c5530c613c0e28581151e063a9c7cf802d1e4a44042ce84dd0262056c07c92131cd13c0e2858115247e3c0a909c519016a484a781c04b21363c0a936c3e7214149ae02590a09e0712dc45186611e063a642ce85a91d563abc1489098a25312b48944f039146198425b859d0b523e8c77f8f0302d24272934d1250f59498636e86089bef18c431586f92365142e08a923f0a1632f46928d171bee33e289dc25305160be21a1c27b03ea0d0a84bc327110d31ae018813b016a021c3dc87bd1f2e40846354df7806204549308ce71bee12dc42b9081010e02240aa827b1a5244ec6844df7822a161c84b859d0b2234bc6948d2b084e057c6fb5261806204ec05a80870f721ef48408f972042215c25b85911a5631ac021804f21de334a635c44724461414066450b822a48fc016850b1b5231ac6348efb1d4e03e4930808701120554138827b1e4a3b5c933d133226f010485a9136a4c31ef484083e710ae019c25b8043008a16447098f2721df12bc0d080a88a17012c0168115247e142c6cd8e9901f2429c84980671dfe021c1f3813110b2228c25b86610b524274781450b822a48fc2854479a22a145423c4191895e064284ec7230b8215643f3c4810c51142e08a850b0fce498284cc7230c611f9e025802d022a1f9c6be90a7213a3aac25b85250b0e16a42ac87231d5d1f9e025802d022a1f9c07c80670f5a0f9c7cb8859088e12dc2758587213236bc8778db28fcf00b48498089213a228c25b85870b3a16442d487e71e6e3ccc877c4271bef06640f547e784f6043c02580f900ce1eb47cb844709da1f9c6fb888318fa31e48574df7a27637da3f3cf7d009643bc41d809f0cd60aac44d87e7031d4276025909ca4c3012c016926924ce4982934c04b086a00b46b580b501f2019c3d787ad07ce1f440088f9710b207c40fa8447096e363427e804104a6238647080d0a4cf012c09d80f902aa019c73687af2102022413d913b1c9d49960449093a102424c42b84b6a4c7186c30c84e324b7138435c50938096496a285c1310096142c9318131005a426c25b9265212635f2932c131005a057c2ce90931b59498e01690931ad5142e098850aa4c3021c84d84b724b71ee43de8f9707ce496a92ec1f50021142e025850b213700b484e450b809600b425b925d2446142c84d525da4ba1f4405a925f81f2033292ec04b0f5e210492dc0670a0a111a92cc42705f1495e2d2817d0922495425b47cd8f9a217a92ac8551efa432a929c5a5096d49463db885ea49f1d042bf517b805645ea926c7230aa948fe248923e841f07d4107524b90862162924d0450a81491e257857ca48b228c921c2e90111490628c8824a47f122c246848f1d4e3ca477d8e131e4e48f60d090c4a29b06848a64f83805a3e0a814d02910ad48ee29581b6a47303ac02f52378c2e196a6d5c57100d904566d59105022948d67ca820ea46700bc903522f846e0bca86bc49521ad06ae0d580a8a43b013c90e521f893a027a90ec497013d21264218848a4071f348ec51fb81f6487a8f7c7410ca9243e47883f7121d475615380a29f8b04b48ea8128914f12ac02a88a69f5b00dc6364f31801609a2797c49d1f593cb67be8ea89e470d2436a4ea9855a3e2a735c33b0585349e69380cc9c2b15642ab86cf0df21ae2693c00700cd31c6382920e8e0702d48fc43f58e060fd43a54c6d82c602424a0c4af035223c22f3c8650e21) (ReplayFast.packedGroup 6 0x387403f929527c94f8e7cb93e327cb31bc79d53e38a3e16d42568f62a7b3122c1f38859261536ce9ec8db327bf00fc99253d9a7b23cec9ef88470f6e4f86640926b1e554f7e6408f2b27bb012c63753d9a7b23cdc9edc4a10b62407a9eccc8122fa3caa9ead26d0f794c96233843ca20b14ec246880b264932069ea8db32656320479b93d3022a167426c910510521edc3ec93d7805a03e46935105a7aa44146d953d599023cdc9e9811512671674959815509ba24ca969d08125a54f4e24f845b26a932069e9849f08b63204641c68d099132069e9845b20f24f3c6418c8127a2138c8da849f27aa3f1c14d53d58d0a13142a6862ca7a703e4016811527a612ac2548e1d26b23cf29e9cc831902465e22e843d002600548cb53d189c24f3e22e8438a4ab124492a92529f2b3e5410553cd847a09cc022802f082601a29e5c17902554f26248925288271eb47be87af100a104a9e3c4a109954f160a391faa78716fc26653c1808a4e8c79753bf899e13ca9dec51524294e66140808ca3cf06148f3508589424e6232ec3b9230d195e32e847d0cad20569de8815117931be2498c6e8ca705540a98d2887ab1d3c3b583ef07a9193e3278653090d41a6834908485ff121423f807f05fe0b12946c34b0d7e1ddc94646bb8d761b529dec6bf05f90c6e1ab86d106351e2e3c583630efd1c9e0b58726870b0f4c1f88384a7770fc432d53b3853e235a892c491224a436a8f5cfb31ef6415e135826708ee415a7bac49d23d620fa108cf7504211c9e3938558a25700ac8954f81a766046206cc7b91efa1f043d38f8080930364024435d86ba1b3418d53b9892e469a9dbc14106e202341d5882f905e1efa9dac6812545012606b8049276711bc04f4feb8da63faa227c72d0c590dde13b837681df03bc2279008a76316ac9d7c667097d4b2603b92c904994d9e3a181a30b013f8e28c837126ce3f8c95353ad91d20b8a9d5c14f01150a4e0b68292a753058c04753a78b3a12ea9d2c1f51f41470601991c08173147c25093a4809302e406b8118808f011c02453a58b6216029d1d26d0f914bf624d92fc852700f414953a18b4a12ea82ac51906e24d9c005905485270a4c0474f8f82963e3a9cfc059058529c62008a70a54f1844953539da4a212fa9cdc02f1f314dd60259374a73316e42635375a6ea228a9cbc35b06314e5607a81cea72707fc01353918626269a9c7c4dd0a1d4e3605a938b8a324d9a9c4d0450a794e1e27589e6a70b0aec950404d809a060404f5269a4d2019a9c1c04520f54e063218899901a22629bfc27b11fa3e34873537d80d640dc065537b89724de642b908126d94dde248804509724dd69288068a6e7228c928908ea6e3228c7c1cf8310b14dbe019936d84f6022285fc7ad1efa42fa538c70d075111d62758a7088e711cc006847526ce0dc49b5c7e326d31e9c136536786e2051408e536582fa07443f687eb0fba3df4051809d08de001c08c41938176064c094536386b20c62449c0a91f7605ec14e8892a6c312bc054535f85d24aca9aec1d91ec14d6e2c592e6a6b30ab4978443f807610fa7b1c4971ec54d5e2d580fb26294d5634284c8a6a7123c25c5351852e453a8d3c04f1efa3e5c8d380a0a1770a6404a504d80a2413485d5203a1aa013c9018846a283012c2759141088d4d3e28c813902314d360a6808ca0ab3dec7d9811b20aa099a478d04d11e14b5e2d484b69ec73e5c7be804f1ec6027c27392d6a6971204310855aa693012c18a53478b62131a994c407265147fe0a791fea68b03ec4a941ed815207b402b8059082d4d0e07684f4a68306547b0514588b610ea3e2c07508a603943e248738a7a4514439533f8d9e139298ec5ab01f64c7425f533d83423d8299dd027010d4ce61b6829d04dd4cde3928630a49b147c2d9924ca66b3d842b689daa66700ac98a5331835204ba997c04522f512f62d484bca65b29fc543838914e54cae01f8440809301243d553298b5a074a993c90d264b216c25b437986f2021a991c669097d4c8602290a0a63f0c4c504531da4a201b298dc05b0956114a88cc4a922314c6619b832702154c5e102820707594c5602284911e073c0c03347ff80261ffa989c2bb1ed605ec2d581cea623123c33384b8a61f01141e3c02b078d4c36245930b8b5612da984c025043d4c1e2cc84b6a60b05f4865846f02314c0e07a8954a603125c7b14a0d87fe283297fc491096d1ec63d887bca5fb062c86552fb82a64be6142808c95db0fec3a74a5d82da023a1d1c3a107460e5c576439d873a2b1452e838914c12b161ce838d07262b1297bc04524d201a297ac48d0b2212da524c0b50062292408e4ac38bde1964160805b09ea11621ceca5f15860e74564508786263082390cb7f174e062c5bd40e38e42421a06fc0e301be009a979c49101414bc624886a9808a1aa405052ef808a012c5e352ed977a01145ab4fc19ef63df424d8fc0a5d719c494d4b1d8ff21f7a58cc0b51a9d2c56027929c94931f843df808c863f1b4c18f4a47962a2c64523850314912c66283850516392c5658a8a450a1a2c627e8c2d1044e3f42974c59125cf123425e4f23892212e245ec6bf1e451ea63d488bca5cb1b8436f8654a5c700bc970c04500d1017602e8454a5bf017c46752dda37a4b6e7bc8224a5b3137496a5125808a)) (q (ReplayFast.packedGroup 6 0x5ac2ae40c7818e01b27c4c0391f1153f602d84ab08aa53ee950823525994fc69f890bca9f303e409f80cc8e8f16d428f8746a9ef0dc495354f5895e068405753f18026005c0ca815b27e153ce1b8896ea9e3240c2c254efa5d253b69258c6ea9d71b8c36f857ea9d30a8430881f52205539e3c182c68203065495e40738072040403954e587d610aaa71c3eb05853f3609b80f306263f32a05d40b255d52ee2008ec0a8b304dca2c9013297553867d0890b05c5537e40982e2a9bb0ffca6dc0f5296120ce1f7874e8d3b20cc1d6451d8a3a1a72a6cc29d0cad41560a29054a9af121c3828382a9ab04dca2cc37128b1534e0fa94d18626082aa67c1fb0bb117761ff82e2847708ec2ee54cd8b3a12faa65c58b1a010b8e150827505c517762e885dd0bd15326021907a9cd70cdc73554c78e8216cc3cd4349880e0d22a62c48b091a3c2278bc5a51e2d23a625c88e905c150b6334942ca9870cec1948106a98313aca5754bb82fe52eaa5fc8970c8552f61f882c2a95b09d4a5646438c22190aa5dc1371ff55216255948484ab12bc0d48255025d3f5e28c8fd6a9730a74950486b83a621ac2a054b78542191245cc8b904413f5e09c853a8177038405d8fd6a96b101c2cd81d08447092411154b382c614942ad54b18292074a3edc0f3245e04cc05a87daa95f05fc28d8564a95b0ffc09b837105c647ac40754ab8e662c3aa54c163294f149409552cd9ec24b3495046438542190aa52c3ed0851528e0bd907291e3014401b88f0a94301fc0288039119d527e15b80ad07da0bd2a4ec13b028e526e0aa8e46a933086c7fa82f8a343005c8d05497a8aa04b405e91b4a92b05340ac8eba8357015c0d554938a32050c29e54919dd647d47a8548f8dbe1b8c0d08584a91b106c1ec548b890218b2856c0592159522615b80aca90f016c7b0819b2159521637086e300b61162a41c195025551e6145868704a6498410d830528f14d2e318934b0c5d3aae0aa81531d5512f624786630979520613d827d1dbd067e15b819f014d51fe247848b1a6d51f613d8c3ea8f32234a3c82b3056e0feca3dc42104b60be2a3ccfbb015a0bcc02b819f1ec951de245848d1a6903ae15d91632552185c25886750cb603ac17a86b1084e1d32a3ac28f28e71cb43185243a48612e2a38c48f09163adaa37c6e108b151b6147844ea3eb07d48fa546b829e451aa34c62909021552a33c495255d519634584af0576185c6f45463891a518628d881ea42b14543089214a8bf1a1c318545d891e122c7a4545b8a32145473d54598a3605fc08d5457860a0c1c1eb545586160c1c0965453815206948565451895e513e0d480a8a89b057c0ca8fd704ab0074054407384aa01ca888c52f22214b9e2cc92e6a897120431752aba5561b4418e5291901a217a8b1c4af034202b27b7c31704351e4e23e862e87f71e4c8b140eb857612c430b929121b2196c17982f5015a03ac1fd835f1edd512637180ed068149863709260a7df4fbc10554478cc64dd2a22c79f0f59510e396816b0a69510609d8116a1571264855543f894a50f62369354a8771ccc4d253b78e6627fa946c27d276d3f461a58fd0868700cc1a14931826624c2891c139224547c609c91f089ef3d8427b441384e6104a1eacff907a9480e16d928c9eeb0ab47ba4fe384ea3f8a8a0c49322812b1624b920287470e8c56250f98916494a524c13b149112d624784b48c2709dc3094815895a43e21a4c34910294d9e2dd93668d771da435d4473801e11ca86ac49721a94d36015934ca45b00b4916513b8d0e44ea948c2bb252150e61459132a59f125c96752a989624aa2870c13f21c13fae25781ad07f202ba1dec3bd1fd50c6e1df831aa18f00fc21d431f86b60c7a072c0e52011187630e90c68f031b8c3c04a058c2209b24ecca0313b21db4502543788360be2a1ac31d043550ce25085b91f6150c624f84630991097e3fe825ea85f14940af8558a85b101c171542b90ae50a62d592fea84f1cb4a0b542584b201e2a11c5150ac9508613d91029ffb3ff432a541f81f2032aa0ec5a30975506e81087eea153161c854541989164d22a0bc52502ca156aa0ac1990a5605740944fb585323ed2a09c51525a950463e880cca81f165427584930ac950362d884caa817139c2be5409837a1a8c2fb860aa80f11b43c7540586d206f27cec03b08d63e72a01c8572803124496553ff891e4c2a697cc81216234ba9fec5ab27294fee0b99100a7f3173c4ed53f7853e26aa3e2c03700aa127c23187c4a7eb039422953f3894e121a9f8c12908f602a29f7c7f9100d102e02388370815427e84f844691a7197c46953ed808a487a9f5c04521514fa62a18486a7cf3d9417c53e3891a162c25b5307891a4c1a9f0c2370dca18329ecc04523b1499628a853c8cf3128c33c522f82661c0a836c2970c5d3e1641487b70fb2349a79ec13320d93cee24f845b09913cde23390789e57122c9324eaf853a48ba340c6811f0901ae3d9806a9c3b10d428a8493103d36ce22e830c99034f846408f2b1b660454245804b0f5a3df47cb92af09ce4f6475793e31e7a4f9c79b8c6f1e7620e47548e1ca7cf32047958db3022a122c9f2c3e710b24b2a9f1cc811e5636cc08a848b07ce21649f192cb1e6d4f8e30b8c811e56012c6d981150f5a3e5c9ec8eaf27c6) (q (ReplayFast.packedGroup 6 0x2dc07d956f020a110c31982cb00fe1e8434384df06b204540a48313146e282451a816f0cda37142d68a3303221732336c5330ea61c8c3368a39113e2274360883510ca176c34d870e8f43137c0178115050a47b49a645e5a11616cc2aa879909c21cf435c40b7816e1794ab787a1196e24cc67f47a1888618ccab781050f42330c0a585a501ea207c34395730b9e3324528c66314a1207e0828179197a284c18985cf14121a2c1ac47a1892a52ba2f2c5e509be55bc65b80f5020a110c3198cbd06261a1c4a6835986ba0c8418c83590c121a8c19485f68bcb02dc2f284df2ade00cc24a958f2b4e33e404687c10f7242043d38f9710ae28148fa837119c212e431d8315088a010c27594511a01179624a90dc816f55bc66080b72ade330469d8cfd0066041407a84dd228e0a3c69d8cfd0b421a1cab9827b0b9e287a1b9c36f06e61e8205bd56f19fa02dc26fc28f28e502deab7853316ca2da408a861106260a1407a81470066125421a95cb0f821ee43de87a71f2e207c8108a0501aa56541b984df000e0c5463785e5016d57f651783210da610e2afdc5af0cc612faafcd09326d957de24a9272abeb125427593dd0e66211443d8562abe74d34841907aabe30db450255ef816a0dc43d188071409579613c95e4a28f34ec6608cfd028e04540bc83132b961ef43df90211016034c8a380b1016a34f467595ed8a5606a409455eb87fa0be2af4c997272e2522af3c27b23e91a5634a84caabcb0dc45024849886a145442493dc84830d4c12051418a2a4502af1c6d1064157868da955ca95f52bc9b755df86da520a9bcc03326f24bd2aeed0452229576e40d908110ae4c32aecc81b2102215c98355d782aa439cae3d5c70f7d575601d88ceaba7065405495d188f604baae7d2150f7157360a095cb80664be2ae4c5c7270d55d63459574a84318440fa94208c6b111431a92e890ff1f9443f5381a95e02228d7c611270247d2826c47d235d2a5601d8469209929d654a8a5b040e29d2acac03502920c4c065556f80a23e72502c1f514094dae28d813d06e207d4308827926d628eaa57d0812add437686e930a8423054c1898211011921e6275817f295e146c09b887710f21f7442195950231571e4059114835712bc0d555c584e247d2ae1cb8116fe0d02597c733165d086601c8218ab8309e46d455bf8fba21dc2b355bd84f22e521d8c3b102f204a2addc5a50b163612adcc7331b3156de09d8e6ca1ef40242ab4e8b828e054c7454fff8d4a3ffa1b5c6ed06d60c8435086d121ed56d6091816eab67186c3a55441816a5102ad8c12f025205741bf550f8e5a543a1d8c12f02520ec41db82f88177059405d55af828e04ec72155ad85d20222ad5c12f02ed56a65fb814f1865569e67c828519e956960a9813b19cd046e08b811b0016568e23b826ca69f48ec09643b5843646841da4fbf82fa3efc9a755a1811a567e7c6883eab3b210c403559b86264a32accc6631a5d52661459498ab2f122c25b5595800e31ba117c22f04660d02ac9c37b1ec9018e105800700c6032aac8c7230b8251a2ab0c27d2ac1563e0a3815319f1563613e8d2ea9331a1c129949928bd56061949580ab17086c8d088010769562613e8114ab0f05f405155858d0e18c4315915705f20bcc30c878b1ed21822a93c4a10b62549aac1c8c30f1607baac0c32705911eae022883b013e089c1f187aaaaff11bc2389058aafb0a3c318872b1bed55ee3868938aaf351d41bf88870c3618a2abbc5930e662cb2abac7230b821e62849c48b212555ce1479336aae312042ad5409891e38da2dec4cd0b7a3e1ca04860caadf215c9854eaf89223abaab6c70d0a8155ae2fb8608aad3126c93450778b6241daab3c49709363c9a727c27b1c9d559609a942b010d558e13d8e54aac309ec684555f9e461984757555d8e5a18baaadc27b1d1d3abe9708eaf10755566343888c95732ae455d8765156d51ce3439472aaaf1cb49a5555586d2041aa6cc5e329b1554e0218314aaa30fbc32d51a7977a3e2c61342b9892e12b48d342b5856a0ae2a15d08128550866182830904310ae615c8340aa9f08dc17c554d9f1618ec967554b817a1ae2aa4c77f037a1b2c2ad5547882a0bda764c4eb1d9155163db90de838b022484088570f723df424884832196071497f55439f2e1ee27f2c135039e3f9404355418f124692a9fd02721b554f67b282f0a7474e8c41d553ba42e2152a9cc513025d54de90a815922d92fc65f78bf1068154d62df8558aa67054c08a5269808a49a2a98c6df0cad54be28a8538aa5b04ec6ee53b589464ed2a95c5a329250ed61da812caa5311ec26455278a3e3d8aa92d3dd1c55548e84190deaa431b7436f879aaa3f1244921551d83de03840f555198d2a5462433c8670111546e888812eaa33170c26655178f92210c86a55158da2086aa89c371028247ac8b6551180b6114aa87c52502ca156284fc04b213d48062d89200aa1b04ec043550b8276485c8b65509847a1ec48e048e1801607c447052658b1e499240ac1a11029541e0288f88aa0b0dc48f555038b6a23fa039c05100e646e2a5fc15f294d0fa61f483b3110d520e0af8525290551862499460a67752fc3e0451d826a4cec28e5501880e074a3d0c70f10ca1e82a7fc525025d147609a91f8816f02dc05a851c8abb) (ReplayFast.packedGroup 6 0x51c079917b0f7a1efc0218007204224340138041184e5654634928326263242941cb99091e4a0c26f8c8a98b3479c025823920f61eb47cb8c588473122c11c51e7aade2d24aed8b608af315e432b4379807a03241bc8bf1a3ce436251cc307060a2d445ab8b5f129f0c4c1b889b486f301fc2598309060e0c2c1bc8255195a02dc4a78c8e86f301fc184830b2b7205ec1bc894f80b600fc0134379aade12cc1928333060e0de45f880b717c6040c079894f06e228e46344bf189660cc4197832506662fc41bc8c91009655bc1928333060e040c079907b129e1ebc1b887dd18fe449c96194c8ab7357bcadc8cacabdf3d8425980b7191e56e625780a923cf004c37440c9807a12cc19783330abe03240d990c51ec2479c0bf8bef016e2f8aa64cca9016e322a8f3cf6106f255bc1928333020603cc4a24379aade2dcc05b8b60819300f41bc80c927c6215c48491e6a953532446751e78296445262cc4b3173202dca0c8baf0bc6209e15d84b10c2e19d432c4379aade0c1c18585252ae604bc098816302f6166424681cb169203cc0e7890d10b64c1a0e5c03106f1032601e956f16da16642af84b3064a0ccc07981030b8e256201ecbfd104e316caf7803d17fa06d4adc903116b500f65fe81b52b722d6c01b910d189a209c62d81cb007a161c1978333060e0c2c5e081b7030a013c90e87c712121f74afb922f23ce2f7c064812f2952144c29d8c58abef0c1c18581310266049c5ef510d86120c2c88655b9904e316c5fe95b92bdf57645c755b981e600b40da8309061600fc013804300ce1ebc1f387dd10b248bc9f18bdf18da3162ad3c1632ae54c0e245804b210f3e0c9294827904e421a12ac52b04a9421e62c8bfd0d4e0c9435b833309ca041c26e9302a0630144aea501582f62a2e295812e904f42c4413489595160e5453d4827864a00f42d986a7037a318c19784310a3e2ff40da86b106662d6c08580fb12a225843b0877712ca191c4af471382ca55ca0e5cbfd064a0ccc1828107038f03d44a6403d97fa00f40e385ab171e2ff40e5813107fa40c440d41cb92ee053c09a8c592ae62f7a0e3cbfd0e2631642d2803d171e053c4bb81c7188e072c41389f3079a267c18289bd061227b41048c21044200e4ad34827860a26f418389c707b62e3c5fe8c59029e25dc358832f104e22543a987710eb627bc4fa866f0e95209e37a8837104e405408781708e272ff401e8b8f038e072c6238307060a14cc2d589c7137a421c38486f50d860f4c1e8813104e2569c045908110ae56e43898894ab731ac419787530ee21d6c25d89f509161d2c8798c4ca10f1cb44f941cb8b56273a0e3cbfd060e0c140e389c3136e273c1ca85af0b4a275c631872318b1071e5fe85ab060e0c144e38389137900f6adc8c47065e0c942148bfd060e0c1401e8c590b4a271c4de8389139d00f619783252b7210a46238bfd029256fc0da830906660c1c182830b02c657bc4da89c71386421c0e381cb007a260c4a78027035e014408155ef865e0c94adc8429188e2ff40a495bf02c60dc45ef55bf860e0c144b7896d071225c2adccbfd064a0cccadc816d2ae647345ef8b5b020604cc8e855b997fa31642d295a717fa06d4184830b220200fc013816100862f7c05a80511782124489155a797fa0c941998b5b0206563e0798958811f0a6404755738a4a5152aadc16d0e5a0a64a2b55378e4605e2a88cb5b0cce2dcaa57cf7b271551ce13e953687970a3c129945f0796086a9c9cdf70e5218c29b8c05b095601fca8884550f0217cc9c951f9826a47e290bd5b91b2947e67bd9217001a47e2939c79d0f321bb43a18340a3db05c44a1502ba056073a837c00b20dd451e1c481cc9d1721bc2a04b69a4c246d25b2c27922352946a0c863b097d293e23d855a949b094cac24a39851a3f0a51bc04b26e128d60fa95ee816f3e8c05b4a27835202ba510c04b113f03e41e3469b85161a2c31845e590b2228a1b9c5a526bd0d663848540847300ac93940b7a93202da0c8c72328d102deab780b703223a3c68691cf1b21064624a956f032233d486e8cb883231254ab78105032235e4079802d0b563e6490383e71b2a216492995fb1b26227c6cc4191892a00ac939802b1266424c74890db09be3a2a05bc0b7032255bc082869b047209ec07c868704f235f426f95731b0636242e7859d14a108e6ab78105149a03e43438239051e55cc51086631b1108e607c8687088618cc6be8359062608e40bc8d8302ae282211cc0f9005e1a1c1898a370cc6362451a8a1903ea2e0c5c3804b086a14cc3918a390c521b0430c85e510821fdc4028011041628140598239047e0dca2f2ca370cc636245c48b8500965064637863b1b0a289c2d982e701c61792526c02f148b424c044489f8b662562432c6912ae51a6e01795f68cdb18ec8fa41918d36360405b804b2ab6064475d93d521cd064634d80b701f255bc0828d81088618cc165807f09be1a1c08a953306b20c4c5048a35146e05bc3368ec110ca064475e489d82760d0e05a834290cb18cc2af84eb0e66164c2e68a530e6e293240fc4eb14891c3e0bf922f0a3656fa34dc0b72ade041407d869b239e36fc0a585a10e1e0a3c34386312ae6173c50987a1943e293c1e5820914651c3e6df814b088618cc08a817906261a1c1ac8a088d37))))) (q (q (q (ReplayFast.packedGroup 6 0xffc4cd4c1d86e600f460e827704ea2e5260ec373007a30741399123a1962e2a60ec277007930061b9803d170a09dc01e8373170a300489180892102215c9888c170c2e455c3308669183a459e3928628a2af00f41b98b850112420442b9311182e547c97484bf1776304c2ce807f252a303a865c0412195448e014803317ee432e14a8a149803300401e90cb080230741b98b850506479c045908110ae4c4460b86710c2e24cc45b8c0ea1970dcc5c28c0123ce00f414182cb065e0c942148a3f133656fc31389d30cd254dc60e4fbf81263ed46114c7f865e0c941838305079e0f5c392843086e70dcc63ac2991f852c5614f894a94870a7c4d44a3f860e0c14516c9b713860e544eb498396e608f461f497f96c208f4613437392ce00f41b982cb065e0c94214833112fe308c8588b5f04c208f44c18bc505820a7c4c4498392ce308c017823d0512010c03e805b18d2122c9ba80690cc2199c1f38c7f10b2185c2589253090e4cac314854718e925fe01e83ff12fe42c401e83ff12ce1a9c19286b706660c1c1828b572656042c2d580fb145a2904521854d09c925fe01e896705960cc419290b104c22744182898d040e26da1b9c96706e62fda4b3c03f052e28523f0c29f16290dce1448043007a3f1c8588b53047a00bc1b980690cc219a433383e7183a305c42c861708ba18a4602872309164b2c6074373807a08f49ba9377180a016c5dd42f7a2ce195a144c07d007e233a10cc17b27f9071601581c483a30c1c18594fe83833efc42a93c8827304cc9fe40c982fa259a01ec289019200f41978333060e0c1417b8373021e06bc10c8b7b092205f409c87e1051e1cb41eb83d102620ff420e8bb50b5e4d940e8829d0fd607047be90ca8fc32e541b88982827305f40878ba1027205c44b34219947e25fc09a8219169a436c84088570f7e24343de83e70f723dec3e087a70b56412407d84bf224608dc0e9866104e257aa10cc13504322ef4019827b010e1f043df908110ae1e9c3f085ab224712dc25f848f2afe19845e983710c2e51b45e24983860e260a4bfc135065e0ccc08781af12fe09c4a15808a92ff05f4248813510361ee47be8f7b0146027c003811704c625fa51fca3f0922448cab24fbf9efa3dec7df51238002000c0148033224630cc80ac28b142928fe5e685a5179a043c05a881b02e21ee43df8f7b10164e2ca498bc50e120a3ca2b437385ee00f414480c9147e4054843881b2102215c1b98beb27922ee21b9c81b2102215c3df880b028e05ec183830b224a04bc0bc852b051e0dcc5e68bd124ca455c9ad43738a26051c2488185194e16941b991570a79421e0bd830706162dec5bf8185025e14ac5d35015a02a2dec5bf8ba109220204865814b210d455e38486612915432e865809f1692010caea5015828e4052892c32f06660c1c185812724765152551c72507a128fe064828905ee0cbc1998307061628fc04095730a4a04c4097817b036e475c5518b7b202b206c80a87be954712445518baf055a028c843c7cb202b24349fe4aa38922206c89287b91efa028c04f80432baa0ab45b94a3f86620cbc19283332b8628f45dc42198516086251ed42b10352856184830504410bde064828905ee00f21d2c37115450bde14882f70922123c8ab8bd285ef00fc03e88cf00860a4404a92c7060e0c2c17b8b4d074a2d440b18b6d279221547be91d9013e40545b843a5969a0ccc01f807d119e010c1978325060e043c0be81af013e3df442a93c916da556c5af810306e203d450a42f786664b1c01f807d119e010c1488095064a0c1c18282f7244a2ee48438bcd2ab62f1408180fb06e216ac50d8a2b147a0e942a88a3ea44b058c8438bcc85ef0cc419992c7007e01f4467805f00860a4404a82f72196489c8ec80a102f648941f3885927922a2c0b18bed0a3e0ab48598bee95170c1c1858beb1516329a912c03f00fa52a217bc03f00fa233c02192248513032401e828905ed4a0e7be918b90aa4b2a5a3c505096d0a267e1832506660a341448b4708d609740838078968f2fdc600807d007e233c198832506660c145a9805f0216117418980f9145d0bde85882f6885b0c24182821e85ef00f4184830505ee2fdc0208253043d0bde5c28b53005603245dd8045007a12445a3832f064a0bec8c587c10f721ef484083790f4e3df41f388571076027c86f92e11e460a741a880d7046e1eac33082f7113623f4147866b0ea610b21bcc02b09221ee43de90811efa0f9c42b955e8433094410c40c9807a03241bc51e78262055409d8c0f2ae62f5a1bcd56f16a61adc1998379182613d42468591096e21547cb93dd180a316622e931a86f33e8cab78b5309662e14015837900b6301405b9093182e022413d915517ed0de6ab78b53170a12bc1928333021601fc25983090616009c0208bf701f224cc607851f090e0de460280b70c2e305a1bcc30508ba28bc18984df1801032601e956f00fe0c2418580c906f2316402d80270082479c5a48b57028e206c3e087bf0b5603d43d3890d039e05ec839829d0576579c5b951e7a3ce16941998c590d6e117498d933509e9479e8f38c5908ba4c6c2d59334a3cf01fc184830b18b2016c0138041174e329c61c814701e6436c8bd87bd000e4084aca84df18f1316603f83090616479c62c8b991036) (ReplayFast.packedGroup 6 0x504a1e9c03d002643bc86c86b706660f4c25584f508ba114a1e9c0290112420442b8881096e0f4c2c88c8e87a700a4522437381f2542211dc2cb06620c94100823d04c2261a038cb7b02fa421a01ec03d102201c41e9823b06e610c434189b086e70a84521423b8ace420442b83d300e20dcc408823b183a300401e86f508621e1438988a5097616bc1508cb0914b11bc247848b19222fbca5188a48f0b1bd42b3908110ae0f4c0388811180222bc4834431807a0b2c19783250862159c84088570f821e9c40983d300e208ec60e8c01060e0c14a168cb1091e47d44838c430e5a0a541e846f58ace1a0c37a456786e608ec60e8c01007a0b2c04591c10ace04c409a871318fe0a545ed46f587a601c44088c01007a420442b89b10dea1e149d088af891e122c9508c908f0b0a8465446f5807a300460e823b102201c43e083d30f4e420442b92e70dea16cc0388c010b5627ba37accad054247d455f829518710f4e03888110476300430b83d30ce21bd486188af0e2606a42b3908110ae4b9c3c28ca68deb00f411d8387102201c41e987530e4a19c447d863306e630746008307060a268c4e489bf136227f414a86f50d862ef438891c1116a4204630885707ca4b9c4ff874117a123ee14f89b087a70dcc11d8c1d180200f4165832f064a0c1c182843113061cb438983d30262022c3dc8f7d11f62fcc5e98bd509220a7cac34bd3930601c46008373183a00f4165832f064a10c4183830504761cb41e981310116420442b92e711f632bc51fc51f095a185c03f848691f730741b9808b2102215c03888fb1801260e3378983180201c42b3908110ae241c2448617102243424c1cc0106e601c42b3908110ae241c24584910f7e2434408803d192a322c5e385af080e053c7f990c2920f12ec9d085af195501c6408823b180200f433086690cce01c4658861721a63254245890719564a042b349078a662f4a038c66104761c944e88070915f0cbc19984b12186196c3a081b280e308ec0388713007a199c1b98c1d18022fbc09a808b0f7a0f9c33382cb219642c44c190492a2101c611d8725007a199c3308373102230041658331064a01c4654814f219642c44c182610c6226244b482d507822632038c6611022185c0388489091a122c32d874121a6323a038c5672102215c6009253115d01be038806f004d22be45786170ace420442b803d0cc20dcc4088c0121a6322c1bb84b7179a16642588de9194d22be1b981471801159e1b9823b183a43cc01e437384760dcc01e85670cc219a43338bb5175e1c944e84567807a0dcc2b38c01176a101c2d788af01ea403a2b3c811120e26c41b9823b0ace1c4c5bf89071022300401e829f05422dec5d786170962196c3988741174e12342cc870e8acf241c1b98811180200f45d085a513620a7c1508b7b175e185c258865b0e621d045d3848d0a2a4d6c42a884d20a6159a483c23b06e63074600803d0ce22ebc24782a1120e2e849d08857100a47d4891490784760dcc01e8671175e0a844088c010e2616ac48385b31359241e5bf832f06662e9c0d9817f130122be1b98c01026222bcab9813316fd22be1b98c0102962e82408c23b183a30041b9803d053a22bc51f87090e5a3c842d7942d1022204c484885d221a2e849d0846f120d443601e8c01183a0a74790942d1022420411d8a3f0e5a43ce165808b238204c4ad4829518fd3c8611d8a3f0e5a1c9438488af183a30041b98bb5195616940a793ab0f7e420440588570a7a11bc9d04a3f866200f4165832f058619bc198803d059628fa457c23b066200f4165832f0586185c3308669115e459c5e9ccab136f1cb431448af807a19a4330833104760b2c19782c30c2e30746008373136e22bc42b908127562b0e8b38bb4936f30042d28533007a19a433082cb066208ec19782c30966122c4db8725066228fe19782c313a3185c31449b7864a0ccc64a90f30216173cac78b76915f494c600423b807a0b2c1978325085230041b98331158622bc1ff823b13a226dc1608a3f1352189431389d30cce434c521c29f17a526de1978325085223741988307060a26dc4e192cd1ec20e4c85995b52b7d274601e8c0107fe30741b9830717320534045908110ae27444e1930706e2323c12a8be293a30b2c198832f0582290c5e3423b807a0dcc1658ac305360c24182823b0072096410f423b807a300445783ff06e60b2c561829b04020cbc1928429060e0c1451f89b71386189431389d113a61b1c1c98371007a199c3348709091630041b9823b16fe2ed45d78fa90e462e9c5d09265208a494a11dcc1d01161ee43de90811f2e0f9c42b803d0cce300416593071e42423c11d94189e432d44a888fa916e122be1b9803d05962b0c14d8c01172a22bc7908c6920622f141bb8131026a44945f04f2180720b2c198832f221a528416093b3178922be1b98b95007a30745af88ed0f723df48ab8c691e422f1424888aea2af0dcc5ca802b24ea3002790c07f06e600f41658ac30536016c02088ce95870dcc8ab8b95007a307460091571e420b2c197832508520cc435b833320622d7c4cd88ed080e1ef48408c8107ce215c9128c6909564b3430b86710bde47bc561522591460b6c8474f2185960cc419782c11e422f12818c07f2061455e01e8c01183a0b2c19783250852)) (q (ReplayFast.packedGroup 6 0x117414f805f0f0b235c467423b938a26e41c489cc81df063411d80ef0f0a42c45a6478586620ccc030878516f61eee16482888f0b43d403092ef0acd03be0c680ee8e73122c92283150cc2468a2b3c567233208dc2168f2b0e71159e1388a150acd0f3e1e9862881df0f3c184830b00fe009c02d8043206200f43538331064a1adc18387bb0f0a0984865902d20f22854077827109ca520c41c919916c22d44ad2947718d6072a3c2c7bb079e0c24185807f004e010c818803d060a10b4468898b0ace46645ab831316be1e1444e8b508f770f3c184830b00fe009c02d8043206200f435386b7060e08dc21685670e72122c7958b5716b6470484088570882139425b948318d62d4239cc97f18990f3e184830b00fe009c0219031007a0f3c39c8f9f27e2259c7df910118662f6c5ab813106e202d48a4926d0fbd1ce61e78309061601fc013805b206200f435383250d6e0ccc5a48b99171640b483c80ef09ca042407c883912ae13ac5d343cf864a40c4198820104c20c24185807f004e016c021803d060a1ce45a48b99171e00bc11e843500d2262c3d78313172a1e141e78b7e8e730c94198820104c200f418293f11f6a1eec51c823d0e72262c1898c688e7310d439c47bb988e20445ef4739805e0c144c580690f5e0c4c5f083cf816a497211dc18d047623a4182956f06120c2c03f802700b61eec1e7827b132e00cc02189a1040e23542b58b60879f00f447480eb0f763e8c184830b00fe009c02d80430d4e1adc1838305088223ccade841b0e720f3a474c7bb007a3e8c184830b00fe009c02d80430d621adc13888e90d0e1104479861709620aec8628629090e458c0ca85470a6123ce5cc956f169200f45d790a10f5e1eb44028f9723ea31bc14e9163174d23a613887bb006602243de83e706120c2c03f802700b6010cab788d521422d8246ac03301121ee47cb87c10f4e55bc2458315248a178c41390930cda2dca3ddcfa306120c2c03f802700b655bc3dd827105162e2c5ab8f2b184d1eee01e8fa306120c2c03f802700b6010cab78a1501d62e2c5ab8c27187e00ac34386312b0a08dca23856b188609f43928c228477063411d9015177908ee7d18b7b06120c2c019827b01121efc405823b178a1eec01390b107ad1eee1838081069a2ee21ebc33106660b2687a805e847700f4183830507ad063601e8307060a00a401f803b008208ec0c682c916f62ef413d80890f7e202c3dd83d7851e106c1eb83d1079e2f34384872502ba2f54a958bb88f772ef45a68b7b06e62f021b7c23d13110b2611d818d06de010401d8029007a0b2414e829f055a1eec3438881851e4afa3ddc491007a159c62e8b5b0112185c337914f008a42043148857079a42a425b42c9808200ec014801306620cbc19283050592214c8a78271051e022413082c10f7226244d389af1efa081c8d342c9808200ec014832f06620b24248803d064a0c143dd82610ace26244d389af10ce081c3088c3e8f770c1c182828f083644cc1e7860f0262219c043827b28fa1ee48b78b5686df12440c6803b007e2d2402293a3055a0a7c5d78b8f0697185c108c28f2265063611d8041007600fc014803d06620cbc1928333060e0c14185818d04222dec5c58b9509220c4c07c810924d228acafe817b086e28c426e837117424af4ae14211831a08ec020803b04224bb46118153212908460c6823b005209ec04487c10f7a1ff41f3902104222f1417dc31302a6018c8504243833204ba031c00900c5084613d818d008a00a43dd418d8476010401d803f0052004c17d8b49169a2d5c5a28b5f050a0c4c0a980890f821ee43fe87a710623df437a861711020b2c33a81f50422082c3148709251a0eac98b8b5106de0d2c7d48b7110a62d847c5921d044e0634121488196922d5c5af8285060a0a6c4cb46f5969a23f45b9423b847600ec0208b57007e2d2401e801300521bd45ad91c10f821e9c14081f51f422dcc44088af8536453a440c617007e00ec5a4804116ae00f400980290dea2d6c192833104c20c143c28b51229e04ec33786290e4a0f345bb866914e91e16183830b032a057409343d7860e0c14396816b07ad1bd65ab90d916e643bc3c2861104f62dc45a88a392a160a3c46a43d38e4a0a6a11dc013007e0f4c0208b8b0dea00ec198832504762ebc25890d904c22e3c11e88af23fa2202457cb8b060a0a6c5ca8313155d220601f8617110201045c5823d03ea22bc7d9826908e223a2457c80f05c222063308669158508ee5c586f5007a220411d48a592160b82440c633065e0c941988b8b0f0a2dfc4088b95051e09841618b8f047a0a844c44811860e0c144a74785860e0c2cae9423b971643bc3588633065e1d445d38307060a08ec4cb89a5171e0c4c3998b95176a106c55146f5807a1ac41978307060a09c4ade8273171e436420d8baf21de0f3c1e88611174e1d44098816b02ba1c243928ba116fe2ed449c873310d223cca3143d38082004c01e83d321de1bd47b0817b032a09ec61c8bdb0a3604eca9f81128deb0f4c01e8013008209c42b390ef22665564054860f032a09ec6138c3917b610d4a31813b0f72436a2b3c27704f630821e9c041005202241e98567212631341b98c268acf11741e98013007a1adc199931b09ea53d40098331065e214c16144318b16) (q (ReplayFast.packedGroup 6 0x41e476e827b1b5d0d461078d2b195e36bc23181150056022484088570f7a0f9c3dc8f7d0f821e9c7808c7718f618ec70c8491008a547c1bc809f25c2437c97f828b01ae0d443d58edd113623f42d4866a8c77118c08a802b0112420442b87b91f2e1f043d387391e724d4c31d91f529323b7231dc463022a0a7431d92a128323c9a39cc463022a02243dc8f970c2e436415d84b10086016c39c8f26995f083c7d18f00995b00bc91a92e0995709c48a7420f9a56083c6d78cab08c60454015827701121ee48408f7d10ae228c793845d192a41e479c8edd22a208f47dc94b91c3132ae23181150056199c79c8277011232548498f26992b214c00990f4841f34ac107823d01263b72107cc951d5a4404098803f08c604546958c7718f616ac07d806d0f660f9c486885903a612fc16a809321ea3c9c1078edc992b44040988463022a34ac7cf89971e6532462458f02932f00b42ce80f9132d323e7fe82c0990719547fe9070941f119c7c3446388c64f7c6d7446388c6283c79990b11a5600ac63f84a50946386479c91510f8e42049584c7f88ce4d5263ec4071a5d31e623e862888c7118c7804c698f821e9c47e446388c63e8c6d7446388c6310e2528bef8d2640fa351c6b30d461392231cbef0062283c7998e1918863c9c2318d2b01f23176a9192b288c7118c6414c43941e3ccc70c8c3f1a562fbc2348c8297df38645078f33093e3c9c5f78c3f809e429a33cc4670cf130ce24f845b1f79283e5078ead184716fc2338c218d0a133260ec5bf08ce4b1254ac49d23a9283e5078e6f152a38640be80f5026630840e78587183a122424f8f270746013c3e48843244648b45f74c2182fa04cc05a81bb0fda1fac84087dd1efa4c1490e8d2b1e4e206c3e28dae983b283c7378a951c323d749158d2a952b2a546d784a52202119c2638bdf8a9e431a54aca0f1cde06ec041816f026606ec07a8a9523c5283e2338bdf1d5a283c8f08d2a941f02042928a0f090e31f463c803b08d2498c21d4a0f88fa2f7c756846701ea4c948588685007e041421c86291b5e154c0a38a0e980309ec4854bf38076116c21e4be188a2017602e915c97bf14940408c7d18f216fc0af85570326138427a8bdf093e116c24384510baa38525efcbdf1c32559c0af85250b7e064c8808daf17c22fbea038d2a97c300c403080f924d205ec491c1e7124607aa5efc4a528992f6e00b911c81ff08ac07f4bd382b2572a325c64b07f21d2a5e0c017003a01da59fc01f003201da588c3f705852c364ec8b11167e2f045864b118eba1d943ab8b1097831ddc3b08bc0961b1d743aa8b0c97831db45a14bbd8eaa1d7c5834bb586661adc27a4b958b2a4e525c7c18b224e3de490e4b8ba5660554ae34b7f80964f745bdc8470f6e42825afc13b03952d16a7684b6962700c408990272a192b0e809922e955f21641f393209547051c7f3881a94f7058c8e44a758b2212dc92590d494871c8c8db4a39a95e21a2518d32b0c5213648764a158e46522c2ac49c9899e114a4e2c179255926e6295808127e5269e7bb826e93430a6452e499789ba3e124c9d263090d26363e3884110ae5534791498b82c2220a4c4c7e50731261ea2881a904aa0164a5e80ac930712849a3497f83324af220ec41d0f31253e0d485809273401c94a492386c20422490c48f259524461c1870729ad242e015808c920f0dc48f5882b074d0e8e0be921c873b09cca7441838d96060a1cdc39d07460e6c536838b14dd0e6e1cd839114f523ee47d8907160a1d9459d49078ec61dec58948fb8eee1dd43ae8b0891e736b409f8d6a90971d544eb46158c321762073c0e7024244b22b7c51f2252408c43e44e98cce3cbc3e684be87ef3eec1fb80a8841f122c025802f03ea09cc03487af0f5a1fdc4028f97041e082c88d9419255e174436386150bb613a442545698ade15a424348e98e464baa473c4ab290d236e0a1808691b30504141808c91ab169ca8048d1894a132a44ec6cb037920de4c9898d05aa26223f2c7e5101a4162408c04120291eee02d84ab08a9159e11e85668f0b4c4433388572486201437ac0051f41090e29583070616090a2b5c28b04a6086a2b3c04508264b822aec72d0ab912163e68ea887af1f34454436f82ce42ea1a6c15f2ae50c2630b9294808f011c41b42c9853e084601680f925e106360ad91cc81df03bc04c818d09660cc41998307060a42c418482cb21ea017c467848522660a3c186821105d6236c46c838911b90846858818d01de12cc87a830905960cc4199809900be233c2429133051e0c3413888e7010211048048fa3059208441838305069a2dfc1b88921040e24421a6c02f008a0c1404484830ad6420410388571246141497f430985920804108804506620c941308309069a43d42b3434d8662026419782c1171e0a7c1b7430986620ccc04c87ba85930264198833305920c241a687bb17150d361988099065e0b04199896720f220445c743099f4640545c542c98422011404c8331066600ac87a805f119e159c2429133287209c45228c26842322745ab809906620c24199830b07ae3e8c5a4803304f602243e087a70dea185c10882c9004d0846183808116a208441a68b5e87af0264198832f16b60b0414f878501320f5a44ec09906620cbc1999079142a0a2c5ad82c11023) (ReplayFast.packedGroup 6 0x6d40268fe6836b013408a81b5041e12849aa41b5836a345c0269407022906d60da8e05030a163c9ec87cb121a3e3a0dac1b508be013408a84a526a9117e107804d022a35ac2348d16836b06ec299804d022a117c6cd84a5036a44040b99451035209542958059015a52f41f8837f0c3f187c243445f809a045425281b508be144c28c84871cb606a412a8c710159117e0a7804d022a50fc68b927f0b421efc405904e857b213c287404d857a4404098804d132e345a026c1bb057a440429981730262013470288a71282083ca6295dd24a50af64998d9a80ab00cc1be404d80aa3bec027814b092216946248c452792072c42b885510b2217c6cd89091efa3e5c1f3884f0fea41ec68b846b218e13642a0921d1f160f8c248804d01ea0af40e94055a79221641f380551546117c78d40558086015483d8d1695472a8c78dcf231a2d2a8e0dd803b223e01dc07883651546083c25393f5020d2a8e0a585a50a2a061455181cf1b361fb4863890921c90af67c592cf0a2208a43b6834f05793c562db903498d7146483a94929897012c84d4c4796fe083a5edd5db1df52d7e6358b5e81ff083c2c8848d01fe11ac68b8daf096e3bec42b84ab2102513486d81471d3103fe107848d01fe12ac78a40ff841e312c6238efb1b5e345c0288f1b1d32520c0ca8101014e2f6c5e083f101fd3c6eaec820e9e2b513486e8e988e0700dc7d680911cb604c43814d6b9ad6116c77d4d6b81f64f74275884510a235aa786c1852ad13b267bf91d89d4b3ff494c4e67958a381270ac617057602b432d8f730c5136ce02784971b6538462528fb09b4f49fc0a7902e952b185c0b18525052219d40108fc50c591b560c28a948d7b1af436a4d238a1a25ea633c6ff0e9131763418c5c98c701fc88448bd8b4a492492948ab9d923ae235fc3632a91179e35f88bd0bce22aa62ec62b236a1c7c3184213805e0192106c213000a083243cc49310f1240e3ee887729812126249884889831294243424b894613043068607049617da38cc0610215070624881c08c4318842434715894216e40d081ab015a132c38a87191205193630b92928bab065447b42198056481a04dd0b10432317478d809b1f3e369a04dcc5d1e363c5427082190c9a3a942df92c51c22348c631809b18ce3fac78f8b7f19223c34733849f0a4a057c0c984871c2a13d42ea84509fd7193462e8f1b1e2a318c04d8c6709423de628f89929e2b3a9421c4c91a3623de497e464d9e2a348c85e8da718ba3c6c631809b18ce03e46488f0d0c9a384499985911e3e147c253848724c64f3a326cd23217a369c6488f0d18ba3c6c752821901361eec98d84ab00b6456c2da851f034216047f584870c9a56ca8adc2191e3e1e0424685910202072c09d8e6698bb348c10c8c5d1e2a3c8c70889331b4e00fc9f880911cce04c47c34c5d9d4a348c10c8c5d1e1a42f46d38155210a3c7c77ed3dd1dfa445285ed0bd1a4531767528c5d1f8e369a62ecd2301f200b410c915b267a3174708515b97163c7a43fd12710fe508a7c3c0b50a3200b47c350bd805a086401f8f9f220242f478d81671cce137469780b529f24436a5787ce9d4b348c01682191d4a369c01f910d1e2a116c85e8f0d1f3e399c0258f1b016a428426e87af0fa253e2886cd231d4a369c886910083d304240f4510d843204c40b489971e353a962338f1522ce32464998f1b01f200b402590931922436c84a858702a6443473342199d4a08642338f149d4b1e3c75291e11a4508668ad8da71d4a206c84088570432348c2d5845f096e122c7864219a2b6369c752881b0f7e24343de83e7028e00c48e791211e1a384410c8f60a2df49fc3de902107ce03cc0a384dd1a4d456e9ef8f151d4a456c69180f3020a49dc4a9916788ba3c328adcf1522023a9423590c70b564fe42a789daa2af498c99551498296265a896c04b1921448e7b18481277144762d8911389421312887c5ed0c294436a878d2e8a3b02d428e50f381ea3cf27b5c2bf1ed543b63de90d787ce408469347198d5e149c32585808e2b15f42bf85290c951a5e38a86970e31434e1fc915aa1a31d9459e50cb8abe025a861d3070f9a4762854c4350096443a7d2c02f1f492ef63b08bbca12b00c4a865087837602da82cc43528c11f6e01687da91cf52144735053886a435a737c5b51cdd412613993a4a047051c8f3442d808210b280ac4a12819229e81888a68e8f068c3a346bb895e523a26bc28b28bd0d4e1a986ba81d303a426b4c0b807a302a06dc49701b5224e24c8892840700d4101501381024812807c02d26f9349e0168d269c2b120470a50078dfe121a7f9c0b5027e4b727f3c46702293efe07a91e89f7b1a4c79d4f8789ba3e1490894f89f0b16748274f3982b64402799d1011e4f04c44cb4f23805a1674790c0f926293c0e3d690a09e03424c86d4edd9fda15fa756c045055a4bca737c51f254938660278741095a36ce32d8655053a178c8ce4a75892229d26d7c49300962d162c88b449ad716249c74d2b8b724f1a658d081280522fe02888bf237132be333848f04ee490a107d0b1041d31ee017911298ef133c8da489b8d161c8ca458a428f571fa40c74739847a4b8a335c23d263918ee153929c88c712e492890de86f300ac9214351a2de2152107c35104e2083c2318fc31b66)))) (q (q (ReplayFast.packedGroup 6 0x3ec2c3855f020605ec2b681cf22321fac6548f7d27d9040e545817d142d031602282df24fe1ef41f38213046e183204ecab3013a03bc4088c2d00e22d9c015827b018a0222064c307061614ac99840c5902230b4038827b0f821e9c1218b67060e4a8464280c917ce09540628c9b0432302a064c811185a01c413d87c10f4e090c5b380c90205090e14e82bb23ea327a081cc0b0f7a0f9c038802b25423e6464240c9902230b40388b670056040c0648c96820703145f3814305be09ec04687c10f721e9c08181150836090c64f82bb051e0bd2121d1f50c220a749509163190a416464d41039ef641541b884b1140a327a062c307268209540ca834d190a326c8628c9704f610d487395cf193d0276559809d00e20b7c081834d048603bc5b38bc9192e326c015804510221454616827b22e607d44768c9f0f821ee43df80d9192a453c30b8831101632141478629086a387408a87090f3e09940ac853f018a0eaa46dc5150b1621ca081cab301de040a389c59d2925040e04e8b6717922f9c0818c9700e215e601588db0f7a0c1681081e9816a03fa081c811185a2d9c022807100560c94199813b192202d464d85b5010e1ee43de8f7d1ef640847c0817b0206106c0b581e882070454189941e819320446168b67064a0ccc183830509be0454084831306e203e4515409d80e200f46058b67179203240228811026230b404e8be702061ee460041039efa3dec498409d807a2f245b3804518160b7c1978333154e05ec0db8103192e49fc3dc8f7d013a487404f829d190a127422e8c9f223217bc2bc4103807a2d9c605832506660c143898103022a03cc554c31312992a9e0228307061607440978c970a5649fc7648c9a819300f45e48c0b065e0ccc8928be7035e04d4064472185be3cea340cbcd181e2db48fd8ca689f70114853407181de3e8c5ce846701de3e8c16f8b9d1f561c8488e8ba70d6a1ac4198832f0d6e0ccc79d8681099a2e6427d8baf0bee1d442df8b85036e01c4553472181de3e8c5ce82df060e0c2c554817b00e22e148429529025e1c82554c0ef1f462e745fe843b00762d245d082df1e7613242668b990942161c8a08ba6954f13ac5548aab0c722a9a5fec6b70d4e13925adc7af21412ad61389198956742c470282df15663cec6264ab388ce0c945ad82df06662acc62d84a1098a16e45fe810b26892ace5bf8b5a9563129481f82df8d0e0b7c3428e0485bf0b7c13980ef15621a146164ab185be024c077868504ee2e7216fc68705bd2ab625785b5034223fa2fcc4ab00b64c6c2fc8458901f0b0c05642df8d0a0b7a3c7c2c322c50b7e19882df064a180c3c7907904c10b7e0778e0505be42c45b3823d085a30b216fc6830cde1ac4198832f064a1d2c0778c9f18a6328c16182a105be2ab4616829508562ac408a42df8cde1984198832f054241241618aad156a3ecc313880f15661d6c16f4ab188022ac2726cf7725e538160778c5297bf201488d440b8712102a234d1cd1eba11a45ef49c193820e244e54b478b52026a223c04509221ebc420885721be2d1c2234d9b9a3a055465d458f9d42163c74f4d6b8276398a68bc757153d2a86550827704f63b42638cd6904f63932624ceef04f6370a5f9d49d17e635c40998d82988f12bc54e4c458d5a1392123c039048d2fce0a58fe897b704fc6b4463d806218f2231c49108c5091e12388f295470cf48564aa19b4209cc6c94a9d80b202a231ec1552566471406a43e58c7a0f922c7c58f0b163a72463c591118d2a6614f89ac950301340ac81451ad129fe13e951294fb240c3b487551535142653e8a810a1229fa479c1f90439229e45388f302aa56da479c8a711e52a1605b8cfa947b361c05b8d7e8497127c125490395322a743ae8aa091e305e4a7f816e914f054c09e8ff090ef29fc540875f15091c0e9a78126856700ac1be422580b20acc05340ff805a1374a7c404d809a3a648588d170e06083c07f8f9f22023bfc098815b1cb600b405a80f909ba03343e78f7b1f2e449c11293dd02f638147b08efa81ff42c468b8d9b114e0454381820f091a21dc77f802b0b2203e498a81cb01fe3812453c04d1d3221dc77f8c331df642c468b8703188d21de6cd87031716083a381d0b11a2e013474c802d0e06045443b8e05008a124407c8f23214249a477f87af02f616d48408f9f1b36425486d8e5b026225fc0f381eb06c23f6243bc703022a013474c933d21de3bec91f801d0086013474c88771dfe3e7c0808d9b16be396a43bd0b11a2e013474c89331b3644049f881311f0e396a381c04d1d32131e25085b9203d04e67b187ac81ff03fc09d8e5a809b04e46cd804d022a2f6c09c8d9b009a04542638a3d1c09131e263820f0272366c02681150b563d84453817b0352345c72d80fb00563f92263c1391b360134aec8114809b04e46cd804d041e131c77d82191a2e50fc73344c78376116c5f991de809b01349ed8efe88bf3dec3f58b948273013477f9101007e058c72d813927b6083c0bf851b245e1f7443b940f1df6127c0dac45b228a153c2634139809a3bfc88081631cb604542d581b51c0a05f42489327027106d608a85ab009a3bfc88081631cb603d401f81b5114e3bec245845f041e240c381445f837612bc23588f0836b013477f81bb020a25642a78440809b) (q (ReplayFast.packedGroup 6 0x2b56342864f893e1184262444f81d6051c09d803902aa39e434293d31a5639d45bf8e8081d7051c09d803902aa020c22788a70c9e03ac1478ad5229e3a0a56ac66310ca3a12075c0f9051e00c42318ddf01d62d24741935310ae21643e883e7214201b4003823715aa558a327c13b02aa113c730864f1bbe020c4538b511cea325402d84ab08ba452c74184551caa123c33385e308192d468bc8e55052a453c5688e82969349149218e75091a4cf47404b21a4c618a2572c43909c611ec240908b0bda176400f845495c32cec59e876d1611226e33a929a889f04ec0a9844f15c22c84572827102a604ec0a38039089e2b8407c8031010604c4247889b1cb6510c6b58591096e215c42c87d107ce42840368007046e2b54638489b89be09c407c80311136320425e885710b21f441f390a100da001c11b8ad51c9d2b960a9813b089e2b845728b219ce2137c7324ae580620224840885702a604ec0a38039089e2b84098848f26a612f425b86610b222b9426f94431cc52b9684e8d2e95c300c41b98ad11cae09dc0449093229639da56ad02d09b246b410d464f81f200c41088463059e120a227c0f9028e04ec01c803102a6113c2418089078e4204849804310ae193c1b98ad500fe12c44298be317ca45d47284ad590a6376a327c64f21b2376497a88e9a8863782327cdd700fe4bd4731851f29ea193c556444f81f2051c09d80390062054c138827711d2185c227955d1cb5113e30b867501d6113c6ec48e984e24ccc23185a90cc2185c474844f19012b4e13b83c695a300c46574ac38e4a2ac6341863095572aac569875515a12aae3b0875b15c12a9e5728ad50eda2b8a206c27308191c8611e802f0e412a960b6955695170584960457584f63dd2120c5752685089e11382d3048129560808195003a029a393c51f0e4d29364848825250e14f2515c5130a71285e3499014942b00bc93a49798a5604a24b4c58b0a2a441249fc85b27c524c626c843891bf145443946a7a4c622da31ad291262115ce26a85730a610bee79391ca80730bec71f803904ee359413980931c79103615091ae8073103471e8f371c8a237c6b290b119c200e4721848b0d4e012c31a46a785f638fc33386a691bf00e4721840d1c7a3cdc72290b11e563382353d3511c9100e6353840d1c7a00e412c90b8914b4cec8c946a799c24f4c722911708ba35942068e3d05f638fc5ec8bd711da267446f9081052a215c35393111c9212a48ba46a782ea41a44b9440d881a39243538a0f1c89204636784d109c91a9e45282fb1c7e20446b291c10066424c3534565891613ac2c8856490232044452ce43081a32547244811881a392430b866f05f638fc24590b10c523384995802f047a012c03483e7279a21646e992cb18c6151c723440d85f638fc206823d0d4d1c0e4529048881b1a9c381840d27a6390a390c04525c2197c797440d85f638fc025802f2092103440347039c8a0bec71f93110deb215c366c80520910bee17d86a68d6f037c083468188d641e231ad09b09710bee17d8fa31ac90bee01582fb2102022431a893e85f71a1c015885705f6022486d8131293609c43408e450d6e392424784bd096e392c2c38a1485f71ebc3de90210f821ff401586351c7a09ec36684df05f6390231ac6811c8a2f645eb9439205a498c31a46cd8d0218d472246cba05a498caae46b784fa3904358c6170cea51b2340c6810d4f42c4670468197de12946e98a0f1c921a0471e8fa322e63592340cbef08fa50e231fc4a30d1a38547084637912e42aa31ac9331c8d18b613b86f5232516de25686711bd115b61458a4c8a7725a44bc82db12e10bf6361839f05f91326365940488e31b348cf444598ce3fe431643ab84f228121ccc275254d0c2e8e5902d24c6154c8364307806e097485c424b82da42ea121c4eb08ee11c42c8824310f6158c31b863f25d2492c222424389d611c4422885b0c6907462c995f4837b12442478d60837314542c4853c836f1c24439410b8c2212541cc4103816a47c2062c2ad006609ec433409da1622acc04e80c510222d5c03882df0e42309c0818d2b16fe30e2081d1cf17ed031604e8ab31562031423382df02061284264410386662d34233832f16e22ed43908b6109d6040c0dc8b5103162a92081cb71169a01c402784eb02062d4c8118fbe82072ed45b884670d621a9c19786b72a320d345078b770e9a2db42728b7309ba1ccc59040c5813a2acc23382df0d6a1a9c19280c52a32133426481bd0495031604e8ab3156201c4199832f018a06dc081810b24fe16843df880b09ba053c183830b28d614ec2898519025e2fb2085c333065e06dc811868103a2042c5f6922b17a1042e8fd8bb91586411a081c333065e06dc5dd8c131716303c0e88c9117ad031623382df0d4e0c9419984a1223a13142db810b037a040c0628bbb181e30fc60240c5806603145e691ff178d031607d855f00660314645849724d205ec0be8a8a82071a9c19281bd0b0e00cc0818bbb181e01141218bd704cb146496c424397760cbc199830706161c0c2958131025e021c0bd856d0f7244647be921f182d040e2c3803305be0c1c18580fb02062f345ea814f24fe369c3df890d1016073c0bd8243292621cca9c8bb884871dc43b68a54820703ec0628103026204d48928bea8207) (ReplayFast.packedGroup 6 0x4147538aa9864203e4554493f927e35fc4998eb29807185c258807f230924fe20580fd0cab0a448a7440b9c7e3a3475b80fd032237b420591731afd102e07e8eb7032237b49378f231d650b761568e4d107d0aae0bd81a9224e00e207ece3f1d1a3a6c11e802f180e300c1558d7f238209dca8491990f82420407e80090086011440987fd0f4e215c6f6820b26223adc2588fbb053a3ee413382dd0cd20f6c20542ab9d360aac30b807d1c7e3a34604803d0cde453c314829926561b3c9e68ded0962318c37d851309a2151c39786b91d6617ac2ce865514621d04405893f1d6939062f58b98855738fc7468e9b1d6e0aa6333870281af0114248885510b23df41f380a1013e4b8486f82ab0552035c8524e3f9c7e302418591cb1e4e3aca71fcd7f12663acc6048e3f061635fa71fc0f90082110426c8061020a138485a8c09007a15b474d88c904ee23b498787bd210237b41f3902110ae349c98895af1d6e1494258900c832338fc7d181909c7f18cc25990ff147a12cc05b80831c7e3acc13e84df1d4d38fe31984b3126628f20c8c633096628f405b848f11da420442b819125963aca0c8c4b3016e23b484088570f7a40841f3848f0d0e137c7538153096e03e425e8d2709b2161c0c88eb8950b55bc5428d028e070a8411e82730e0538f60af855a9c3b087410d81fb0da61ae262ed3f1032a11ec47b8cc118ba41cc6da852b1c332dfc6e04c5d9c3214b4240847b27e22e745cf81950d063174314865d01523d846da93f1032a11ec47b8cc10a4a36fc2958dc1003a049c0988efc9c334fc40ca847b11ee33042958dc10a2637149a08db51c3207446e14e19832a11ec056852f0a560afc3a68195218a4fc4296848108f62e745cf866f1732453c31485eb01521ae402b86d10e560a6c11187fe9c2b2dfc660430386020c0c3cf4e1188ba1eec2f6937088df4d7c23792d49c0b411429c4de99e7e16247a040d58eb61d8450040cf81aa000c067476b87ea0c243b5434f8eee0d3a6f0d071200e1d326efc03101d6023217ec39f05f93766a0c954311d9374e245959724960c523d4c48528011c4619590328d870cb419c842a85fb1b0c17e87a90e21369e0b0808e849b0934306477d8dee1b243be4d71865a0ce42144d6ba90209e46cb4d6584fa0132670c1e51f351b7e36e86df0f2d32be15082ad1c111bae37586b89953120493c46998c361a62552c27529ed259e14c8aa48e4f16cc393410b886a042a185c96706151a562528694994f04fc7c344d589423c52120c4d50481326e1f794e686d70c9c1b547f9aa4249ca061c7f90185324624b8e1880c700040314a3584f228d2645cf7b20a9320699a931a8adf16cc2b74c71805e3f3262dc481292d0d361a690ae98a7062c01c43b7876e3fb2626c3eb2aa130e6a6f885c98670ca47e442fd868a0bf206dc02b11da420406d4323864617a2613cf7d1f2e5532354c02b0d51308611685f6983b1b4c1904c1787ce4e0a609c00b0415303e138947a980b09c48814c0183ea2ff611e90a897ef12bc03f861f8a52187a219c4330a1d2a0e6b7813f1b7d225644a8389073e2a0a5f7c519027e3e125f6c4dd01f216742874beb82ba06649564be58b4655b25f1c90d29b52f6e249804f030a027c8f28ffa90f3165443c4bd79fba1f349884ae3a56e044a56fc131114e14b47e24add97c605245eb48db82aa236a56ccadd15be2b6c3ae8ad895bf1d8c3ba8ae295bb2b7456f875f15ad1af69ee9545108d159e22e911887bb159c5ed8da0869f0d3c35e8fef07b90ff61fe866105b620da5f1ceab17ae055c6c14bd99d3e167474e4bd797ae051c0a58dac97af3aac6be494f8a5612bc4a743ed87da0fac05640df86ca037c037810897ab0d7c175842a87bb0f742044bd18a3e1562323d0070c8d2f1e0758d70815f47cc0574bbb86c622721ddc357077610aa39ac73529492ebe32a82350cb52e9e01992fa9733185c33786548b4f169cab64b77880209d4a704aab8d06426234cc6830e3618a22efc5df0d321782553caab154d2dc630b84b125ca422c6314b6daae218a227bc1a109ed2d868248cf096af0a543184b53852a5782227c59d09220df209dc4912b5903ae0988147027600c401c80eb089e159c85895a519d6137c67291932102215ca2188e919de33cc24685970cd212ea5a8cb33166a1db458148e98d064272174c2e923811f9e01d846b25911b2e331809a8bf3420442b92f48acf055409d80eb216233b2241c27b2489113e0aa844f027603aca038cec889f03ac0a3813b007204c422795a50e5a1a143f39534889f16fc2368c2081d7113c0758147027600e40a981310bf2159c07c803121be120c3d68c330d95120e07c80310e5a54d4240955d04e2120a365ce6916fe549c10744518dc61b842284567806204544748e730d96452c729828f0ace397a365cbe917ce1b2c7299173229e39f2474cb7f288639ea2fcc44f01d604ec0a985f911d2397c26f811491d3113c0a3813b007216fc2fc88e91bae1a4c5a4c467099923a622781470276307401c45f9889e051c09d803902a617e45a48b7f183a23a46ec45f9889e03ac0a3813b0072054c098952d022a510c73d8b7f1ce6016c94f84ab00fe0b2ca21872d16a2121c29086290cde17e473584f496a32fa45f392632ae12d262df8c1d1bb6))) (q (ReplayFast.packedGroup 6 0x9ec16e4785891633d43c28cfe8c6b18d406d90b119ed1e162ce80548c6b42c431a46b78ade10ea31ac62d0d6e036c018866f0c2e09dc245924506fa19a431a88b71a091ade31680db2162122c67b8d0306b709dc3c24259807611ac12c8c91284a2cfc00d87ff06b61ada648c46b1f1118b61ce80db216232da179d081100a18b2128c9331d89091e128956f05161a1c89d82f3048e3e42645c279107d2ffe3378bff18c5306e30b82b8873b3e8c1ce4c15a16233ea1ced0b1182a00fc6368039220205b47e18271073a036c67c8c1b19ee333403e8309023e340260dc0db19f60e74666804f19ee340c31dc6670c75306696d9168823f0a7c08f4c15a1620e7406d8ccd19f633fc01f86e916aa33da608c4e326551f9ea8b88b0823f0dc428d818b237a1f1c3ee88050fce047a5fcc85712122fba5aac8b11efa2154a00490f8c2e243a4fcc70d0b464e2497f490f8ce232423f3c00b04cd0e7606d84b3073a2fc4542439d807a0e745aa8b87073a2d54898817b0962243c028910113f2058401c87e7224e3dec4348bee8fcf00f460887e693f30e745aa89f927f52d561ce80db007a2d5451e803f1f6a036c67f839d17f24404098803f23ae340422084d912d12fe606d8cf919fe0e747e18cf7220204c413884b1007214641b88c8b105621a45388d050ce2185c67f863514612fd60ab8968970f3eb4258890f226201f418481b3067e28f24fcd13118c6048c8e646358b3a33fa29ec5150b1614f21cec03f22020e74636816d007242c406d8cf71a0633e431a8aa4873b42c488081311f8609c401f947101b633dc6818cfb19fe0a84333843501263ed467a8cf9073a07d45bb89f90a2a341401c8d010d06095434c920f13612e0e3fb94d0905b0dc40fa885710aa1fdc41691eb04160b441d34aa9a4c6297634188b6948b40840674a3d8c2e19bc258807d0612300c2f58629116e3a945cc49f98c2214641b887e50215234e18192ca813f012c28f887d0b66027c894482589060c0e017804b086a215418188550ba63e5c36c9418813f05ec273809f202e4aba17dc6e12a6103f61468a5c81b7036c01780fd104a0bec44fd14f04e2291217dc89f05f6234c41286870c2e51b406d8d7d0402018431481050e522aa24d2c6170d0e12c441392e50bd6300a412c89f01b60bec07e89a5104a27de01795f8904b012c6c38d51127e361c3438824934b0bec44f80db005e27e2469c89f01b60bec07e804b0d0e28f4319914f0c2e09c4147862911a62e0c4d289f7170e23b48cc87b9046e22ac9dc86510efa18225c3d5bb1b052e0e0178deb1aa2424c5d34a3d85f6036c07e804b147a2e0c5c3827105ba3b142ce89f6970f1a1c24588251d8a305460c87aa970700bcafc8d50947b036c01782fb13f303f425995f9147927de017848b06fa4bfc5c38b830ba6360a4d2c48b095a32449dc87b910aa23b425b8d830b463622469c48b104e178ca0c88411086420442c88ed096e360cadd85a328ca3622412c02f009618c44128c270f5a01a411b82f305f20a7464d92f30f92210ca0c8639134a08144fc4825805e4dd44d1881d840a27da320c27905b90646017848b086a215c42a8f7d1f2e309c7c5921d28324abc9ba82af0c820ac406e823f104a4ef40c847aba596174e017804b091610d442b885510b23df47cb83e71f164874a0c92af00d208a41f180dd047e207441187e9111e17a42e9882525a214640c74191903a14643d540db85f6526444f82fb059603f45fa8bf91af206446f380db04e2234c8a78e9491a7227c6bc80fd17f22fd417d82cb0322379c06d827100965614860823711a5064644f8d7905f603f40c88e95104e453c2f182711bb1274615682109157012c7be8f9725e65364a0c489f9f460bea241c48b2595102e28f928a85f70bec07e804b081622ac4e88d7b0906306c75186630136227c5554c1b915603f417d840b13a235ec025914f113f09c444f4bff85362002241c9d11af600bc24149d1807e2684026820100c24cac08284e3155122ae20582fb01fa45e47d287af07ce201442c88ab2092361c30b89d10cc219a445b8d8893a3185c25f85a91b1219c445b48ab80fa03f4245840b1f4a1eb47cb92af07ce216411e802f05f64dd498886610cd2274430b8309116e22aa4e8c03d13a24caa205c2fb01fa00f42058e8917fe306c6bd802b205a42d42708b53183f424c026815321b5306e5ff830b1d11102e07e82fb007a302433086670cd2102c81690b509c2274430b861d116e18a460f919093a3306c3538eca8817102c3918e96881719844e8840a9c7f24cc6bd42fb81fa0bec71f8e45805a390e2ce8e429c7f360c74f8c07805609dc52242fb81fa0bec722861700fa122c259866f229e18a414c932b180e38fc5ec92cb10ae21544848f9714624f74289864d1d41301e74f8fa5279a1eb46f88f97096250649ee86fb0bc63b0c603913c9c8b0bec07e861700fa122c9a8866f1d221674965885710aa24247cb8a3127ba144c3268e929c7f122c6f64c078e822e6217dc0fd05f600bc2598c071c7e30243338bd91c8703e48964e3f89163a8c6f6d3e51f49301e76282a91d3d0bee07e8c0718120bec2054c098096426c4514c0781263a4249fc27105b9102e74a86671d1103f60308e3f01fa102c49f867b1d1a185c31484df0e52) (q (ReplayFast.packedGroup 6 0x49346e849018966365c6a980b71b16365c3338901184b21641f390b116c349ac65c46df81c21b7c514c6170cde18a49958553220122be45788b0930b185c45b493f8c2e19bc51e84b125c9072601681c88dbf038436f80db14522614937804f16c224fc7e14b61a162341c2d584e8967f199c7ee87cd120126169378984950b00bc0e4d12124a207224c2c04f049626143908a84930b0184125804f01b600f401f8fc322024cac6368b3f0aa6261431486610d06026c6978e59055a52b2514ca2924de2c04858803f134202646908d2d18220b14190829f27212c068588d1295df199c3f9c3ff0fe612fa518d049252212fa36fc6df14623f0c8588aee920f0c4c1ff82a1120d2bbe391803d0d062cfc3144a31a16228c255bcc7d0136100c0264a3194523f0c1488299085e036c25985ab146217346128ab7013601345b08d1e956f0a643338c7d15fa2c0c3018c1116022adc190820715dd30966a68d491a5a2d8620184eb184a4caa518c291053210bc06d803d14622cfc5ef8cdf19a20b1466982a1080626a259fc291167d28c666e8b7522ae2f7a514c0db00c24cac08291010a9e16acac74a158c4628c243cc98501351b7e36f887892fb0ca411746df8d061c8c01e8aab05220a64995862924c635c436f487981b600f42598a1516c221e41488299085e28a45ef897d0b9a42c468a8d071a224cac20384eb184b4efc57f4bdf80fa2f7628f84af090d28a68588b5922ad21e601e8a2910f12d868588cce9453147c03e9153095e2d648ab8486942b036c0258a15145226145bf8ef894532dfc77b4879807e268404a93a9225e455c6128c3d10f22f7250ac06100fa036c01e851f142a0a4414c842f16c2121c2578e011c060b146fa80fb080e0a840828a2896c30a4401e8b3f8c464cac518d263065a0cf41309260942b285423e803f225e025250ac51f00fa121c04a932b24c6153c47149c7806a28d24c8ccf918f5261683d92512bf525f62d785991df125b6074812e926b555430648af84e60a7c5ef87c682c30584880458385760bea1e4c04f1f05038685880e107923e8c24580db0b06185c457914f09ba0a3c0efc1df197922be30b8687009643e442a8f972832178c4138a150f433e5c6a98c6f12f9160e24584b30b06331c05b9253090a32ca2c1c4b321f221547be8a151b2e02dc7548d528a2f136464843c981c2036c28b92c72ade3574343804f07923724242930c8a2f038406d84b31f46364c6618687005e16ac9038f991b8e1eb41f38f9710b2506425f85e30a2e372430b84ad104e4ee46ae4517816e309c6ae41c98b563e640e484be8793185c1e48d5d1a0a430c42a8dc72b2e243c2d78dca8793209c2f18dd30b5e16646e594651b8d0b7625686fb19ed072661387ac837f3aa46a240e181b60b7428b87a1216212cc2d286170cde453c31488af070e1c941e483b907860f342e789bd13de273c4e3897703920f6c0df8959130a0384461858313e2480c4c847a180fa036c2d28617091619bc9298857121200fc8a786291462110414c87090a26145426c864d117a0544107451785ba185c06d85171b26368433790b1198600bc7d2823d240e1eb498e8dc71f2e19a4256941912da372a28bd0b10c2e036c3378629229e1c2499582710532145c3d08a151a391e8606d914f05321e841ff85ab091612dc3f9c85f0fea536a3d0ca151a51145e06d84b31a1e3b4476d80fb0b560ffc28b8e5523ae171c77985a7a77e4e1a28bc137126a074c41887f285bb036c16e851721620b7424587a1142a494c65d86f5198d077e9298857121205442d388bd19921c240ef47a1a4ee32e228bd0b10a2d19ae18984dd0f41179e18980ce8a2f036c245925310be1fd442c884f10ae1f442d2866b167e2854690803f088213648298517029603d406788bd0a22074c189876d0bcd2cfe06d848b24a6215c40287d11212169459f803f088213647eb8c39011e05845b04c39a09234b40a883130f4303d4067466b81b6122c929885907ce19ac9358d068cd7036c245925310be1fd442b89090b4a00fc22084d91fae4c0c67194dd1b4e342216ec2dd1b2636843c290b10cd6330a16ed0b105b90b8e37a93b085bb12cc01f932b09b216ac1718299011e2b0c0b081050b9e0b7461c84bf0cc21ffc31880fb0f4130e642b88590fa20f9c9cd8ced006a43ca16ecd0f05ba012c528d09b097d0b8e2d58c3905c63c6468e804d0c2209e40178f990f5e1eb41f388051f2e2164528911a85c716ac24584b710ae217442c880510260f9c67d8fa507fe35143ff82e298733bd476882dd1db624041ff8c388c2b17ac30a4d05809e430c9dc8d01895a371a67dd0491e6931f61ff8c7c99f349449914b8397061eba67bc4ad25ca3ebc243469d82a21a749324c918e1222f260ac71f20052cfe87c92511f492a16320804c92fb4ee42568d9492db178c8f747ff9a8a199c68e47859b42199c6e442dd9dea199c76840db85ba036c60a473b851640b427092630c5e1c7470e42dda1620b7231ac59106f918b6256848b01120df43dc858722450b7631a82dd22aa036c3168cf500660b74245827b0f0a0df42d485911a0a34042b7c56f249910fe4be95e312d90e76235825d0076087421f821f050e1cea16ed0b10c6a036c2598a85199a340c02780db073a32dc31a949919ea) (ReplayFast.packedGroup 6 0x13c7be8f970142487414e817b0cb2112485145d38056227a0e2c1c5030e185c337914f0c521cb414d45b782b255ea227c6170b6d0c0e65891c0838b42c40e283030ba63474683914f006609c422745d3860607145aa8d0f22be47021e9c48b06fa18b498085611a850c0e0e281870c2e19bc314914f19760c0c33483d319910c0e0c3848b097221547cb93b9095a435466241c5860600ac0e281311e010716181802b0916110c8a7827103890c0e31981870916110c07081bb0606362c6d08b8d1722174c25b93e30b46187c6d14303830e0c0c6c986170cde1ce43d68f972772435468043038c66110c07081bb104a0c0c3308669030e36641e7c61706930f3c8a74303888603840dd804f013218cc0c388a310aa0c0c30b866f0f41071647681c506fa42041a480da841b3c8c6c94025804a18520c3c20d2436061a298c97f0b6a066495680e91db90c468858fa4860325fc94a85b5033203a4324420d8106110c0c08f39030d07de7cf80da83e724e473741898b561fca0c3c0930886061c04186de830f3e7c29840f7805a02d42458fa5047a2ff439087af0f5a4bdc18081f703e61f443fb8f970312061c96786d90bd22224447886310460c4407b820d01a21b142ed45318106110c29881808dd3013c3d24531a16200fc37485308f4b217c23bc7a508ee4da2298c03f101a14c47308ced02ce39b43f080931ca91f8613a802d03ea289a298c03f101a122c21a81670fc214c4350882d01263b42416c03f02ce1a840498edb1bfa04f41b8926b0f5e1f744028a3b154a144c6318ef48d4300b402580b5086a07d46008a2a8a6334746948cd9027a09d40498d0f006a0c4c41685310ffe12e2298c313006a0dc463192a90a263f4c42f89b500860c8487786a50d4214c23f0c03f02ce1f8451b82c91da24d444e88f18946f00b402780b5086a07d49e68a2b8f4a01343d3837110be09e4ad147e19a3a34a43f089910ffe4d446874991806a10d402788af08ee217a4adc03510bd20367d18093101920a60ab8996901b42c440680830886060401f8167009a256c0ab899719c9059e0b3808e901b42c44ad8b550106110c0c0880d1e66338a406c991220204c401f836f0916110426c89690b3a265c25b882919ce33bc42b880d22c6242414e8f8508ee2d92513c23d17063e924c8c48b1bda332a4adc48b17f24b2a470c03524b922f601b8fb502e60242455cb6f1a8a462466c485f827a02d40fa83710f461f7c51d46db809e306230fc90f01350c8e58e820a861f122c5a240dd8e42122c0178739047a32b43d787ad25ee0c040fb81f30fee3df47cb820d1f164abca0c830f054a1b6c06e8322823705f41b8813702350b76256861f05ba1cbc2f591ee8c3f12b430f43e38a52121a1a4c58727d506460c8940084b312bc513418181c209640c041df8cfe3dc20c0c0e103024d441f180db0692122c42f8617229e40b414a84d903bd217e02790f924aa495c861885502f6185c337914f277222ac14a847b095a3fb49e58d728dcf185c33782b887c7036c1a4848b24a621641f380e103024d4406d83e310ae242406d83490b4a03840c084b100fe185c337902d0c52121c26c870914550d26070818126a20d241e4d0b119850d26070818126a20d246ae80db285235741e480da869303840c09351007a12c403f861d1746185c3378c65205906060c080e10126122c06d94990692494c42a8f7d0dce3aa43fac8b11b491b9e1a4848b24a621641f390b107c741f465943499b92357459f8da08303036c1a485a501c2060404983e30bba12cc81693bf2b9117768588cc4880b42c466343e381b64c0c1a4433f867e4eba1a4c0e10302024c06d84b31b92371c05b8da10f0a1664acb885d1026225c30882a10bba42ac6d68dcb052a2b0a19fd05310ad001600288e0830303840c080db067e0d2406d85a5095e122c25990b1205a331c26c80b724a6215c4848fd7130e32d21a4c0db01c20604981833f8966372405b8785216228dc661423faade35120c0c0db0302122c2eb92291f8e40b426c84af007a12cc14b91cb026208fc45e870920da18c4a25861b0d06180c2e7821b11c632a43698c76847f16ac10087ff1a3a12fc42b885910be1f4442787f501ea537406785110692074a0c0d27701b5038606d80e10dbe08fc0c041af867e0ce40d788e4847f16ac01e84b3045208fc1f190b1198a2b1465943e380c203ec30b810514ba0d562e6895885c72b146ca423fa16203d41848105119108a630b866f134a26dc5ff41818dbe038406d82e3030208a454285ab009e13a48588900845342c40e48cb8830316ac2458bad1b2e2ec48588c39198e041401780fb1f3208444ad926912b21ed43d683e3030216cc7cb8dd1283208a436b888f104608fc373840506220d52480ccbb09be190465e42e38dbe038406d890113220b8a15ec0f505790b8e2598c3905c631f405b8d5f216248cc6594c7d9b4648cc61ed0b1197530e68588dcd2466331a5f1c6830b99264648085ab132235848588105196600d407a8f9912b20f9c2d988592bf6358a4c8c4af00fe147c01e8487132221e6858851f00fe12bc243803d09662f8c05b8cbb1726498c025924d10f12f8e2d58bb31b4a331c93184df009649346d890a11ba2100c5f187b2932342c42d582e31766331c931804b1322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac0a9829d0f5a118c040830103324ab40c98661184e310476f837b076654f2187c30f216214a2187c44301b601bc0188560815742c4688404380de0b2c04e844301b601dc27e8043061e3cac13880ab126630d47798687095e06aca4f8f652b090c3e055956f0a51010e22180db0596027427e830f1b5e010c7ce8b591a1e333c8c485d51a2513f622184fd0aca17a40158f2b212609c486d81310aae18b4336c4df02a6083a2abcbbf1bfe147c2da913324c6155a316c51f0b6a20e40d590f68bd3122c5ac8ccf1a2216d4877834d00862d7c6714565891655bc12e846b1f3a37fc5e0804316be25fc6ea44fd891615941878daf0b2200240218ccf096e436442b8d13100a090c27e8ce314aa4ce4a4145659f3a010c18741ff856e06ac7b2407780ee07fc499827b006642c479580890f723df490e8f97210249144c6866107a635120ffc07700de27dc2f489332ade0b2c04e80330916110c13d8089248a07fc2b287c10f72350c06d87a71f2e068425788ab015219b4aa945e9926642c466c42398cf608e203bc077088617a203bc06f006601dc4fb8561a162137c343848b2ac202241be92430f72161c7be8f97184e19dc90e93010ac21a8431685a91a951a862d48d4c8c930c4c0a980ce80ef01bc165809d09161a1c03b89a509be1a843248f2b04e20a14a408aab2b311a8626f82cb013a2694ab780332ac202241be87c10b0e1e9c33b85a916f234bc6a6834d2bca33ca33bc68705960274213959114ba548493146498066122c921881d26e901de165809d0066137c4fb90b109162d3cab0837d03fe16a466d807719bd030600880c100cd13f624584350b22090ca9d84b684730aec17d9188831f02d436d40758d065642037c187088601bc03a818f01c2362c11c8da1216232ec0178e428473061c6c58da5216232ec025864929de03e48508da30f5e1eb41f394430fa23e5c42c804d28ce12fc18984fd0b52033c04d813111d1063e03a806f031e08e44998f18847301d4037818f1daa110c8588d2104723cac6d780db050a3c74a21804c831f42c40c780751266061c68e8aa11e55063e03a84432162063c33b8ed31a0e00ac11c909301b6021c2da80eb02a6543c0264677888619dc06d827b0066159233bc0752162122c019937b0c932acc330866301362aacac88a1514b9063e8588075031e36bc683456589164e02290c59d2569063e019827b03fd037638d879680eb01d406e82810066063c3339244831f01d406e806f2382420442b828122f200cc0c790b109db122c2218b7316ea491496b90dd0cc2353406d8aa92b21063e14091790066122c1be859d2162351206ec07500de2b446038b0080eb159403a844301c201bc0c780dc854b27a439b89fe8547170439189e7277e13cc2908554831f199c22180e1030e0aa4858818f0bba510c14d8cbd03ea2aac5bb8cc8831f199c2c88a3081ef297466440dd8376061c245840500963e943d087ad09ce13ac2768f7d1f2e37349a49443107236c46b0827f0142487407b80dd05460a940c786d711161fa22b2c07500de061c32487851b9242c42b24649830e122c2ce84b710ae216440283e71f4a412420245d58486122c2ce84b710aa10d49de45d38da613922b2c7031985071636687c680eb110c070806f030e365c33380751b262f5c6a990b11972012ca778d951072139c850913528cd01de554924c80eb061c6cb8667091630949d3406f80ea01bc0e280771566061c114407780ee42c4019848b13ee34742ce83cf99560df203bc187126601dc76841c580de01d40e2848b088637d40198cab1e5607fc1be8cd11c1a16a42ce803b08d6026c35b8e0a80df01d41e7806f030e01da037c5652382420442b828122f200cc24584430ade0df42d5806f01b515be2458443248a07fc96b837d0cc203bc2ce85ab16de350c6a380db0c2e318c314881517ee149c60a4565830e01dc24584430aca01bc30f4565980e14a64998d0e879f01d40e283cf216214a40199179050249143308669130a337a294c5d3199d0f3e05591792382420442b90b105c3122c9658cd883ff122c31a40ab926637f203ac1c5088603840c38075156635546c58b9300fe01bc65d804b005e390c6d0830f1b46147c2da89390602155c3248d6880eb061c2b7807500ef03bc1144075888603842b7806f096201fc0c3848b0aca01d403b86170cde453c314848704e21c2428980ab198633242ce84dd1c0a1a82055c187091608f47d287b50f5a0f9c4098f9710b24d242f18659053a0b8433492cb1b9501de03b807f0cee205445085eb090214a40778cf70e3e18a203bc1870916371c6f68cc480eb061c259855f079e1714865866f00ea19a466484eb0f4101d62af8187088601d466184eb09ba2c9c9df8b2280eb4e747d2406f896201fc01d846b00a2175447b9031117e066c055807500ee1aac35680bf03fe01ba1e7c677030e0f3a2b2c4b1088603840c3848b1b26167425b885510b23e5c42683e70aca36548dd8b608acb14549ee8565197205ec47b456f830e354c2b78d630cd216a436c84be8adf061c36f8d5d1aa6110c3d2856f1abd1e960c384eb0d8a1e862458fa5226a4aba36fc1871aa6122c2ce84b70db321641f38fa50d8b42c465946a18cd25072324c16b0d41187e86e80da8bd3576c06d4449895a) (ReplayFast.packedGroup 6 0x10c30e818701de39145d18d5d0c2e19bc816807f09623192071c0e3030e0f245aa8c3c81c701d402181870c3a03bc362807f0962038c30b866f205a2d2c632407b8b1654ba00fcf9d08d6007c1ce807a81c711aca8340758086061c077807501c62ecc6b0823f1b92091c145926686034e4c151c4e12059091e0c38da50592101211fc0e300ea061c6b08043047e091c7918cc6847f038c03a81871ac2061c24592830fe9038e03a844301b6038c02180ef008208fc129868724c21cea11fc23f058a27440c38043205a03bc5be8d550546498c2da82a114ba26b42d48d62847f061c02180f781de42d481690b109c21b145a591b5009e50e407b8cbb0b5213a2071c0750086110c02080e3047e0c04187c28b0ad6094c343943911e618642fb8609234a21942384301809618ec0c3848b1b421214965423f805a0d32071d0b1030e330c3d486c480eb110c06d8187091601d402580e3047e36bc6e6883909ce2dec957423f81c6110c06d8075008651e46d780ef030e42d48168c4b047e12fc333866317262aa404d423f89c201fc07785870b52083425781a10a3e079c24394eb236508365d58aa91b9d04e600b930881c701d40258187091604e40718dc88273110c06d80750272010ca3c81870916302433386630f0a368c04d84af03424b2c2dd885710aa414c7cb85132815079e30d83e28273010c22180db28f201d402581870baa1e14a7740758886036c858807481d31844a5b407581d201fc02181870916110c66394791976199c1508075198a510c257851f155a32f424380e10e62183c65a864511322a9203ac187008651e465d82a10cce110c2af84eb0b22090c25f807510ba18dc66440758b821a0c03a93bf164d03a60c3813901d246ec2ee40e98272010c0c3848b086a110c6638cc3198a51e425781a11976199c988885710ba242444b86110542414c92086450a2632d43988585229a03a42dd941512f213746648529197904e68588043030e331c66194790b16145419f8cba81e3373c1848dca81c3510c0af853081af065495c40d190724024926409f9036036a03bc671266d01be6a394651a8501a611f8e32808701a406b8043030e01dc1068077030e01a4021809f01ae012c22180e100de16d40788d970cf60342078c30100ef027c03480d7009601bc221804301c2061c24580771b26038e84d92ca80ef354c91e8d97288601da04fc187008601a41878d9480d3038c06b802f0096110c02180e1037601bc0c3806907661a1c04f8139121e12b430b914f23ae4ee46d98629051e1eb43a28067227a03c4220801502ee19342b4857703cd111e38e925a81a303447814139830e122c5d68bb10f563722068c4ad2245027e2da851f005e061c04f80d10b523c82068c04b1ba212b409c90a0813f00bc22387d10096061c245809f0e4e36c407c90a1062649a498a87ad02f63e5c91180cf01a204c409e80b112f235d21d9c0690603035c02590a10f5a0f9c61385e480d3038c06b802f00de110c02180e1030e01a41d986870a6a390c1804535830e122c6ae8d610b3a4b2c8eb861710ae215442c8d4f0c5224247cb83e70a321c2484f85388767061c017804b086a0a940c88d6123ae42840fa8b192889064628f807f247a458c2578aad090e0adcad9406981c6035c0378443008603840c88687005e012c0c3848b086a110c1a681a122c612bc87781ab053a0adc009844120120ecc42b8859100a0f9c03482372b8a5612294c13117c90ece165809d259612dc25e8ba30b0e372c7b281f50c2215f492c851318090d360c38e431ab9064607180d7005e012c221804301c201bc0c384350b6a510c15281910b52198c52841919ac62edc697834d146a35da071c0e301ae110c02180e10376061c24583b314ea371c469818717522e940c843b381c6035c017804b0886010c0708187091610d41d980f9214207d493487af002205ec05880b5257a35ca27ec5251f8a1534231c01708810ede2918486876729d4071430f9b5e035a071c0d7005e010c0c380e31b5e390c6e34301859602745d191891b91038e06b806f0886010c070818705460c045bf80e28603110c02180e100de1a1c06b8187054a2dfc6e784df0cc6083c18980f9137e4e5c4af42a58b8219da151cb7f1abd08462e289ee81c70b2c04e8bab2312373203bc6870b6a038c03b8d9881c73634343872311d2109c55580e30f32057c1db83211ace0dc44da89c3073e272a06bc0d7030e010c8588cb881af01bc16584430086038404e81870916035cab78b4b0d0e46246638211198616742ea84b70bba215c0d09163095e311c402829d056e0fec60791f48423110c108883921de06ac8048013088108460c38cc70886331427585910546332439986630549035e021806f030e42c4659868701ae330ca008a7510aa17747be8ea91836331a06bc187008601bc02786870886038416584df120232f466383130c2e03dc31485a90e520c8453a85dd0b6a249418440778b52198c4f74043abb601dc03782cb0916110c06d809d008629d4187802b1e56424c138830101ae00ac0438131256608440758153186a3b6c14e81990a564ab40c9841b0d0e564c17840d785963bcc61d8c3701ae4b2a180c02b2126021c53a866d0056424c04381310a6a147c7958271009e110c10890a101f2)) (q (ReplayFast.packedGroup 6 0x102c0c3815b006a013c24b843511520a7c13981f50f8e004440280b104ce0db4245812c8187030c03241878c524cac0c38161020a171c36784cf022a0c8418989bd129a14144dd40ff8cde185c01e8cc1089e35bc05a8b8f1b8212b407f93b90f9d113e01e84059982475c70c43498cde185c01e83491b7e12fc7144349807a10141a490b1090a13447048dfb19ae113c6ee44d18cde185c25fc48b18c512e62058527030d122e99584d1030d12168588349080a00f46cf8d91198235bc227c23d016a03e407f903700d90d2620290b10692475c01e844f0907335c5bf8e2a889f19bc30b81bf18c5102e01e8d0d16fe3bb21a4c0810c2e00f46ad84b1069231742434349807a33040258d91006a367c11e866f0c2e36040a580f300ca1ecc48688d50692371206bc0d7031a356a202c66f0c2e00f49a88d5b00fe12c41f1c4870c520f4e408902c8793545c8b443b5868600e21d9c6170572013c01e91d9074639ea1bbd08312150d560a78e8e85c317144ed42bd80ee44f4816420d991e1962078c44f0e822ebc07841c98096217a0dfc52d030f4cac093d33f0c5103c680582c10afe0cdc80440c1822a2adca5d8e9c813f168407d8a40810b475c3a681a71ed60074093406984ea3c3a021cb7f1b4500f60218085007a01a4015809f0cc20304037839d183d0306021809f0cc203c401e80690056012c8588187091612cc221909301f23cac5af90db225a09c45e3813102a616a43188801061a1c941da82530135027e01e80690056012c0218041091610d49b987c30972490c11b885710b209c410e83e703e20302042c03d180e01a203bc617052a18aa034c04300ee01bc042807700d242c401e809f114606fc3dc8c27280235120dfc0312566021c6a28653097a21946a3409f810a01a4858803d10ae21548408f7d256606fa042c04322aa01de042807700d242c401e8043006207244518661073a027c80287b9184e13b20e4c03d0062110c021907910ae21548408f7d10364014043921d01b609c404f80eb02f64af41ce86032341021603b8043216a42c40778085114619840e48b5d0546185c89c41c9807a228c3308069008619a411f839d1a5e06060a98376810b215c840803d1956401203bc0772162122c04288a3096e16743ff4077807a42c403b809f010a228c3308069009e122c01890050ca6476c3dc8f9728020f4a03bc085114642c4021848300ed03de14a914e810b215c84090b1007a061c018820d010d01a6042804300d201be85a82cb013a0a8c14582530d0e2da48994069810a01a442b848b096e0214858804301ee3364a3c806e81ef010c042848b2162110c92980db28f20b82034d081008642c4259915501ee01a466c9479016d03de959803c810b0724021803d2162060404f80ef010a420442b88a30cc2122c81682bd16ba498c96b80f6857b010c858803d2102215c4518661262219a415e803109d90af64c2861d19be2de460141c9807a42c40c0809f010a420442b88a3039233643ff80310add072624592d301090606042908110ae228c33080432162120c1ce8077852a072403b87fe810b00f40429005013f09dc6b240858302027c07790b1007a010c0c39005052a41e404280eb041a42d4151839d16a6180c8d08101169d08368c98d9a813f00f4221809e80df12cc22180db016e16642d7806f1a89072668e86691a8d06262e389768303407401e40f7916e026a078c933007901d65888fba807b00f4a4c8042807b061c03a820d01320604021803d039203da01ec0f1030201d40dd803d0086061c15e8188841b060402190b501e201d40dd803d030e08345be8d61205a0a8c9318b531aae0d54a1c8d5486ab16ac577420d80860104078818100ea06ec01e81870966083405b8bb304a61cea106c0f1030201d40dd803d0086061c10682bd0cce198c5c9809b155240b215ecbb31b4a40b4334926314ba3742106c189030201d40dd8043030e40b426c90b1020a0ecc1068599097e216427582bc841b06ec01e84b30bba083407d85ab0ea60d521d9c043030201d40dd8105030e40b403f80f1007a147c257848710f2498c19c833d16960b0c15080fb129506260c08043216a03c403a81bb007a061c5d98da505462d4c0c48db0873b1cb45ab42b593560b444e640f1830214cc03a81bb0086061c30b82b522aa08fc1238ab7085e2374184839d158a368c33480f0867f185c12342b58c2e060403a8043030e455411f839d0cc218a415a8d550cd2358a15ad155037608fc30b8247085e2adc01e807f0962318c18493e90a960ad419f8599150d0e76021818122aa01d40dd823f0c2e091c2178ab707390cfe19f8617048e04dc5cb9182873b19bc4e9433f98c614945c09182856b2eac8c14247852a55720c0c44300ea06ec0c041df8a5619320cec747084e5484205887d298e067437682b5289217c40ef40e3826204a203ac0e300ea4554021423f8ce22612071c187047e0cfc0718043216a01d4077839d1726091a1cec04f11663c0a1a6d0b500821104a67925a867f038c03a8043030e03bc34090b51696091e30b82a30c3a19bc35c871d0c5108fe0718043216a01d40c380ef0546187430b866f0c521c7435c8b7116f9038e11f80e3030e091c1648da0848f01d40c3940114ea21547be88b10dce368a11fc0e300ea) (q (ReplayFast.packedGroup 6 0x564ae587b91f2e42c48eb952519ad03fe06b8073007a0454ac481530116185c02886750c521c248eb90b1007a1ee43df880b01fe3d3c61f8d3c81ff3e5c01e93dd037234ea06bc07301ae00f430b8081252a37048588e1481af035c039852518c600f408a80ff1bde37ec0a68033050a02343de83e721623e6466b40ff807a54cc02780730102185c29284870912014433a803d0c525624045823f0f723df47cb921d1f1605ec14e83150bc6195c3b594a7025e154c23140f78a4a10f421c80170aa63f1206bc073007a0454ac483770a4a318c30b8081252a00f47cb80d71c564f748588cd681af013c292815f1486020430b84870912014433a8f7d1f2e48747c5817b053a52fc3b582f680e700f402880731ade394c019936f0f721ef41f380d7007203dc6ee956f1f3233aa07bcf7d00a219d41d940d79f2e0144165809d0cea00f430b80c31bba0ae48588ceb27ba39ea061c4b125ca4622039c051018600f408a843500e6364406b8dbf006a55bc28c81c9198101ce0618051114e01cc07f84ad02ee00f408a86752b12022c3dc8f7d1ef6047407b82bb246e3db4a79411d807a10d402783a3076a3a3a07fc4ad007a045402886750c2e48f406b958901161ee47bd93b901ef4e3471440738186229c0bb80510cea01cc15d84b1246e3db401e94f30229035e21a8d911ab600d405a837103ea09e437440c38c2e035c94a803d022a030c828816f1195030e30b80d7252a01fc01e811500a20b2c04e86750e8e16d47e9819d01ee36446ad8dc5027a0c4c1b88279018624b4495882b0ef60e9a07bc617252a01fc01e811500a219d40a0958901161f043dc87a71ef6030c6fd80b506e207d4ad1811c8187125c2244073807a0454061803d022a10d40278073009e00f408a84350282562407b83431dd903de36d8fc1000645b206bc051059602744d2803d022a19d430b803d216218a43848483007a10d40278073007a0dd469e8eed0056566a061cd5b2b12356c715851b04cd01ce6c88dc10a36256a028c051012601cc06b80810612030a06bc0f7007a35bc03980f7007a367c028861701fe4a5403f8d5b11620a7c3e387dd100a035c19f811481af04f41b8827520ad01ce07b803d00e636046e080ff01ae35bc2928c63158a356a06bc03d01ee03fc0398d811b82367c0bf922f02663dec3f5823f079101ce07b803d1b8203dc01e8e1501ee00f45ce8d9f173e014403987e71ab5014606180f7007a0f34028852523ae318c7048dfb062214946318d5b02c6475c7158dfb1c12110c06b80371bde369c08a831307fe05242058a6f0e2213e423a440b86421b4c394855a80a30f3407b803d00a22acc6cf893f1c1101461e680f7007a102c0288c2d186228f46fd405181ee0f34205824b00a10c4601e8cd71c56012c1884051807a014407b83cd0816185c03e9295090a122c5f48be71479122e01e805101ee0f34205861700fa4a5424281150916012c0178c630a2610d442f448b96d62d9c51e4485886a335c6ee8e2b009600bc28d824b10be0452028c3cd01ee00f430b840b00fa24f401b9295134204540288def1bba38ac227c59528b1014601b893d00fa01444678b86881700f46ad8b9d04510f3607b803d0c2e013c1e68d9f00fa4a54788840b089e2dfc68d444f9e2224f401b8e9d1b4e06148ec81150f9605244868b94881700f41e6861701ee367c03e92951e22013c72f91690f8e1f243ee884308164f7468d440b927a00dc74e89a129aa04521e6c03d079a475c85887e709090f3607b803d0c2e42c4205807d252a113c1e68d3d1cf648ac75e43cd807a092c1e68114889f185c07b90b1081601f494a803d089e121669e93cd1dd9113e07b90b1081600f41e6836f02290f3601e844f04ea0f32227c44f04e6047a227c03d089d102e01e8d91279a33021e6c11f1ca50f26a5a8dc48773061462943ad8e521c74aa58fc486ef1ee48204375809e0f221a4d183045103de85880f6831b409ca6a40f7807a03dc0c68d1a81ef03dc061803d06920a0401986170cde18a452e87090e5a350408a815308020c4c046882f07590d268bc80f7807a06340618d0d16ce2dac07b9183022a060466b426786e229220c6c0c3009600f430b866f0c521cb408a914f04e2061e0a983772141030e337803d01fe061c78790b11a76063471480c31dd601dc0c081148187125c0258031086a08f4454841301861f220c6c187007a19bc30b862918c60f4c775807f09621bec8588d3b0096453c1388c99192e03fc04181f505360f3439283b90e56063429680851c821ae20c6c031007a10d473c80eb06e9061e07f803d030e06348588c3f1a3506360c390fb01fd061e07f92b30f7a408401e90b1031a061c6ee81e919ad061e07f92b30f7e202c0aa84b100fe061a0c6c0ff007a06348eb8b8b1c55063607f84b101024acc3df880b02aa061e33786170c52121c3848513126d03fe01e834901fe3c3c6df93511dd6061c9e68d3a830f00f49a88eeb0cde185c0c38e79007a102a0c3c037007a06348eb8da71d763d3c08a81490b2a2f6a07fc3490cde185c01e90b101fe01f40c38d1b091619345bf8f10830f099c0c3804f092e00f421a88a90f8e238405a844fa79a33aa205c62b0532264408a4267a6a201f43378617081612e43264187a6a219bc30b803d23ae) (ReplayFast.packedGroup 6 0x19bc79f86171f524fc47a08eb107fe18a438483130d3902169e68f0480f701ec514802280f703c403d80ef004601f485880510c2e02147718d0b1dae19bc2688df90caa3b340a28ee523ae394414f83710c52067416e871f1dd10516022849107ae4f8a091c70706fd03c663a802280f7008c63a81bf010a008c03e90b100a2185c0918d3319aa349403d84ad23ae19542438ce90a26051499581c113f2036c0788d3880f7014485880230c2e34d4337862926561c2426c807a824706fc042802300a21954114802301de07f432a861700fa12b4243851323ae06fc04280510cde0c5431482dd0e3e08fc14093cd02463972140ce071c4e08f42d184010cd20b9211fce13279a01320fec1bf010a014406382290cde008c02886170c524cac38484d903fa01ee03d93e284533c1c9e68e2083fb388c9e68f08837f13440114085837e008c04280c723ae07f2091c09b028a27e2042c0c70046021409181fd80fa42cc2548617235619bc1144123810a031c01180ef00fa42cc25486170cde17bc9728c83024618a20c5c5c7118e276a0c3cfed27760dfa091c71f03164442042c02300b601f485981fd004603bc03e90b30a5e12a430b91ab0cde17bc15f862917320dfc091808500fa42cc09186710c2e1c7c0c342338ffa408403142298bde07f4119820c837f008c03e90b3037e016c0fec4a90bde2e6422c87010ae506fe33780230c2e01f40df90b2831712a42fa85d903fa08320c3c4a925ca44442fa85d900320242091c1231ec103662d294ca818f3e8c011c02300a2031c64a8ee0818f185c33780c7136e01440118c951b6a045414290b11a62321406382291c3e01140c340c7804642c40288c951a6236d40c58f05050223b40638e1f050207d414f80d8818f008c8588c95047e12c403f80511a6236d479f866f005e185c0aa8629018e1c942cf8f4486070db45f5423f992a008c0288db5022a42c4698818b1e0a00bc14088ed0f821ff411e94d28317008c64a90b103160d2c0288db51a62387c08a8ba70f7e202c3de83e7005e014479f8db5022a056411f8e730c2e19bc314870918d6437a11fc6170cde18a438480511e7e36d408a81591f523d046f488de8317325401180511b6a42c469880511e7e321c64291891d62053c33784b100fe00bc30b85a1018d01263a985c4804742c402880ef0092008c64a8d8f1a1608a46fc914f04e2077a011c04901de42c40288023192a32fc019822919aa12440c58d190502490c334823f1a71062e02890b10cde185c3588d25174e420442b8cd5092218a439192d71a7100960bd8b12804701240778051060632541148d5900464f346ce402380a21ac46ac84910cde2e6c01780ef0c2e008c6dc862901f249a4786818b01b600946b640238cde01445cd80ef0c2e008c1844303860612340178591079d0c0e0288049192a03bc1148cab0cde03bc30b8303095a0c249728023802a008c31487290e3a110430a925a8607388c0efc0f9261d046e246802f04cd012685880510092046c64a8d0a836f03e4999411b8092046c0288c951dc5046e024893302363c8c6a9411b80a201244998d8f036e162c28a811a836f012449986171b2a3ea46538d668237123402d84a90bde2e6422c873109ce404425b40c389ce158a024cc95018606dc0288049216234cc08d83731e0d046e0198617096219d415d865b00fe121c0ef811b1e8d077e2c8848d079d06de02480c30b3a19bc01984b100fe185c0aa80c7890e18a428981b68187012485880511b6e32fc06180c71b7236dc30b8fa9194e35b2063d0b100a232fc6ce823d0c2e19bc31487090a2a162c9f1885710b224241f38539018e14f2061c0511b6e030c6dc8617096219d415d865b00fe121c08dc5770159030e30b867501de030c06d848d0cea185c8998629051e1c246d481510a7a202c42d92ca809342c40288049023647043de83e703be34cc39c8e2083bf01448e087bf1016185c0ef83031c463ea46ed866f0c521c2438941df8bf2470208dcd591b6e32fc24892cb24a21ce2024d0b100a20e8c01981df074e34cc7108f070cea01142488e75191a322430b91330c5209c4147870901123c9408d8a7f0f821ee40a08371261e0df48cc88311efa3dec1d480490b523f421d3d0b100a224cc1d141dfa6f201440ef803304f6475c04481b925a50e8e65f8d591e4636da1bbc31309ba03d431e413b850204ea1bac0f50a1d0d0e0a48b94867f0ca421441df8102077c7a34315862a3b3413a8ed6862b09e4139804c82371ee47bd87c10f4e39d408d8f2486230c446c7827d1dad0c4613d95c085ef4b5c7a642b9853618c207fc31302a603fa133c27b0c6908662188f08839305dc45388ca823b02d408e41b9891a1244711407b90ae242403d419d84ea05145389505105503c625686170ce216ec078411d94722fba06bc47b1f8a18a2012c66f0c2e057c29280d7004a3f1207fcc1301a5035e0af8525075a18a2039c03503ea0dc413c885f016a11da028c0730caa0142039c05122aa01441a5803d00e6035c858840481af035c039808100a20b2c04e8675007a185c07f811d216218a48eb819d057612c44138c6305f648dc37d85eb0a5a3fb435c871f02f202120cecdef1c56086466b411d81fe035c039803d022a0144165809d0cea185c0618e291bf6)))) (q (q (ReplayFast.packedGroup 6 0x94454592c7007a445c7a48e77194e34da128c2510ea6172c011828f088a198c1478597071618c41e98147029637221e9c34b078a1e2c03d438b9b0e2e2c76242518cc6008c0dd82811f46008c1c582511b0d0e2e3a985970b8a0e2a1e7c03310e50e2e3a98023051e111420d834a85cb0a3c396948b0ea615541728bbb07150f363a98a8f00f62a342648a12812b058c04a439195f20e4457a43c99ea2199478743b9888a2b6a1dacc670e921c0424343a781e652c21d2c59713dd0d3e01e8f0a869b053486d43498ea611141788ac6865b0a0c0a0808d0f821e9c55243238542087a18ec8e7051e51ea18cd029097508ce18982790a36217c1b8813d14761f8c11987de842b07d410a421f8c22087c824413b806604ea178c31906ba0d5c47d42d3808a1902168d1c50c910af6142959f174d0a063a9872d28da05ac147841b291a319c8d28b0c843f22643224219974e21bc2db4217a36a46a2084d02d0c561be489e40dda1620372078c54d2059021647d808501e21de43b38b4081e3021447d8b0f0ebe2c2a06ec0dd042e1ca4396871d01e2008c1628ff9008241e481684e10aa61534ac18187013604247fa86c324c61ae41a681fb0bfe087a084c0d703de547412b8108842f037410b80f100460b1406e80231ff2171404b821b13de061c1d24217852a3ffc99f902c8373057409540f181ba008c2b581b91fea0a2c39682532a2a03c20dcc25301ba0a2c0118041205a452c479821b0d4655aa091cb1b15fa1d9458f411f865a4aac0a240f185e25604a1a407b80f61dd43b18a9e81bf025c2e2808481bb135c5ab80dd0c52186c81690b524c60cb419c86dd0d860c741bf828081bb008c26b82c5040218a42e2809718ce27bc4d689f313da27d437985df0eae085c1f240d7906e035c1fe82d281af274c16889b080ef15540f1855a80bf0a2c318405182463f2c7e94023804619bc02f84b10c2e325402883b500fe4b941a483e280bf325402883b5004618743378617205a455431486cf01be111c33786170c52008c81686cf26a201dc64a8051076a037433786170c52017c01183e922aa037c3c5914f04e240b4367935100ee325402883b50c3a06e49df82bd0f061c6c07886b901ae047c0bb88a712ea25ec2818218857b008c33786170c5240b408682bc830f061c19189fb0ebe27fa0c3c9f513e21d744f740d788f602f4097818701ad0d2649f834885570684155433d870e35aa0e0c77103810cee2928e3c85bb0b541a7420d86620832160c8190ed5092622e8ae4842b19945bb420d86762a8a0fcc6e514f9072699e8714830f075c833405f804618743378051192a0ed430b9155205a18a4367805f09c21c7435c80df867a061a02fc6170cde18a4011902d0d9e4d440288c9500ee0ed402f80dd83920b7202fc6170cde18a48a78271004641e481686cf26a242c48aa8051192a01dc020861d076a06e4160869903f20e9c12485ff042a017c0c3820d0d7211fc26980dd15be037c08f81771286348c10c43a780a23254011902d09b2185c337862905821a648a782710d9e01dc30e9351076a498430486b90392134c1f18adf0ca21e6c2c382191b720e9c6da421983963d04aeb8f3e83f3008c0288c9526a2455416086990c2e19bc314902d0d9e136403b914f20f2010430e83b50dba18143be85fd0d72195c238821907a6134c32e821f15be07e429d900b2b550b0601186170cde18a41008633057a025c2e286f10dee273c4fa89ed06960f8422585df042f20d4462411f8752047a0dcc1b91e82126c70f411f9b5236e46ac811f1b39061e19c82c105f5037635c80bd042e48e4a8d405f8e36185c4438fed030e3f5419b833901ba11fc44680bd00be085a169c2d31351086e8d2877f04ae086a1dac0ef190904e62e981388767036c75843ad834253c208fc11f1ad904fe0758db7027e35b210ccf051b3a086478343a98752013413b8da8875309d413e8d9c874f25a46db40f1989a03c21d2c3a501350b9659982e51669092e12583a70ee21ddc50043a793aa1da44eb43a5933e0b3c4d643a38ef61dd44ea43a1832a04a21cbc58f0b323c5a1c6c9fb13fe1d544fe438b966e2cd43ad8b028697273c4f7876513e90c8e3ba876314050c5618a832307420e5c4e1432393320e344cd431592de25ac1c589708503031c14042e58eaa2cda15fd06302290a0608a804d1a5e19a4125c9fd13f61db44e941c98102072211fc52b0b0908a61148a8914b60b44535422984520b541698a588453295c16d8a6683fb2d440fe8b390eee2c1a0fec7710ede1da458241c18eae1dbc58441bf912a29b453b838f14dd03564ec80d5109627520cecae1177a2ce43ad8b04828b1b8ca3740dd81ba43f43cb40f1975e0b0432d40c7945a27041c7839f1369021647d8fcf16661d84581407b95221d745494023804602141258051192a01ec6438c850046021451e80c7028a3c12063c07b022a014464a8ee104f2387c011807d010a0c247a092710522226c54a83b91faa39cc0d883a4810b008c0428299229d02160288c9500f603c470f8ee1216234c40638084828b325403d8051216234c470f93cd1dc103c603d8115192a014479f90b11a623b84017802317e23c1413c823d03ea03c4739837106260c8c87040f180f604540288c951dc2008c5f882791e0a) (ReplayFast.packedGroup 6 0x92179c49128110006153849d0c2209dc17988670f8e00021a4c03d1e46381a19ecfb71a410cce57191148227470c0894331816a471a18dc6e108ad0c661ff83a6861b051c8e9430181161efc486859529b90bc601e8d5885d30ccc19892de85cf45443e693ae8003000479742e58f3a0fbc3ca42818d3e3112131c59105d107160e286d4844f4f7442387b720fd08468b0890a841348640f44197832e0dec0dc42078a9e44020fec7e5108d070607d85950a1d066e0a4931e830f181c610860c80bb11742f784a900ba159a091c4f506560cdc0cd8e6b015d042622e94fc812f03cc4af407b85960274145830080ab01243a9802321620f4c03d809700aa1ccc084872d0246164c59b8a530cca03e468d41238ea6230c0428361207610aa084c7330b262cdc332809d18ae031a02ac09700461d4c1e990b10092327c6508d3f0b2603e4063872d0e52045402a8109052e40b46e184d90aa6061a084c1150642042202ac0231942327c315915700a9031e314809fa4c651a204bc753012e027c03d80230ea60f4c8588049018e1ccc59b86650792346c28a812304e2074478291172bae367a091c5152162012403d80230ea60f4c3998b370cca346c49d8b3109320ee4140808503a20fa47828af9222e452c1318d9f28423b3a063c09f00f6008c3a983d3216201247898f511a7e031c09181151ffe100415984f31e8613ac5968b2715fe1d743c58b2882471d4c011829507863bbc042823d0efe0d9c55c40c7804642c469f862b0c1e084488b8b7f1e85027e3a980970c6218a403d80230ea60f4c024809f0e662cdc59e83c903821da43868b3b022a0d8c1e0889d152614dc592409f8c1e008c7a88211222e0a649958f43022a4efc275870d165501ee2c9807b0092027c39484df022a008c3a983d32162031c145832102121ccc59b8b3115ea048c59d808505d60b9c55d8aeb040e089c1ef85de82471e2c3bf8b09064e0e244438af882131d4c69f8eef01f20c4c5198af515e2230c3ae8af2818f01ec024809f0e52137c08a926f05960274011875307a601543998b3107720a0404283e91fea0e4202ac115004632846e18055018e520441e8348813f0b2c04e86290c6251a493186dd24c2164c17581fc80f71d4c04b8049013e1ccc011875307a642c40918b31127601ec147828b0522045408482eb06362aec57a82071b223bac686802b28e504263a9808516121b241ae872f15ea1bf41c48af880f70124011875307a6048c04f873322660ee430d81091f862cc43a9807b1fc2562457a82091b2101ee5988b370ea60a0404283c5077e106c03d8af5041236441aa8eea85031e2c8d28b0915ea3d9c3638209102e21d42f041098ea615ac084821b077e021204fc0231ea2027c899860f1f86084601190b11a7e370c4248f4322963124aeb412389ae18c41478115013e1ccc59b8b31167a07043b4870d05d62cec7758abb06ba081c57a409f8522008c7a88dc300460a3c145811504323bba02ac2a31bed01263a9809f00463fe402a93b7007a1d4c04f812304220154024848d0b2e008c172854d205a4f3c14042e58ea61714091424984924f3c255899285674cfc9e742819dce36ec1748f0a84a33b9c1898f28842300fc220854d0b89048e02a83a4813f18a4011875307a6015402480ef074a17341c685c50dba498c816932b2ae205ac15c405580921d4c01186690cc60f4c2cb848d00aa048c02687092162348401e809f1e163c6488b93cf1b4a13642a6855301f2061e0a983cc82471c243968f19013f00f4785911721ea369401488da80ab18c402a834f222e45aa02ac27105322d5c6d280551da901262cb87530092173404f89ee818f2b5c9c982a305e1027e3a980490b9a008c1e982110b2e031c331848d0b2e027c93782b3030e1d4c8d2821b05e2048a04fc1870ea63ffc38490b10b2e03bc36e91a50d921e2c4618df70ad609c414883cf071636c46e48cc70806027a063c0230ea60f4c2e6834a80930844165859701de1d4c01180c70e66198c85883d3166e094402487290aa2153454d84fd205a4f3c7ea8321061a2bec1c98af684a3008c3a983d30596135c314863109021714140862909022d0c85886dd06ba498c57b93cf00ee2c3c1cf830c846700bc11940c784a23e8c2468597004600f41728271018e0e9402483190a9a4f3c6dd40c785ca008c3a983d3007a0944108859701de27bc0638048867708341fd42f1867a52046d842519f460844246859701de1d4c011803d05ca0a2c12890b107a60acc06387090aa2153427e93cf1cee3ca47738dbb204a566a063c28b0c5212040638281961a0bac1408076818f186c24086dd06ba498c9e7833b00ee3ca41c180c685670a2c138834b05e2061c091c71d007a1e2c8df832706fe0acc6dd845d02450ace858803d056634b469b93cf02a6154c99642518ea6008c1e985c504a10f4e6338ff90c5109462cb825106950f3e85883d31a5a3514689851502b20f3a1e9c48d05650d2e4fa875713e507060e090d1160d0b9601e8fa3042212342cb802305ca012485886310a9a40b49e783111b7640941be42e58ea6008c222863104a309440c34281a4c2498a128c5970f160d2a108c28104a21d4c011828f088a165c10885cd05c90a060118281042309443a985970421094626f86630046)) (q (ReplayFast.packedGroup 6 0x85e38e821685034f3c22e862918f21144931425b88ba1a1c4ef413d816a04f4189900e837f36b46ae8dc905a6364a06cc3f100a102ae1e680ab01b2090c0df412180b612ac7b092a1259a0fdc0d2812112f9090e01f803d21ea34620dfc0ab01b214cc2ce8cbb1a42123c6cd81ca8247505416340d98156036409181bf007a090c6538e5c84874fc41eb41bf807a24cc6ce412381b202ac1a440df8006001c94240d9815603647db91170246117412180df1901048e0df8533222e11743dd85f3263612ac02d9485013a4f3c08684cf09ca4cfc369825b024653d427883411e4e0e1212dca81132d06fe22e87bb0be64c6c255805b032a463c414804d02ba06fca5e8bea833b11740ca84ab00b6463c88b931b21ea4f3c83c8017021a133c0c182b3033a0574a0a81bf9cd606fa0cec4ab00b6463c0ca84b305721a0c04d8b470c9606744bc935d129d067627a85c5065653940ce4235a9f6116206fc5330966037a117d2a107ee39ac255805b290a01fc1618329046a08ba121c4b30a660e5c2e3810512b203ec71f422f88b21e0411741bf8f0213d4296812881bf16945ec40d98156445c4998f231aa902ae06f80ab01b1050e0a18519050104b613e95cb1f1a029a06ccfa30966008c06c411d807a34da06cc0d928fe148206cc03d197d02ae06f80ab0122037c055938501be02ac04e80d9025a06fc2ce811d198e0994678411d8a6641a408e848f0b3a090c96c851919ce4d7c1bb866104b6338a121c2650071047608e8cbc81b3027406f80ab04860362120c1a91ec106260c48cc681b306fc255853301b206a483989c5056e014206cc0d9037f239c18e8f6102f64d0499e81bf198e35246788d2d04fa433a0dfc05b033e4d047e98421267a14cc24788a702ee0cac62c84e71ec205ec255807f0b3a06fc673887f041d06fe27a8241037d0a06308827d06e211cc4c440ab9f4602aa12dd02d0a2e017a055c09d015614cc259802319ba08942598023198e124425980231a5a05642ce81ca83132e2c6a440ab9f4602aa062c611018902ae04e80ab025b14cc112411d823a32d2055c0ab0a6605dc453845d12e502ae055853302f20364253852b21ea005c09640d98a662b740bc8533096603640c440e7820a03d44a140ab81ce02ac66992b30f8242043d38857096a34bc345845d074e23f468440ab8156129c0cc852b11ca0dec33192b30f821e9c12d833b19bd096e29584a70332239419d914b19163452055cb8b2566452c3e080ab0f4e322c66d40e7996632f40ab848f0b3a13741c88cc501ce12ec42b8909100a15045f28c8b0e12332434d8cb881cf2d2c331833b1991037e07380df05020244073828101be027418a80df0502096c8a48f611242215c3ee82aa86ff03e44a1425b8966027406f8281063a14cc2e388c7020a03e44ac41bf8d4a133c243902d06420e6c31281be81db117498d80ed0f7617cca4293cf0d0e0d74267825b241613d21aec45d279e060c3064315862a14cc56e899680a30dfc3828050862b4d0402d819f1fa6239c210933d091e14cc4538177119a0c54107921523150c564b8896f062a0e241c7828b087d0a067d1828101be24cc22e8f231aae4f3c87a868720f213640148d5302ae07d413c83130b3a03e406787d70fa21ff4430820b27c2144219dc19906b90a0606f82438a660274112c68708ba4f3c87a828f0502004c093d559139255f206fc09d07960efc1128fa301be12cc05b807f0c6614cc3439479048612bc0d0936122c606ac0f38013056e1104804833b0902149c093433b834212bc27b85850b761d2a121c48f0676090c6ca820f078a35ca121c24310910cee0258435091e065419d8d95041e00bc0fa82790c22029c40387a720421e8c41080b10a260e8409884dd01f2179a19dc04b18de13ac422885117d90b1e0d09361003a06ac257852b04aa56c47f686af0759037e25980b70c6614cc20d836f0d0e0a3c432863110025564a4f947b058e1dfc19d86bb01be2eda112c3bf07ae0f4c2478fa31b521a1ca3c8d8f06220f146b68195044a029c40487a71016217425e8dbd084e0f846dc85bb22c606ac12a91870ff10f8628a81571f090f4e1eb836f17361a1c147888128f6556415b833a814f184488d8a05053a0db405380ad003a57421e5c3bf007a3e8c6ac94010f9a3ab21dfc3bf2565039e1e583d307c60f8449991491b0e024622e87bb00b601fc01f85d7218e024411880e71ec10f8e1e5938507c30f2c1e983d7a292036a1e9c3d307ad0f7e522880687af24cc1eb8fa32682329c6ba431d8d0e0c721ebc933007a3e8c6dd43d3813a08e21e5cf2307950d762dd84a70d22117429592bb26ce160427884ef1eca1cf4306835d0c150f3e2598d2f0092083a1e5cf3307960f362598022879724cc6b043c99fae484479e412d825a25e41f99012878b146430895e504f21e9c2398820878746844bc43bfa102215c49043b9806631a49b643a784a61834238856a850f0f2c14384d70d0e094cac543a5928222f21cfc03123290e4e01e8db681cf039c013439189ba2fd21c6d51f2486123c70742f3891a0bca10fc733043d032e189815301950c8e399832287172fac075437b89ba16742374363800e1f4a1a0c419081e0d021aec5ed0dd50d5605a8fe2869f29348409288869700cc9cc40258a36) (q (ReplayFast.packedGroup 6 0xb344ce4109859612cc01182c50cc20ae41c38341135627744f082dd1399037602d885301b9037e5f991ec81bb0094165810881b723ac96840bf8b16168c71c40ab8b3a08ea031c68709ae1c8c06e405da412073a024c68727cd009e248848f1c6500960128027048601240128027007a346402e8633067901760128027007a34640848049804a009c0558d1d013a00f468c801b004a009c01e8d191a42452c012802719a2124465d80c51a0d009e1e680630092009402e803f11de00f401391171e16036c2478293009a0524079802d26564c2c06f84d92822215a013c03f11de009c01e8ecd01b600fc4d0804d03be04140e34027807e384401f805b00fe117486387bb2636138411884f1004e486c05f405d80ba018e259802300c6009408e811f216a027401e8d9d189e3c2c015848f205a0a8c5a99263075229743659242823f452c08ec06300920094084803d1b3a3c2c247802b007a3b3486e80db023a099c784411da886013407080c71cb9018e1e68025015601246d0803d1e0e4f3c26c8f19091e00ac07c90dd1d3e067473083dd0661012601280490966008c01e8063222e381a076c1f51f2a4062031c03d222e2744785405d804a02ac01e91171e0d01261e680488037214c2b3845d0026006c371843b12720172024c049004a018c6aa8e0f007a381c5e1809d08ba43d49e7801327a2138c0a2406380920094076811d0092009401e806304a6096c08f8f1c84b7117404e90f5279e004c9e884e3039605168da8a5d0136198c015809d0b520e344ed82710a9a0512031c0251b4a362c0178062823b0124012811d007a381c2538bc30a3e04b604e81ee823b0094024811d01db04b485a809d13a2317c1518b5301da0132096c9d11b49047601e809d023a04b4129cf0b22e63b32096c51f013a0b4a08ec51f1b3a2e4c25381ee80930f3405580251b4200f47838e0b1e3245cc8a58ed0804b0124055802504a649bc1e680ab00920094129947f04b604b408e80db096602dc86e8cbe825b0124012811d01560124012825304b600f465f806f1a16137c69280c702a633a40ca812c84b70474a3f806f007a32fc66a80c51a15094e01e8d32818f031cae64025a22e00920e3c313038d085e931850a804b027402480ab042e0092112d3cf0d0e1534140421788ba4f3c87a868727a2138c00980190502072c10b4025992a330c6a2822519b2123c01290dd19fd009699e93411a863d840128cec844b330c0188d45091e1844156886704fa0894694423b8b22350a0efcc1106410646148899880933e8c0244117a28e045a08dcc710fae1e9caf240f786420c4c51740ed84fa077a024c3cd0091031e7c695e480c703e49ac4049815603dc076811b0092031c06d806f007a00ac26f831111da1f043de90810ffa0f9c810885727fe3b9c0a3825100c641aa068c3630f79031e259806f01a2221401e82a509be0c44476908110ae4bd417b4049813a046c02480db01f601bc01e8d8f1b762e6c26f8687020a36a418981911b7a1c8c52e80c718f2498c2d9823b088205bc009894d28a64d8c1ab836a8323198c4af4049807a0122068c1ab01a20642024c4b3054a1a1c0c88dbd009236e2127c4eb0865046ea2e8393007a3d2408d861e849323b407982d08237184401e868728f23b8c13d81f511da1f043d38269053a220479295e51cea065405340ed81ee027408d80ec84771c8c34586a72ae222da10dc28f0e5a05ac9a5411b80fe521412440ed813a12ac02d80ed015103de05580f70236086c178803d00de37e413d88ed0f821ef43fe83e72042137c70981530626018c850421b807a08ec4e8806f04b63b9a08dc39328ba00ac01e8f491c4245cc30882ad1dc6219c020828b04a609f426b94390d0e23cc792872504361864ab540f781ee02ac04e811b049e097c28f82d3894e0b4a12fc4a7005611748a590f5044a1a1c6fe83150026385c0fa88ed08a60c4c3e0825f06b9093e05580f7094e0274127851f05a7117422881ee84b709ec0ef424f82360114253845d21ea1a1c009845309de0d741598237156a18c208dc09d094e046c6ae8b7d048b147c0f7d0f5279e00544c941b7833252fa08dc4a70236147c0db89d1176640b40df9263020a121c07c88c8837f16d4020828b205a1cec03d9263225e0bbc122824f03d6108c0f741b7837a27446cb802f036e4d5c6c341b79b2e129c017851f008a16d4a218db101f249a40bd85811fda52fc6ba845d00e60dc4494411b93a2372207bc0ab01ee046a08fc591036d046e12d803d037e047c711806f023637e208fc1bf04b6047c01e8f4b00de45cc772411f8b22096c179811f05e62abc25d425b85e206fc11dc03d00de363c26f803d1b7601143208da8837f00f47a3803d1c423d241a892f481ef02ac04e80f6823f198401592f50b22047a07bc25b01ee06fc11241cb8dc60c6a0dfc66128e9047e1be8271023d03de12d80f7037d047e42c83e710aa3df40158eae81ef198408f845d279e0a0427184e101ee1c74391832103963f541e782d305d608ea08fc28b00f6017c446811e839722342289392837f198417981bf0056452c0e585911eb63bcc8b98e30839743d400b837d04e218c40e58adf056506fe8a581be862b09ec6fe42d3a4c242dc30541458c5e1e4c0a291b4858f31e43ce818308a5) (ReplayFast.packedGroup 6 0xf1e00a8cc0878b00546c043bf802a35ba1d6c0151b890ea600a8ca4874f00546504397802a32721c9c01518190e4600a8bca871b00547894385802a3c3a1c0c01518a90df600a8c5086f7005462b4379802a36fa1bbc0151ea50dd600a8f4e86e700546e0436b802a3d5a1b1c0151d790d7e00a8d3c86b700547aa4357802a34fa1a8c0151ea10d2600a8f5886830054788433d802a3a7219dc0151d810cc600a8eba863b00546ee431b802a39f2188c0151ca50bde00a8be685e7005473d42f1802a39e2177c0151cfd0b9e00a8cea85c3005473942dd802a397a169c0151e850b4600a8f40859b005469842c9802a3b82163c0151b690ad600a8f3e8567005478242a9802a321a14fc0151e890a0600a8d3a84cf00546a04263802a33f212fc0151a35096e00a8eec84a700547674251802a3bc2121c0151a1908fe00a8e8e847700547754231802a364210ac0151ddd07ee00a8c2c83ef005461841f3802a367a0f7c015173d072e00a8e2c838f00546f741bd802a38aa0dac0151bf5067600a8e28831700545e44189802a387a0c1c01519ad051600a8d5a827f0054717413d802a382209dc0151ab642c408f8cc081b7036c3eb411f808a127485f90a0823b129c28f84868213127c01f81b5220103be1fa83812a0503b607c813c81bb07ec8c640db8f4e322a068d59d191503160a8866a817f00c453f406d8a4a01b2044c5c103d501b60b18558807b13741ba4015a1620052013c8650b8900960628e92803700b481c806c8033159c5da801a802b00f400a8093004d005600c80151a16006400a8027007e2d8c25980231a6e03bc012932b011234cc4d092631a4a297410a8d388113006400a80250966008c69b866728fe1bd49d340278966008c00c80151a6e51fc012835b197d0066012803d002a12cc01180270032022401f809313423b9c0168f2904a208f413f80ec8113009400c8027007a005407782cb096600fc0498c1113421104270808918523b5c8da80f9059229746fc8ee91f3e2f7c2d48401020a1734055c42f14810226333823d263a07da00cc0270966008c012803d002a03bc00c8dbb005612cc011803d19260dcc07c8ee7054642d48168b5309b209dc794917f078e054c0684019804a199c2478027007a005407782cb00320a8c85a808916a646d41d48a5d06f236a46de85a92646100415093ac8113123c1ad8b9a804f00f400a84b3004602247a480270966008c1eb803d06de20a479440898112024c0134089804e00540128667007a02243818ee2811300fc01e82a9132e055c098808f1dad009e2598023007a00540448015004e0094333803d15a236dc6dc82a10c224d6c42b885d112e42ac06d86831b79009e2598023007a005401380899e9224cc6dd4027804a0054333848f007a2b446db94cd0b3a215c42e885905ce1f7444b884f1ab203a42578731132e2fb48a4813f09ce0aac11f4019807a199c56887031b1d005688b914b01de005406e80270112009425980230032331c6898d492382420442b92e90cc219a414087231a990066077801501ba009c25980250596008c33380ab054e0b1408489b1132a0a6c3138387136612cc01282cb01ba008c16289af0d82199c0778015004e0224179853321ea11749e793d1002600640e584e3221e1ae43788717117620d42ef85db0ba21032055c4b3004602241798025199e336c1318cb28113452c25980230a3e129c0448b7503dd022601281090966008c16582c50a3e129c3338089054e235c4d889950c46121a044c51f094e2d3c0f74027a22e452c077801501ba009c0128089017e33646618d0f015604ea05fc0ef002a0374013808901ba12cc01182f3004a00542ce811f10ae20149af8144811312cc01180250596199c0c487fe804f009c04484a70966008c012845d21ea004c01484550bc602fc66c8cc30002351205fc0250b3a047c42b885d2102225c8c98cc7037a190a044c4b3004a0b2c011866719ba340c08280f5058a2c52013c4b300460474253802508ba43d422880130052114c22a84ef09e2178c2f982b30112330c01388a51a89022601281090966008c87a802900264f3c22e80bf023e215c84088050112051666390491971047e01284bb275e124466e40bf8b0e168c05f8683082e0b1a08ec4b3004a0b2c01186690cce1ffc6a68cdd0b7616741628a98821309dc1398cb8817f33241bd8d4680fb01f40f94015a22e009406e80bf059612cc01182c501de117487a93cf0026005400c93d109c6072c88786b9236a463438e8489050218bc330827127ee0b2c2598023058a26ac1bc82a11ac102fe88b914b021212cc22e818b08ba042425980250596037401182c5023e0b2c2598023058a26ac4ef829f0d06047405f82e0823f117425980230cd2199c16589ab059e0b544ce89cd05360f0420f89731ba205547af410981ba04248a584a7096600941658023058a117487a93cf0026041422a84530be6060c08f8145131e17ec4ef4145a79e11740c184b3046e0d7434185cf12a6278428689da823f041401282cb0cc2183407c826112960d7c16a89508213452c084411d804e35741ad8e328213009406e80ef094e0b2c2598023058a117487a93cf08a2004c22a84530be613c42778183056604244ef85fb023a0d0415a898e823b263c165829b1356))))) (q (q (q (ReplayFast.packedGroup 6 0xb1a006d11510d221b490a9021001a0332012c0bb0086087c126826f01fa2e2c24e802481fb42c407e426f9d222e2c749424d8086087c0518467216232dc228810501f24f4c6c28d7f277e207a10fc2bf014503f68b98cfe81871a24695404381fa028c05d821f0086000405180bb01fa087c02190b1049a09bc5c580c284df45cc68f424d9da22e2c76940c3a2e63472021c0c308ce501c021932508a21a14009824d093e1154229824f8be645741ae832b04c109360508451021a1a14319824d277e162412787490e4232fc66484eb0cca2cba127c2a708ce18cc2e182c515d109363908cc48087501c9e980428187028424e8d8b1b2a14542c490b1197245443e487cb108621ec9ee8d8f093e116c99292970026170c22992170185087e26380a283731e6c869879c81a303449ee40fd8176028c346846708a2036ea8c935518f25564086828f227902ce9ee84dd01f2162412740a5a57609342c040a38176028c11f833126fe0f12051c0bb0146029485880b325661ee47be937f04a6454412140b384760e143908280814b028c01880bb014a4dfc05d80a300620294858821e814b0b2c24e823b07960f340aa84dd2162090c02280f9010e18f43dc87bd1efa0f9c810883b00ca033415782b1068e02cc7c940a3817608c405190b101fa07ca051c231014242c41e380db03ea1844156828f0d0e13741f081ef093a44cc432957d100218c41d686a50e12167c0528541026210ac62d80bd06da04a40bd80a2814b0114438886910da1e9c7be902104de02940f4836d02f606e41df40db81f2137408a80db01ed087e8b9828081ef00542f3811481770f7c05d90b101ee087c11f82630e420cf210fc21f22e64f04129421f893a090c12f82a707d604540b5944311d2087a05dd0b101ee02ec349846727860b2c04e843f22e6111a22bcba70f7a40844988648888f119c88e8bfb1d262dfc746849f232d10fe349846727860ee467a40bb81ee42c426f8423022a054c12e80ba857b4f545d3425d89be0af205dd165048501e612e846d0d26111c03c84cd017616fca6143eb82a6184a1c7c0f908621aa2065c03301950af615e811485c7128c011419b82c60454171819a824f013c05090b1024d0cfe1f5833e8147127430882ad03ea269c05142e386421b4436994b28277288c50e838f1435049e9ef803f093a18cc937910118da05b408a82e3054e0ffc162813b024d0b8e12f922b05b9071607a819a82770e1c0dd817d13021cd44d4412785ce011409d40a181420de479b80a11aba013c6c981271b420b8c0e28dc685c70de46ae8da11b261284390943d1985049e0508d931aba013c1718dc7030a0de43468ba1174606ec858932508a2119c6618013005203ec8fd8f750d7a2b7413881271b6d0b8e1bc82bf894231fa0e0c49f08aa2f8400991448143028479b80a1009e42c40e08d5319661a149e990151ab248cc6af41c1838210fc07d868527a64054171802f057d0f7e342846707bd0afe78682be887f32ec34293d3202a32fc21f8cc487bf4d5426684510a9a31e20e0c3df196607046ac849f08c2089494b41c1a7b6357c27593dd108a21440e084d908a3119c21c422580e208921efcfbd07bd112622d911c87bf0f7c9ed82e3005e03ec7869121089236e21efccb908ce137c21c8cbd01ea136410242e385c6363a1b4c45b130509361fa896c820f16c45e840bb8c1a0da42de40a1809e051405081f30176041c1e391510f920f9c8a5907d058d041e34080bb83e6051411880bb078e01148a880fb005e08f48bb40bb846205140f982a703760f840f7863301ea0b143088273132a252c4578f7505360b1c0c2817d08ca0dcc1df89b9017655543118107064e0932050c04f028a42c41e380a1005a452c1638ea90cbe3e62050c145078e08c4022849d055a02843e3880519160c1e26f8114840b052418983df191504ee0508c170f9103f639083c6809f03dc07e93df222e0cc40ce804f070a42c49e08280809f0ad4027843506de175c79c81150476271c17840fd81ee357407e813b1b4208149e08cc2840b501c1bc413b9f7a0de207ec0f71b6e360c6ae83792162330c9e08da1286615b46e38d9309d64f744208847100a1edc83f80fd08ce10e49df8b1681fb081441f40f7827603dc228810901fa3f1c232845681fb3ef40e3845d060e098c022826301f2041447a80fc88a303dc9ef8450840f1a4c23384cd040e431a22cc04f086a02d436d8073041d11467e38451038d115e19e81c72782098a228c3b308d6098c027844ba142112679687ac81fb00fc07e811518da175c01c8073047d111e349943081ef35445c28b89078a119c79b8d790d0a42c465b810508724f0407c84e324c635eca3680f71af9014e233825d0d263e7403c80531269087e133821f06bd010e0218cba82773e7c09d4445907e094a10fc665043d04ee611813a8087010c6ce443faa2e3f7215fcda30e42365200ac015057d01a600a806881830054060443b802a516a219c01520bd10c600a8cae885700545414423802a562220bc0152a59103e00a9532881b0054a484405802a5252201c01520a10ff600a905c87d300545b343e5802a2daa1f1c01517d1045600a811487c300545ce43dd802a370a1ebc0151d7d0f4e00a8ca2879f005464f43cd802a30aa1e5c015185d) (ReplayFast.packedGroup 6 0x6fc022809900424f4c6dd8b7f214237343d784a10b72030c3e880a503d235d20c2c1bf004208847d18f9f01260612110c09904de00041ef8dc8837f0004137809921624f7c663418580c209bc0008f1901f2061204cc00104de42c41ab80f901323e8c1c6822101260266137800101320d44858835709f60f7204cc26f000242c41ab80f901320e34110800104de42c41ab8099071a03e402283a706162b4c1ee409984de00048588357008a0f3c1d3802101323e7c1ee8063042a0af41834063837e018a110c22104290a3615e8f2884bb09bc000825d187e2e2c7a5425d9eb62dfc7a442238bae0e120c9c1990326065c11183c2843b2dfc16442078af20b720d7c57905c1063e26c821e82fb055426e8e8b21cd0426858835e80430004137802107ae04249ef8d868213008413780012162340c13780210002042427d8ec482130084000817d035e0f5c08484a108d2340c07c821d040e0f5a084c1af0042000476383d7031e340c07c8109043b3a8c79b82211d29042601081af00020f5c0be85d724364b0c08491011d2a00e475b813108b1063e0d7802100020f5c0be8fad239a1f1401c8131031e3ada0d7ca2902fb0084137800102fa340c0d78d87005601141eb821d1d6e549c848421d804209bc00081af06d20f5a0d7c001004209bc02983d682fb0004010826f280e0f5a0b0c0810a4a121a073c2ff04390086146826f004242c49ef80e680430084137828d013205c40b7872d2162041407a80e702fa128428f8983240206bc21b88c9090e0584931417d851a09bc858800101ea04140be40e780020c6c915835680434404146826f00020974073940704de0a3400083dd04ba03d4018802109b6478a146c28d007e369c13782a7216203d49ef800106a204541ab802d2242047e2d084dd0296047a153d21b051b0a9c15f8001216209bc14683dd06ae13ec1a8428d854e4f6c00090b104de03d408283dd06ae01140a3894302ca0a3408a42a7a16209bc02982a6804b009477b42a780020f741ab93c506b50a3613e95f284df283c01141b1a0ee16c425087110f061e342bd911d08b640220c2cd4504423bd20bec099036225140be81851d0d09760a381331ae90936019808c84430114016823d08260192107c5c712b208162ca85a106e9058616f844905d1049e2ca85ad06d5047e3d787b312121f444868541018a033c846870b0e1a0bf2010c31b23ba0b4a000d0b10002008408f826327be00841104103a9ba506c062402180420afc01080010c66014e342846718fe114424f8c7907be133435185c90f12061a010c0210002026408182a70c6642c408280f500a5040e010811f01c742c412f4053858a252a010d4990041009615e820e80430084029932f004901e62d685a106ed014e0818021004a01e402980e30d2616840a7849d0c220ab499284510052136493e88670f7e09c440583590c61038e68780330aea23f413d817b02fa06143d38ced1a861f04992852b011a005c0714103804242c4081407980420584019812700f2009426f9561028e56820b0c12700f21a4c0108025093a0ab4233911d028e34440c292211729049e01090b104ba090a081c3b9048502ee08a840f25f1009601290e90041009601080830132009479b80012162098a038c3210da64caa010c11f0041013e4af895309862562010c0211e6e008485885d7078d0086010804f00a63e8c0388001196e32e45a585a109ba03d40a5868d264a11442338013040a32f4147957d2ab218c4267870908a6150465f92311d51014e0008052809f008400090b104860f1c13180f50b42137402782050229013e131816102060b9a010c0010132013c05081270042014c687803f1f8603d41468d2920860812010d0b1050100060dd809905620004049826e8003026400081bb27be0932000c02101260002051c1e905e5000600080ba80430b8c00081bb0132008405140d1a092096a010c021007e059c08a830f222e4f0412980d105650c3e12d872106810b8e00090b105c600841e3835f04be0a9c18791cb02b63fcc173430fa162090c12f8611115e445c16640018376026418785d700010c3e0dd80991f460932171c1bb0132013c158c083000104a6810821e817b16fc2624021898e09bc1b7802127820084153826f013242c408a82cb0376020c02785330c6613740ab82b105ce0664295815b0252472c16280bd048629a418984e50da62992158c35502290086137836f022a42c413782e3008a02640dd8083009e13741878347033214ac0ad81292392472c0588021056209c43eb87a708890d1e7d182dc861f0b8c0f487d50f664284171cfa304bd0ac60ab821e855f07a4188426f8376088604c80008247090409140fd850a03f210fc02d24bd00f62d0803c8383116c0e040558abe015210ec2e3246d0836194820c830318fc01141398cf2008a07fc673004503f601880fe8087134c09c400180023cdc012401f843a433411040018086009400f90b101fa09bc000825e81fb12741c790b104be0fa41f28281043e42d41518b530302045200fc043004a010407e801f21ea0b340378045214e0ad2137d1712565087e8a582cc81fb0094020863308860c3a021c0251e6e010a052c1990a560292021c025008602ee0f990b127820f1a021c041003e0f1c02290f50896)) (q (ReplayFast.packedGroup 6 0x1f5481087d91ef61efc436810b1476377c29f82a906da09ec38483fb07a20c5c164402182aa55bc01b817b1ec22214017835706be0b3426e8611004100be017835b1dfa0b4a017c43b005e028c16887d9021500de01b835705ce0d7c88a86110932438a01bc43b006e00bc199831a806f10ec051811305e500be0158042802b55bc08a8015005e4d040228037078e0b1c0598372808b458c87782b7003a048a01bd56f04fa00dcaeb835e806f00ac04687c10f4e575c1ad8195014e51e412d402f802a0454ab78177005e0f1c04583be805f55bc0179163034206ac14e8923008a161c2dd802b04fa29fc177870d02f900be017888504fa00dcaeb835a806f09f40a195d705e500beab7933d25420a74022802b005e00da022c0bf05cd00be015802f0087137407c800c806f29fc18d402f94fe0bca013c02703d50096165809d0d0e51e417a82f903ee07fc12d400b84fa09e411840038006002c0179229050200b41c2833101f600bc1a8803f006e045414c808f1b4e04c417880b5004a09cc11d902d09b23cf43ea87b31f32445c15a402586a20a84012823b081a445c11e8807056a0f9c83f4037805a0e1407d814900d20a84308911726560ad426c8f9900861eba017d0b1066203d4082820f00ce037a005c0030015008621a8478801742c4017833d029613742d0802104be00b4005803f1b4e0b7428c820880170cf40f9814f0b42097c07d927f0f7a1efc1f3890d1f32002a017d0b1004200bc082803701ea029463a84af07ba037c15081a904aa01144a540a5806e03d4082820e805f42c401740998c260b22017c037029e020c08280f5005e083c0b88067895e261a022ca9d297900de0108037078a0a6401f91531b4e098c01c81e90faa1ecc88b926b076500de13b90e72bae1ee41b18f7b055642c41318a211ec20eca019c27712910086019802103e648a4010833d01ea00cc0f9811504be00b488b82b3023e3e62010d0b1006e168408a83ff020a03d403381510042011414b902d09b22ac4384886a80cf173c05540458b4204540a883ff03a61fbc1f387ed0fa2008499584d91a4e0314121403789ba00cc1e28c0b07260f5c03f8045006e0e9445e91cd06c6171c09085890766169c4f14045822a09d40ab84dd04c603e401691170766012c85087af0c220a840214033822a020c0bc8405216200be082894301ea03e4131400ba0560aca001c003001600bc1b78378805f42c4140838506a203e4015802f056a012c5bf806706ea1ebc84088050c220a8413b826b12160db41c5402f805e452c11d402f8e06184c3308665026203ac1bb90f50e4a18a400b84810741006e5bf83728017000c005801b06de42c41e38295008207bc1f0802f02ba452c1638b7f06e614ac0c9402f877e07a43ea87b321ea428402582c680370dbc0f990b1078e0f74118823d01f236ac824400ba162002c1ab80f909ba0554007d0ed2565002e001800f052a002c071802b01f213740aa800d0682068401782dd02ba0f0ca0a82370162006a017c10f040d002e14a902d008213640aa80310c220a8413b90e70f821ef43d3902104d2002c0f888b8801f000c007825301c600cc07c84dd02aa00bc16e827b001a439c1a087c117d61e9caf8402f83d21f543df8ed8801f000c858800f18e6090a007c27711da1f043de87a72042412400792a7055e0c0c12d4003822a42c4017809300060f741bc83c703e6005407c84dd005a1844150827522960b1c0258b5b00871f444028f310199000e04981152162000c1c28281050600540214003822a42c40ac800306ae0e34141804391da1ef41f39021205a13649eb4003822a0564858804504be0a0c26e8031011a575c3e087bd06be204c3d39021034240b4150800307323e84173836d001614ac069812f071242240214045a05a1364015815901f209f4876808c80070a847f1800314fd00be08a90b1005e0d5c1c68351042a01141ee93f10636022e05a910d03d1011611e8bd30f821ef43fe902109ba03f2017c115008a02640458115216200bc1bc838505020ad49f8823d009603b4178402f81160454858802f078e097c9f8835505cd00be08a802f017a4fc405282e105ba012c07c823d1006412205ec1f3058e08f407c84dd20fe40dc07b40a5abca0c14403408b822a022c04cc23b0462094c9f883550621022e08a90b101160f1c9f8933d05ce4dac084408b8956016c08a808b267a0a2401f822e811707d413c802f03e608f4824831327dd011608a90b10116011404c838505020ad411e90490ae2423a04ccbd30f821e9c82480e322fa0aca045c27d216208ec129824302b200ac04587c10f7a1e9c8108fa101f241ba022c083022a01141c280150c250116255805b04fa18445e987c1018e1e9c824911b05ba0a748c7401f81ba007a012c02d205a1364066801b0fae08dc3d3920d1181003e13b802b093214548cd9193001e1632010c11502f20ffc4b8903d12850006052809904de008400080db008a030c3428467030a009412e85b92225009679b84670d0a02f488e8c790e5a06fc5bf8024837f0a3477340db813209bc0108001018642c469080db030b4c940098f3708ce1a1422890b1093e2b5422a8453017a16e412740db9a6e0e7c05240c381320084346845108ce0f7c06d40a581324f7c0c2800104de) (q (ReplayFast.packedGroup 6 0x31e02081f703f646d43ed8bdf04b501068588040806f00dc1a040418146007c08a80c712ce028c00f81150e5a031ca0b82e70082097c1e3813500460d5c309902d0485031e00f81150082031c05180dd00fe0f941f480cf1ef20d7a067c0c70146097c01183570e5a037403f855f019e090c149829515620f1c13383b504ee50ea067c0a304be008c1ab83e507d203145548266818f028c12f802306ae1cb406e847d095e31e4123835f048602ee34180ce8083007c08a84df0145009e19f94e2803f42c406e807f0176090c1f283e90146460405d90b10486010405190b501ba01fc1f283e9070e06ec0638027095640b4151828b003d031e85880a30176090c1f280dd07d2097c816830b24c60f1c095814d018e0d7a0c8d485055104de13e827503e502ee05190b1017504ae03f8bdc817703740dd8023026e14940c880270956058407a8a7b078e02ec120835e8177183c01ac27903ea00d41c381bb01761f043de87bf0f4e4084486826d2b2a0d0c1b680b102f623c40954191826e097c13f8201070e06ec07a810503360c4c14d95e8826f008c1ab82e7026e064412f827f120d064606e80230376009c25582e700fe0e1c219891104f2082c0c883c68417008c1ab95e50f4e1f0413c81370499033e062826680d714cc0004009850a0922003c313029200d413f823d01e6001c067820b0faa0024035400781e61fec3fe87d50f6a56540038212801f509c08a40018002003a006c001001909a6000831484bb000420b42598002354212bc0011bc9093e0008cdc847700041c8422f8002382a111c00119a108860008e24841f000470d42098002378a103c0011bad08160008cca83ff000418e41fd80022ee20f8c0011c2d07ae0008d5883d3000466a41cb800238820e3c00119b106fe0008cd2837b00045a741b58002333a0d7c001199906760008d6083270004659418b8002358a0c4c0011aa906160008e34830700046af417d800238da0bcc0011c1d05de0008e3a82e300046f94167800238ca0aec0010395056e0008df082af00040e341558002388a0a8c0010379053e0008cda828b0004718413f800238e209ec0010369048e0008d5282430004700411f800237f208cc00119bd044e000819c821b00045e2410b80022d32081c001179d03f60008bcc81ef00040c540ed8002062206ec0010305036e000814481a7000409f40cd800204f2063c2830601031624c86650645030e06180eb0789030e09980eb077d02fe05f89e50a0e255205fc50109fe258205ec45f245d02460008533012102ce26e83c881570ffc0b78970814f1ccc24c859b0e1d029618d80b705c1028e00080918046003a045d0b10115023e12b8f6e8117000466c828100f3129463f407195da52fa034c66508022b9a02ec66529550126147868d286e40043468880808b498ca36403781a20d6a007c00f1f46003200ac7090b3e09ec0be400f800606740068037002a071c01f813d1b4e04540078093036900de001800d033a005401f813d1f6a071c0ce811502e6003c8e581b4802b072c00a831d02b600fc0e58167239604540da807108620b140ab831314c9005609e80b5007e059c7f18114801f1684081400d800606740a2815509ba42c40c180f9001d000e00182cb2ade00341a88281002a00dc15a8435016e012c9f8822305e208ec039836f022900de048801586a20de400a8037056a02dc0ca956f050201141ba93dd10822014a3c823b04f6029a01bc2f1016a55bc14082b5009602dc21a9479047601cc47081150f5e1a1c20d828f2a9e41fa017c51b03fa4f7200ac3792ade0a0402d80f9002a4d04082802f022a012414783310b8e081450f827b050e08ea017c3792ade0a049a08331028e016c13e934d0f7e51447b0890d06ea05ec5ca4015aade0a041bc82f101d603e4255807f002a05c40828331005e045443285cf00f2284a017c38706e224445054015816a55bc140933d1ec24a841ba817b053a47dc3f187df0f4e408410f84d9205a08ec13d840c801b000c7d18003002a0034021802722de0092006c02f002a016c00683c501ea168426e814b00d200dc024c259056e012201bc3dd2ade04142e38373149604347b0928f14a61ccc1d6868b0e4a1072006c4ab00b600bcab78037029e03d402e835709ba00c4006944f06bd01a6ab7810500b605e45098a110b8e04340d4825921d6271202ec03701ea053c2d084ab00b649fc3df890d00b9012602488650b9d012603f84ab03ce253c432874a806f12ac02d802f002a55bc1eb8263005613740aa80f9001a513c1b1402f802a00bc0128027006e010e1ee80b7058d009eab78026806f00ac93f87bd24f606ba017c01517e655bc01783c5078e03d41df85a109ba00b41e4402faade00bc13182e709ba03d401885a1079100be01785a124fe03ec3df890d205500be2bc8038804f0d5c05b82cc804b0f5c05b83b280430d8c1ad908705a1005600a841b004206540ae8045004d008600a828f083655bc01083c7077e10ac0168519016a07a43e78f7b1f2e04640bd8f61058e10d402593dd0f3e07d40124021851e106c165809d2ade00848b181ab056e00bc1f28048805f458c15b81a1188e06ac99e84af051e106c165809d005e0e9c024402f82aa0a3c20d82cb013a00bc1f18048805f137428c81e90f9e) (ReplayFast.packedGroup 6 0x45415c815306261c8c7fc95e3017a02e602a87330aa229e2056c053008201b4026810904de0d5c05180690d0e137c08a936b05ce027ea418a5507e255e204dc16124c61102040c07f0981014e0248a0f057e014a03ec051034e0fc4056407784be01e41114069a1620372026c4c70122039403b804d007a01f4034404d810201dc02680e500fa0a94066408180ee147c02680e51486510c0af807d03fe048c018811480fb1354026c04d00ef03942638112809b03940268f9f007901a6072823b01ee024c03e815c809b0384a218069036e12842da8fb101ca013403b809b0612079c0bb8179041e09dc104874b06e20fbc040409b809a510c072809b013e083a04dc0e10b6a03942508fb1288601a40db804d00ee04e404d409f8b6a04e204dc27d02ee05e4104840106e2249c48a83ef17aa0eec17692a280ef0134070944300d206dc25085b51f62039405c81a300ee027c04d820e813f03fc073409b82ee05e410484010c020dc40eb892680ef0134070944300d206dc25085b51f62147c072830902ee05e4107827704120dc40a08081020e1afc43b406989420b0402883f301710136a2180e1094216d47d880e50c660b1403b81e7009a01a416080ef033202e2026c4a10a3e01dc24394430b6a3ec4072804d1a5e199413b82a101361a1455f409b821a147c25088e30c46189404f4069836e038425085b51f620394034809b04ad01a613e81b701c2128428f85b51f62039431982c500ee121c03483710282020408395350c4a297a083c4a10a3e075c95180b907de191a040c51f0b6a0384250808115962b243bd8773159a1884567408181c2128428f84870c4634aa034c27d0942147c24386330b6a3ec407282070542100404080690c462af2040c4a10a3e121c2da80810c42326c312878b15b1020607281fd0a3e16d425088e324c6480203bd443094216d47d8851f01ca0204085811904fa04fc08882070cca0a84200811d123a244c48d862700ee041c48f83bd072a245a088c27d1f620dc408e89151256050c49381110c4e4a8a0a1c77b0ee624b4313892e827f070c40c80b8823b0a8420089191fbe246a08cc04d0cca0a84342891c8217020412b8d2f013700c404d40e18216510c08a80e501ee08ec07081ff0062046406640e18b6a0204070850b24c6047208cc0e528860454065c371016a09f485880dd01ee08ec03180f9027a281489f80ca8217048c072c10b01ca0722085d33d0216000408c883901ca042c25781ab21e200e208cc10b155a0002072c0e5013a0b2c197810b034212bc54e878e81cb16ec0d084af021604fc000811929d64cf40f680e5249904fe2dd868f11a1046609f811921dd04fe2dd81a1248e042c34a8000823316ec0d0857f0e86042c9cf9162821728fc08581c90145042e877805700b6068421289050b76493a063c36b00f204fa05ed0b104cd02860bf80bc809301e402482bf029d00c6018832c8093157c0508079009211ec251849f049e07a406381c70b7e057ca17850b14863fe49df84eb2aee0462063c079018e012423e810a809301e405080490a4a12040e380c70217575c1388fa6809301e40de810b0142020424386170092050c0e395d7018d050e2df82168093031c13b827d044606fc0cb8048814301e410280a1037e031c0a981430446146c01888d902d21ee20a1c0c70d1a3cec0f4849302c6071c0c18143049d060e06391550cfa06d410c811882c71a340de93b500f6093c9b581b48143028404e816300f2088c0de81c70d1a011410d416380f2031c102858904c9028603c8a0f000e00f407580a1000e00f4309824e829309541fa894e8237076488340d98b26224a067c1ad2911031e06d8192812b12940d4825513160364056406d84c601e40d740398e9606b40c1401f80c20412003c0db27be008c0008f9f02c6001c04a81490c4e2f7c5f1806c800f4f7c01180011f3e3e8c01f9101265615242a9854f000e0a5c185879307c60dec1c988e3089e0e5a003c03f070e4f7c011800103be4cac27184e109b2036c7cf8fa30072007c0308105019e031c08d800680734f7c01180012656058c16f80db1f3e00fc1eb823f072600e4931936b17be0d8a0b1d0b1007e0e1c9ef80230002058c88081b3052e077c99584e309c2154c26c80db1f3e3e8c08281eb03f6007c06780c703ee001e003838c83f70e4c59041f781b64f7c011800102c64cac0d98297007e3e7c082838703be138c27084d9019e031c08dc11b003d07ae17b81fb07d2302c08d83ce83674f7c01180012656484c8804163a7be008c90d800082934f7c011800102c64cacad38f9f007e498c0a48392833b12aca428992807f00fc7da93df0229066e25781e683170cf412f8341240e0aca0c4d28f0ea2060e1fc80ac82db016c11a407580ea015c0d9880e82d33dec7fb40db81b64f7c091c02302b900be1b8802e81b74f7c035c63300d6024e0899101012604f485880dd02c605a40b681ff02ae046c08a40a19e6e06d201ec0db1e6e00f48588192807b07dc0c1820b033a028428a80db08ce066c0f584eb0246012ca3381d1108a211c0c588510f6e062401e82588313036ca8c8c7b0311082e50780da83ef0afc06d41f58fe23e620cdd3d301b505260208061020a05248e840cf80820c440798313000e09e450c829105b9)))) (q (q (ReplayFast.packedGroup 6 0x2e00482cb00c6027400580010cfe0aec17d84b100fe4364862808b034e3d92005c0190012018c04780570a4a022400e82cb013a55bc018810501221a2c024800b00fa153c0ce8045183a008408a81c50439002e02b8063000e1a2ca138049022a002c00485250e46156c0988063284e015c3458049000e023c044803507ba02dc9e782c6806b002403181152ade024407a8089011e015c2c38525003a00c4015890b0f7a1efc1f3890d1f32073c0bd809300420b2401a861105a5024e7b08008812300242928089011e018c012800909560e4c038c2cb0259015e0048089003a018cab78105011e02442558057001255bc08280910956016c1fb820d25425214165809d00e10246004956f0062009401080fb0b2a2562047c063004501c620a869100e102260048063032a109c862800302be0222045c00900b2551a03fc00906560cdc0d280ae80fb00240c880b70b060e9a03bc191016e0e9a038c1b92a42418202bc00900ae0694054406da2562102033c067220200f4026817318ea019a034c95f12a20b6c4a34067809a01b403480f900cd01b6a03810480d3013401e80de80cf501c01840639886002202fc2d905b61ec4485403da3ae00a600e806700110076004803d003a000c25781a921910076004803d0052015c00e84af0a5606a447280c9009a033c04a86931eca0ec201ec00904aa220c09280092bda05940d4852b025e12bc03e4029a8a2002200cc07f001342c4004400f83ea4ca2004c00f00520022007c019001e017c07e8103028a022c06d806101f200f45bf81cb08b63cdc08f845703e2116c24f8685279e4c9400981c108a617cc1ae915d099e0cacabe826080bf00a4858805e8053283c007401987be003e06d803d001e42c4014400f8122044c034815100320574036800f011e034c399806301f201dc2c9806b058201c2035c9f512ca153426481e501a9018e0368091022603dc11d90b100c604f403480f9003205740a8808f01a61ccc007806d00d600f4048811304f6024c20d816b051e1cb41ec83d5063e2892049c13d02a2023c069859300d203e400784d900da00640ae806b007a02440898115183a054c189864926d61f5c0ff87a702be0eac5048a7306da076ca5f408f8122044c036801902ba01ac01e87230b8250bc0ff808f0196219408a408f8122044c391806d0b8250bc03bc01902ba01ac06681ff016a00f4075800f09b20544034821f16fe1f5407687bf0696452c09e400f8122044c036801902ba0544816813d001e1574285811526d607fa007c00f205a04f40478091022601b400c815d02a21704069873300ee0a3c08a831326d607fc292815f0ab6102c7fc8a7880ef00640ae81510122044c03685c101a61ccc007806901f2024c0568076801f00640ae806b007a0244089825d02a6003a056c5c102d607840f18551022a2894160813a80ef298c47c8076812700640ae902d027a01ac13d803c811f023c066801902ba01ac13b803c811f00640ae806b007a054403488ed0f723e5c9ee93cf01d901de1da8ff9149d01b6034801902ba01ac01e8091022642c40ab8077022a01b40ff8165061901b6087806c80ef00640ae815100d600f403b81ff02ae0534034802b0c2247e48a140778122044c292815700320574035803d029a42c40a8806901e604142ca894312b2153c816813d0c2200d2036c01902ba01ac0ab8069007a00ac0a8851d03fd00660a88091022601a400c8b7f01d9013e2d080b2802b2c343778de08013005402f8009012600f4014c031005601340ab80fb020a206c3de83e71f3203b422e89528013013c02f8031142e0b2c04e84a1009a1a4c081815b01b64c942288f3708ce00f413480130052136408f81470012242c0f887bd2afa0f9c2678f9908a6072a027c4a1009a017c00a80310d0a3c5480a84cb030a08bc0ad85870cca101c07d804f20964c646704047808e102202fc06d01b6017a036c06d01b600f48be803080db01b403b82bf01d901de29993d3000101b60a893d302a9017e5c5803c802b005406d803c802b00540b383df02b9005602f817902ba00c400a820f02b201dc0b880fb08ce01b203bc15d0d1a00ac026817d1e7614542c48221086a124c9ee834f1081005602f8179051e05743468f3710ca18c4090801502ed017e03b8171011e05f4018805f1716059a02fc17d02ba16fc342805e80ef023c0be803102ba00ac9038076811f00c40ae804d094205c407d808f0f66243478a8147265205da047c04d02e200ac0ae8f9900ef4f4c110406d9e6e115c090405f8c9e2dfc110405388ce4f0a024c0f100bd00c6018806d00a60102018c007011e012405183c700460d5c08a80bb0b821c8ca1782e7015a00c403b40bb809202f4024802306ae013408487330932023c08a8007078e028c034827d015a01dc33280e91122201455292a72bbe0b9a056c049014602b40378242811f023c026804906bd023e02480ad0146090c396816b052a023ca258a42811f02b4121802306ae01a405e8733011e51e412f408f859602b41218295009a008c051816b07aa02f43968357000e0f1c034808f0f26512caa48559054209dc5608aa729c6077454e40ad815a01dc029804100da0134084826f06ae0fa41f28007078e028c05d804d02120374396816b0c52498c5b640dd8402) (q (ReplayFast.packedGroup 6 0x19202cc0231ed217dc02c808a80db008c02a85ff00ea17dc03683350e9600643a74075889a008c032406d800e008c00085e31ed217dc056806d161a02142a88229081e017608a800108020f74033805d06e501b608a83ad017a563414f834902a6125403640558dc2178c35986b50c3217b42f5939301a622dc1388075110a001c08a8055075a02f403c829e80ab17ac30c80d30dc21acc35a85ed0c524e4c1388075000e045444285e3006201541b982d100f3054c036c06d2691015600380550a9a40b402d4073808206ec00f905a80cf00f40268067001a00041e28115080602aa033c04d00fe013405b807300ce045420180f902de250a033c04d00ce05bc02680630b66147c0648bd080cf01e402680b700ce01cc0ba906906fd019e026806700f901e6026807900ff003403ec041078901e603c804d02ea41a4000800d078a045407c8a0c80f3013400f407386c21c62030c329064e01ca022c061008900c6235803080ef1194018403b807600c2035c75300d501c604c8000807303440004035812a00d2017c02f0071019601280da809f09dc0004049805e23fa023c01d26a9010e026810880030034051800d000201dc0268079019601f404e803516fe012201ac025232d00060068041005a03cc01a80890296000426e804f00e2475c03c911521ae21b2000c00d000200d60068023001a01040dd8061006a00b4067845d013d00d6003800d005e01f404e80cd001a010401a803d00e202d4099807f0106206c3dc8f7b00860124049817b008d010e3de902107ce1ee4006804101e600b421a804b00ca080c8168042808f04d407d802b010e1efc48681cf0b5a07343de9021016a51047ed83db022e0d14023917a80eb007434284cb014e18a2004d0b1006201341b983dd03a20eb2001c00300ea002206ec1890011036e001816d001103660a48008807300e40044037800600da013c003004d0206040800881ab000c09b40d38256002200cc01903360022067c0030315033600c8f788197000c07140c9800606c2060c019076902ee00182b88173000c06040b780061c42059c0031ae102be001901a815b000c61940a987da0022053c01927d1029663180088143520c004409f800653f40044095a90a0022048c1010011023e0018e6a81173eec004405980b20022044c0030709020e001838080ff000c1be407d80060dea03dc019090d01e6001834080ef000c19e407380060b0a038c00305b901be001842880c7000c217405b80060a6a024c0030565011600182608087000c1294035800607ca017c4af001100962558008803b12940044015a2ba291a006c0790011002e0018631057200d41e08b0c800700246218009030200041838019001255bc006804d020a060402484af00020b2c04e8f790256147c0018083001600c41c3840304fa05bc2ad80f90c4a281a006c0090302000400a872d022a1c8c7fc868700b60034001800b2bc603ac00e831b06220bbc18980b8803b002400e84ab001a146c01280090302000400a872300b60034ab78031042a0b240e88250804b002400e84ab0302000400a872d022a0034ab7803126d60b4c21a8232803b006400480030016060400080150e5a04540758687003a108c012800d05960274ab78031090e08343078625293e51ec1fd8191005e0f8a00ac009004a0074343818100020b2c04e804318f218c4022926106721b741d482eb002901160048c790c52498c5b6855502361102021c009003a06041528000804b1a1c240862900121a1c0c08001090251b408a800b003a148c1c1800d00061c8c2a185470a96560c02a82ef07fa0504284401d8d0e007424080250c51007600c8009001a0604021848709560072021c0090302012400082cb013a00949318042804b0024343800d03020004005872d0e4604542e680550049010e00481810d0e00045b680090302000400180830016137c0b7402585de010c19d401d803a00240c0804500490036006805b801206040378000801b0024ab780310006002c075805b00560034046405b8f821e9c004868703020d6c1cb800b05e6000426f807b022a579412d404583aa000a021c009000655bc018818d069900d60fc89031a2e2a5a001c06300050076004800b0149000e004802300061a1c004804508fa55bc0188007006a0b1c025843500160efc00e804d06e6146ca36811500860eb4826828b00e608c2022c009000e00d4163800b077e007402683730a36008cab7803100860eb4213957503121cfc010404386e6008c0e883dc806b002400582cb000e0efc00e804d06e6146c01183dd013a12ac02d88e7033e108430880212aea0eb439980d900120b2c003801d013a239c2108023009a12ac02d819f004255d41d683730cc2089402a402180321d4437f83b6803b006400482cb000e008c04e801d00420eb401a80a30a3e06749264035800e0dcc1e2800b077e030c05040218046001c1e2800b077e0f7401080a706e5008600480230596001c00e84ab03de02741228000803b010c004400d84f6096a005c0090596018c04e800b27e208e400680090d0e027c005c6870012023c01a804500c6002c00e85cd00aa0082022c0090016018c022834880af165419d4035801200d403184ab011e01242928070809301dc0044045816e0a7a01ac0630145) (ReplayFast.packedGroup 5 0x94200ac003070e00fc0118013001600740008277002a0f5c0208407028e03cc48587bf121a074c0e685870b3605ec1ad8049003200ba00ac00100060e1c01f80230026002c00e82770cca00540108040802b002c00a402180020a8401187031362268c030808f052a1c6404b823e803b00041d683dd078a01f433282a101e626c44af8061011e1c62005c003003a1064011804d002620cc1c3803f0e5a2d5c0108027004a2274318800b075e0284075402780020eb41b983dd018a08c200ec021004a008400e801300061cb458684e109c618a436e889d064a46d2012c0030e5a004c1d483d316410086001816b0e5a2db200ec003009a004c011872d18f20302009c003002605ac47440138026008c001839d002a0004020807301f6007c034895f05aa252c030822b0089005600a80028027000c20f8013002b00541ce823e802b008c1eb80030002302c1c98387007e0f14396861301862c84a1340138006107c1c3803f008210443a9802300021cb429980fb003e258c4af8697117622d44568c61002a543c06189430782252416782d7002500563c8878712c225941a987590027251c057894a8007001c001801320f202ea009c0070006004c31486dd0c0a02ec21691368007009400180230e46004c3bf80610e46004c3bf836701ae0002001cb490e46150c2a68551002a000c697801d00a602040318625002655043bf90970735007606380bd16fe4f3c14f4003802a150c05285510e521c8c010801d00a6020400986dd0efe0ca4193805118b6000a010c71d0e46150c05280150e9215442a68007022a0354816805b004200963c580128043000408a840100ba054c53040158aa21c8c02685b101a6018c05c8007022a189406a8067081e2982009c013008e008c009801501a6186404f8186802b004c00a803b08790056009860d000e004c83c84390176181c2a6822d008a0cac1b28014802701540068023000e04540098021009a00c4003800108ba182411b80250506054c108402586e6089c1634021806202e4031800113a600841ee86650759008605c806313a60454000840f0506242c4b887bf02de243401089cf01b20e8c02b80c6804300042c3855104960c6419d4013801a045400380230002015401085c10b6600c400f80f912ba257c013840f00be250c4a8854f002602dc05f802509f2255a013c00107ba0f1431c83ff00e61e1c4b24013801a00842d985c1000e15140b7807b0c361c8c01180dd0f2e02cc01380a9011601bc009832501350086391800d000e008c172879500b20084026803d20c901663918c7880ab003402a802300da297423e8059089a))) (q (ReplayFast.packedGroup 3 0x1102009c0030d0a001c004802b01d600641708013016a023400a87bd09b204a200cc007001203ac001868500962dfc85082f30f5e02d43e8818f002b001c004800301fe40b4015804f011a1f043dc87a71f2e00dc9ee807105a5004e000800704ee0022007c03b006210f2004c00f000603fc3428009058e01dc04f4009801e000c3428683017a01f402180ff07ba1ccc026800909d6146c1df809101421e048ac89ea801f000c342800b058e00b434183ad01fe000407c8013009a00a41e280c3001d004e00d82c68017000c16f8034800700340018387007e1cb400080230026002c00e801506760d240a3861316ae) (q (ReplayFast.packedGroup 2 0x256409383630b260cea000c00f000e00240008005003e000c07c80d30c4600ca002c00301fe1a1400780070012013401580f90016004c04880170162005421a804b16fe42841ad87af0fa22014008843d0882180c26c80050071005600180ff009a02848ac8091002e1a0c34282d105a60a7c399859300d6) (ReplayFast.packedGroup 0 0x200340514001801a003c002801f000603e434180010b9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36052 : (runProg 6 (evenMask 217) (s36052,get4 s36052 0) p36052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h54 h72 h74 h85 h98 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u118 (R u101 (R u98 Z1937 98) 101) 118)
  have u114 := (R u118 (R u116 (R u98 Z2579 98) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s36052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4901 u8 8) u72 72),Z883,Z883⟩,⟨Z1621,Z6306,Z1621,Z1621⟩,⟨(R u116 Z2690 116),Z7093,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3763,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1107,Z5135,Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z6530,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2895,Z7383,Z2895,Z2895⟩⟩,⟨⟨Z608,Z4194,Z608,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5732 u114 114),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2227 44),Z6788,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3143 121),Z7638,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z729,(R (R Z4770 u8 8) u72 72),Z729,Z729⟩,⟨Z1496,Z6040,Z1496,Z1496⟩,⟨Z2432,Z6938,Z2432,Z2432⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z934 u114 114),Z4962,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1649,Z6354,Z1649,Z1649⟩,⟨(R u118 Z2781 118),Z7139,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3830,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1152 21),Z5192,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1986 101),Z6624,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2931 121),Z7429,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z4422,Z645,Z645⟩,⟨(R Z1358 u74 74),Z5795,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2307 101),Z6827,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3196,Z7687,Z3196,Z3196⟩⟩,⟨⟨Z759,(R (R (R Z4807 u8 8) u72 72) u114 114),Z759,Z759⟩,⟨Z1514,Z6078,Z1514,Z1514⟩,⟨(R u44 Z2448 44),Z6976,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3644,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1011 u52 52),Z5005,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z6396,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,⟨Z2819,Z7296,Z2819,Z2819⟩⟩,⟨⟨(R u10 Z460 10),Z3881,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1195 u85 85),Z5430,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2042,Z6723,Z2042,Z2042⟩,⟨(R u57 Z2951 57),Z7467,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,Z4722,Z679,Z679⟩,⟨(R u91 Z1393 91),Z5870,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),Z6862,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3245,Z7771,Z3245,Z3245⟩⟩,⟨⟨Z781,(R (R Z4836 u8 8) u72 72),Z781,Z781⟩,⟨Z1540,Z6122,Z1540,Z1540⟩,⟨Z2477,Z7011,Z2477,Z2477⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3726,Z141,Z141⟩,⟨Z1036,Z5091,Z1036,Z1036⟩,⟨(R u116 Z1850 116),Z6489,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2859,Z7337,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4014 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5506,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2148 98),Z6764,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7531,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z705,(R (R Z4748 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1426 91),Z5994,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6899,Z2389,Z2389⟩,Z3271⟩,⟨⟨Z816,(R (R (R Z4865 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨(R u27 Z1560 27),Z6250,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2567 u34 34) u52 52) u54 54),Z7063,(R (R (R Z2567 u34 34) u52 52) u54 54),(R (R (R Z2567 u34 34) u52 52) u54 54)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3522,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z901,Z4908,Z901,Z901⟩,⟨Z1628,Z6316,Z1628,Z1628⟩,⟨(R u116 (R Z2695 u114 114) 116),Z7110,(R u116 (R Z2695 u114 114) 116),(R u116 (R Z2695 u114 114) 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3786,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1133,Z5144,Z1133,Z1133⟩,⟨Z1958,Z6577,Z1958,Z1958⟩,⟨(R u118 Z2899 118),Z7399,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4226,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z6795,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩,⟨⟨Z738,(R (R Z4785 u8 8) u72 72),Z738,Z738⟩,⟨Z1501,Z6044,Z1501,Z1501⟩,⟨(R u44 Z2436 44),Z6945,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3302⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨(R u27 Z954 27),Z4968,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1653,Z6368,Z1653,Z1653⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z7146,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R Z348 u72 72),Z3854,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1160 21),Z5288,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1996 101),Z6666,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2935 121),Z7436,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z666,(R Z4475 u36 36),Z666,Z666⟩,⟨(R u91 Z1380 91),Z5820,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6833,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u118 Z3201 118),Z7703,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z765,(R (R Z4815 u8 8) u72 72),Z765,Z765⟩,⟨Z1524,Z6083,Z1524,Z1524⟩,⟨(R u44 Z2452 44),Z6983,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1019 116),(R Z5018 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1788 u36 36),Z6451,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2840,Z7305,Z2840,Z2840⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z3974 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1200 u85 85),Z5443,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2060 u72 72) u102 102),Z6730,(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨(R u121 Z2973 121),Z7482,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4736 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1398 27),Z5954,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2362,Z6876,Z2362,Z2362⟩,⟨Z3258,Z7785,Z3258,Z3258⟩⟩,⟨⟨Z789,(R (R Z4845 u8 8) u72 72),Z789,Z789⟩,⟨Z1544,Z6138,Z1544,Z1544⟩,⟨(R Z2484 u108 108),Z7025,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3742,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5106,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u98 Z1857 98),Z6498,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2879,Z7344,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4034 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,(R Z5544 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2172 44),Z6770,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z3074 u52 52),Z7538,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z712,(R (R Z4752 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1430 91),Z5999,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2411,Z6920,Z2411,Z2411⟩,Z3275⟩,⟨⟨Z826,(R (R Z4879 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1580 91),Z6264,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2616 u52 52),Z7070,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z908,Z4912,Z908,Z908⟩,⟨Z1636,Z6328,Z1636,Z1636⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7117,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3820,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u118 Z1137 118),Z5175,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1962 37),Z6594,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u116 Z2903 116),Z7405,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z621,Z4266,Z621,Z621⟩,⟨(R u10 Z1321 10),Z5750,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6801,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3180 u54 54),Z7662,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z750,(R (R Z4792 u8 8) u72 72),Z750,Z750⟩,⟨Z1505,Z6055,Z1505,Z1505⟩,⟨(R u44 Z2440 44),Z6951,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3309⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3603,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z977 91),Z4982,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1657,Z6372,Z1657,Z1657⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z7158,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1168,Z5329,Z1168,Z1168⟩,⟨(R u101 Z2000 101),Z6710,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),Z7453,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R u91 Z1384 91),(R Z5842 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6848,Z2325,Z2325⟩,⟨Z3211,Z7710,Z3211,Z3211⟩⟩,⟨⟨Z772,(R (R Z4822 u8 8) u72 72),Z772,Z772⟩,⟨Z1529,Z6095,Z1529,Z1529⟩,⟨Z2463,Z6990,Z2463,Z2463⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,Z5038,Z1027,Z1027⟩,⟨(R Z1812 u97 97),Z6461,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2849,Z7311,Z2849,Z2849⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z3987 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1206,Z5461,Z1206,Z1206⟩,⟨(R u121 Z2096 121),Z6736,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2979 121),Z7506,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z687,(R (R Z4740 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1402 27),Z5966,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,Z6886,Z2371,Z2371⟩,⟨Z3263,Z7806,Z3263,Z3263⟩⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4853 u8 8) u72 72) u114 114),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z6150,Z1548,Z1548⟩,⟨(R u57 Z2490 57),Z7036,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3413⟩⟩,⟨⟨⟨Z181,Z3747,Z181,Z181⟩,⟨Z1095,Z5119,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z6503,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2887 118),Z7351,(R u118 Z2887 118),(R u118 Z2887 118)⟩⟩,⟨⟨Z565,(R (R Z4046 u8 8) u72 72),Z565,Z565⟩,⟨Z1249,Z5634,Z1249,Z1249⟩,⟨Z2214,Z6777,Z2214,Z2214⟩,⟨Z3105,Z7545,Z3105,Z3105⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4757 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u21 Z1455 21),Z6010,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,Z6926,Z2418,Z2418⟩,Z3279⟩,⟨⟨Z830,(R (R Z4886 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1590 91),Z6288,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2627 116),Z7076,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z4953,Z930,Z930⟩,⟨Z1644,Z6343,Z1644,Z1644⟩,⟨(R u118 (R u101 Z2732 101) 118),Z7123,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,⟨(R u118 Z1141 118),Z5188,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1972 37),Z6608,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2916 57),Z7423,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4374,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1354 u74 74),(R Z5765 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2285 37),Z6820,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3184 u54 54),Z7676,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z754,(R (R Z4801 u8 8) u72 72),Z754,Z754⟩,⟨Z1510,Z6066,Z1510,Z1510⟩,⟨Z2444,Z6958,Z2444,Z2444⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z4989,Z992,Z992⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),Z6382,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114)⟩,⟨Z2811,Z7166,Z2811,Z2811⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,Z5399,Z1183,Z1183⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6717,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7460,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z675,Z4666,Z675,Z675⟩,⟨(R u91 Z1389 91),Z5850,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),Z6855,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3234,Z7725,Z3234,Z3234⟩⟩,⟨⟨Z776,(R (R (R Z4828 u8 8) u36 36) u72 72),Z776,Z776⟩,⟨Z1535,Z6106,Z1535,Z1535⟩,⟨Z2470,Z7004,Z2470,Z2470⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1031 116),Z5077,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1817 u97 97),Z6470,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2855,Z7319,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z3998 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1216,Z5491,Z1216,Z1216⟩,⟨Z2117,Z6742,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7514,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z691,(R (R Z4744 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1422 91),Z5976,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u102 102),Z6892,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3267,Z7817,Z3267,Z3267⟩⟩,⟨⟨Z807,(R (R Z4858 u8 8) u72 72),Z807,Z807⟩,⟨Z1552,Z6236,Z1552,Z1552⟩,⟨(R (R Z2537 u97 97) u114 114),Z7057,(R (R Z2537 u97 97) u114 114),(R (R Z2537 u97 97) u114 114)⟩,Z3420⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3753,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1100 21),Z5126,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6514,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u116 Z2891 116),Z7371,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4130,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1253 u72 72),Z5692,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2221 u108 108),Z6782,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3136 121),Z7560,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4764 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1470,Z6028,Z1470,Z1470⟩,⟨Z2427,Z6932,Z2427,Z2427⟩,Z3283⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4893 u8 8) u72 72) u114 114),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z6295,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2679 116),Z7086,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,(R (R Z4902 u8 8) u72 72),Z885,Z885⟩,⟨Z1622,Z6313,Z1622,Z1622⟩,⟨(R u116 Z2692 116),Z7094,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z247,Z3776,Z247,Z247⟩,⟨Z1109,Z5136,Z1109,Z1109⟩,⟨(R u101 Z1902 101),Z6532,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u118 (R u116 Z2896 116) 118),Z7386,(R u118 (R u116 Z2896 116) 118),(R u118 (R u116 Z2896 116) 118)⟩⟩,⟨⟨(R Z612 u74 74),Z4198,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5734,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),Z6791,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3144 121),Z7642,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z732,(R (R Z4772 u8 8) u72 72),Z732,Z732⟩,⟨(R Z1498 u85 85),Z6041,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2433,Z6940,Z2433,Z2433⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z935 u114 114),Z4964,(R Z935 u114 114),(R Z935 u114 114)⟩,⟨Z1650,Z6358,Z1650,Z1650⟩,⟨(R u118 Z2783 118),Z7140,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3835,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1154,Z5210,Z1154,Z1154⟩,⟨(R u101 Z1987 101),Z6626,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2932 121),Z7432,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z648,Z4438,Z648,Z648⟩,⟨(R u27 Z1377 27),Z5798,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6828,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u118 Z3198 118),Z7697,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z760,(R (R Z4809 u8 8) u72 72),Z760,Z760⟩,⟨Z1517,Z6080,Z1517,Z1517⟩,⟨Z2449,Z6977,Z2449,Z2449⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R Z1014 u52 52),Z5010,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨Z2829,Z7298,Z2829,Z2829⟩⟩,⟨⟨(R u10 Z462 10),Z3882,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1196 u85 85),Z5431,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2054,Z6725,Z2054,Z2054⟩,⟨(R u57 Z2953 57),Z7474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,(R (R Z4733 u8 8) u72 72),Z680,Z680⟩,⟨Z1394,Z5871,Z1394,Z1394⟩,⟨Z2358,Z6869,Z2358,Z2358⟩,⟨Z3247,Z7774,Z3247,Z3247⟩⟩,⟨⟨Z783,(R (R Z4838 u8 8) u72 72),Z783,Z783⟩,⟨Z1541,Z6124,Z1541,Z1541⟩,⟨Z2481,Z7014,Z2481,Z2481⟩,Z3380⟩⟩,⟨⟨⟨Z149,Z3727,Z149,Z149⟩,⟨(R u21 Z1044 21),Z5101,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1851,Z6490,Z1851,Z1851⟩,⟨Z2867,Z7338,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4018 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z5507,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u98 Z2160 98),Z6765,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7533,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z706,(R (R Z4749 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1427 91),Z5996,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,Z6900,Z2403,Z2403⟩,Z3272⟩,⟨⟨Z819,(R (R Z4869 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1570 27),Z6258,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z7066,Z2594,Z2594⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z904,Z4909,Z904,Z904⟩,⟨Z1629,Z6318,Z1629,Z1629⟩,⟨(R u116 (R Z2696 u114 114) 116),Z7112,(R u116 (R Z2696 u114 114) 116),(R u116 (R Z2696 u114 114) 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3787,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u118 Z1134 118),Z5146,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1959 37),Z6578,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u118 Z2900 118),Z7400,(R u118 Z2900 118),(R u118 Z2900 118)⟩⟩,⟨⟨(R Z616 u108 108),Z4242,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5747,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),Z6797,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3168,Z7658,Z3168,Z3168⟩⟩,⟨⟨Z739,(R (R Z4786 u8 8) u72 72),Z739,Z739⟩,⟨Z1502,Z6046,Z1502,Z1502⟩,⟨Z2437,Z6947,Z2437,Z2437⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4979,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1654,Z6369,Z1654,Z1654⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z7147,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R Z349 u72 72),Z3859,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1162 21),Z5291,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1997 101),Z6670,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2936 121),Z7438,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z668,Z4486,Z668,Z668⟩,⟨(R u91 Z1381 91),Z5821,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z6834,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u118 Z3202 118),Z7704,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z768,(R (R (R Z4816 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1525,Z6084,Z1525,Z1525⟩,⟨(R u44 Z2453 44),Z6984,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1022 116),Z5022,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1791,Z6452,Z1791,Z1791⟩,⟨Z2841,Z7306,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z3978 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1201,Z5447,Z1201,Z1201⟩,⟨(R (R Z2061 u72 72) u102 102),Z6732,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R u121 Z2975 121),Z7488,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4737 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1399 27),Z5956,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2365,Z6877,Z2365,Z2365⟩,⟨Z3259,Z7789,Z3259,Z3259⟩⟩,⟨⟨Z796,(R (R Z4847 u8 8) u72 72),Z796,Z796⟩,⟨Z1545,Z6140,Z1545,Z1545⟩,⟨Z2485,Z7026,Z2485,Z2485⟩,Z3386⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3743,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5111,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6500,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R (R Z2881 u52 52) u54 54),Z7345,(R (R Z2881 u52 52) u54 54),(R (R Z2881 u52 52) u54 54)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4035 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1238,Z5571,Z1238,Z1238⟩,⟨(R u44 Z2175 44),Z6771,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u116 Z3089 116),Z7540,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z713,(R (R Z4753 u8 8) u72 72),Z713,Z713⟩,⟨Z1446,Z6000,Z1446,Z1446⟩,⟨Z2414,Z6921,Z2414,Z2414⟩,Z3276⟩,⟨⟨(R Z827 u72 72),(R (R Z4882 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1584 91),Z6270,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2621 116),Z7071,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z4914,Z909,Z909⟩,⟨Z1640,Z6330,Z1640,Z1640⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7119,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3822,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1138,Z5177,Z1138,Z1138⟩,⟨(R u37 Z1969 37),Z6596,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 Z2904 116),Z7406,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z634,Z4314,Z634,Z634⟩,⟨(R u10 Z1324 10),Z5751,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2276,Z6804,Z2276,Z2276⟩,⟨Z3181,Z7665,Z3181,Z3181⟩⟩,⟨⟨Z751,(R (R Z4795 u8 8) u72 72),Z751,Z751⟩,⟨Z1506,Z6056,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z6953,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3604,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),Z4984,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1658,Z6378,Z1658,Z1658⟩,⟨Z2806,Z7161,Z2806,Z2806⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3868,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1180,Z5338,Z1180,Z1180⟩,⟨Z2011,Z6713,Z2011,Z2011⟩,⟨(R u121 Z2942 121),Z7455,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4538,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1385 91),Z5847,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6850,Z2329,Z2329⟩,⟨Z3219,Z7718,Z3219,Z3219⟩⟩,⟨⟨Z773,(R (R Z4824 u8 8) u72 72),Z773,Z773⟩,⟨Z1530,Z6096,Z1530,Z1530⟩,⟨Z2464,Z6991,Z2464,Z2464⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1028 116),Z5041,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1813 u97 97),Z6462,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2852,Z7312,Z2852,Z2852⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z3990 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1208,Z5462,Z1208,Z1208⟩,⟨(R u121 Z2100 121),Z6737,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),Z7507,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1403 27),Z5970,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z6887,Z2374,Z2374⟩,⟨Z3264,Z7807,Z3264,Z3264⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4855 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1549,Z6162,Z1549,Z1549⟩,⟨(R u57 Z2499 57),Z7053,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3415⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3749,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1096 21),Z5120,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1882 37),Z6504,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u118 Z2888 118),Z7362,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4047 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1250 u72 72),Z5635,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2217 u108 108),Z6778,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3106 57),Z7552,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u21 Z1456 21),Z6022,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2420,Z6927,Z2420,Z2420⟩,Z3280⟩,⟨⟨(R u1 Z833 1),(R (R Z4887 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1591 91),Z6290,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2630 116),Z7080,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z931 u114 114),Z4954,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1646,Z6344,Z1646,Z1646⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7126,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨Z320,Z3826,Z320,Z320⟩,⟨(R Z1142 u85 85),Z5189,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1973 37),Z6610,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),Z7425,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4378,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1355,(R Z5770 u36 36),Z1355,Z1355⟩,⟨(R u37 Z2291 37),Z6821,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u118 Z3186 118),Z7677,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z755,(R (R Z4802 u8 8) u72 72),Z755,Z755⟩,⟨Z1511,Z6068,Z1511,Z1511⟩,⟨Z2445,Z6971,Z2445,Z2445⟩,Z3315⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3619,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z995,Z4991,Z995,Z995⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6383,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2813,Z7172,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1184,Z5402,Z1184,Z1184⟩,⟨(R (R Z2035 u8 8) u38 38),Z6719,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),Z7462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4671,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1390 91),Z5851,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),Z6857,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3236,Z7726,Z3236,Z3236⟩⟩,⟨⟨Z777,(R (R Z4830 u8 8) u72 72),Z777,Z777⟩,⟨Z1537,Z6110,Z1537,Z1537⟩,⟨Z2471,Z7007,Z2471,Z2471⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1033 116),Z5084,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u98 Z1845 98),Z6474,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2856,Z7332,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4002 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,Z5493,Z1219,Z1219⟩,⟨(R u10 Z2124 10),Z6743,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7516,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z699,(R (R (R Z4745 u8 8) u72 72) u114 114),Z699,Z699⟩,⟨(R u91 Z1423 91),Z5982,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2380 u102 102),Z6893,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3268,Z7835,Z3268,Z3268⟩⟩,⟨⟨Z810,(R (R (R Z4861 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨(R u27 Z1554 27),Z6238,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2562 u34 34) u52 52) u54 54),Z7059,(R (R (R Z2562 u34 34) u52 52) u54 54),(R (R (R Z2562 u34 34) u52 52) u54 54)⟩,Z3441⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3754,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1101 21),Z5127,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1895 101),Z6515,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2892 116),Z7372,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u44 Z583 44),Z4142,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1254,Z5704,Z1254,Z1254⟩,⟨Z2222,Z6784,Z2222,Z2222⟩,⟨(R u121 Z3137 121),Z7634,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,(R (R Z4765 u8 8) u72 72),Z724,Z724⟩,⟨Z1476,Z6030,Z1476,Z1476⟩,⟨Z2429,Z6934,Z2429,Z2429⟩,Z3284⟩,⟨⟨(R u65 Z866 65),(R (R Z4898 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z6296,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2680 116),Z7087,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,(R (R Z4903 u8 8) u72 72),Z896,Z896⟩,⟨Z1625,Z6314,Z1625,Z1625⟩,⟨(R u116 Z2693 116),Z7107,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z264,Z3778,Z264,Z264⟩,⟨Z1112,Z5137,Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z6570,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u118 (R u116 Z2897 116) 118),Z7387,(R u118 (R u116 Z2897 116) 118),(R u118 (R u116 Z2897 116) 118)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4206,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5735,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z6792,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3149 121),Z7652,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z733,(R (R Z4777 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1499 u85 85),Z6042,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2434,Z6941,Z2434,Z2434⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,Z4965,Z936,Z936⟩,⟨Z1651,Z6360,Z1651,Z1651⟩,⟨(R u118 Z2788 118),Z7143,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z326 u5 5),Z3839,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1156,(R Z5269 u36 36),Z1156,Z1156⟩,⟨(R u101 Z1988 101),Z6628,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2933 121),Z7433,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z650,Z4442,Z650,Z650⟩,⟨(R u91 Z1378 91),Z5801,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6830,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u118 Z3199 118),Z7699,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z761,(R (R Z4812 u8 8) u72 72),Z761,Z761⟩,⟨Z1518,Z6081,Z1518,Z1518⟩,⟨Z2450,Z6980,Z2450,Z2450⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R Z5013 u36 36),Z1016,Z1016⟩,⟨(R Z1786 u36 36),Z6449,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2830,Z7299,Z2830,Z2830⟩⟩,⟨⟨(R u10 Z469 10),Z3883,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R Z1197 u85 85),Z5432,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2058 u102 102),Z6726,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u57 Z2954 57),Z7477,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z681,(R (R Z4734 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1395 27),Z5875,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2359,Z6872,Z2359,Z2359⟩,⟨Z3251,Z7775,Z3251,Z3251⟩⟩,⟨⟨Z784,(R (R (R Z4839 u8 8) u36 36) u72 72),Z784,Z784⟩,⟨Z1542,Z6126,Z1542,Z1542⟩,⟨(R Z2482 u108 108),Z7015,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3382⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3729,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1057 21),Z5102,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u116 Z1854 116),Z6491,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2868,Z7341,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4022 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),Z5508,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6767,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z3052,Z7534,Z3052,Z3052⟩⟩,⟨⟨Z707,(R (R Z4750 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1428 91),Z5997,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,Z6917,Z2404,Z2404⟩,Z3273⟩,⟨⟨Z822,(R (R Z4873 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1571 27),Z6260,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,Z7067,Z2606,Z2606⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z4910,Z905,Z905⟩,⟨Z1631,Z6320,Z1631,Z1631⟩,⟨(R u116 (R Z2699 u114 114) 116),Z7113,(R u116 (R Z2699 u114 114) 116),(R u116 (R Z2699 u114 114) 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3789,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1135,Z5158,Z1135,Z1135⟩,⟨(R u37 Z1960 37),Z6579,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u118 Z2901 118),Z7402,(R u118 Z2901 118),(R u118 Z2901 118)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4246,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1307,Z5748,Z1307,Z1307⟩,⟨(R u44 Z2242 44),Z6798,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3174,Z7659,Z3174,Z3174⟩⟩,⟨⟨Z742,(R (R Z4788 u8 8) u72 72),Z742,Z742⟩,⟨Z1503,Z6053,Z1503,Z1503⟩,⟨Z2438,Z6948,Z2438,Z2438⟩,Z3305⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3599,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z971 91),Z4980,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1655,Z6370,Z1655,Z1655⟩,⟨(R u118 (R Z2803 u102 102) 118),Z7150,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R Z350 u72 72),Z3860,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1164 21),Z5313,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1998 101),Z6682,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2937 121),Z7439,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z669,Z4498,Z669,Z669⟩,⟨(R u91 Z1382 91),Z5822,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6837,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u118 Z3204 118),Z7706,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z770,(R (R Z4819 u8 8) u72 72),Z770,Z770⟩,⟨Z1526,Z6093,Z1526,Z1526⟩,⟨(R u44 Z2454 44),Z6986,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1025 116),Z5029,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1799,Z6458,Z1799,Z1799⟩,⟨Z2843,Z7308,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z3979 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1202,Z5450,Z1202,Z1202⟩,⟨(R (R Z2063 u72 72) u102 102),Z6733,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2976 121),Z7503,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z685,(R (R Z4738 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1400 27),Z5958,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z6883,Z2367,Z2367⟩,⟨Z3260,Z7790,Z3260,Z3260⟩⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,Z6146,Z1546,Z1546⟩,⟨(R Z2486 u108 108),Z7029,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3390⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3745,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5115,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u116 Z1863 116),Z6501,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2885 u52 52) u54 54),Z7347,(R (R Z2885 u52 52) u54 54),(R (R Z2885 u52 52) u54 54)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4038 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1242,Z5587,Z1242,Z1242⟩,⟨(R u44 Z2179 44),Z6773,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u116 Z3096 116),Z7541,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z717,(R (R Z4755 u8 8) u72 72),Z717,Z717⟩,⟨Z1447,Z6006,Z1447,Z1447⟩,⟨Z2415,Z6923,Z2415,Z2415⟩,Z3277⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4883 u8 8) u72 72) u114 114),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1585 91),Z6274,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2623 116),Z7073,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,Z4925,Z910,Z910⟩,⟨Z1641,Z6341,Z1641,Z1641⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7120,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3823,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u118 Z1139 118),(R Z5179 u114 114),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1970 37),Z6598,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2905,Z7409,Z2905,Z2905⟩⟩,⟨⟨Z637,Z4322,Z637,Z637⟩,⟨Z1329,(R Z5761 u36 36),Z1329,Z1329⟩,⟨(R u37 Z2278 37),Z6805,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3182 u54 54),Z7666,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z752,(R (R Z4799 u8 8) u72 72),Z752,Z752⟩,⟨Z1507,Z6058,Z1507,Z1507⟩,⟨(R u44 Z2442 44),Z6954,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3311⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3613,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z980 91),(R Z4985 u114 114),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6380,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2807,Z7162,Z2807,Z2807⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3873,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1181,Z5339,Z1181,Z1181⟩,⟨(R (R Z2032 u36 36) u38 38),Z6715,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z7456,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,Z4542,Z673,Z673⟩,⟨(R u91 Z1387 91),Z5848,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6851,Z2345,Z2345⟩,⟨Z3232,Z7721,Z3232,Z3232⟩⟩,⟨⟨Z774,(R (R Z4826 u8 8) u72 72),Z774,Z774⟩,⟨Z1533,Z6098,Z1533,Z1533⟩,⟨Z2465,Z7001,Z2465,Z2465⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z5051,Z1029,Z1029⟩,⟨(R Z1814 u97 97),Z6463,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2853,Z7314,Z2853,Z2853⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z3991 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1210,Z5463,Z1210,Z1210⟩,⟨(R u121 Z2102 121),Z6739,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7510,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4742 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1420,Z5972,Z1420,Z1420⟩,⟨(R Z2376 u102 102),Z6889,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3265,Z7810,Z3265,Z3265⟩⟩,⟨⟨Z804,(R (R Z4856 u8 8) u72 72),Z804,Z804⟩,⟨Z1550,Z6166,Z1550,Z1550⟩,⟨(R u121 Z2525 121),Z7054,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3417⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3750,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1097 21),Z5123,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1883 37),Z6510,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u118 Z2889 118),Z7364,(R u118 Z2889 118),(R u118 Z2889 118)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4083 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1251 u72 72),Z5637,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2219 u108 108),Z6779,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3112 57),Z7555,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z721,(R (R Z4760 u8 8) u72 72),Z721,Z721⟩,⟨(R u21 Z1461 21),Z6024,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2421,Z6930,Z2421,Z2421⟩,Z3281⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4888 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),Z6293,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,Z7083,Z2632,Z2632⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u114 114),Z4955,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1647,Z6346,Z1647,Z1647⟩,⟨(R u101 Z2738 101),Z7127,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3827,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1148,Z5190,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6612,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),Z7426,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4406,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1356 u74 74),(R Z5771 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2299,Z6823,Z2299,Z2299⟩,⟨(R u118 Z3192 118),Z7680,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z757,(R (R (R Z4803 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨Z1512,Z6070,Z1512,Z1512⟩,⟨(R u44 Z2446 44),Z6973,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z4995,Z1001,Z1001⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z6384,(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114)⟩,⟨Z2815,Z7293,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨(R (R Z2036 u8 8) u36 36),Z6720,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 Z2948 57),Z7463,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4710,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1391 91),Z5852,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),Z6858,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3240,Z7732,Z3240,Z3240⟩⟩,⟨⟨Z778,(R (R Z4831 u8 8) u72 72),Z778,Z778⟩,⟨Z1538,Z6114,Z1538,Z1538⟩,⟨Z2475,Z7008,Z2475,Z2475⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1034 116),Z5089,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6486,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2857,Z7334,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4006 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),Z5503,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6746,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7517,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z700,(R (R Z4746 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1424 91),Z5984,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u102 102),Z6895,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3269,Z7836,Z3269,Z3269⟩⟩,⟨⟨Z813,(R (R (R (R Z4862 u8 8) u36 36) u72 72) u114 114),Z813,Z813⟩,⟨(R u27 Z1558 27),Z6240,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2563 u52 52) u54 54),Z7060,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3443⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1103 21),Z5129,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1896 101),Z6516,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2893,Z7375,Z2893,Z2893⟩⟩,⟨⟨(R u44 Z585 44),Z4146,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5710 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2224 44),Z6785,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3138 121),Z7635,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z726,(R (R Z4766 u8 8) u72 72),Z726,Z726⟩,⟨(R Z1494 u85 85),Z6032,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2430,Z6935,Z2430,Z2430⟩,Z3291⟩,⟨⟨(R u65 Z872 65),(R (R Z4899 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1606,Z6302,Z1606,Z1606⟩,⟨(R u116 Z2681 116),Z7089,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z4906,Z898,Z898⟩,⟨Z1626,Z6315,Z1626,Z1626⟩,⟨(R u116 (R Z2694 u114 114) 116),Z7109,(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3780,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1132,Z5141,Z1132,Z1132⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6572,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u118 (R u116 Z2898 116) 118),Z7390,(R u118 (R u116 Z2898 116) 118),(R u118 (R u116 Z2898 116) 118)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4210,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5736,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),Z6794,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3150 121),Z7654,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z735,(R (R Z4784 u8 8) u72 72),Z735,Z735⟩,⟨Z1500,Z6043,Z1500,Z1500⟩,⟨Z2435,Z6944,Z2435,Z2435⟩,Z3300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3589,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u27 Z941 27),Z4966,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z6366,Z1652,Z1652⟩,⟨(R u118 Z2794 118),Z7144,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R Z347 u72 72),Z3840,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,Z5287,Z1158,Z1158⟩,⟨(R u101 Z1995 101),Z6654,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),Z7435,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z665,Z4470,Z665,Z665⟩,⟨(R u91 Z1379 91),Z5819,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z6831,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩,⟨⟨Z764,(R (R Z4813 u8 8) u72 72),Z764,Z764⟩,⟨Z1521,Z6082,Z1521,Z1521⟩,⟨Z2451,Z6981,Z2451,Z2451⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R Z5014 u36 36),Z1018,Z1018⟩,⟨(R Z1787 u36 36),Z6450,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2834,Z7301,Z2834,Z2834⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z3895 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1198 u85 85),Z5436,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2059 u72 72) u102 102),Z6729,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨(R u57 Z2955 57),Z7481,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4735 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1396 27),Z5895,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2361,Z6873,Z2361,Z2361⟩,⟨Z3257,Z7782,Z3257,Z3257⟩⟩,⟨⟨Z787,(R (R Z4842 u8 8) u72 72),Z787,Z787⟩,⟨Z1543,Z6134,Z1543,Z1543⟩,⟨(R Z2483 u108 108),Z7022,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3739,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5104,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6492,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2869,Z7342,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4026 u8 8) u72 72) u114 114),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1229,Z5538,Z1229,Z1229⟩,⟨Z2170,Z6768,Z2170,Z2170⟩,⟨(R u44 Z3071 44),Z7537,(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z711,(R (R Z4751 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1429 91),Z5998,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6918,Z2406,Z2406⟩,Z3274⟩,⟨⟨(R Z825 u72 72),(R (R Z4876 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1572 27),Z6262,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2613,Z7068,Z2613,Z2613⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z906,(R Z4911 u36 36),Z906,Z906⟩,⟨Z1635,Z6326,Z1635,Z1635⟩,⟨Z2700,Z7116,Z2700,Z2700⟩⟩,⟨⟨(R Z294 u72 72),Z3792,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u118 Z1136 118),Z5174,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1961 37),Z6582,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u116 Z2902 116),Z7403,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z618,Z4250,Z618,Z618⟩,⟨Z1318,Z5749,Z1318,Z1318⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6800,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R Z3179 u54 54),Z7661,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z747,(R (R (R Z4789 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨Z1504,Z6054,Z1504,Z1504⟩,⟨Z2439,Z6950,Z2439,Z2439⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z973 91),(R Z4981 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1656,Z6371,Z1656,Z1656⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z7151,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨Z352,Z3861,Z352,Z352⟩,⟨Z1167,Z5314,Z1167,Z1167⟩,⟨(R u101 Z1999 101),Z6686,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),Z7443,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z4506,Z670,Z670⟩,⟨(R u91 Z1383 91),Z5834,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6838,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3207,Z7707,Z3207,Z3207⟩⟩,⟨⟨Z771,(R (R (R Z4820 u8 8) u72 72) u114 114),Z771,Z771⟩,⟨Z1528,Z6094,Z1528,Z1528⟩,⟨Z2455,Z6987,Z2455,Z2455⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,(R Z5036 u114 114),Z1026,Z1026⟩,⟨Z1800,Z6460,Z1800,Z1800⟩,⟨Z2847,Z7309,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z3982 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1205,Z5452,Z1205,Z1205⟩,⟨(R u121 Z2093 121),Z6734,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2978 121),Z7504,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z686,(R (R Z4739 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1401 27),Z5960,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z6885,Z2368,Z2368⟩,⟨Z3262,Z7803,Z3262,Z3262⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4852 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1547,Z6148,Z1547,Z1547⟩,⟨(R Z2487 u108 108),Z7030,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3412⟩⟩,⟨⟨⟨Z175,Z3746,Z175,Z175⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5116,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z6502,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u118 (R u116 Z2886 116) 118),Z7348,(R u118 (R u116 Z2886 116) 118),(R u118 (R u116 Z2886 116) 118)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4042 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1245,Z5601,Z1245,Z1245⟩,⟨Z2207,Z6774,Z2207,Z2207⟩,⟨(R Z3101 u108 108),Z7544,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4756 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u21 Z1449 21),Z6008,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2416,Z6924,Z2416,Z2416⟩,Z3278⟩,⟨⟨(R Z829 u72 72),(R (R Z4885 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1586 91),Z6286,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2626 116),Z7074,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4927 u36 36),Z921,Z921⟩,⟨Z1642,Z6342,Z1642,Z1642⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7122,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3824,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u118 Z1140 118),Z5187,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1971 37),Z6606,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2915 57),Z7410,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4370,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1344,(R (R Z5762 u36 36) u114 114),Z1344,Z1344⟩,⟨(R u37 Z2284 37),Z6818,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3183 u54 54),Z7673,(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨Z753,(R (R Z4800 u8 8) u72 72),Z753,Z753⟩,⟨Z1508,Z6060,Z1508,Z1508⟩,⟨Z2443,Z6957,Z2443,Z2443⟩,Z3312⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z4987,Z989,Z989⟩,⟨(R u98 Z1753 98),Z6381,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2808,Z7165,Z2808,Z2808⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3874,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1182,Z5366,Z1182,Z1182⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6716,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2944 121),Z7459,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,Z4546,Z674,Z674⟩,⟨(R u91 Z1388 91),Z5849,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩,⟨Z3233,Z7722,Z3233,Z3233⟩⟩,⟨⟨Z775,(R (R Z4827 u8 8) u72 72),Z775,Z775⟩,⟨Z1534,Z6100,Z1534,Z1534⟩,⟨Z2469,Z7003,Z2469,Z2469⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1030 116),Z5074,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1815 u97 97),Z6464,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2854,Z7318,Z2854,Z2854⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3994 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1214,Z5490,Z1214,Z1214⟩,⟨(R u121 Z2106 121),Z6740,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7513,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4743 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1421 91),Z5974,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),Z6890,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3266,Z7811,Z3266,Z3266⟩⟩,⟨⟨Z806,(R (R Z4857 u8 8) u72 72),Z806,Z806⟩,⟨Z1551,Z6234,Z1551,Z1551⟩,⟨(R u121 Z2529 121),Z7056,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3418⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3752,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1098 21),Z5125,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),Z6513,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2890 116),Z7368,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u10 Z579 10),Z4114,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R Z1252 u72 72),Z5649,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2220 u108 108),Z6781,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3132 121),Z7559,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4761 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u21 Z1467 21),Z6026,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2424,Z6931,Z2424,Z2424⟩,Z3282⟩,⟨⟨(R u1 Z840 1),(R (R (R Z4890 u8 8) u72 72) u114 114),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1596 91),Z6294,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7084,Z2646,Z2646⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u114 114),Z4959,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1648,Z6348,Z1648,Z1648⟩,⟨(R u101 Z2740 101),Z7137,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3828,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1151 21),Z5191,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1985 101),Z6622,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2930 121),Z7428,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4414,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1357 u74 74),(R Z5773 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2304 101),Z6824,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u118 Z3195 118),Z7681,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z758,(R (R Z4806 u8 8) u72 72),Z758,Z758⟩,⟨Z1513,Z6072,Z1513,Z1513⟩,⟨(R u44 Z2447 44),Z6974,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3642,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1003,Z5000,Z1003,Z1003⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z6394,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨Z2817,Z7295,Z2817,Z2817⟩⟩,⟨⟨(R Z455 u74 74),Z3880,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1194,Z5427,Z1194,Z1194⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6722,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2950 57),Z7466,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4714,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1392 91),Z5869,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),Z6861,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3241,Z7770,Z3241,Z3241⟩⟩,⟨⟨Z780,(R (R Z4834 u8 8) u72 72),Z780,Z780⟩,⟨Z1539,Z6116,Z1539,Z1539⟩,⟨Z2476,Z7010,Z2476,Z2476⟩,Z3376⟩⟩,⟨⟨⟨Z139,Z3696,Z139,Z139⟩,⟨(R u116 Z1035 116),Z5090,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u98 Z1848 98),Z6488,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2858,Z7335,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1223,Z5505,Z1223,Z1223⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6747,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7520,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z701,(R (R Z4747 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1425 91),Z5986,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6896,Z2382,Z2382⟩,⟨Z3270,Z7842,Z3270,Z3270⟩⟩,⟨⟨Z815,(R (R (R Z4864 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨(R u27 Z1559 27),Z6246,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2564 u34 34) u52 52) u54 54),Z7062,(R (R (R Z2564 u34 34) u52 52) u54 54),(R (R (R Z2564 u34 34) u52 52) u54 54)⟩,Z3445⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3757,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1106,Z5131,Z1106,Z1106⟩,⟨(R u101 Z1897 101),Z6526,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2894,Z7376,Z2894,Z2894⟩⟩,⟨⟨Z596,Z4182,Z596,Z596⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5725,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),Z6787,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3142 121),Z7637,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z728,(R (R Z4769 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1495 u85 85),Z6038,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2431,Z6937,Z2431,Z2431⟩,Z3292⟩,⟨⟨(R Z878 u85 85),(R (R Z4900 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1620,Z6304,Z1620,Z1620⟩,⟨(R u116 Z2683 116),Z7090,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36052 ok36052)
