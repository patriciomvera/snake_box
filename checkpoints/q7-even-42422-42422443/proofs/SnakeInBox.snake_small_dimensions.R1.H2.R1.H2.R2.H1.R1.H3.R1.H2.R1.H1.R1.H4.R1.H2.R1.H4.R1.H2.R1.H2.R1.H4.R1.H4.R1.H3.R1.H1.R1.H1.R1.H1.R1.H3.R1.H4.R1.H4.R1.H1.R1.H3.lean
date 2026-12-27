import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s10199 : Store4 := (node (node (node (node (node (lf 57349) (lf 1908841) (lf 10335518746) (lf 57349)) (node (lf 10805780631) (lf 68726792364093) (lf 10805780631) (lf 10805780631)) (node (lf 101716168319113) (lf 3227973) (lf 101716168319113) (lf 101716168319113)) (node (lf 15436669062) (lf 1135043453861691504) (lf 15436669062) (lf 15436669062))) (node (node (lf 1122437) (lf 1957999) (lf 11006607396) (lf 1122437)) (node (lf 33537319477261) (lf 70926889525345) (lf 33537319477261) (lf 33537319477261)) (node (lf 7449468943) (lf 3342685) (lf 7449468943) (lf 7449468943)) (node (lf 16376307922) (lf 6174572595) (lf 16376307922) (lf 16376307922))) (node (node (lf 1188963496369373188) (lf 2007219) (lf 13288308806) (lf 1188963496369373188)) (node (lf 87421577519247) (lf 3227913) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622825) (lf 3383707) (lf 16711622825) (lf 16711622825)) (node (lf 12839492372788973043740) (lf 1044909887320522760) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 1319049) (lf 2023655) (lf 999902477678247996) (lf 1319049)) (node (lf 303139) (lf 3211553) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 136352327729216) (lf 17114325151) (lf 17114325151)) (node (lf 59930162520101) (lf 15972810764) (lf 59930162520101) (lf 59930162520101)))) (node (node (node (lf 286739) (lf 136355080077480) (lf 891797393312874522) (lf 286739)) (node (lf 828750302635278472) (lf 2089087) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7181033517) (lf 3162439) (lf 7181033517) (lf 7181033517)) (node (lf 1486246157188972610) (lf 974860) (lf 1486246157188972610) (lf 1486246157188972610))) (node (node (lf 1006706695) (lf 16040902830) (lf 12617023548) (lf 1006706695)) (node (lf 10805813403) (lf 70926621089857) (lf 10805813403) (lf 10805813403)) (node (lf 1482931) (lf 3244397) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 84671522357256) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 756688309476966532) (lf 1859795) (lf 14898937948) (lf 756688309476966532)) (node (lf 122606218043535) (lf 3244301) (lf 122606218043535) (lf 122606218043535)) (node (lf 1126004373065261234) (lf 10201464856) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105784551419033653416149022) (lf 10334978060) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1269907) (lf 136905641238713) (lf 1269907) (lf 1269907)) (node (lf 6641602578041397330052) (lf 3162411) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 1116998268758130752) (lf 141300197728417) (lf 141300197728417)) (node (lf 59930162274341) (lf 103363622961166) (lf 59930162274341) (lf 59930162274341)))) (node (node (node (lf 1335443) (lf 68727060930667) (lf 10738171936) (lf 1335443)) (node (lf 86871888846994) (lf 140204578824415) (lf 86871888846994) (lf 86871888846994)) (node (lf 3020201997) (lf 3342663) (lf 3020201997) (lf 3020201997)) (node (lf 6375989263) (lf 974916) (lf 6375989263) (lf 6375989263))) (node (node (lf 4764852231) (lf 70926084202605) (lf 140750105870396) (lf 4764852231)) (node (lf 103364831715482) (lf 141304291885248) (lf 103364831715482) (lf 103364831715482)) (node (lf 12685058213) (lf 3408241) (lf 12685058213) (lf 12685058213)) (node (lf 1549291054145634328) (lf 103363220307976) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 1206988891270258692) (lf 16980582645) (lf 17180917852) (lf 1206988891270258692)) (node (lf 35736342749209) (lf 3162383) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021021) (lf 105563719991326) (lf 139100906021021) (lf 139100906021021)) (node (lf 17047478430) (lf 90167201529868) (lf 17047478430) (lf 17047478430))) (node (node (lf 954862087250788484) (lf 1153058410315284664) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 15503581351) (lf 3359031) (lf 15503581351) (lf 15503581351)) (node (lf 1459212463387459588) (lf 917600) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 134155788370084) (lf 140747018862606) (lf 134155788370084) (lf 134155788370084)))) (node (node (node (lf 4630585349) (lf 13429734148749317144620) (lf 846764697050382368) (lf 4630585349)) (node (lf 18143888236557) (lf 70927023743041) (lf 18143888236557) (lf 18143888236557)) (node (lf 59927477723173) (lf 3178845) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 1466476) (lf 1744981) (lf 1744981))) (node (node (lf 13355835527) (lf 2023669) (lf 15570108484) (lf 13355835527)) (node (lf 52229017165839) (lf 3318163) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639541) (lf 3449251) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 122054918258696) (lf 6376087579) (lf 6376087579))) (node (node (lf 11745353871) (lf 16980549861) (lf 15570141288) (lf 11745353871)) (node (lf 53330676293657) (lf 3326223) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 12080513076) (lf 12819325087) (lf 12819325087)) (node (lf 6510321697) (lf 753676) (lf 6510321697) (lf 6510321697))) (node (node (lf 14429642899) (lf 17114816699) (lf 14429642899) (lf 14429642899)) (node (lf 57728185999369) (lf 3375425) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664488512300269574) (lf 16643981424) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608643271) (lf 90170288537626) (lf 128108608643271) (lf 128108608643271))))) (node (node (node (node (lf 155653) (lf 136355080093924) (lf 10335649818) (lf 155653)) (node (lf 10268893321) (lf 141304224768189) (lf 10268893321) (lf 10268893321)) (node (lf 128105521160357) (lf 3260741) (lf 128105521160357) (lf 128105521160357)) (node (lf 126458200121478) (lf 16577003528) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 11074084997) (lf 110621361574202983892762670) (lf 122056797306916) (lf 11074084997)) (node (lf 51129505521677) (lf 70926889525313) (lf 51129505521677) (lf 51129505521677)) (node (lf 11142328850567594819598) (lf 3162463) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 7986708548) (lf 1761367) (lf 1761367))) (node (node (lf 1188972292462395396) (lf 2023635) (lf 122059079008326) (lf 1188972292462395396)) (node (lf 105014032031887) (lf 3326217) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622809) (lf 86871619387416) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441811996) (lf 74774039003144) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 10738581640) (lf 2023639) (lf 108858899480644) (lf 10738581640)) (node (lf 11208532131) (lf 3277089) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 105560633245760) (lf 1581121) (lf 1581121)) (node (lf 59930430971973) (lf 17180917772) (lf 59930430971973) (lf 59930430971973)))) (node (node (node (lf 548883) (lf 7449976939) (lf 103364830920736) (lf 548883)) (node (lf 10404368998033204142098) (lf 141304358887647) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1342130966160048162) (lf 3211591) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989319) (lf 12013830180) (lf 6375989319) (lf 6375989319))) (node (node (lf 1543577607) (lf 17047609518) (lf 12617220156) (lf 1543577607)) (node (lf 103914654638235) (lf 70926620958785) (lf 103914654638235) (lf 103914654638235)) (node (lf 1532083) (lf 3309933) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951382) (lf 693629113969360904) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 147336437276676) (lf 1728691) (lf 15570108508) (lf 147336437276676)) (node (lf 122608365592719) (lf 3260685) (lf 122608365592719) (lf 122608365592719)) (node (lf 9224227824150620029082) (lf 138548666662936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 10737680396) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12147990681) (lf 141303956185273) (lf 12147990681) (lf 12147990681)) (node (lf 8412526040113757855906) (lf 3195179) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 1135012667536048192) (lf 565315) (lf 565315)) (node (lf 128108474425509) (lf 9530015758) (lf 128108474425509) (lf 128108474425509)))) (node (node (node (lf 89070240841860) (lf 68726792478765) (lf 122056528871456) (lf 89070240841860)) (node (lf 102265051635858) (lf 140203773386943) (lf 102265051635858) (lf 102265051635858)) (node (lf 7315234853) (lf 3162443) (lf 7315234853) (lf 7315234853)) (node (lf 7449731087) (lf 2023492) (lf 7449731087) (lf 7449731087))) (node (node (lf 10134560903) (lf 70926084186217) (lf 13288128580) (lf 10134560903)) (node (lf 1302559) (lf 141304291852480) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123072213014) (lf 3391859) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 9127362568) (lf 6376104027) (lf 6376104027))) (node (node (lf 1171471) (lf 16712114405) (lf 127558247841886) (lf 1171471)) (node (lf 53328528793625) (lf 3211535) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 10603986974) (lf 4362592303) (lf 4362592303)) (node (lf 6510338141) (lf 12616957964) (lf 6510338141) (lf 6510338141))) (node (node (lf 954862087519223940) (lf 1121531563521933496) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1384489) (lf 3424567) (lf 1384489) (lf 1384489)) (node (lf 1459221259480481796) (lf 16643981408) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 134155989721252) (lf 78072573886478) (lf 134155989721252) (lf 134155989721252)))) (node (node (node (lf 2483134469) (lf 13429788193594314407980) (lf 87968178536480) (lf 2483134469)) (node (lf 51129505521691) (lf 70926889590897) (lf 51129505521691) (lf 51129505521691)) (node (lf 59926403915789) (lf 3244381) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820755) (lf 2023532) (lf 6241820755) (lf 6241820755))) (node (node (lf 13355901063) (lf 2056437) (lf 884804) (lf 13355901063)) (node (lf 52228882915343) (lf 3383707) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825541145) (lf 3187075) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861204) (lf 9127690248) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 95668115988614) (lf 991351) (lf 15972810860) (lf 95668115988614)) (node (lf 10625756950164884652056) (lf 3162395) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325179) (lf 12483166266) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 14898937868) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 14429708439) (lf 2072701) (lf 14429708439) (lf 14429708439)) (node (lf 10920940896786378440740) (lf 3440961) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12027736546106338197510) (lf 136347495825504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 103364428267546) (lf 131407277777095) (lf 131407277777095))))) (node (node (node (node (lf 286725) (lf 1117020816129425576) (lf 140747824168986) (lf 286725)) (node (lf 12416458905) (lf 141304224719037) (lf 12416458905) (lf 12416458905)) (node (lf 128104447385737) (lf 3293509) (lf 128104447385737) (lf 128104447385737)) (node (lf 745551) (lf 417804) (lf 745551) (lf 745551))) (node (node (lf 1351813) (lf 140203773452463) (lf 11006738468) (lf 1351813)) (node (lf 51131384602653) (lf 70926889394241) (lf 51131384602653) (lf 51131384602653)) (node (lf 104465350049934) (lf 3277151) (lf 104465350049934) (lf 104465350049934)) (node (lf 6376054855) (lf 9126903816) (lf 6376054855) (lf 6376054855))) (node (node (lf 1188972293469052934) (lf 2056419) (lf 13288439878) (lf 1188972293469052934)) (node (lf 122606218076303) (lf 3178765) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 105563317338136) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1152996279988027400) (lf 1826911) (lf 1826911))) (node (node (lf 1204243) (lf 8658034793) (lf 7248511044) (lf 1204243)) (node (lf 15235063971) (lf 3227941) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567457) (lf 1116998268757999680) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930430971941) (lf 127550597431308) (lf 59930430971941) (lf 59930430971941)))) (node (node (node (lf 1204357) (lf 893035) (lf 10737975328) (lf 1204357)) (node (lf 102815008792731) (lf 141304358887615) (lf 102815008792731) (lf 102815008792731)) (node (lf 1342130966965354530) (lf 3227975) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5302181903) (lf 557107) (lf 5302181903) (lf 5302181903))) (node (node (lf 2617319431) (lf 139654017630382) (lf 122058407919676) (lf 2617319431)) (node (lf 12684861595) (lf 70926084087873) (lf 12684861595) (lf 12684861595)) (node (lf 1466515) (lf 3162479) (lf 1466515) (lf 1466515)) (node (lf 5839167513) (lf 87970057289736) (lf 5839167513) (lf 5839167513))) (node (node (lf 147337511018500) (lf 9224480056518695862450) (lf 884828) (lf 147337511018500)) (node (lf 8191210140627843104918) (lf 3293453) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 10469900316) (lf 35738222026805) (lf 35738222026805)) (node (lf 17047478486) (lf 11006148620) (lf 17047478486) (lf 17047478486))) (node (node (lf 810733705035399300) (lf 1153058410315284712) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8412526040113757855876) (lf 3309867) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 9298276011418640646208) (lf 581699) (lf 581699)) (node (lf 134705812644005) (lf 9530212366) (lf 134705812644005) (lf 134705812644005)))) (node (node (node (lf 872488965) (lf 68727060930661) (lf 10738303008) (lf 872488965)) (node (lf 102265185853586) (lf 9408965512754617893054) (lf 102265185853586) (lf 102265185853586)) (node (lf 7315365933) (lf 3260747) (lf 7315365933) (lf 7315365933)) (node (lf 14430150867) (lf 1466460) (lf 14430150867) (lf 14430150867))) (node (node (lf 11208302727) (lf 1657395039200723048) (lf 753732) (lf 11208302727)) (node (lf 18144022454287) (lf 141304157634752) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 3252619) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 108860778528776) (lf 8255152219) (lf 8255152219))) (node (node (lf 1216014782356905990) (lf 16712114389) (lf 14899052638) (lf 1216014782356905990)) (node (lf 53330676293663) (lf 3244303) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 10604118046) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051105) (lf 557068) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 2080579607) (lf 1153058410315186360) (lf 2080579607) (lf 2080579607)) (node (lf 57727112241161) (lf 3309885) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940565910645915652) (lf 16912449632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 87971265249306) (lf 1892455) (lf 1892455)))) (node (node (node (lf 4630618117) (lf 13429788191944845590572) (lf 11006410788) (lf 4630618117)) (node (lf 51129237069837) (lf 70926889590881) (lf 51129237069837) (lf 51129237069837)) (node (lf 59927477723149) (lf 3277149) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820741) (lf 17181335680) (lf 6241820741) (lf 6241820741))) (node (node (lf 13356032135) (lf 2007267) (lf 15972810820) (lf 13356032135)) (node (lf 105014166282395) (lf 3178761) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622837) (lf 3219847) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 140746616209416) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 1171593) (lf 2040055) (lf 17180917868) (lf 1171593)) (node (lf 10625756967207516225564) (lf 3195163) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819226783) (lf 12885688384) (lf 12819226783) (lf 12819226783)) (node (lf 126459139874978) (lf 15570108428) (lf 126459139874978) (lf 126459139874978))) (node (node (lf 1253401) (lf 70926889492573) (lf 1253401) (lf 1253401)) (node (lf 92919941079177) (lf 3178821) (lf 92919941079177) (lf 92919941079177)) (node (lf 15436792007) (lf 138546787516512) (lf 15436792007) (lf 15436792007)) (node (lf 128108608413863) (lf 10335322138) (lf 128108608413863) (lf 128108608413863))))) (node (node (node (node (lf 286727) (lf 128108541542568) (lf 846761398515499034) (lf 286727)) (node (lf 12416393353) (lf 140754468946164) (lf 12416393353) (lf 12416393353)) (node (lf 828755251310133384) (lf 3342661) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876635) (lf 1466380) (lf 876635) (lf 876635))) (node (node (lf 1105927) (lf 17047609574) (lf 140748495257636) (lf 1105927)) (node (lf 51131384569869) (lf 70926621089889) (lf 51131384569869) (lf 51131384569869)) (node (lf 130854635823270) (lf 3318163) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631495) (lf 78074452492296) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 1188972293469052932) (lf 2056403) (lf 140750776959046) (lf 1188972293469052932)) (node (lf 122608365592731) (lf 3195149) (lf 122608365592731) (lf 122608365592731)) (node (lf 105016045559963) (lf 10201333784) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424664186958) (lf 9529573388) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 1237139) (lf 113643749955258445950943288) (lf 1237139) (lf 1237139)) (node (lf 88255274378863047984037892) (lf 3375401) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705601592) (lf 1135012667535917120) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731139018789) (lf 720654010268516366) (lf 57731139018789) (lf 57731139018789)))) (node (node (node (lf 1335429) (lf 909419) (lf 108862389141536) (lf 1335429)) (node (lf 837756402579759250) (lf 141304358756543) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1417261) (lf 3260743) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1466436) (lf 7449862223) (lf 7449862223))) (node (node (lf 4764803079) (lf 62129856946281) (lf 12617351228) (lf 4764803079)) (node (lf 12684894365) (lf 141304224751809) (lf 12684894365) (lf 12684894365)) (node (lf 12416622757) (lf 3285391) (lf 12416622757) (lf 12416622757)) (node (lf 6510256153) (lf 90169080578056) (lf 6510256153) (lf 6510256153))) (node (node (lf 147337511141389) (lf 8121131061) (lf 15972810844) (lf 147337511141389)) (node (lf 1318945) (lf 3326221) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 1026906483659112476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 14967029918) (lf 1044925280483049484) (lf 14967029918) (lf 14967029918))) (node (node (lf 954848893111255172) (lf 9445854497302812360888) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 3154452519) (lf 3440943) (lf 3154452519) (lf 3154452519)) (node (lf 1459221260487139394) (lf 14227996756) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 127558718603428) (lf 9530343438) (lf 127558718603428) (lf 127558718603428)))) (node (node (node (lf 2483101701) (lf 13429788193594314408036) (lf 140748226822176) (lf 2483101701)) (node (lf 1286173) (lf 2105473) (lf 1286173) (lf 1286173)) (node (lf 7315234829) (lf 3211609) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 2023516) (lf 14430134419) (lf 14430134419))) (node (node (lf 13355786375) (lf 111830139851395718072385586) (lf 14898937924) (lf 13355786375)) (node (lf 52229017165851) (lf 3252619) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362543157) (lf 3424633) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 9127559176) (lf 6241869851) (lf 6241869851))) (node (node (lf 1216014783430647814) (lf 16712114357) (lf 140752387571806) (lf 1216014783430647814)) (node (lf 53330676293661) (lf 3260687) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228243487) (lf 11677859886) (lf 4228243487) (lf 4228243487)) (node (lf 8657838173) (lf 13288128524) (lf 8657838173) (lf 8657838173))) (node (node (lf 14429659287) (lf 16980598971) (lf 14429659287) (lf 14429659287)) (node (lf 57727112224777) (lf 3350935) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 17046683744) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 6936696432321592819738) (lf 131407277777123) (lf 131407277777123)))) (node (node (node (lf 4630814725) (lf 13429788193594314358828) (lf 108862657576996) (lf 4630814725)) (node (lf 51131384569883) (lf 70926889590849) (lf 51131384569883) (lf 51131384569883)) (node (lf 1433647) (lf 3293533) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 17181892736) (lf 7852499029) (lf 7852499029))) (node (node (lf 1122313) (lf 2007251) (lf 17180917828) (lf 1122313)) (node (lf 122606352326811) (lf 3211529) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711688377) (lf 3416479) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 74772965261320) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 1319055) (lf 2089207) (lf 891816085010546748) (lf 1319055)) (node (lf 10625756967207516209176) (lf 3277083) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 12885819456) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 884748) (lf 1876069) (lf 1876069))) (node (node (lf 2214797321) (lf 70926889361469) (lf 2214797321) (lf 2214797321)) (node (lf 128104447402149) (lf 3195205) (lf 128104447402149) (lf 128104447402149)) (node (lf 14362927238) (lf 1135043453861691488) (lf 14362927238) (lf 14362927238)) (node (lf 131407143297191) (lf 108861986488346) (lf 131407143297191) (lf 131407143297191))))))
set_option maxRecDepth 524288 in
private def p10199 : Prog := (q (q (ReplayFast.packedGroup 6 0x4cc11341098212015a0a3c025098d0216098826d010a01b205ec02f07c902ae0558147017a023a0bcc1ad02f112560ce811705cd11d623a82c8866f028c178418b805e062a157c1b302d909b601e80128317062c24a413f855e04fc19b425184a209b217dc01d095e0a1c0ba408b836e022c17d804e83e709540f944cb8146013a264c147024d0aee01582ba898f04c407444c580720cea261c0ad0189022e04e808a88e311c402741cf831a073a05cc1f7006202e418844a3836e026c045432f814a07540d98406839f0c241688031065e01540d181ce863b00a425140c3802a028c06141bb82e20c740dd44ab814612aa260c09d05e10c6e18d82ef02dd12de25b804e857700b415d41498292024a25fc099096512f601c817e866b00a400a83348977063419743e5803201021e7c01d0099093e1e781e907c904e6127813885cf007417344b980760602036c02500d9019e033806c839f02cc0e744b788e206f225ac19d037505ee018817a867f007424b415788de070a07dc0bf039d03be0ce807582e20c740de4043802a00a419f8055008601040ab807501de03ea086c20d021912ce00e804a84e700dc19d421985660ac412882728037006c0f28218867b05ac19e44b1803612be08d804c852b058414a448989120242256c015092f028c02542e5815202fc0484189892e06cc0c4421984320b9402642778032038a062c0c5012104ae13b812a895700640ce8275063a05c20bac01f03d205d224fc1b704e9096e018818d00a902e616c80b88217083408541398272096a244c159012508f611e8166831311bc0c44481890a02e416c832084eb067424041b182e209d40d841b9837205b60c783128197028c0b640c98192032c09a448583aa127a061c0c301d90776076802f031606940ee40c3857e0b1c24440b7816e06e404540c18186030216bc02909090b560db80b505ae022a0b6c16d05a902e60c880b900a912a6018818d016a0264233c05508ce012a252c01d03c612940254267822e099a253c1fb040d0b560ce82d4894b0a1c0b94495834a05e2137c20f01c212520cbc17b04de065a251c01501ee126c15b804289430b141688468864f0b3416282b905a20c9a13cc00700ad056e0ad8279052911a60c98468891b123418c449f836606f224bc1b3092d12760b8830905f9126e0f3817288eb006417780e285bf0a2c23a41cd8516073216bc2df05ae0152124c24903e112660fd817c892f074c0de41dd857a0c240bc40e581ca077224ac1210215124e00e80e3833a05c2009c0e3002512460c381be891f0a2c15842ff804a0bfa246c2db036e022c0058312891700a40204489802a012a241c01d02e107de0d2832e83d7083418940858102021409a41dd83d607dc0ee44698052048402b433f8052015a02dc03900b50cee0fd8180865f00c40bc432d80520b141688056864f015c003810a85ef068c0bc40fb802a03ea133c16b090500d60b5803482e305ac0b8417582d605d20b7c16b02dd05ce0b5817284b7096c133417b82da05ea0bcc16d02f10b6617b82d8846f0cfc11b42f5864e0bd2189c33b06250c8e19d832c862b0cec1914189862a0622189c3130311065e0c6846880f3065c03c425384ba094a139c25d04e50a5612f829484db097413641ab84c606aa192c32f06490bfe09a8085025e01b215bc2ff057d00d600e811b03d20ada019c033006904ee08b804c806b00d409a40fb8086010409d80fa835b06b402042c385ee0b0a20cc185080f0a040df40df80fe076406f40ed805e0cca075c1030269003e076800f01d503060608134867b007415b42dd867a0b721fbc3f70132028c20343f7883202741fb4487857e0b1e19e82c6863b0c741978302835f06bc0e0421b8502086a242c2c7067a0afc199c07f0081052e0ed81be825704ac0a54237866608da241c01d03c60ada240c1d9037911fe03f8044808f01fc06d4045808e000402242f1833a0bc223ec2cb05c6037a0a4c12b029111ee0eb81ba859f0bdc16742e3865e0b8a23cc46f037d0246034809088ef0054026426984d20932021c01500850b7e19782de850b0a2c0e8428385060a14126447583f6089a235c281023a029c10d82e5009d0cae193832a80f301e40d5434187960274208433980520cd602682c7067a0afc020427184ba09c2160c33505810cde12e846a861b0c341e4832981461002186c09901360f6217fc33d05fd0bee16d82c485e305ac16ac01d05aa012a173c16b009a0b560b88287859e0bdc183426f861a0cd416a413382be08a207dc0fb02660d04173425785f60ce419b4245848a0a1a09ec25d04ae04f413742bb85760bc409941118222044c1ef4317884a045c1e6430184c601dc0ca81aa847b04cc1a082f883e7097423a41ef83de08f40f942f386520bbe19a830084eb0bfc19e83168247048c09982ef06720bca0a0c25d028209d211dc23b048e0682139c14104e511d60a1827284a7094c13642e986760ba2239c16b03c600640b942b7809a0b2415b830102e511c6165846f865e0c72236c16b03d2007c0b942ed802e03dc02142b985720bb2175c33d05d5039e00d80e7009911ae1288270820f0504083430986760c221a0c34105e111a6018805688cf0b14168c33b05a10b6e19d82da85cb0cac19382cc81cf039c164833505c9) (q (ReplayFast.packedGroup 6 0x94c1fe421b80c2095208ec20b045e047410d425583260f641ea83a502d609dc17e82e5079206dc189820b07bd092e178809d0495094e250804a849b005408c4041850206bc0204113860a0ae4089423d866e113a0b7c16f07b9004e0568012847702d412641b9813a09120d5c1fb093212e40d5412f8476123a07bc0f7025d015e0dc8056812b01e404a81aa82030b1c16e8101092d00b6016802b02aa08f2073c11d01cd004e0988012849f045c235818701cd08ee0b481088453097414141eb833a014208dc1eb05f9002608d8009011507fe2258273089d06b60ce849d0391060e25e81ad00b5039e05384710475002600480e682cb0dc41ae829906ed050615483728183060c060400f84a6003a037c02500dd04f61538360801f04f40a0800e81d30a840b2400d801a03a20b2c2a7055a0db20aec1ff02ba0dfc154836682bb0a8c150829b06c9014600e8050828f0094034826d028d053e0b0815d0455049614582b2802701a4012801300e500f601e812481bb11d423b40af84fe03740b280b305fe053a040c02905d9019e0128131015e020403341af813a06ba05cc289017104960928228846f02741d4419f82f204220cdc19f033608da125c2e507f105be0f1816e848b0b941d44243810605940844241813a0fd20b7c19d02dd08ee0538406817702ec0c8809d08cd08e61438108800700c40c68285000612a210fc21f01320ca210fc34107e9083e226844b045e113a067c0cf041d07c600e817282b3026c0f840dd814a037209cc1bf087504de17283fc81db0adc076410d826e04e2046c18b021a0c42038c08d02b201c210ec1e3043d07fe1bd837d053e0d8a0c0c169091d05f6131826102f905b60d9825e8037082c00d4157807a07fc0c04151850209dc0ce8156808712c4021412b823611da00dc22f003502c60b5816c80eb007404e81b700e901c60a8812a80df01bc03881310161081e0c381d3096904a6103838b004a0e1c1ca838f05e2025c0944207870e0e6401a838e83d30cb423b41bf822e0f520dec3e304fa0f7a04fc109014e027c1e441198326082c0de401f814a0464140801e80470474140802282670bdc07d404f809e0c82084c3d3085610a40998109085106be0db81af037d070e0eb827d037d04261d883d3085607a4205805f07d213041fd81c308ee10ac172842d036606441d8802902d609dc17e82d102120c4a0f4c3d3066e10aa0e1c2c905de09dc2154197831a065a099c01d09260c1c1678061092e102a05cc031031a04ca044c4ad014611f2043c19d0636070a00fc46d003e0c0c0c38478803f007c0f44085807e0222041c45107c610fc04383e3010612cc21f40838106115c0518417013a0b94202408388a206cc0428417087e067404183bd09560f8a041c05d07e2020c1f1408588a2074c22e80b9088e06cc21f8061077a0f8c00a839d073e067403a809d014e101421880690156021401a8426840b02ac04240b987c6081420b821d077a02e4103421d802a0772102c43f08a2124c17e830900be0812089c11304dd081e02e83f0840b07241f8413982ce095c09c411182220c5a0b8c25502e10216057808483e302d40ec819d036e09d403a82eb0631004e03484890025065e018828b026708ac113811f03ea065a092c1330249079e00a8117067106f608b8206812b01ec04a41a184b209140f84135826a093a0a4c11b083904d60f181e707a1021e16482ef0925020e24280a309020c84000804f859e125a019c277003200a41794023809e0b34165832b08de124410e401380d2021c0de81a1004600cc0a48083002604d20a4c069047605e40a441bd8472090a0d0c24b048206820dcc1bd05a504b608b820480970274025403980720602094c241049604a409681a100e502de15d82f88017026416d81b9001602da143c0a5050d0a0e14182b5056209ac1478134864f0ae408542ff828a0252049c06901250a1e14081c2841f028c1434205841e081216bc2d700950ade15b827685e70c1c16183328487090c0d0417b861205ea048c0ad0121081600e8326821b0b0c24540e181c204320b6c16d0409051e054814680db01b413b41e983d20bca12fc1910625087e10f8172802304c4008414780d20bfa008c011028d097612e825f05650fde167811708ed0ebe08b833c864f064c103c121064e01320bdc20703ea05ea146c20d05e508b6146822c80db01b417e414b84fa052a0bcc13107ed00be017817884d300d41d7424d8132036a060c0c100b5081617e827683db09340f68204835b068c05981ac840b04d4075826904090bce0b982f3043901b6184818a80230044036415782ae0c0a097c307058611fa043c087025d0bae00182db0945087e182832b043d06f6175810a8203000c25140fd820203f409a4093815a024a097c12f00d903a600880e881ff06dc04d81bc81d703fc07543f780d202b403640dd83b6059406e41bf836e02740df418384c2098c01c8182850f025c05083f7018a11820b8c19503410146028828702e11216051848482db06cc107816c8937067417343e580d202b4012813100e50b5613682fe850b026c16a408b813a022a05cc18d0171006e08d801a83ef006419941c9831a07da00bc017093505ee0c6817a817f02fc142407984c601e20d6c1b30391021601280848267) (ReplayFast.packedGroup 6 0x10240d7804104f6060422f40098026003c0068037002200740048023803e0b2c23780030106070c09b401f837e11da00ec013001a003c01b8011076606fc00180bf003a0b2c237833507fa01a40d7401d802a012c1fe4013801a10d2004c3c1078a075c0044011801e0034008801f006e10dc0c8801308c611941e181a50366074c00e818a8027080421981a503220724185830f06220b1c19282c305b2004c1df83a10746010a009c1b303a6004a00fc00d08760044007800d006e10dc21c83b30052005402b841d086a10cc0d981d30176023407383fd00fa067a00ec30f064a004e05c81c68023003c0068053004610e421d80370766000c014801500ae04a421b8435017610740d981d307fa039c0548066801309f41328008801f0f54006c00f003a00340088013088a065c018401380220fdc00c8307062209dc2418441031a073c15e802e8023000c00882e5080613042264011800600d4008824b0841004609483f7060e11cc13b81f108960e5c0ef833b094e00ec00f80ea801f0074006800f003201241fb8307062209dc220818b0891003e00e800d007e003c0088425063a004c22c4011801e00640b58035084610840ce82770936074c0d982fd0376084c12f400f800604a4007839b089a0bc404e80a70806051c217400f82520fdc183847304ee07c42258449072e077c19d81fb0322129c08b81ab0076080c0f48103047e03ac08f822d04e100361ef8003001e003400e83d707b2067413b82fd06060c2423784bb034603ec1e481b700aa065c041400f801a00741eb83db00da0f62006c00d003a00a401f8011001e00f416f83d90342020c0de81d706e9003e00c813502e60c1c161800e8023003400e803f0022004e01e806303550046006801d003204d40b98307058600a4007c3cd05da0f72006c3df003a003419d803b02fa055c24c81fb01ca04a41ec827705fa0c0c237800f034e007c0288226801f067424c816b07b606ac0b68207032a08441b7400d803a000c03283dd07b211cc0ce830308de004c087800d0106003c0eb826506e5003605f828b00d20f240db81c1004a025c04f81690262049410c800d00e607cc008401387ba006403a8083037a004a03ac3dd03c60064146806984f60a04097406582d60f741ec83db08e606cc0c8811a803b00dc00e83ba80c708fc124403d82ae07ec25381070405007600e803d006e09a202ac27d08f5007601b801d0775014614881ec803b00dc01e801d0006045c1db819d0372014200ec003003a0ee40c88055076a06b41db4055841a04a40bb83b7011208dc05380aa806300740018445089a020c0c68031033a038c0eb82fd00ea0c2409984028093111422681ad08a900f61d2803780c2000a011c1fb007a0cea001c003081a008c0018411033a00740018483060e0b3c09d8414806709f411982168047000c1e5402180020f8200fc293029e0742009c2330439000e001800107c2008400183d907be0764019819d074a05641e4802302de0c0c23782870212004c1ec81590792076400f402387b200cc1d2815907920f7c0ce81d904e60f5c00f8013020a04240528281050e021c01b8318803f0f7c1e6846d003e0c1408482b90126051408880e08043000c1ea400984660dec128837c8007000c2268003066e10ea001c00300c600740008009013212fc25484a5059611bc24f81ff08810026004833704ce112a004c02104e600240828023022e0f3c19e82c5006f077c0bd4023804209cc00483ff0882076419f819d059611bc00982388013002401a80cb084100262208009083d0086000823c8013067417d4003804602c40328069016a026421a81d9000606dc04d843300fa00dc1398021009210e40798009083a04e402a400983ca0022034c02307f90196011806900ca0eca034c081075501560458055096d019604c801505ad0156032819900dd008e03180b1004610d41c98021025201a40ec80a30026042408b80e7099606140d982cd058a0b2c21b82f505a20b8c0578083051607340e8807b0166031c06d805501fa01f40138048804702c40318435083a05240ec80a3012207bc21c81e500460424056834e8123028c0ec84b1059611bc17182c505a20b3417a838d072201a4000820104e610cc12d80b301220424073824f004602bc14381b5046a07840cd83308163000421e409b816a0404170823a810301fc0f340578256121c04040018162015c00083ca811305ac1db819d077206241db40578112015c08a83d907be07640ce809b01fe0f3204dc19307b2082c04d83c900260424143831905a2048413c8112822b015c129833700af015c1ea406380a6018a044c0530162018a000c0010829015e000843a800b01fc0ec80888003064c0908119022e0014000805682270a1c08a8327063d03fe08981748137026c05a848d01fd02ae03483b5070608140844067804a0e4c1fe810900d2019c05582d48163091410d822f025a018422a80b107750916226812d845e04b4122414780ce01a40558146848b08bc0308245041605ac10d83db055e0bf413b83a4848b08bc09683d8845f10ec03083d5049a0eca10dc21b045e09540ce806109060bf4168846902d6064c1dd820b062606dc1224255843608bc129c12d089908be030822f043502be05280ae845f10d41d9801505ca))) (q (q (ReplayFast.packedGroup 5 0x1132005c3af0001002604b8047043d001e01080010032001c1ec83d701da0f2a003c007038a00040108009066e01fc22080bd057e0b1c25f84b3080200940274009882200dc04b80470011001e0108001000e002c208806d0825002e0008019066e0774224400780420004220840f033a00a2000c43500b2008400b83d5081a007c25682cd05960cac237843b0002082c00884390036047420e8109000e10dc242800b03320f941fe40078002005c00f801108720f54010840d095a0b34195843b023a0b2c17182c9058200540518391071a037c007847f000e055419980f9052e00fa008c3d50042103400b801f00ae10ec000820b04420f54010840d002e007c25682cb08de016418a803900a200ac21b81d5065e063c005810900220ff403c80ad007900ae01c81f903fa07d4028843b0002082c1ea8021081a005c00f84ad059611bc17180a300b20c8c09481a70352037c0ec800f02c602cc025811f000e08a40e88109051210641114007804210341ea80a3002e007c25682cb05c6037c21d846f0106090c0e1802507f9000621e8001000e0124219400787aa008420680170075000621c843b07aa00842068017003e12b416582e305920b0400a80a300b20ba41c8838d01be003c23f8155066603d407c80070056000409c810a80b30f541628021081a12b400e4057818610ca008c183002101560608010807300e4008405381920042028c4bd0021013e06780108097016c0084049898a0042023c0c50021010e02c8010805300a40618442807b004402c80f1007901060ae80e900820a9414e8368808303a41b582ab070100a600a8028806f00dc208402589860042011c415022e0f2a00ec01d0021008602f8010803b017400f401780ba0042009c0f7002d004601080130082008c08b801109360072008c023022e018400f80dd0021008e012819d00460b9a020c3370021008e08b8022807f02dc0b3400f8146003a01dc0c3003f007c1d2805f075a00ec1d94033836600ca01ec4c9011d00ee01e803b076d00f608b83ba8077028c0f54037881a0bc41e5403383a603ba018c34506ba034c1a8402f80320764013c277033a01fc18381b10586068c0fb802702fd00a6027848480030004091402580020fca011c00107dd008600083ec803f00041d3401d80020f9a009c001078d004600083ea801f12b416582e303b2011a006c14b030e00ca004c0a30481000e1ef847307b900060048003000210f4000800308b600040018495089d00260108003801a10ec006800f006e004400980090006008c1d94003800602fc16f83b30052005400f82c905960b04237848b032e) (ReplayFast.packedGroup 4 0x16009800d000a1192009c1630025000e001844a80270074004801d004200541b8835f01aa036406b800306aa0d241a6804306ae001c0a98051004a0de400982ab00e201ac1ad8359029a043200ac017002a000200bc01d0042001c028801f0046006c01282b3002e020a012c07702860212011c021003a007c003803900a205f40008129008601ec115802301060acc0b8802507b2083c01a81fd04d6108402a8053010a01e4037402580220072011c23102ca076c227401f803a001c02880010032000c010801f00f6072c0b080cd004a012401183dd0146112a012c1cb052a056c12380948047000402484530066112a00fc01d000e00e402580f102be0894093401b803600c41a180d5068d006e03e803101b203441a94017802e04f41ae4015802a0f7a00bc2ad0281004e02082b5010500460ec8009000e000400c80268013008420a83cb0002006409d82c905de104413b800080070084000800d00061044011849a8007000c00680a10212000400980a30042001c186800908420f940bc830100a100360008021000e0f2c01783d88007005c1ec801100fe000400b820100060c1c161804501f207dc181846f05c60c1419583df03c60e141c481d902a2003406f802d01b5005e0008011094a005619b844c8023008401b400f8146)) (q (ReplayFast.packedGroup 1 0x2c0ef8117009a0b24160847f01e608240128349001a085409f834a801b004c1a24005801e001400682f10899003e006800f0011001600280210835) (ReplayFast.packedGroup 0 0xe800100220022000c0030012000400c8021000a001c1ec805100fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10199 : (runProg 5 (evenMask 217) (s10199,get4 s10199 0) p10199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h85 h88 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u100 := (R u104 (R u102 (R u72 Z2050 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2052 72) 102) 104)
  have u120 := (R u104 (R u102 (R u72 Z2053 72) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s10199 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2647,(R (R (R Z7337 u24 24) u88 88) u110 110),(R u1 Z3 1)⟩,⟨(R u74 Z592 74),Z3178,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1029,Z3635,Z1029,Z1029⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R Z5869 u120 120),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z2806,(R (R (R Z7506 u24 24) u88 88) u110 110),(R u74 (R u65 Z63 65) 74)⟩,⟨Z685,Z3278,Z685,Z685⟩,⟨(R u21 Z1164 21),Z3749,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6545 u98 98) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u121 Z2934 121),(R (R (R Z7654 u24 24) u88 88) u110 110),(R (R Z163 u8 8) u36 36)⟩,⟨Z761,Z3353,Z761,Z761⟩,⟨(R u91 Z1429 91),Z3881,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2354 u38 38),(R Z6844 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R u121 (R u91 Z3040 91) 121),(R Z7718 u110 110),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3470,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1598 91),(R (R Z5714 u36 36) u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2548,(R (R (R Z6980 u24 24) u70 70) u88 88),Z2548,Z2548⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z2699 u100 100) u120 120),(R Z7353 u98 98),(R u1 Z15 1)⟩,⟨(R Z616 u108 108),Z3211,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u21 Z1046 21),Z3642,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z6055 u24 24) u70 70) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z7633 u24 24) u88 88) u98 98),(R u1 Z89 1)⟩,⟨(R u74 Z698 74),Z3282,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3813,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,(R (R Z6767 u24 24) u88 88),Z2214,Z2214⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z2942 121),(R (R (R Z7673 u24 24) u88 88) u110 110),(R Z191 u100 100)⟩,⟨Z768,Z3375,Z768,Z768⟩,⟨(R Z1495 u85 85),(R (R (R Z5017 u36 36) u100 100) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2404,(R (R (R Z6920 u24 24) u70 70) u88 88),Z2404,Z2404⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3093,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z930,Z3517,Z930,Z930⟩,⟨Z1648,(R Z5747 u120 120),Z1648,Z1648⟩,⟨Z2560,(R (R Z7107 u24 24) u88 88),Z2560,Z2560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2755,(R (R (R Z7428 u24 24) u88 88) u110 110),(R u65 Z31 65)⟩,⟨(R (R Z666 u69 69) u109 109),Z3251,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u21 Z1101 21),Z3651,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1973 37),(R (R (R Z6455 u24 24) u88 88) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u1 Z101 1),Z2861,(R (R Z7642 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R (R Z721 u70 70) u110 110),(R (R Z3314 u112 112) u120 120),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u74 Z1350 74),Z3827,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6818 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u121 Z2973 121),(R (R (R Z7677 u24 24) u88 88) u110 110),(R (R Z272 u5 5) u38 38)⟩,⟨Z783,Z3382,Z783,Z783⟩,⟨Z1536,(R (R Z5258 u36 36) u100 100),Z1536,Z1536⟩,⟨(R (R (R Z2432 u103 103) u109 109) u112 112),(R (R Z6956 u70 70) u118 118),(R (R (R Z2432 u103 103) u109 109) u112 112),(R (R (R Z2432 u103 103) u109 109) u112 112)⟩⟩,⟨⟨(R u74 Z509 74),(R Z3101 u108 108),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z980 91),Z3572,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R (R Z5770 u36 36) u100 100) u112 112) u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7117 u24 24) u88 88),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2776 u38 38),(R Z7438 u110 110),(R u1 Z39 1)⟩,⟨Z673,Z3273,Z673,Z673⟩,⟨Z1113,Z3742,Z1113,Z1113⟩,⟨Z2117,(R (R (R Z6482 u24 24) u88 88) u118 118),Z2117,Z2117⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z2930 121),(R (R (R Z7648 u24 24) u88 88) u98 98),(R u65 Z127 65)⟩,⟨Z733,Z3326,Z733,Z733⟩,⟨(R u27 Z1398 27),Z3861,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R (R Z6824 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R u72 Z334 72),(R u121 Z2977 121),(R (R (R Z7682 u24 24) u88 88) u118 118),(R u72 Z334 72)⟩,⟨Z796,Z3390,Z796,Z796⟩,⟨(R u91 Z1591 91),(R (R (R Z5613 u36 36) u100 100) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2448 44),(R (R (R (R Z6976 u24 24) u70 70) u88 88) u110 110),(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨(R u91 Z554 91),(R u121 Z3144 121),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1009,Z3614,Z1009,Z1009⟩,⟨(R Z1787 u36 36),(R (R (R Z5783 u36 36) u100 100) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2623,(R (R Z7308 u24 24) u88 88),Z2623,Z2623⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2694 u100 100) u120 120),(R (R (R Z7340 u24 24) u88 88) u118 118),(R u1 Z5 1)⟩,⟨(R u74 Z593 74),Z3188,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1030,Z3637,Z1030,Z1030⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z5984 u24 24) u88 88),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩⟩,⟨⟨(R u65 Z64 65),Z2832,(R (R Z7507 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z686,Z3279,Z686,Z686⟩,⟨(R Z1173 u24 24),Z3750,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2170,(R (R Z6547 u98 98) u110 110),Z2170,Z2170⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u121 Z2937 121),(R (R Z7655 u24 24) u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨Z764,Z3359,Z764,Z764⟩,⟨(R u91 Z1430 91),(R (R Z4927 u36 36) u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2355 u38 38),(R (R Z6845 u98 98) u118 118),(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),(R u121 (R u91 Z3041 91) 121),(R (R Z7738 u98 98) u118 118),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u65 Z859 65),Z3472,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,(R (R Z5734 u112 112) u120 120),Z1606,Z1606⟩,⟨Z2553,(R (R (R Z6981 u24 24) u70 70) u88 88),Z2553,Z2553⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u37 Z2703 37),(R (R Z7423 u24 24) u88 88),(R u1 Z16 1)⟩,⟨(R Z640 u5 5),Z3245,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3644,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1969 37),(R (R Z6354 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z7637 u24 24) u88 88) u110 110),(R u1 Z90 1)⟩,⟨Z700,Z3283,Z700,Z700⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3816,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2219 u108 108),(R Z6769 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u121 Z2944 121),(R (R (R Z7674 u24 24) u88 88) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z770,Z3376,Z770,Z770⟩,⟨Z1496,(R (R Z5019 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2427,(R (R (R Z6934 u24 24) u70 70) u88 88),Z2427,Z2427⟩⟩,⟨⟨(R u74 Z497 74),Z3096,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z931,Z3519,Z931,Z931⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5748 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2571,(R (R (R Z7108 u24 24) u88 88) u98 98),Z2571,Z2571⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z2762,(R (R Z7429 u24 24) u88 88),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R (R Z669 u69 69) u109 109),Z3257,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u21 Z1102 21),Z3661,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1974 37),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u65 Z116 65),Z2870,(R (R (R Z7643 u24 24) u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z724,(R (R Z3315 u112 112) u120 120),Z724,Z724⟩,⟨(R u27 Z1377 27),Z3835,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),(R (R (R Z6819 u24 24) u88 88) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z300,(R u121 Z2974 121),(R (R Z7678 u24 24) u88 88),Z300⟩,⟨Z784,Z3384,Z784,Z784⟩,⟨(R u27 Z1558 27),(R (R (R Z5270 u36 36) u100 100) u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2436 44),(R (R (R Z6971 u24 24) u70 70) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩⟩,⟨⟨(R u74 Z510 74),(R Z3102 u108 108),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z989,Z3575,Z989,Z989⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5771 u36 36) u100 100) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7134 u98 98) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2777 u38 38),(R (R Z7450 u98 98) u118 118),(R u1 Z41 1)⟩,⟨Z675,Z3275,Z675,Z675⟩,⟨Z1114,Z3745,Z1114,Z1114⟩,⟨(R u44 Z2118 44),(R (R (R Z6484 u24 24) u88 88) u118 118),(R u44 Z2118 44),(R u44 Z2118 44)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z2931 121),(R (R (R (R Z7649 u24 24) u88 88) u98 98) u118 118),(R u65 Z129 65)⟩,⟨Z739,Z3341,Z739,Z739⟩,⟨(R u27 Z1402 27),Z3866,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2350 u38 38),(R (R (R Z6826 u24 24) u88 88) u118 118),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u57 (R u27 Z3003 27) 57),(R (R (R Z7685 u24 24) u88 88) u118 118),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z799 u8 8),Z3441,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1592 91),(R (R (R Z5668 u36 36) u100 100) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,(R (R (R Z6977 u24 24) u70 70) u88 88),Z2451,Z2451⟩⟩,⟨⟨(R u91 Z557 91),Z3158,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1011 u24 24),Z3616,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1788 u36 36),(R (R Z5847 u112 112) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,(R (R Z7332 u24 24) u88 88),Z2626,Z2626⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z2695 u120 120),(R (R Z7342 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u74 Z603 74),Z3197,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1031,Z3639,Z1031,Z1031⟩,⟨(R u37 Z1879 37),(R (R (R Z6053 u24 24) u70 70) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z2850,(R (R (R Z7509 u24 24) u88 88) u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨Z687,Z3280,Z687,Z687⟩,⟨(R (R Z1195 u85 85) u88 88),Z3754,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R u121 Z2939 121),(R (R (R Z7657 u24 24) u88 88) u118 118),(R (R Z166 u8 8) u36 36)⟩,⟨Z765,Z3372,Z765,Z765⟩,⟨Z1447,(R (R Z5002 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2382,(R Z6847 u98 98),Z2382,Z2382⟩⟩,⟨⟨Z406,(R u44 Z3069 44),(R (R (R Z7756 u98 98) u110 110) u118 118),Z406⟩,⟨(R u65 Z866 65),Z3491,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1622,(R Z5735 u112 112),Z1622,Z1622⟩,⟨Z2554,(R (R Z7031 u70 70) u118 118),Z2554,Z2554⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u37 (R u21 Z2710 21) 37),(R (R (R Z7424 u24 24) u88 88) u98 98),(R u65 Z21 65)⟩,⟨Z647,Z3246,Z647,Z647⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3645,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1971 37),(R (R (R Z6453 u24 24) u88 88) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z2857 u103 103) u120 120),(R (R Z7638 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u74 Z703 74),Z3284,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3818,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2227 44),(R (R Z6781 u24 24) u88 88),(R u44 Z2227 44),(R u44 Z2227 44)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u121 Z2945 121),(R (R (R (R Z7675 u24 24) u88 88) u110 110) u118 118),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z773,Z3378,Z773,Z773⟩,⟨Z1501,(R (R (R Z5153 u36 36) u100 100) u120 120),Z1501,Z1501⟩,⟨(R (R (R Z2429 u103 103) u109 109) u112 112),(R (R (R Z6947 u24 24) u70 70) u88 88),(R (R (R Z2429 u103 103) u109 109) u112 112),(R (R (R Z2429 u103 103) u109 109) u112 112)⟩⟩,⟨⟨(R u74 Z506 74),(R Z3099 u108 108),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z935,Z3524,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5750,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2582,(R (R (R Z7112 u24 24) u88 88) u110 110),Z2582,Z2582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2764,(R (R (R Z7431 u24 24) u88 88) u118 118),(R u1 Z36 1)⟩,⟨(R (R Z670 u69 69) u109 109),Z3263,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u21 Z1104 21),Z3666,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2093 121),(R (R (R Z6470 u24 24) u88 88) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2884 u24 24) u40 40),(R (R (R (R Z7646 u24 24) u88 88) u98 98) u110 110),(R u65 Z117 65)⟩,⟨Z726,(R (R Z3316 u112 112) u120 120),Z726,Z726⟩,⟨(R u91 Z1393 91),Z3854,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),(R (R Z6820 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u121 Z2975 121),(R (R (R Z7679 u24 24) u88 88) u118 118),(R (R Z322 u5 5) u8 8)⟩,⟨Z787,Z3385,Z787,Z787⟩,⟨(R u27 Z1559 27),(R (R (R Z5273 u36 36) u100 100) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2439,(R (R (R (R Z6972 u24 24) u70 70) u88 88) u98 98),Z2439,Z2439⟩⟩,⟨⟨(R u27 Z518 27),(R Z3103 u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z999,Z3603,Z999,Z999⟩,⟨(R Z1737 u38 38),(R (R (R Z5772 u36 36) u100 100) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R (R Z7295 u24 24) u88 88),Z2594,Z2594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2778 u38 38),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u1 Z42 1)⟩,⟨Z680,Z3276,Z680,Z680⟩,⟨Z1115,Z3746,Z1115,Z1115⟩,⟨(R u44 Z2128 44),(R (R Z6490 u24 24) u88 88),(R u44 Z2128 44),(R u44 Z2128 44)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z2932 121),(R (R (R Z7650 u24 24) u88 88) u98 98),(R u65 Z130 65)⟩,⟨Z753,Z3351,Z753,Z753⟩,⟨(R u91 Z1424 91),Z3868,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),(R (R Z6828 u24 24) u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R u121 (R u91 Z3029 91) 121),(R (R (R Z7686 u24 24) u88 88) u118 118),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z801 u8 8),Z3443,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1596 91),(R (R (R Z5710 u36 36) u100 100) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R (R Z6978 u24 24) u70 70) u88 88),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩⟩,⟨⟨Z565,Z3172,Z565,Z565⟩,⟨Z1018,Z3632,Z1018,Z1018⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z5848 u112 112) u120 120),(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2630,(R (R (R Z7333 u24 24) u88 88) u98 98),Z2630,Z2630⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2696 u100 100) u120 120),(R Z7347 u110 110),(R u1 Z10 1)⟩,⟨(R u74 Z605 74),(R (R Z3205 u110 110) u118 118),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1036 u88 88),Z3641,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1885 37),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z88,(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R Z7511 u24 24) u88 88),Z88⟩,⟨Z691,Z3281,Z691,Z691⟩,⟨(R (R Z1196 u85 85) u88 88),Z3756,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2207,(R (R Z6736 u24 24) u88 88),Z2207,Z2207⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u121 Z2940 121),(R (R Z7659 u24 24) u88 88),(R (R Z167 u8 8) u36 36)⟩,⟨Z766,Z3373,Z766,Z766⟩,⟨Z1476,(R (R (R Z5014 u36 36) u100 100) u112 112),Z1476,Z1476⟩,⟨Z2403,(R (R (R Z6889 u24 24) u70 70) u88 88),Z2403,Z2403⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3074,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z906,Z3508,Z906,Z906⟩,⟨(R Z1628 u24 24),(R Z5736 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2557,(R Z7072 u98 98),Z2557,Z2557⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u37 (R u21 Z2716 21) 37),(R (R Z7425 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R Z665 u69 69),Z3247,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1095,Z3647,Z1095,Z1095⟩,⟨(R u37 Z1972 37),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u1 Z92 1),Z2860,(R (R (R Z7640 u24 24) u88 88) u118 118),(R u1 Z92 1)⟩,⟨(R u74 Z709 74),Z3303,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1347 74),Z3823,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2236 44),(R (R Z6794 u24 24) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u57 Z2950 57),(R (R (R Z7676 u24 24) u88 88) u110 110),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z777,Z3380,Z777,Z777⟩,⟨Z1524,(R Z5172 u112 112),Z1524,Z1524⟩,⟨(R (R (R Z2430 u103 103) u109 109) u112 112),(R Z6955 u70 70),(R (R (R Z2430 u103 103) u109 109) u112 112),(R (R (R Z2430 u103 103) u109 109) u112 112)⟩⟩,⟨⟨(R u74 Z507 74),Z3100,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z941 27),Z3539,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5757 u36 36) u100 100) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R (R Z7115 u24 24) u88 88) u118 118),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2774 u38 38),(R (R Z7433 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z671,Z3264,Z671,Z671⟩,⟨(R u21 Z1105 21),Z3726,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),(R (R (R Z6472 u24 24) u88 88) u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z2929 57),(R (R (R Z7647 u24 24) u88 88) u98 98),(R u65 Z118 65)⟩,⟨Z728,Z3322,Z728,Z728⟩,⟨(R u27 Z1395 27),Z3860,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R (R (R Z6823 u24 24) u88 88) u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u121 Z2976 121),(R (R Z7681 u24 24) u88 88),(R (R Z323 u5 5) u8 8)⟩,⟨Z793,Z3386,Z793,Z793⟩,⟨(R u27 Z1570 27),(R (R (R Z5547 u36 36) u100 100) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2447 44),(R (R (R Z6973 u24 24) u70 70) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u91 Z548 91),(R u121 Z3138 121),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1005,Z3613,Z1005,Z1005⟩,⟨Z1765,(R (R (R Z5773 u36 36) u100 100) u112 112),Z1765,Z1765⟩,⟨Z2621,Z7296,Z2621,Z2621⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z2779 u38 38),(R (R Z7503 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z681,Z3277,Z681,Z681⟩,⟨Z1148,Z3747,Z1148,Z1148⟩,⟨(R u44 Z2129 44),(R (R Z6492 u24 24) u88 88),(R u44 Z2129 44),(R u44 Z2129 44)⟩⟩,⟨⟨Z141,(R u121 Z2933 121),(R (R (R Z7651 u24 24) u88 88) u98 98),Z141⟩,⟨Z754,Z3352,Z754,Z754⟩,⟨(R u91 Z1427 91),Z3875,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),(R (R Z6842 u98 98) u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R u121 (R u91 Z3038 91) 121),(R Z7688 u98 98),(R u104 (R u72 Z388 72) 104)⟩,⟨(R Z803 u8 8),Z3446,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R (R (R Z5713 u36 36) u100 100) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,(R (R (R (R Z6979 u24 24) u70 70) u88 88) u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u44 Z583 44),Z3174,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1019,Z3633,Z1019,Z1019⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R Z5850 u112 112),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2639,(R (R Z7334 u24 24) u88 88),Z2639,Z2639⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10199 ok10199)
