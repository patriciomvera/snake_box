import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s27882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309885) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 9371900836136794882072) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023044231) (lf 8855473108646722584676) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 8707601871202370748430) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 783709907374686232) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416805) (lf 9297996768450533867548) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 127555362160682) (lf 14698569875) (lf 14698569875)) (node (lf 16175194349) (lf 10335109146) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 1116999921515298860) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 8264916056523206393896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 9127067656) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 8707709969688055742500) (lf 16846119099) (lf 16846119099))) (node (node (lf 846763051944411276) (lf 1135032459752079460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311901) (lf 9371954890327439704108) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598678076773038304280612) (lf 6936714439023520940044) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3318163) (lf 130856782774366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 9150296715071022415900) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 1044933528968298504) (lf 1679555) (lf 1679555)) (node (lf 68727060930605) (lf 129751902421006) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 954848892238331932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 8486529180390187106332) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976631495) (lf 16577511494) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 129752707727386) (lf 2023651) (lf 2023651))) (node (node (lf 101165338640532) (lf 1135014320561684532) (lf 101165338640532) (lf 101165338640532)) (node (lf 2023591) (lf 8855392010868080934952) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 8781496930589865377800) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549869) (lf 12616957994) (lf 16980549869) (lf 16980549869))) (node (node (lf 122606218076311) (lf 6420169582758764707864) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 9371954891426951331886) (lf 106115557073053) (lf 106115557073053)) (node (lf 61029942616135) (lf 1062926485121531916) (lf 61029942616135) (lf 61029942616135)) (lf 3244303))) (node (node (node (lf 2483200005) (lf 3260783) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 6641602571436743295004) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679501) (lf 1071955127001006092) (lf 1679501) (lf 1679501)) (node (lf 9298226494919463764140) (lf 9932455956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1812111379) (lf 963857191004717086) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 6420223629252828135454) (lf 35737416622125) (lf 35737416622125)) (node (lf 712729) (lf 1071965574978715718) (lf 712729) (lf 712729)) (node (lf 7852564565) (lf 129749620178976) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 6862972516317008347180) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 6936615359831718608908) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114718431) (lf 1062952873400696880) (lf 17114718431) (lf 17114718431))) (node (node (lf 53328528793625) (lf 8855148807692109463576) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228341807) (lf 8855446063959214129210) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 8560280119092047478796) (lf 66527500755045) (lf 66527500755045)) (lf 3211553))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267570048622602) (lf 8264925057125391384604) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 12013748250) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994799) (lf 8781650059574266019860) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86321931657349) (lf 1080956278874701864) (lf 86321931657349) (lf 86321931657349)) (node (lf 417827) (lf 9297942726354516951070) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 6936615357632695353352) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 15838576672) (lf 2023655) (lf 2023655))) (node (node (lf 51131384602653) (lf 1080981571400237142) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126004372998078618) (lf 8265006130714777223212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 8117261023746805940236) (lf 15101321437) (lf 15101321437)) (node (lf 16980582625) (lf 127555966140476) (lf 16980582625) (lf 16980582625))) (node (node (lf 15235080355) (lf 8264925054926368129048) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 8855473099850629562452) (lf 35738356162593) (lf 35738356162593)) (node (lf 66528037642281) (lf 8117261024846317568014) (lf 66528037642281) (lf 66528037642281)) (lf 3211569)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 9150593950447406153752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 9298240003512342544486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742763) (lf 1044913185855193102) (lf 7315742763) (lf 7315742763))) (node (node (lf 352267) (lf 963853892469833752) (lf 352267) (lf 352267)) (node (lf 33538124849165) (lf 8265096193911231774748) (lf 33538124849165) (lf 33538124849165)) (node (lf 7852499029) (lf 1466416) (lf 7852499029) (lf 7852499029)) (node (lf 1974511) (lf 990876586591256602) (lf 1974511) (lf 1974511))) (node (node (lf 14429642887) (lf 954870335063883822) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 7822203205952626606120) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 8117306057544056471560) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727731888189) (lf 127554355527716) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 990895282651824268) (lf 1080990367493259366) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 95509714830349899919622172) (lf 9372080991117006307372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307497681061) (lf 76969035513868) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178761) (lf 8781641079862801956934) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 6420223628153316507676) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 98415686189068) (lf 1695939) (lf 1695939)) (node (lf 13429788191944845590572) (lf 8781695092272004923406) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105863866925062) (lf 1026927927893983260) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61026184060967) (lf 9371972895929856196636) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553951382) (lf 14899634270) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 8707854079378573721626) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 1116994971498381370) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 8265105207707556298792) (lf 4362543157) (lf 4362543157)) (node (lf 53332690034719) (lf 127552476479496) (lf 53332690034719) (lf 53332690034719)) (node (lf 16980484285) (lf 14764703786) (lf 16980484285) (lf 16980484285))) (node (node (lf 122606218043535) (lf 7822122132363240767512) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 9372080992216517935150) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608643271) (lf 8560136003903971360780) (lf 128108608643271) (lf 128108608643271)) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 7895981168451274506268) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 12013649934) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 891794094777827348) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 1116979578335592478) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 8412471989217083588638) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510256153) (lf 1071977669606621276) (lf 6510256153) (lf 6510256153)) (node (lf 16712114389) (lf 122052099309600) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521691) (lf 1035944475614822484) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 8486285994806401679404) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 666609712812425228) (lf 122610245099679) (lf 122610245099679)) (node (lf 9408965512754617893054) (lf 15570108464) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 53330676293661) (lf 8486258962213521129496) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341855) (lf 8855392024062220468288) (lf 8523341855) (lf 8523341855)) (node (lf 7584161895) (lf 8781650055176219508748) (lf 7584161895) (lf 7584161895)) (lf 3326241))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 26941055131685) (lf 9150368772665060474908) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714383) (lf 974880) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 84665616826394) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108257235077) (lf 783720902490964012) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466515) (lf 9150539910550412492830) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 5682263782215928414216) (lf 14967087323) (lf 14967087323)) (node (lf 16712114409) (lf 1071977664975962144) (lf 16712114409) (lf 16712114409))) (node (node (lf 51131384569869) (lf 1144031966183538774) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 9298023798844391161900) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 8781343810401557757964) (lf 6913040483) (lf 6913040483)) (node (lf 16712081633) (lf 8781641074365243818044) (lf 16712081633) (lf 16712081633))) (node (node (lf 55528357437477) (lf 7822257240352062128152) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238779568160) (lf 9298239993616737894484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 128108608659625) (lf 78068547059726) (lf 128108608659625) (lf 128108608659625)) (lf 3375413)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 6420178592157042720796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047012361) (lf 9372081028500401651824) (lf 7047012361) (lf 7047012361)) (node (lf 15906726115) (lf 999877188910448654) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 1116976279800709144) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9298113862040845713436) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184283858) (lf 135804450734128) (lf 134155184283858) (lf 134155184283858)) (node (lf 1974505) (lf 8117414153830718210074) (lf 1974505) (lf 1974505))) (node (node (lf 18143619751945) (lf 1080959577409585198) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023609) (lf 9297942731852075089960) (lf 2023609) (lf 2023609)) (node (lf 139103053766813) (lf 999873890375516168) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020088513050675216444) (lf 8781650068370359042084) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18144022421519) (lf 1117024662070427760) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665325) (lf 8265096203806836424750) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079461) (lf 999876089398771724) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178765) (lf 8781650099156684619868) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 98415686320140) (lf 1794243) (lf 1794243)) (node (lf 139104127639725) (lf 8781343814799604269076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353871) (lf 1134992877333479452) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810447) (lf 9371981903129110954012) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510272597) (lf 16577790056) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 8781713113267584204826) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 963877535526600768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 8855464068462118993960) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451415) (lf 8191345235418162102280) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664395965) (lf 15972810794) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581552459926) (lf 9150287705672744402968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 8855401024664405458996) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407143526599) (lf 120955675049996) (lf 131407143526599) (lf 131407143526599)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 8855211860285916020764) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449862223) (lf 891811142040076302) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567834670) (lf 108861583835156) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 29138736029715) (lf 783718703467708456) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446953) (lf 7895981169550786134046) (lf 62126769446953) (lf 62126769446953)) (node (lf 991329) (lf 1112519965682810988) (lf 991329) (lf 991329)) (node (lf 16443547861) (lf 990895278289027104) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025421) (lf 1135023663659057236) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 7084360466799689891884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 8117234002149041668108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833089) (lf 1044956066809086000) (lf 17114833089) (lf 17114833089))) (node (node (lf 10625756967207516225564) (lf 6862963498122637312024) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114341567) (lf 8265105231896812109908) (lf 17114341567) (lf 17114341567)) (node (lf 7047274537) (lf 81373390077966) (lf 7047274537) (lf 7047274537)) (lf 3309861))) (node (node (node (lf 2751668233) (lf 3359103) (lf 2751668233) (lf 2751668233)) (node (lf 33538124898341) (lf 7084360458003596869660) (lf 33538124898341) (lf 33538124898341)) (node (lf 1974477) (lf 12013830180) (lf 1974477) (lf 1974477)) (node (lf 62129856946281) (lf 1044919782924877850) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957885309074) (lf 1008900883859898412) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447573) (lf 8855446048566051340318) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846151899) (lf 81372987424776) (lf 16846151899) (lf 16846151899)) (node (lf 8389615675) (lf 11006197796) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 1135030260728823904) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 9150539918246993887276) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 846753699786391564) (lf 15772475619) (lf 15772475619)) (node (lf 1144052860462170336) (lf 129755660517446) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 95119098552483) (lf 7822284261949826400280) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559225) (lf 9372081013107238862932) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803301) (lf 999877188910317582) (lf 136905372803301) (lf 136905372803301)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 7822131141761518780444) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 9127223304) (lf 647179) (lf 647179)) (node (lf 1126030764565946594) (lf 108861181181966) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9887652997285959254020) (lf 756690508633669660) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365704188044) (lf 8855446047466539712540) (lf 103365704188044) (lf 103365704188044)) (node (lf 1098999269653364884) (lf 1044938479656304700) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 108861986488346) (lf 2056437) (lf 2056437))) (node (node (lf 84122774184073) (lf 1026919680415924276) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 8265006128515753967656) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 990866690986606600) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599005) (lf 122052099309610) (lf 16980599005) (lf 16980599005))) (node (node (lf 52228882915351) (lf 1144052853146370172) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 8412724199592309817390) (lf 139100906021037) (lf 139100906021037)) (node (lf 1099005867797004452) (lf 846753699786522636) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293453) (lf 8781713156148537688168) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 9150341751067296202780) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925259) (lf 891811141905858572) (lf 1925259) (lf 1925259)) (node (lf 9298240007368016167116) (lf 990873288056242196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171593) (lf 810734803673841694) (lf 1171593) (lf 1171593)) (node (lf 130853629116558) (lf 9298275991627431346204) (lf 130853629116558) (lf 130853629116558)) (node (lf 794711) (lf 15972884590) (lf 794711) (lf 794711)) (node (lf 8121131061) (lf 1062939679260966944) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043492070650799079562) (lf 1035935129564659776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 9298194933431208296488) (lf 12416622761) (lf 12416622761)) (node (lf 105784551419033653416149022) (lf 8781650052977196253192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14093884496544902529118) (lf 1071978764487606314) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18144022470681) (lf 7084261376612771282968) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592315) (lf 8855392020763685584954) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 130851279847436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293467))) (node (node (node (lf 1543626759) (lf 3408249) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962452104) (lf 6862972507520915324956) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1827023) (lf 135799618404372) (lf 1827023) (lf 1827023)) (node (lf 110621361574202983892762670) (lf 129752305074196) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 86321931657363) (lf 1008898684836642856) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124835161333678120) (lf 7084333437505344225310) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12691900407449786155032) (lf 639585916024897544) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1040503) (lf 13288128544) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477269) (lf 1008923977362178134) (lf 33537319477269) (lf 33537319477269)) (node (lf 855787295844221082) (lf 8264979109117012951084) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510338141) (lf 693631311247785996) (lf 6510338141) (lf 6510338141)) (node (lf 17114734817) (lf 1071984262045827120) (lf 17114734817) (lf 17114734817))) (node (node (lf 2885984291) (lf 8855211858086892765208) (lf 2885984291) (lf 2885984291)) (node (lf 12819226783) (lf 8855446078252865290324) (lf 12819226783) (lf 12819226783)) (node (lf 8121032805) (lf 693632410759413774) (lf 8121032805) (lf 8121032805)) (lf 3195179))) (node (node (node (lf 10268778629) (lf 3473791) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723179) (lf 8264979100320919928860) (lf 59927477723179) (lf 59927477723179)) (node (lf 14698586323) (lf 12012879914) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662171752) (lf 90170288537626) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10268893331) (lf 1035935128222482476) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 9372080983420424912926) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 8117261021547782684680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 11006246948) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386137229) (lf 1080989264223535204) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 9371909854331165917228) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 1062926485121400844) (lf 1876069) (lf 1876069)) (node (lf 1144050660901912768) (lf 129757136912476) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 125906229436579) (lf 8265096191712208519192) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 9298185957018279116896) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 738668407435853838) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359035))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 8265105198911463276568) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442498) (lf 9150621013826612281444) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449976939) (lf 78068547141646) (lf 7449976939) (lf 7449976939))) (node (node (lf 106507) (lf 783709902542848024) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 7822284264148849655836) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 129754385449002) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 1062934181702877210) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 1135014320024813612) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 8412490009113151242280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 999873890375434248) (lf 68725718556701) (lf 68725718556701)) (node (lf 9372081034554964132026) (lf 108862657576996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990878240020267148) (lf 1135032463510175844) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33538661785629) (lf 8486529189186280128556) (lf 33538661785629) (lf 33538661785629)) (node (lf 13134604255219359170596) (lf 90169349013516) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3416479) (lf 129757942218856) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 9297870667660967264284) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 1112516660436992008) (lf 1794253) (lf 1794253)) (node (lf 68726792429613) (lf 130851414065166) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 963856091493089308) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 8855464061865049227292) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 14764703795) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 130852219371546) (lf 2023635) (lf 2023635))) (node (node (lf 101165338640520) (lf 864793392365174842) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023575) (lf 9150539916047970631720) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 108860778528776) (lf 1826911) (lf 1826911)) (node (lf 16980549853) (lf 1044938474622779434) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014032031887) (lf 6641530511643681980440) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472877) (lf 9298194936729743179822) (lf 139101174472877) (lf 139101174472877)) (node (lf 108203214782563847118798886) (lf 103363488743436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 6862963500321660567580) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 806234502782550030) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007367613317292) (lf 891794094777778196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 1008893187278503966) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 6641584558137745408030) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885273) (lf 1112519963132674118) (lf 8120885273) (lf 8120885273)) (node (lf 7852564533) (lf 103358119936032) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236565) (lf 1008922874092453972) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416524441) (lf 7084333445201925619756) (lf 12416524441) (lf 12416524441)) (node (lf 123710025097375) (lf 78074720927756) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114718399) (lf 13288128560) (lf 17114718399) (lf 17114718399))) (node (node (lf 53330676293663) (lf 9150296712871999160344) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341791) (lf 9298239979323086733370) (lf 4228341791) (lf 4228341791)) (node (lf 7047274597) (lf 8781641047976964751372) (lf 7047274597) (lf 7047274597)) (lf 3244321))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532266470469812234) (lf 8412499009715336232988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165199) (lf 16576282656) (lf 13893165199) (lf 13893165199)) (node (lf 140203773452463) (lf 8781713109969049321492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339658901) (lf 1080971124227833896) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482931) (lf 8265006123018195828766) (lf 1482931) (lf 1482931)) (node (lf 6376087635) (lf 78074452492296) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 15972810784) (lf 2023639) (lf 2023639))) (node (node (lf 33537050976269) (lf 1117010364661170262) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 8486367059599694495788) (lf 1548349) (lf 1548349)) (node (lf 15101321437) (lf 8191048000041778364428) (lf 15101321437) (lf 15101321437)) (node (lf 16980582593) (lf 129754989428796) (lf 16980582593) (lf 16980582593))) (node (node (lf 1017911383462019235) (lf 8855220865286147522584) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 35738221944865) (lf 9150621005030519259220) (lf 35738221944865) (lf 35738221944865)) (node (lf 7584161833) (lf 8191048001141289992206) (lf 7584161833) (lf 7584161833)) (lf 3244337)))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 9150666008041444212760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 9298276032309361573990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 1062927584633110542) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155211) (lf 963877532842246168) (lf 1155211) (lf 1155211)) (node (lf 59927477723173) (lf 8412670146501176623132) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820693) (lf 974896) (lf 6241820693) (lf 6241820693)) (node (lf 16175177961) (lf 999883785980215322) (lf 16175177961) (lf 16175177961))) (node (node (lf 7895918115861830975622) (lf 963877534318641198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564857) (lf 8264925063722461151272) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 74770012258312) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727329366109) (lf 129753378816036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302559) (lf 1117019164512288870) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 7822284274044454305838) (lf 106115557187765) (lf 106115557187765)) (node (lf 134706081112293) (lf 846753699786473484) (lf 134706081112293) (lf 134706081112293)) (node (lf 3211529) (lf 8707863110767084290118) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 11745419399) (lf 6862945485923151052828) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 135799081533452) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314358828) (lf 693635708623208468) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9961593105864873598986) (lf 1080949681804935196) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61027123601455) (lf 8855473069064303984668) (lf 61027123601455) (lf 61027123601455)) (node (lf 1108003719927611542) (lf 15570108467) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8781641055673546145818) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1135009370007896122) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639465) (lf 8855446054063609479208) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 129751499767816) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980353213) (lf 14898937898) (lf 16980353213) (lf 16980353213))) (node (node (lf 122608365592719) (lf 7895909108658213191704) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905906333) (lf 7084387492795500675124) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407277777095) (lf 8707709956493916209164) (lf 131407277777095) (lf 131407277777095)) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 8264916049926136627228) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989319) (lf 9530433550) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 103364025614356) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 1134993976845107230) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 8855193846986918133790) (lf 35737416605737) (lf 35737416605737)) (node (lf 991317) (lf 1062977067421630568) (lf 991317) (lf 991317)) (node (lf 16712114357) (lf 129749620228128) (lf 16712114357) (lf 16712114357))) (node (node (lf 15944730714125) (lf 1080980471888609364) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 8855220876281263800364) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 666609713886167052) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114833145) (lf 15838576688) (lf 17114833145) (lf 17114833145))) (node (node (lf 53330676293657) (lf 8855193843688383250456) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 8855401031261475225664) (lf 12953575611) (lf 12953575611)) (node (lf 62129454243881) (lf 8781713105571002810380) (lf 62129454243881) (lf 62129454243881)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 9297942725255005323292) (lf 33538393350187) (lf 33538393350187)) (node (lf 1843407) (lf 2023456) (lf 1843407) (lf 1843407)) (node (lf 9372026984762365821102) (lf 846761396367786010) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136316053) (lf 810742500255236140) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661720085) (lf 9298113863140357341214) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853203) (lf 6051198663690790535176) (lf 14832853203) (lf 14832853203)) (node (lf 16712016057) (lf 1062977062656868384) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663780156267462668) (lf 1026943869671735392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 8265096202707324796972) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 738667307118886924) (lf 15504023779) (lf 15504023779)) (node (lf 16712081601) (lf 120959567364166) (lf 16712081601) (lf 16712081601))) (node (node (lf 55528894308389) (lf 7896044216647034552344) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238779502624) (lf 9372026969911710318676) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136905372803303) (lf 846754799298019342) (lf 136905372803303) (lf 136905372803303)) (lf 3391797)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 6641539521041959993372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 860169) (lf 9372081032898448162936) (lf 860169) (lf 860169)) (node (lf 16846266603) (lf 1044913185855242254) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094170578948) (lf 1116999920173121560) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304812884133) (lf 8265105201110486532124) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960574963860) (lf 127555362160688) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007733) (lf 8560136011600552755226) (lf 1007733) (lf 1007733))) (node (node (lf 2214797333) (lf 1080959575597277230) (lf 2214797333) (lf 2214797333)) (node (lf 1564851) (lf 7084360464600666636328) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 1044909887320309768) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020088513050138345532) (lf 103358119936042) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 52229017165847) (lf 1135039060579942512) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399665309) (lf 8855392014166615818286) (lf 103916399665309) (lf 103916399665309)) (node (lf 1099008067021611234) (lf 1044912086343565324) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3195149) (lf 8707908158857985982556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8412471988117571960860) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 846775145632071692) (lf 1925315) (lf 1925315)) (node (lf 132507057823917) (lf 81367081943060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892837519) (lf 756691608145297438) (lf 13892837519) (lf 13892837519)) (node (lf 131404458745999) (lf 9150666010240467468316) (lf 131404458745999) (lf 131404458745999)) (node (lf 712789) (lf 15839158380) (lf 712789) (lf 712789)) (node (lf 2007157) (lf 90162772344864) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 1008911878976176192) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 9150611973642008690728) (lf 8120705081) (lf 8120705081)) (node (lf 69825364451359) (lf 8560280116893024223240) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104127525053) (lf 1062958370958917674) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459918) (lf 6198817661073102192664) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298010295745849426076) (lf 8855446060660679245876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143297191) (lf 122055186694156) (lf 131407143297191) (lf 131407143297191)) (lf 3195163))) (node (node (node (lf 1006706695) (lf 3539315) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 9150359765465805717532) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989263) (lf 1044933529370951694) (lf 6375989263) (lf 6375989263)) (node (lf 110620845065368920025317422) (lf 120956211920916) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 878307491728326696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681343016) (lf 8264916051025648255006) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 794649) (lf 5460866824533992112136) (lf 794649) (lf 794649)) (node (lf 16443547829) (lf 1044938474622779424) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069837) (lf 1135023667417153620) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 9297969755648862617644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9371954918371161129118) (lf 8781316788803793485836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114800369) (lf 1071977664975962160) (lf 17114800369) (lf 17114800369))) (node (node (lf 10625756967207516225560) (lf 7084324427007554584600) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 8855401042256591503444) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 8117234003248553295886) (lf 66528037642341) (lf 66528037642341)) (lf 3375401))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 8855247889082935050268) (lf 24741897609229) (lf 24741897609229)) (node (lf 1974497) (lf 1112510065246175268) (lf 1974497) (lf 1974497)) (node (lf 62129856946225) (lf 1062934181702795290) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230218758660702340) (lf 1008913530458210348) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973625493) (lf 9298194927933650157598) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070875) (lf 8781316786604770230280) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 990882084149346340) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186381) (lf 1144037459983581280) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 9298113870836938735660) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504007331) (lf 9395503116) (lf 15504007331) (lf 15504007331)) (node (lf 1144052860462170304) (lf 130855172161606) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 99517145063587) (lf 8265006119719660945432) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115624304824) (lf 8855446079352376918102) (lf 106115624304824) (lf 106115624304824)) (node (lf 132506789388457) (lf 1044913185855111182) (lf 132506789388457) (lf 132506789388457)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 7895918118056491204636) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 12013600776) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 120955809267726) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 774704907143184412) (lf 10537246853) (lf 10537246853)) (node (lf 129753983254668) (lf 9150593952646429409308) (lf 129753983254668) (lf 129753983254668)) (node (lf 134155184283796) (lf 13288128563) (lf 134155184283796) (lf 134155184283796)) (node (lf 2007267) (lf 120956614574106) (lf 2007267) (lf 2007267))) (node (node (lf 101715094446217) (lf 1026927929504596020) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564823) (lf 8855301938875533361192) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 999873890375565320) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598973) (lf 127550328537130) (lf 16980598973) (lf 16980598973))) (node (node (lf 52228882915343) (lf 1144052856904466556) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 8855446057362144362542) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260004) (lf 9395634188) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 9297915703657241051164) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478226382986) (lf 1112510063635562508) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9298240007368016167084) (lf 1071938082556870676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155209) (lf 837756401438113822) (lf 1155209) (lf 1155209)) (node (lf 130854635823246) (lf 9372062967922403770396) (lf 130854635823246) (lf 130854635823246)) (node (lf 8120967255) (lf 1112510067527876678) (lf 8120967255) (lf 8120967255)) (node (lf 8389566565) (lf 3221569568) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539944263818) (lf 1080971125838446656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 9150666016837537234984) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664121374) (lf 8781713103371979554824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14093884496544902529086) (lf 1071984262045827114) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 35736342749213) (lf 7822131139562495524888) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592303) (lf 9150539925943575281722) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 8191246158425383026700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326235))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 32438747504683) (lf 7084333436405832597532) (lf 32438747504683) (lf 32438747504683)) (node (lf 1958095) (lf 135799618535444) (lf 1958095) (lf 1958095)) (node (lf 132507192090855) (lf 130851816718356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190675) (lf 1026913083346157608) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333661736) (lf 8264925058224903012382) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1794139) (lf 6051171642093026263048) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 14764703776) (lf 974951) (lf 974951))) (node (node (lf 51129505521685) (lf 1026938372113596502) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126004373065261234) (lf 8855274919476792344620) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051105) (lf 693631311650439180) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114734785) (lf 108864268189756) (lf 17114734785) (lf 17114734785))) (node (node (lf 2886000675) (lf 9150359763266782461976) (lf 2886000675) (lf 2886000675)) (node (lf 17114325167) (lf 9150593983432754987092) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 693632411162066958) (lf 66527500738601) (lf 66527500738601)) (lf 3309867))) (node (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964941) (lf 8412553052910864777244) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 103366105989162) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510992432) (lf 8707601877799440515098) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671562903) (lf 1080958477897957420) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 6641602578033813061672) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 8191047997842755108872) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 990882084149395492) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572181645) (lf 1080989267981631588) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311925) (lf 8855446056262632734764) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430972003) (lf 1071933684510359564) (lf 59930430972003) (lf 59930430972003)) (node (lf 1135043461647171776) (lf 130856648556636) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 99517413531813) (lf 8855392002071987912728) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 9150666047623862812768) (lf 1859779) (lf 1859779)) (node (lf 1080992019110461608) (lf 6936714440123032567822) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 9150548914451132366872) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583311200390) (lf 9150666049822886068324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742819) (lf 9529802766) (lf 7315742819) (lf 7315742819))) (node (node (lf 122891) (lf 864774700667502616) (lf 122891) (lf 122891)) (node (lf 59927477755949) (lf 8265006121918684200988) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 130853897093162) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 1071941381091835930) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671546503) (lf 837765197531136046) (lf 10671546503) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 9150359772062875484200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839366271999406669852) (lf 738665108498317320) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 120957285662756) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 1144039659006836836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570810925) (lf 9150611975841031946284) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132963) (lf 8117306059743079727116) (lf 130307766132963) (lf 130307766132963)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 15503532199) (lf 9371657643955939688476) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 1062947927477813256) (lf 1925325) (lf 1925325)) (node (lf 13429734148749317144620) (lf 8707754993589701623822) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879698046982) (lf 1008892087766876188) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189349391) (lf 9150611967044938924060) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609976533143) (lf 14765416540) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 8117459189826991996954) (lf 2023603) (lf 2023603))) (node (node (lf 101165338624136) (lf 1008908580441292858) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361316282518) (lf 9298113868637915480104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034775) (lf 120955406614536) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980549821) (lf 1062952873400696874) (lf 16980549821) (lf 16980549821))) (node (node (lf 122606218076303) (lf 6862891440528599253016) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472861) (lf 9298239972726016966702) (lf 139101174472861) (lf 139101174472861)) (node (lf 108203214755541699262988326) (lf 7305757406889440149516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 7084324429206577840156) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738445) (lf 98415820488718) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 1071938082556952596) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1026907585788018718) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 7084306415907579953182) (lf 35737416622121) (lf 35737416622121)) (node (lf 794709) (lf 1112516666074136668) (lf 794709) (lf 794709)) (node (lf 16980582645) (lf 393248) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236557) (lf 1008922877850550356) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 7822203208151649861676) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 8707502790911056789516) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114587327) (lf 14764703792) (lf 17114587327) (lf 17114587327))) (node (node (lf 35736342732825) (lf 6346436649659320827928) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341883) (lf 9298276008120105762874) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498665) (lf 8560289126291302236172) (lf 57731273498665) (lf 57731273498665)) (lf 3277089))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 8486285986010308657180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 417824) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 738675003700281370) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525703317) (lf 1116999921246863400) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532083) (lf 8855301933377975222302) (lf 1532083) (lf 1532083)) (node (lf 8255168603) (lf 8117206978352254140424) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 1044956066809085984) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026805) (lf 8855301941074556616748) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 8559982881516640485388) (lf 1843423) (lf 1843423)) (node (lf 16980517057) (lf 130854501072956) (lf 16980517057) (lf 16980517057))) (node (node (lf 1351717) (lf 7822230218754297856024) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 9298194957620464107604) (lf 35737953509409) (lf 35737953509409)) (node (lf 8121032745) (lf 738668406630514702) (lf 8121032745) (lf 8121032745)) (lf 3309873)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 6198817663272125448220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 860231) (lf 9372081023002843512934) (lf 860231) (lf 860231)) (node (lf 7181459499) (lf 9529851918) (lf 7181459499) (lf 7181459499))) (node (node (lf 1171595) (lf 1008889888743620632) (lf 1171595) (lf 1171595)) (node (lf 59926403915789) (lf 8855392004271011168284) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 2023472) (lf 121510330785941) (lf 121510330785941)) (node (lf 16175177961) (lf 1071941381091885082) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 1008901983371526190) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 8412499016312405999656) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 846751500763217928) (lf 123709890978005) (lf 123709890978005)) (node (lf 68726792364093) (lf 130852890460196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18144022454287) (lf 1135033563021803622) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187757) (lf 8265006131814288850990) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132901) (lf 9395585036) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 8781650087062056714310) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 7084306414808068325404) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 98415686270988) (lf 1925327) (lf 1925327)) (node (lf 139104396091627) (lf 84672327663636) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81605370723245044522893318) (lf 1116978478823964700) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060943) (lf 9150620974244193681436) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553853078) (lf 15570722920) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 8560289133987883630618) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 954870336271843392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 9298167911833444024360) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 130851011411976) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 15570108458) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 855771350710796430) (lf 8264843990133075312664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401697964) (lf 9297996781644673400884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407277777063) (lf 8781496932788888633356) (lf 131407277777063) (lf 131407277777063)) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 8412490002516081475612) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731143) (lf 16577052686) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 8117414150532183326740) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 1144001176099864606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 6420241643651337650206) (lf 62125695672361) (lf 62125695672361)) (node (lf 696345) (lf 1071984266676387944) (lf 696345) (lf 696345)) (node (lf 16980549845) (lf 130849266073632) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025429) (lf 1117009265149542484) (lf 33537051025429) (lf 33537051025429)) (node (lf 67624059232299) (lf 9150368781461153497132) (lf 67624059232299) (lf 67624059232299)) (node (lf 9371954918371161194702) (lf 6936642381429482881036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114833137) (lf 15972810800) (lf 17114833137) (lf 17114833137))) (node (node (lf 10625612834976808796184) (lf 9371702677753190219800) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 8121032807) (lf 5682263785514463297550) (lf 8121032807) (lf 8121032807)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 9371729701549977747484) (lf 26941055131661) (lf 26941055131661)) (node (lf 1974479) (lf 98417296883748) (lf 1974479) (lf 1974479)) (node (lf 9372026984762097385646) (lf 10335027226) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6641530511650192507012) (lf 954857688331354156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 8265105202209998159902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846135515) (lf 666607514460258312) (lf 16846135515) (lf 16846135515)) (node (lf 1121531563521933496) (lf 1071984262045827104) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86322065875085) (lf 1035951072684589152) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504365) (lf 8486457131592242069548) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772459235) (lf 76968632778764) (lf 15772459235) (lf 15772459235)) (node (lf 16711950529) (lf 122059079008326) (lf 16711950529) (lf 16711950529))) (node (node (lf 88253503491431971867082756) (lf 8264979098121896673304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208974138999439392) (lf 9298276022413756923988) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 132506789404841) (lf 9529720846) (lf 132506789404841) (lf 132506789404841)) (lf 3424565)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 6862900449926877265948) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 806221308240166920) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 1062927584633159694) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988890263601156) (lf 1134990678310223896) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 130303739076749) (lf 9371909845535072895004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 129754385449008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111830139851395718072385586) (lf 8707709964190497603610) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677893641) (lf 1116988374428614702) (lf 1677893641) (lf 1677893641)) (node (lf 1466535) (lf 7822257249148155150376) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 1071931485487185928) (lf 139103053717661) (lf 139103053717661)) (node (lf 14020088509751603462204) (lf 393258) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 34636831121423) (lf 1135043454868357240) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 9150539919346505515054) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 1062926485121482764) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244301) (lf 8781713149551467921500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 8486258964412544385052) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925339) (lf 12013633548) (lf 1925339) (lf 1925339)) (node (lf 139104396091597) (lf 846758097832902676) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842271574514024582) (lf 774706006654812190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 104465350049934) (lf 9298239962830412316700) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120885333) (lf 16577822828) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 11006148640) (lf 8389599349) (lf 8389599349))) (node (node (lf 102814874558611) (lf 1026926277485690944) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639529) (lf 8855473075661373751336) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 8781641045777941495816) (lf 69825364418591) (lf 69825364418591)) (node (lf 9335178535360133824700) (lf 1071977664975962154) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552427150) (lf 6346391613663047041048) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808193998979228) (lf 9298023806540972556346) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394310) (lf 127552744914956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244315))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 9297933718055750565916) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731087) (lf 1062947927880466446) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567638062) (lf 122055723565076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980732527781374738436) (lf 954870334661230632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795126824) (lf 8855211861385427648542) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967193) (lf 76974940848136) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 1062952873400696864) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569883) (lf 1144030866671910996) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 7084387488397454164012) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918370892693662) (lf 693631310576697356) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 17114800353) (lf 1071978764487606320) (lf 17114800353) (lf 17114800353))) (node (node (lf 10625756967207516209176) (lf 7822194189957278826520) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 9150548947436481200212) (lf 12819325087) (lf 12819325087)) (node (lf 7584161893) (lf 693632410088325134) (lf 7584161893) (lf 7584161893)) (lf 3457321))) (node (node (node (lf 10268778631) (lf 3408255) (lf 10268778631) (lf 10268778631)) (node (lf 59926403964965) (lf 7084387479601361141788) (lf 59926403964965) (lf 59926403964965)) (node (lf 131956429406412) (lf 1062947929356861476) (lf 131956429406412) (lf 131956429406412)) (node (lf 62129856913457) (lf 1071941381091754010) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957683957892) (lf 1026915282369413164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702591025301) (lf 9298239963929923944478) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569883) (lf 693629112224530440) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 1062939679261016100) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 1035953267949748324) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 9371900847131911159852) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772442787) (lf 990868890009731084) (lf 15772442787) (lf 15772442787)) (node (lf 1144052860462039232) (lf 122060555403356) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 99517413499043) (lf 8855301930079440338968) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 9150593984532266614870) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 1062927584633028622) (lf 136904835899561) (lf 136904835899561)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 8264852999531353325596) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 9127780360) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68727060930661) (lf 122055320911886) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11611119757) (lf 878296495806578716) (lf 11611119757) (lf 11611119757)) (node (lf 129754989961356) (lf 9298167905236374257692) (lf 129754989961356) (lf 129754989961356)) (node (lf 1761367) (lf 13289021510) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 122056126218266) (lf 2007251) (lf 2007251))) (node (node (lf 828746454143238280) (lf 1035935128759353396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023615) (lf 8265096200508301541416) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 1071931485487235080) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067180253) (lf 129749620228138) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52231030431759) (lf 5829873772398985314328) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 9150593962542034059310) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008067021611172) (lf 990868890009862156) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 9371702679952213475356) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810637) (lf 1044933529236733964) (lf 1810637) (lf 1810637)) (node (lf 8855504637150434525356) (lf 90169885884436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9530605704) (lf 864777999202385950) (lf 9530605704) (lf 9530605704)) (node (lf 1071961176664227982) (lf 9372080982320913285148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272537) (lf 1044943977214443590) (lf 6510272537) (lf 6510272537)) (node (lf 8389566549) (lf 103358119886880) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618171440365453450) (lf 1116998270033264704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 9298239969427482083368) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424395685918) (lf 6051171644292049518604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14093884496544902398014) (lf 1071986461069115434) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528793629) (lf 7895918115857467949080) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362592287) (lf 9298113878533520130106) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 8707754992490189996044) (lf 1908841) (lf 1908841)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 7822203199355556839452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695887) (lf 12013699092) (lf 1695887) (lf 1695887)) (node (lf 132507192058031) (lf 8781541973183208931348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235091) (lf 1026927928699289640) (lf 117108257235091) (lf 117108257235091)) (node (lf 434227) (lf 8412499010814847860766) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 639585916695986184) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 14898937888) (lf 2040055) (lf 2040055))) (node (node (lf 33537319477261) (lf 1026938375871692886) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227824150620029082) (lf 9150422824656682041388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 6936669403027247153164) (lf 6510338081) (lf 6510338081)) (node (lf 17114603713) (lf 120958896275516) (lf 17114603713) (lf 17114603713))) (node (node (lf 11208532131) (lf 7084333434206809341976) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 7047258153) (lf 6936669404126758780942) (lf 7047258153) (lf 7047258153)) (lf 3326251))) (node (node (node (lf 92919001325701) (lf 702645109250031640) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350181) (lf 8855274910680699322396) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 1466410) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662138928) (lf 8781388854094412939290) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10268893319) (lf 1080971124496269356) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 7084324435803647606824) (lf 134702322458773) (lf 134702322458773)) (node (lf 68725987057749) (lf 8559982879317617229832) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 1062939679261065252) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730837) (lf 1117018061242564708) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 9150593961442522431532) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162520101) (lf 738667307521572876) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195139) (lf 127558247841886) (lf 3195139) (lf 3195139))) (node (node (lf 125905692598437) (lf 9150539907251877609496) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 90169483231246) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3522875))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 8855446045267516456984) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 9150666050922397696102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 990869989521440782) (lf 8255283307) (lf 8255283307))) (node (node (lf 221195) (lf 954870333587488792) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 8855301932278463594524) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820755) (lf 417840) (lf 6241820755) (lf 6241820755)) (node (lf 16175194345) (lf 10335158298) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429708439) (lf 954858787842981934) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 7084333443002902364200) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 90169080578056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732019293) (lf 122056797306916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990895282651873420) (lf 1144039662764933220) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95507501207548606221221916) (lf 9298239971626505338924) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108474425509) (lf 8707601870102859120652) (lf 128108474425509) (lf 128108474425509)) (node (lf 3383707) (lf 130857722298476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 6346436651858344083484) (lf 11745419427) (lf 11745419427)) (node (lf 1679499) (lf 806229005090111500) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314407980) (lf 8707863079980758712334) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593097067773902854) (lf 1026906486276390940) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026184060971) (lf 9298185919634883772444) (lf 61026184060971) (lf 61026184060971)) (node (lf 1108007568553951430) (lf 14764925020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 8560280126788628873242) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1026922978950807610) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 9371900844932887904296) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 122054918258696) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980484317) (lf 13288128554) (lf 16980484317) (lf 16980484317))) (node (node (lf 122608365592731) (lf 7084252369413516525592) (lf 122608365592731) (lf 122608365592731)) (node (lf 103915996946589) (lf 9298276001523035996206) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777123) (lf 8117414146134136815628) (lf 131407277777123) (lf 131407277777123)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 7822194192156302082076) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480269) (lf 9529876494) (lf 15906480269) (lf 15906480269)) (node (lf 69826572574823) (lf 9932505108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161191059) (lf 1080950781316562974) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 8264898036627138740254) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967253) (lf 1112518865097424988) (lf 8120967253) (lf 8120967253)) (node (lf 16712114405) (lf 120952453464096) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477275) (lf 1026937272601968724) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 8264925065921484406828) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612375) (lf 5682263784414951669772) (lf 140202699612375) (lf 140202699612375)) (node (lf 140203773386943) (lf 14898937904) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528777241) (lf 7822176175558769311768) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 8265096213702441074752) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 8707863078881247084556) (lf 66528037642343) (lf 66528037642343)) (lf 3293473))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8855220867485170778140) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 1466400) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017710) (lf 84665214173210) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190661) (lf 1135014319756378152) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466531) (lf 8855392005370522796062) (lf 1466531) (lf 1466531)) (node (lf 6376087579) (lf 8190993954647226564616) (lf 6376087579) (lf 6376087579)) (node (lf 13872496543863466164280) (lf 1062970465587003424) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026797) (lf 9150449846254446313516) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 8707556834106585333772) (lf 1843421) (lf 1843421)) (node (lf 16980385985) (lf 8560280145480326545468) (lf 16980385985) (lf 16980385985))) (node (node (lf 29140078370853) (lf 7084387477402337886232) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568176) (lf 9150666041026793046100) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136904835916005) (lf 78068144406542) (lf 136904835916005) (lf 136904835916005)) (lf 3326257)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 6346391615862070296604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581641) (lf 9298276037806919712880) (lf 581641) (lf 581641)) (node (lf 16040960235) (lf 990869989521489934) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 1026904287253135384) (lf 1269899) (lf 1269899)) (node (lf 59927477723149) (lf 9150539909450900865052) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206549) (lf 108863664209968) (lf 134705007206549) (lf 134705007206549)) (node (lf 1974509) (lf 103364428267546) (lf 1974509) (lf 1974509))) (node (node (lf 18143619768329) (lf 1026916381881040942) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515671) (lf 8486285992607378423848) (lf 1515671) (lf 1515671)) (node (lf 123709890977949) (lf 9127149576) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020088513050675347516) (lf 8781641061171104284708) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52229017165851) (lf 1144040762276560998) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 8412580084404233699374) (lf 106115557187741) (lf 106115557187741)) (node (lf 134705812644005) (lf 990868890009813004) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 8560289170271767347292) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 7822176177757792567324) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 135799081615372) (lf 1695883) (lf 1695883)) (node (lf 130307900350637) (lf 8117261028144852451348) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671480967) (lf 1116999920441557020) (lf 10671480967) (lf 10671480967)) (node (lf 25841409253391) (lf 9298194926834138529820) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 15570231400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 8781650062872800903194) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 963875882702389312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 8486529186987256873000) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 8560181037701221892104) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527037) (lf 15838576682) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999886538786652302) (lf 8855139800492854706200) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401697948) (lf 9298023803242437673012) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608413863) (lf 108861046964236) (lf 128108608413863) (lf 128108608413863)) (lf 3277077))) (node (node (node (lf 738671712145571973) (lf 3391859) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128105521160329) (lf 8486276978811053899804) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181903) (lf 891790796242968590) (lf 5302181903) (lf 5302181903)) (node (lf 110621361578709332567834702) (lf 8781496937186935144468) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1220629) (lf 774711504212951080) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 7084324430306089467934) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120868889) (lf 1071986465699643500) (lf 8120868889) (lf 8120868889)) (node (lf 16980549813) (lf 12616957984) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069845) (lf 1117009268907638868) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665770) (lf 6862999537914772619308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265145767599913156766) (lf 81373255860236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114833121) (lf 999920069864292400) (lf 17114833121) (lf 17114833121))) (node (node (lf 10625756950164884652056) (lf 6420241640352802766872) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575583) (lf 9372026958916594040896) (lf 12953575583) (lf 12953575583)) (node (lf 66527500754985) (lf 6936642382528994508814) (lf 66527500754985) (lf 66527500754985)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 6862999529118679597084) (lf 59926672416811) (lf 59926672416811)) (node (lf 1843405) (lf 98417296932900) (lf 1843405) (lf 1843405)) (node (lf 1974385) (lf 990876586591125530) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 954870334929666092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 8855401012569777553438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853147) (lf 666607514862911496) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 90163175047204) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186389) (lf 1117015862219309152) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 8855392013067104190508) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789603) (lf 76969035431948) (lf 15369789603) (lf 15369789603)) (node (lf 16175079617) (lf 127556637229126) (lf 16175079617) (lf 16175079617))) (node (node (lf 88255274378863047984037892) (lf 9150422813661565763608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575613) (lf 9372062998708729348180) (lf 12953575613) (lf 12953575613)) (node (lf 136904835915945) (lf 990869989521358862) (lf 136904835915945) (lf 136904835915945)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 7084261378811794538524) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 806234502379896840) (lf 876623) (lf 876623)) (node (lf 16846282987) (lf 103363622961166) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988891270258698) (lf 711654512359882780) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304812884109) (lf 8412724189696705167388) (lf 130304812884109) (lf 130304812884109)) (node (lf 134154714497172) (lf 135805524607024) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023669) (lf 8781496940485470027802) (lf 2023669) (lf 2023669))) (node (node (lf 2214797321) (lf 1008905281906409524) (lf 2214797321) (lf 2214797321)) (node (lf 1466519) (lf 7822284270745919422504) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 9127198728) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599021) (lf 120952453464106) (lf 16980599021) (lf 16980599021))) (node (node (lf 52229017165839) (lf 1135043458626453624) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 8265105211006091182126) (lf 103916399599773) (lf 103916399599773)) (node (lf 1062977070778040484) (lf 1071933684510441484) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260685) (lf 8781713150650979549278) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 8855193845887406506012) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794187) (lf 16577036300) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 9932374036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171597) (lf 783713205909569566) (lf 1171597) (lf 1171597)) (node (lf 130854635823270) (lf 9372026939125384740892) (lf 130854635823270) (lf 130854635823270)) (node (lf 5839167513) (lf 15973376110) (lf 5839167513) (lf 5839167513)) (node (lf 8121131093) (lf 990882084149297184) (lf 8121131093) (lf 8121131093))) (node (node (lf 6862900449933387776138) (lf 1026927930309902400) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 9150620980841263448104) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664186958) (lf 8560289124092278980616) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 1062971565098647594) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 6420178589958019465240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 8265096210403906191418) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 129751768203276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277083))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 9371720694350722990108) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695943) (lf 1071955127135223822) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332299202606) (lf 127553281785876) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980840616371656237060) (lf 963877533915988008) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124835161333678124) (lf 9371720695450234617886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 991257) (lf 5682236760618164142088) (lf 991257) (lf 991257)) (node (lf 991351) (lf 1071960072789655584) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 1008923973604081750) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001394393243) (lf 7822257251347178405932) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (node (lf 17114800321) (lf 1062977062656868400) (lf 17114800321) (lf 17114800321))) (node (node (lf 1335331) (lf 8264916047727113371672) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 8412724220483030745172) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 6051225688587089690638) (lf 62129454227497) (lf 62129454227497)) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898317) (lf 7822257242551085383708) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430150867) (lf 1071955128611618852) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 738675004102967322) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822230220957885309060) (lf 1026927928967725100) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 9372026940224896368670) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846119067) (lf 84671522357256) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 1071946878649974820) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 1035953271707844708) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 8265105209906579554348) (lf 35738221977645) (lf 35738221977645)) (node (lf 8634112179769926238370) (lf 1044912086343483404) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1144052859925168320) (lf 127558113624156) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 125905692565667) (lf 7896161310237346398232) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 9372081014206750490710) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 738668407033200654) (lf 136905372803241) (lf 136905372803241)) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3293533) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 8855148809891132719132) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 16577003528) (lf 1695949) (lf 1695949)) (node (lf 62129722662957) (lf 127552879132686) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13758734477) (lf 783712106397941788) (lf 13758734477) (lf 13758734477)) (node (lf 1062952877763625100) (lf 9371954881531346681884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376054855) (lf 13288529990) (lf 6376054855) (lf 6376054855)) (node (lf 2007219) (lf 127553684439066) (lf 2007219) (lf 2007219))) (node (node (lf 84122707067016) (lf 1080971125033140276) (lf 84122707067016) (lf 84122707067016)) (node (lf 1368215) (lf 8486457129393218813992) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 103363220307976) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067049149) (lf 130849266073642) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87421577519247) (lf 6346382606463792283672) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 9298167915131978907694) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 999876089398820876) (lf 1892455) (lf 1892455)) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826474012186542088) (lf 6420241642551826022428) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1941709) (lf 1062947927746248716) (lf 1941709) (lf 1941709)) (node (lf 9298240007368015970476) (lf 8781388850795878055956) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 954849991749959710) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 6346436652957855711262) (lf 26941189365801) (lf 26941189365801)) (node (lf 991319) (lf 1062958375723958342) (lf 991319) (lf 991319)) (node (lf 8389566517) (lf 344096) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 1135012668542779456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 9372080988917983051816) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195735) (lf 639588116121894924) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816751) (lf 12616958000) (lf 17114816751) (lf 17114816751))) (node (node (lf 35736342749209) (lf 8264852997332330070040) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523358271) (lf 8855401027962940342330) (lf 8523358271) (lf 8523358271)) (node (lf 62129454243941) (lf 8191345237617185357836) (lf 62129454243941) (lf 62129454243941)) (lf 3178785))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 7895990175650529263644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 135800021188634) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 8781641052375011262484) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 1035935127954047016) (lf 117110136283283) (lf 117110136283283)) (node (lf 483379) (lf 8855220868584682405918) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 639585917098639368) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 15570108448) (lf 2089207) (lf 2089207))) (node (node (lf 51129505521677) (lf 1035945575126450262) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126003273486450842) (lf 9297996777246626889772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321697) (lf 84671790792716) (lf 6510321697) (lf 6510321697)) (node (lf 16980582641) (lf 122058407919676) (lf 16980582641) (lf 16980582641))) (node (node (lf 15235063971) (lf 7822203197156533583896) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 9298185950421209350228) (lf 1581121) (lf 1581121)) (node (lf 8121098345) (lf 84671925010446) (lf 8121098345) (lf 8121098345)) (lf 3178801))) (node (node (node (lf 11342651529) (lf 711652313336627224) (lf 11342651529) (lf 11342651529)) (node (lf 26941055082509) (lf 9150422815860589019164) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 108863664209962) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 846761396367867930) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429659287) (lf 1116987274916986924) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 7822194198753371848744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 8781343808202534502408) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 103365099356196) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 1117018065000661092) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 9298167914032467279916) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930430971941) (lf 738667307924226060) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227907) (lf 129757271130206) (lf 3227907) (lf 3227907))) (node (node (lf 125906229469349) (lf 9298113859841822457880) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912925767) (lf 9372026976508780085344) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621449384) (lf 8191093037137563779086) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p27882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdac3a983e712de202436b86b50bca217442d86e6803f0e040d981b7207a1c1421b808f0056007c217808d118606bc82e80fb035a153418e83190d121a44203877483670e040db903d011e02343ad81b3118724141c08437085e230c2a98e8a920b06dc1c08705086e023c015801f085e02344ab81af20ba03ec0d6831d06321d141e789050a99255e4ab8381086e109c217808d1c26154c23a8689057222dc2ae8f551e320ac47084e1392ae0e04213842f08ea1d4c26888c892af0e0421b8427085e070c745855312c6134449e88898ea611d20dbc381084e10bc8118889036e255c4424963884e10bc4abc75b08e924be78d8e1305623d62444c3811112255c260888c911324bc25c8888925f408c0e584d5097a258c3ab892ea0470e0421b808f085e0234811854d035e3a2c46088c3097a21fa811d023070210dc213842f2072154c74588c310fe11d43b584d5119140e6047808d079e041c0d6502387021c1421b808f0056007c217808d110a06bc82e854d0dc6041c0d68319120b1dd43bb86890d22101e376869d0d3612ac2db8406910b221449989051119221681190391109408e0e590229eaf023c7434381a0be0e047ab9063a0aa22f27abd05f011e022c046876f0eda15942b38e8b118e232405e85df20b2225c0c388c70e0a10e42138029002e0e841ce88b50c7e18846bf8f57049a082a82cc08f011641646ad815f1d110d4616f812906a1418616f8350a0bf023c0468565035d4176047808d20a30c3c18581ac870341542b3808f011602342b281af20b622ec466905106620f9c1b18381030e225a198c08f011a15940d7808b065e0cc4459887f00fe02f2828c6ef0db2023c0468565035e416c402887310e21cec32282b9116e192c82848bba0b6022c3f887590eaa22ec46388c90de20dac36b83330d6a0f9c404880b10ba203442d886f0dce1c3c2f085d30c36188445988c5116a07f414d505b87720efc45d87f1119941660a281491b39415e4398870a0ab15947455053a01e0f9a745c08f011a414c745818d1c21414e047808d031e065c6ed505188e6231a827c08f011a15840d7504d89ce066c096504b818204b2824c8051f35411e09690459f721e42821c107208311dc255503f863e06b281ec427085e11d281dc85d0fd91fe643987f8a073070c43f4905837e072c461489592e2072c44a43bb87720eec482503784420ad41858252a06b023c1ca8ffaa06708942dc5031879a40a23f5ce371a9e051471647838f061fac177502f8b0a1ac2816d01f05dd40a611082b4a0130f6c3344d47a012351a3f8c3d720511e163c287f085df0b741775009819e023c0459009011e022c0ab814302b63582815c2e3073e0cdc3678300a04321cc42b484da04209023eac84d0fa91516047808d0a8a06ba814c08f05ca1bf41b050279012409642e885a8cbf023432f5023838222f2182c2e30609197e32f82b8a027023c1729012a0431f54426885ea03f1fcc42c501781f60f740d641b381f60f3c0d641af835e0c6c0d95009a02e05940a78d549a8f023c0458d47201140760e7901b8f26406643187c0836f0f740db5009811e022c80c4d47a012351a80cd0091c5d405e047808b1aea38e40a58e6e9b833a9c6e081451dc940562b58592a0270f2c1ac41b7811e023408381b69067213441950118ad616e2807c8070fe721a43f547878f0e1fcc183482f90e620ba425c84d109538ae0af8e2aa01b16b4192500b8da60c0a6a3ce2b02be351a804c54b1a9205246a8454b82a6051471c41b78a9606da475c2e50dbe1bf435841e791d607a40f3891891d723d40f588eaa00f0b8c17f430385c60c0a802c08b0052005c108820f07520a726bfc08b1afe400e8008f1d051a3622800c27304ea3682789c28f1e253bbe1e0825b0de20d3e16f834e9aff022c15dcefd1afe09ec77742b985720c6415d49db93b6131c4ea47af90861eba7ffc477092d3ff627781389ff70b9437c835e9ff31b8c07f847709513fa636e86c71fd13fde17283589fd71b747fb459d8dba3faa2cbc6e1045215cc2db44958d321aa424a41258b2e1a6c2ce411f824a0c3c08f4ff7868a1b243764ff58da2164a7f9c34304ad126e1fb84068927124c34e849a9fe31a6435484909fdf0d0c7f6c0ff024509663a085650cd610d42a6425584aa0c3412c4fe9868a1bb24fecfe913fa28142588a089fd70d1c3764fe993ee280c25a89f893ef12ec26389f69fcf00fc13f8fe5812a3f8e16a8fe18f26218c3f0425f8112097a7efc8610fad3f763cb881d908620723edc229044e19a23c0c7810fb53f6e307843a8fa320a43e84fd98d06183c31e47d990c61f627ebc05b1fab0ab40544fd381523ed67da87d89fa313cc21d4fb1807e3ec404ac08301293f3e30582a704bd02a604280a89f9b0d141284fcb8ce618927e4c6090c493f1e18387e910e61fca7e2c031004616ac2034fc38fae21843c84fc180b602a27dfc0890152105c12f4fbd8f223eee430879c9f7321843d84fb78f663ed6431879e9f6720e441487989f6307bc3ca87cd90aa1f327d7c4fd0d7a1c427d6c0d901c200ca7d5c6e1044a0c927d4c3d70dfa0d727d3c3410245198e36f86631f4b08b42dd4fa39f46301c2eb8b369f4716fc2e28b3a9f4308942db4f9f81fe12a27cec06908153e6e194836507cd) (q (ReplayFast.packedGroup 6 0x16ea2dac6e10b693e7e3708fa08b6f1b842db440987ee1022202c3f7080915de1fd857683c70b9c0f148b588c23f12421c6e31f3d129e37184a6895f1b8c25744a98dc612a2256c6e309591a9635288b48beb17d47f448279086209a823c083029603048238098a0d7118421d505b89da416a834c41f08561462422c8291089017602e805f0649419e3018654a0cb1054831c70d0a0d1dd608b855f03a908560228774841b085400d820ca0bb067c192505b89d61ac280cc005001201ca748c24f064939ae3c087b88e6b1ddc39a87788f67218c3d9481ba032206a6aece6b1ae235740a48da69cd739ac0a2815f1d2139ae76881531cd5374e1438dd28f27218c3c9505987f210ea6f0c28704da3c926e9c26f1b1537366e9815502ce37326e9cdd3029a378245fc08f117d3ea61728fa8a0ab13a428c504f8e1a189a825c037047a02547f082daa0933f8416b42b38e860acc3355043925e1472811c3cf204606d26b0c3411d8604721aec2e507aa0d726aacd5502ba051c0b08d609aab410c0b481551aa9410e6ba81511cdd4106172835ca07309ac1418d94a0470c3c1f950218d62258c1fd843aa02f1f140e6500f87c60b5a3f3c8030fcd3f9e23b86b0909f213c34a4fe5809205b406280f49eb303ec1ec81ac9eaf1dbc52847ff9f721ffa7a7c1451e33063c2ae8ecd822e073a764c11300720352491c777124619aa3d5c8630f553b0e18d83f29d771e5c3e281d49d171a2423a4e138dc6410a708c11301a9383e343847489571534371810709551eb642a87ac9b3f088415b435b85ca0d6a69fc111083226560e687b18f6221843df4973869628523e4c8030f9125be371904092c7185c30a86b092af0f8c0e8494d853a291249fc0c101a524f634489338e8219aa39ac6c50e6924be37c835a92570fec358492986820fca492c11b0649106620c84152095248e15183df05ad245e14282831b791e6e401879a8f8b210c3e249058fc20b5a3ebc7d710c21f7a46cc8631035233637184aa919713a43a088c98ac6154a461c1610a0d230604780c51ff922fe06284f3027122f601b80949177105c41b48b98dc61b7c2a648b5862a1ab42db489584920202444c1450ed2030482347b790861eda392c34b1d7d1c6e38d87250d612216030849a90ff08e47f34873845a0ada41bc837012921c6386828f02d2189c7d98096903f1b9440f483985d20b9c01948379f66189a1f8c3f10649202e01b823d1fc91fb62d5849a8fcb20a43f2478d804e006422380a08eeb093c08d80808ed3020c01e815701251b9641488388aab0d0c09145518aaa10ac2a84359820612a217fc2e507220c0417f8359009a07d4062803287db1bbc36c864b0e750fae17180e306760c021c0c78d06c606cc00f808d10fe0fb437288bd1196416c46483eb100a21cc43887750ed222ec46388cd0db21bbc39d86450c960e023bac01f1eae050421b84270116147444246e587da21fc7ab8141086e109c217808d0252230428e86e50aa622fa372c427085e1fc4444892887db21fc7ab81b30dca1fb41f688bd025223043ba89228fdb21fc7ab81b3119604a4460892b0eeb1fc43ba43ed8f1a0d8c00f833307da202c406886f101221743f686e510fe20dc0678f5703661ad417788950fe21dd446088b9119a0bdc1c886ef116a1c3c30d8d7e9183007c045808d1bd222140cd85631d9122fe45f81531c1e066c7a748bf8116023469f819b1b3d225641b8f570f1a0d8c0a081b3003e022c1d883af05ee0a6c30d871509f6221243fcf57003e022c43f8884912307647d8488d8d2211d23cec79d10c21e22442cd6f02a63b1a43fc141086e109c827851c90b7023c04681ae906f007c0458d6f1eae052c7234815902a10723c6c08f1d0e007c0458d6f02a23b0a3acc08d20610eee42a878c87030ae445b4331856a08b433241b38366023400f8de9011e39a4198819b0aca3b22198c1b30aca02340d9808f035e1db446484d7099612fc43f88bf1ff223020d9c01f011a37a475d808f1cd2258c0db81af1d92066c81e868905723b3415888b6803f06cc00f8767003e06cc213842f0eca11d20dbc437085e154c81c854c803f007c2b28330803f007c047808d035e06da198c01f12e206cc81e876b09a226520d9c01f086e023c217808d03660cc40d7905d0702153437183bb12e21ddc3ba86910dda1b2426289508cbf408443845458f3e101e4318836877706cc198905d0702023c0468437035e10bc2a68107035a0f541db85230776101c2a284d1127915161988437011e02340d781b3085e0e042a6810720ba07240e5854509a222422a2c12109a222b407284c51299101e499892512de25cc37986d709ae132c39e888d128621c409080eb10e6412448b43bb87021d7c81e4381a0be0cc60d9801f086e022c217808d066222142a98e8b119640f43af86890d2202f403f88c9057222cc45b85e5125d0cc6831801f06620e040df88cb0ec2135c4644331803e023c04585650ace3a2c82c83311196416c44b87610306061c46480cf01ca038c1b188bf11720f9c35b900f05dd0e0682a887e836706cc2a2801f0e9e15940dbce8b119506ce81e801f011e02343a68759127e25c40e18895202e232a00fc08b011a0e040db8905207a06cc499801f0fe2197c05e807f0776236419787f1124a) (ReplayFast.packedGroup 6 0x45e60c58552a2ef0634053489184e622428bac7270a2d45ce233854ea2e318947d98094a2df00f404a516d83760b5a8b5cfbb0fbd10261fb856f0ad600cc204849b08be0d6244ac11b112945a62b1851ca2cf0a947dd8fdf1faa00248a351658b5e0c928b1c33b024145867dd914ea2bf13cc0da515d84de014c80082a50f021e94052515b84de113c84451598c1e19aa45fc1a5117d453621580b320d941ce369914c8fef41cc3fb515786b61bfc21d5155821a03ca89fc49f0a7120560438609102a1eec3ee913ea2a7001c039513fa27e04b28a8c8750e75453e02d844f014d45361029006a24b045c892514b8a7212742025149855a02aa8a3c60904de097a8a2c2a52287182412f5141827a438c09c513f801a097a7eac4551fa944f619686e6a2770c7c15b51398a3a146436686f50d6144de0609106a26b0f5409e51339fa641ea898c8290e1d125624a8618a1f7065c2ad90faa25f101c7e5512da13e43bc3d38820a25741ec7da8fc0a253063422a80ab0ca621143d250f380a643ca893c18d2085449602990fca24708a42b981e29f97180c7e54e91848e3a42843c4e1220e156c7dc9086a24311443fa511f86760c0288ec07f0421446e24690d0a23312dc0e7511788fe233284fc55b213d44561628b00a22705c4888c0c50279443e21d813d0dfe0d6a886c4e90a2d442e26e910a83f307e4019510b88a214e234ac7fd0d29442618581b0a20f063c273812c80cb182c12f406380c60194192505d83464172882c4e1031a04b43d881cea13313840c690990259440e01182109c23122c70851019f6a02aa87fc4c5099a073a87ec1970aba43ee87790f9839e43de3e287a2a1eb01ac19250ef88a643ba879c18d0832029a878c0c101a943be0cb80a6a1db0f541ad50eb80b6113c0c68145014e3ef404950e9817e04fa873c4430e5a123c28f50e58c1e3f460478fd0a1c70f544074fbf8676048a3bfc2a503b23efa068c1d904d207b4068877ea1c3111c14a804b0141437e3d78796a1bb09fc04a50db867e094a86cc453033602aa86bc08f018a03b486ac1f30065434e07686d501dd1be637c835ca1a3184c30886b0a19f03b407790cd8daa401a865c6d306094326393863ea0f7182c0ec907aa18f020c136860b117a1e6c40a50c5a0b61ac4309843aa0b30234234867f0c1e163482c50c38bb228e2826c60f08c219fc82650bfa1061e763ce807281ef114c85f40f181ee006407850598aee4162860c4f50d61160641888230b01416622186390e5a1c7482d90590d6142fe0cd80a6a17b1e447dd8832a1773ef47e050b98f26026285bc7210d6142d622190b38e4e18e2465c7990f221e047dd88caa163002405450af807e076404c8fc39f86213a856c83321571e7c3c980968a8f11f42a384a88dfb1e4404c43d787ae1bf43a4502f8b1640ba854c56b0b6d20ce1528fc0882f105c12f430790660c1a853cfc304bd429623b84a8a107115484150a38c1e19fc31e50a189c204c284fc4dd0a09424626e9090a13b1e6c049504187a6410284dc7410a9904060808105006542663db87a3014d425e0ec825ea12b1aac2cd50938b56100a848c5590a093f462328fd0a11f0184019508d854a422c3cf80a8a1171f640428609054a1074008825ea1130a947e99000a10b421412f508790321412842c7dd1029420e0298fd4a10316ac2fd507f80be02022bbc1df0aed41f635488cca0f70ac412f507988c6019c15180b490f71ff443d507782ca00f404c50758836141a839c8450ca541c67dc84e1025a003c3fa506f818204c2836c0c5027141362d58668a08f139c431504380a6029a819c2871179169e23084048aef161c2d38576a023118c03380b4a003182415282609ffb154c7e7c6fd07ae0d6a7cdc2ad1f8134fe0cd885513ef001c053493d8c060ab432a492f80ce1fb2465c0a90012097a444c2e5208521a6043888890cf050c69f4863807a411a430c2851ba509662328258856711a4159485d88ca24f242ac0872099214e13490008a97052c2a5485189aa27da12ec08904b9098e04482628b4b1b6c2d245a38db6168a132c08904c909860448260909f02247e7435385be0d4a373c6d70dcd1cf636c873c8e731b6439c473b8db21cea095c087025504c60438130825f021c097412d810e04b2055c08501550bb616e82ec814b021405240ad810a02b2053c085014d20f61dc8f9a8127020c04940978106025a04cc0830131203e172892e8fdb11843f6480d88ca232a3fec80d0ff9200e42e880e8fbb200c3ee47bb90061eea3d3c8030f4d1076431841c8027218c00947cb90c61f2a416c869109d20a64348866904721a441647fb90d21fea400c82910011dfe42a877e902f215440b47f590c21fd2409c8611079204643088228d2b214c34a480f90a21a5220ec81108391fde409841c8feb203c20e43078fee0c1a3bec7f5060d004e3be80128eff1dfc0094fc1889e02147e043ed878e0fb27f4c6e120650d6623f83589f8b1b848084fa5811e3ff209dc08f027504de0478136827b023c09e413f811e04fa205c3f70815100e1fb8402816b023405a4f9d87ee3e721b0c2e506c10d7e172835e8e931b7c3a44139811e04e2241c3f90905028604580a08ddb1b7437640cd85d20332180c2e3060116e637085b89f431b847d245bb8dc2))) (q (q (ReplayFast.packedGroup 6 0x43760ba80a08f6f07644274731807e4372052cf4b014a3cbc15387b6814b3d2c3488f83047a1cc40528db70cde487416a48c989d21164464524386aa0ada02ac05500e5490603380328e631f843c98f4b014a36dc01b92051e5d1c7e28e851908761cc438f848d125548e677081451d41488e141923901310b660ec8262814b3b840528ea1016e38840298f4b08820b64785804b24463e1c84182ad0f4a1e843f283bb248202840b68e5900720444039823d0d223e0a16cc7b700763d2c11b8ee1016e3884029866f21060ab43d287a10f461f941dd87c505b201cc0e58111037e490c9225253a1060ab492752238d0e488a290c14d031a0f8c0888520814b3d2c05b8e21014a420c3db40a5814a3d8c05b8e211dc21e943f28f4b0cde0f8c34486911f0e3e0c156823d05b1493e8b582d490cf012c927452190ce073487b9042814b02947bc817f016e3884912872b1dc2063482187a50f461f943e29245031a00e408881430c8614840e740a59dc23d2c05b8e21014a052405b8e21031a014c912904321321e9406087e5248b39640248f4b016e3884220868901423e1c1569244a44b11543dbc6891f0d0296029814102f23b8472c818d244a00e408880c10f6a1edc84c83bb0f46219c03982c50149068e0d180c5221d49461f181610ee9493e14880a0a49b0f7c1da524b8c1646ba924c34304a1491e18f825081a3022406852459e9619bc133924105aa08dc78552438282073c4ab81111ec605e472c52419e9619bc1338291201e3d8a91fc113039d22560238894a47b078c019522d8c1607641398653245a097a919d233015148ee08681d4a47305040a8816302d23a8472c88c11ef148de2198032832301640c880a6a46b434c24880eea4671e9442286548047008c2cb849aa463182c797522f8ca648b63ee8846a457167c2d08f712453115c442522790561e9c053522582e605e47508e59031a03048ff522388263e0a910cfe3012d487e6db921d84da3cba90dc34b02aa04c290cc18d03a21f043df87b31f7602ac0528415000e04b290bc16112ad485617b820a917f05bc45f521384860774105521181860464079520f82a604b2906cfdd012d482e15280a8a41316442c486b0a327108c8c95207843616962b485a4a40b09b404a52038b1a111c14a90a2a403083c10681df05f21ac28ffc4e1029204b28fec1610ab61374831514b89ba20447dd855b21de065c028914aa3f7110c21a862d0a3d47e61438094a3ef041c25451f58b1a18ea8f9c507213b427441044998d561a6c24c51f1887e15943478474a387470c04c51ef89d2158c8ba51eda386025a87ac44322e9047603490f4805b01fc1a1811c803700b400d80f296fb2df42678b6aa3d70d6c09e506b87ee41aa8f4c11113470bac4d151e782b239628f2c06708c61012849c4612125478e23985fea20703fc4664d8186360c2c0914d7d802a440a5fac04d01e62d560168210969f027414e4a419bfa38842bf8e1e870703a406e803286fb07742188437008e017c019437386fa0e0c1b98baa86f30de41b78a4106ca29121b7c37906d20dbc5a8437994862d3c1bc8b5496d309dc1418f131e392d7e6c08bf485172d4c1458b5f1b0e09c46ca4b5f84ee0a2477a428b96a60a2c13c828f1af92d4e8f18b6916a60d945af51e3a3c62d541b88b50a3c70dac1bd8b4e9e2709ec7894dab81d636aa07ec40f1edd03e607e80f9006547866218053182d477e395851aa3bb08e45984d81850e36028edc57f1b6934fe7dc8fbb08a634fa86cc68123493c062c2905a90a34364428879f000642e277ec103006536ae36a83029b0336047a082891df93606141827f1e012fd66c08dab04fa361a391c7230da2146a504c053014928165048bf5140613445024bf589ae134c5fa4a09897212fc2608a089f3b16c47ce4d81850e0a041428d80a3b310d421186810c7144f635c913ca3af1e144374aab8b9e2aaa8eac7f910c9474e2e485df0bc62cda8e8c6e10dbe19927dbc0690935323e02680ec93fb1034647485585ae45ac7e04851a1b2130e7db8854897b27f42618851097a12dc5ed485197aa13245fa44c3899e21442618bd0a39f473c8e885e30baa2cca8e8d1cf1676177460251cf8bbe17942ec8b30a39b01740404e8b88b63a2a8e5c48b2389472614386730c4d471e4fb812ca38b059404991c39fba14128e0c0610809148624285570a37146c2118520a37f0b5c3f087df0f263eec04a8001014944a61569128a37b05141438096a37702643cd8846a373122c84851b782360bc407651b58f321e9404a8001014d43ce3048262812700f40b280928c8704440a180c101aa1ea47dd8fb921e518ee31d84250c8520e6279813a8def00cc41c822706491bd637a86f7087546ce1a38122a3630f1c39d51af854e09828d6c0610fd945c601f857f22e146ae3799060a3531bbc39d51a78d2e1a8c24b43eb8d9e0faa8d2c60f0c7d468e34691a1887e11d28cfc4e908ca10ea8cec03f051a02528cdc001012546661ee8748a32f120c86847ef8faa1fba89ad13520d946562749172a32710d431e5191886a14628c7c0bf1f494636024817b0141462e279918982da41b28c3c037230b057c049518389de04f284dc465213546060a984e10a0945fe21a8638a2fb1aac30c401383b2004a8bdc6e50c49) (ReplayFast.packedGroup 6 0x1c3c199867312f1083e0f3892724e2023c04588f5041e404c7fd8b9d126a2604487837f058236647898f40841f079c493927111ea00a400b82f90426499c19788db05960afc49a820f121d0cbe014801711ea0be41099267011602341978935071e40c445383eb017a243c03f82c3111e25e40e3876f12d50cbe04682cf058225e448782b90d0a40da17cc08d206a250c1c98935114e0e0416582c111b6243c11083d30569079e938808b011a079c49a82f9074623d405e81b3041e243c15f82c311b625e41b4832f08e625aa1d1c08b24550be60f3893524e210dc213808b0052005c013808d05f20a7414d83a30742084405e88a700fe03b46a385670a390be60f3893524e2022c0148017011a23d41099267017a083c48782c3057e25e446d847300fe144a107c08d0eb20ae446d8689059a25e20f3d27105f2083c32e81e7111e0fac0df905f1189079e014801705f2083c109891911ea49c41dc83eb118a06ec45388051012079c46d807f1fde047c4ad80e50966251a404c08f0116023469e4805811e0234402880904f639ec0c68e009013023c0468df7031a39da402c08f011a0a341398e0b031a3a0a32ec65d12d5144e289896a8cbb083c48c82f911ea49c41f581c3039623141dc888e87d723d47608d6a87730ee4047808d10b6148c75c80fb121e06b416083dd107a20144c2420f85f223d4938820f07d6236c1658d7e8a27134c44743eb841e0be41ef8349065e25ac1f5888f09ae1334260897d128e256c3658761196a11dc7ff83b102fa12421f5c33900fe36ac4a38fef0966256a197c339098a134c4a38dab111d083e17c80170052083c19783698672093403f888f09ae0fac4be432f8116023405e42f9877249c4045836912f20a7414d836305f2202419983e906520cbc93a4333811600a400b808d08e602f44b581c90396229c44783a722390be604592710536079414e8363011a40ec81282f912fa0ccc7eb8919075207ec4c088db200a1ad416286e7121e173c15c865d12e90be604592710536079414e83630ebe260417c88db03f649aa17cc08b24e20a6c14e8029002e0234119900504220b1417c890f215a1a1415c4369a4e2022c1b4829c87d71b2c3764369a4e2144c1b48deb101240ec1a483eaa0531ad42f086e687d7022c939829a86d30d8c1b5836506d2260448c88a70e9e1d2c1f5896b24de25f26f5c66f0692022c0148017011a0a7414d8deb24c60e9c48c8211107a0b2448783db205149ce0f2927307521d2c48c897d06523f5a939c1e51302498c1d3926b92320ca435f82eca4c70f7c4538381075e0b440fd88da9bd7109c217874f08e9144e33783b9084e10bc4c2926b10ea1fcc3fd88290a26229c1b491ab0252231442d856508e9144e1ef834924e2022c931896b0a2626041b5829d074e37ac48c80cf06521afc17745138756144c939526387be49c404585570eee0eac14f927324c614541f589470992223a935c6f307720234935873b121e191415c527591b607ec48c5271811e10e4213868f0c721ca47fd89270e4e49c449a9273811e022c0c388a706d23572938c439084e1a3c31c8767207949be26a888e9faf1ae41764eb38d9e401a6b5c08b0052005c1098d6b0052005c47a82131d65038e07181209eb3038c0c04deb924e0d8c48c808f011626041d786bf0de23f5a402c80520ae49526eacde71bd60d2c6ea4d5781f606b269ecd3d031a355a760cf59051a09cc7604f59811635b413a8d789d73023c0468f589d673ae413d8eb2a4db415c8d4526b8c961bcc8d84b9d811e2e7239ec6ef0e7949a61e98360a4cf022c6bf829b11e949961e9866aa00b022c14d829d0052005c1089005074e0e044535263811600a400b829d0425498615282d6a4bf023c1cc8ffaa433052490c525d8dde0efc3f487f30f0a415c403886f0e7a0fa42ad8710a4673f7c7dc826104ba106c0068130a2031154880907aa41f1154919504589c2483c8228096a4ab1bcc39e523186721b4c0ff8302a4570e6c14e52258de614bc39e49718d9642b2096c9710259488e19e8300a15b0cf43764fd7830613ec3884cb5867a1b2c8034ba183b207b24b8c415014d250e1c59012840308044b8850312852e7e1dd8072973b0f4c7fb4b99828a063444b48b18e6618fa236c27b0131102613690ac8403080427f850112a1080645084fd116102961fb83f9220501ee0528d2b0d1202e415c86891f0e3d2c0528d2b0172388415692250d223e0c915866f00f63dc47eb87a5108a495203dc46d014a34ac030840509360fdc3448f871e9602e471082ad244a02ec6db847308e21a447c1922b1dc219bc6598cb500f615742af8f7f1ef2128427492312252194c750883f108e023c3c987a7087602a405585710002062c89c922302ee3d8a03dc46d014a34ac03084050d121a4401183f71f0e3d2c05c8e21055a11cc7c18ee1196a24341008b9d0ebe1dac3a98b9f171a2e841f083e308120d64019807b008e2c2c11c8f0a88131bbc29184a10e7a21d441487130e1e13ec35986bd09222e42100c90d0bb217942658b9916162e44092820108123fd28e0c45723813f8616d8fe1012d1676364859ca44f489c29c525b8f4e20aa92cc0ab22d60b5a89fc4dd227d495e0af8096a4ab48c4329524585aa0cbc16b5039a0723d8a90ec17f10cd)) (q (ReplayFast.packedGroup 6 0x4b461ea81b49b9f055c0ae8dcea59f055c04c52cd82de41b2965c2e305ce082a964c5670eed4b1e22b888ca1c723042a590e323e14a6e171929a8e23116438852c5869643cc006812aa58713e421d4c23a15e05a437e4c219846308419252c18dbe10ba95fc7d904bd4af636e86df0ef14aee382877aa5730ac4465c8cb01294ade845813ea16302543cc87910f023eec8589142a56b17fc2fe856b0b354ace2c785870d614ac621e85671d154abe0338404a2ab4a740c79154a55b1b6436d864ea55713bc0bb851ca5531c1427e877b07be075286bc2f721ad223621e8567111947c60b891f09977102c65d510d887a158488652a79afe36ac328511988a246aa585c55d161512c62589118a54b05140e7488f8ab6223a76ac151028a3b528efc17d23bd021e2258086a547417480852a187f6077c019529f8bb62a8a94ec145220d197e32f873a895f11dc2574fe39fc647e294dc33706493bd613f826d1de94a662288086a52f04540a780d4a52b031c24852938696492a3fbc6030fed4a4624e818b12b54a3e38681550a0d4a361e682b6927f051c08882eb127d19b6301866ca4231c3490850ad88ee210c07647b1828e42b43d8921ca22319cc8884995831e2654402528b8da21242944c603089a1fd220ec603089a1072943c113236d4a1637f835ea507051c856c34b21593fb61ac80f501de0cec7f652818e5645a293fc60904de189a857c089215d49f61f19110a4f70a9c8b852798466084293bc4db0aa518361a5814714e90d3612e825f069a18344165275828e07528b4c4e922d149ce1a48388a2230a9c13582d68b4705b488845818ad216042d14bf585ee2fd28aac1cf017e4552938c4dd11e9489608d9224a2770c6c89d526f9fbe451a935c37b07d5499e3ec9142a4c70b8c1738210a4bf0c3c1295255800647fa760c0031d8148d617182e70d3e1ab42c982108493011408c80c301dd090e1248243064948ce1a48264a457123c358522782de04f2585c49f23550b2e16582c1161548961798c8ea01f0a14807521d831e485290dc17d0a3145963048275212d085610a916509350f4e1e982b6a2e309ac8b851218c16448283cc2d7031641e290ac14712ad102e231840aa4270a148274fc984de3f22903c4e1240d48460ea881b0a15195615386548f6b044440287b90f6a1fc63e883bb0fe1481e0a48504a1bb111486e4247848e16b42fe51fb82ea47c6277851ea36f05640ea51b384d6051c1a5924b1cd642b28d5c18f09ce14e28c6c4070fc145c61f1814706960b5c91987dea1af03140b78c8e827705d4277813a810f021c86b508989e642228adc2f7024144de89c843aa2430a9c3295113879e0fca737c16d077138be0b0855b23fa206c4ab4e2b82ba07420d1c4ef0345152e27791128413152c104815702ca39ba104c54b1c5638ba0fcc20903f1447e17182e7042544760c49089030d44167ee80989da313840a985069c73108c21a863e88171b843718067081538d6221863b23f619020b1c16302d2059471a41639da2058c71c4ee99dae05a4774510188ee1242032c1d900c9431622190c4a1e3057c84f50d789ce1fd2857c4dd0c164482856c4e7031e04ba75bc2e905ca04f2732ceb702a6399284cc0c502de013417b80f4a11713dc86041a3811a23040b881a2a113031409f5087883e10b432050718da6401a82fc06708c6126a822c6e3020e0c9281bc6990d4e166281ac0fb0241407e17b820c8947040c251501382924262804c04d21ad40160a49104a00309bc8444ffb84de422a7f7c08720e11d6613487589faf0ac4880437382a641121b7c37306dd3e7e14691709f3b016c8ad4ec18292421a75cc26d215d24f6339893c90e3020c43843eb865a0faa741c4e1243508060a0820081fb104c07e46438072190a5b4c36316d139ee1438f129cef01148db4e0f84de400212cc68904b1251e2ba89469c0301149084deb808e484a6d5c3bf0e7936661e292549aff17149034d6b88b247c26aec4611f39355607f91b29a8f0f148d54d3d88ce06ac1ed80b4973b11148c64985888a48724c0c33b1b5525f607f896e8aef18542bb43598dc60d62458c443116125e607d81b492eb159c8d1496b8ce6194a4adc4dd0a71251e37f8618894703fc25192349287402433249358ad617a47cf492b809a4852493c68f0c7d23060b888c09233159c23a42e185c20b7401f81ec8c4b19dc312490f800e1f043d580d4911310f42b0888891eb157424f844b0a71236e06d8032918b014c87748a787aa443a447c4dd0a0d20f621d880987f224aa403c45b1c1d20160a191368fe7050c87847f180e600240f747e987ea137422587f48f17054c8f6478988a6452a3c2c19708a6156c26e92268eff012405047598f123eec3c587d90efd105e152841724151c462b084748dcf11dc253466d89ba4482333c6030ce2189232ec27f0131144e1e286f3069e21ec39d442f8cda10b433343eb9fae407c89e43e9888e02821dcc0c5026d0e8e07f812087031bc438843698d761bc430e870e866735546ae43318daa03ac88f432f866a1b9a17cc3c52449083e21c842f011a0cc415c41e7a4e2079c493820f0fe2261492f89810dde022c14e829b06c60e341cb839103ca24d44538919077e0e0419486bf05da1fa43f9878520ae201c43791a907d2) (ReplayFast.packedGroup 6 0x1c74316872d1079400e3358665045a16e25d6c1491e312056229815f10292eae460854b02e201a49684b81891627e25bcc27520f52dde0cb923e95af116423a4ad18d9a3ffa47dc1130fe511ee23d847902791dfe22382970efd1c56378870f23aa4182389c3391d651a4e38986930e2923a61718339064923860fd8cb4870b0e141ba8baa91a3117423a46b98d7240b489e43e787ce409c89e42bba0060aea467c8cf11d2234416188e091d30b3415f8910919f23ec46782c711d10dde1bb8b7715a614d45c0437786ee2b442958ad686ef14b42978b7886cf0d9c1bf837717594dce186831f02454dc60308080a66708dc792c23d1e1139360af81571c992da65b48f2486e30dc499950818d0e4202043c3f5010d24f622a893c8f6f09a43db5135818a44d29a0c3c5268148962239224a6cb1b248805029866a40a288bc10726c9040e08191168e3f05f438f488989d22222887c08f221d42160449084a403498c9005139886a44e2846c26f21192e7e11b80370e623ec43ca8009173d466e2af91eca297031489a86a2902b452c3c28791233502b6152845303363fec40a879f001602b29b7c5651ebd08560308214a513180c228896a9fdf0fd49444f4182a611540c68fef0f224614000800320253c9673d8f2504da3d0220bc001000a105a9b6c18d14394cb62c2932ca6d70a5431e41ef850207ba99bc675266d4da64a182b4a393180c8e4487f8cea0ab443f50bb855a42ea95cc42d0c71452622a9148a02f405c3d14fa584f64ae2034c069019210140838fa4a6cf100c7db90a4a6cb1504852536393f6135c5f34ef5850e3bd25edc03f012919c633885a10c0611343294bd59ed610347bb4bd197a212e42688bd497a32f4425f8bdaa6c336c42458d4ea6bf0c5c35784a8a6bb36bc02d8d42a58b0a34962535b8502360a927d24f015148fe2ae923ea6b3056c87d4c2f81260594617535789de05c428c53558cc208b498f512da1e2057c896882100021e6c8c2522789ee489a9a9c3e324b142c614382a521614d4634191a0a69f0044427534d82b6001c708511da23a20e2132cfb504c9486e2b0921aa697180c3399212a69319cc80753478d921bb29a2c1a50aa5489614b91ef8e524362745c5651d1547ae01b8098a0eb05cc4334a71888647ba2b9c2290ae616e23f7c18d229d18a604b87990f2e1b9440e90750c510e8e1a083a2847f0bb43f7823e8d47124c0629225011e1a5c1bc8ff1008e017435180eb02320c9412181dd042200cc36888088d47124c0628ff121a6435c248847923d51a5e34b86a286f31abc34f849086df0de41b7934514de0d9c538534586ee0db453a5343809a0bdc1095267a4ce1e7a709c4e92136384c40653418de60d3a3eec40f1a551eee136925682631eec3ee8130a677183c798409b862a0c2499d809b0b1a095a99fc69f0d5e0b8c174849101e94cf6002884e92671194499409b85ce0b8c14a90e10136084a99dc2e705c6012c14a820aa673324c1368c80a483023417382e907ee490299bc84f054e1f5e3eb82d4a66b09bc6165165987e09b46414c45a2ca0a9c1568c44875b0a4c1d6516b828a1022401c4871005459662b82a5190931ee8b2826d050631ea8b2c31506260c2418b8c2d04d630ca63ecc8904da31f28afc09d142127ce7da9164838327cc0e081b9150927ce4f981bd134d3ade8b5900e85cb0c4c18b82e505d204dc8af8eb6a2c345843c8508f87ee0b9c1748045211d4abe0bb92aea6671afc1c05331824603b2997c29707d14abe2778eb6a47b03bc19d80f4984709dc611446380ce118c1fb808d255e126c1ac85af24794cb62c590c4801f0514007532b82ba051474753298f7e073a007cfb92532003c8835227818a0d5c913530382c24c0a993c71b264b1dec3bb86eb0e8a0c92991c705106d45f6354917ca643429428f531f8ae216da98ec1cf12b620443df531b82b636c298cc34922393c062c58f00a62f09ec6875315828a3a6a989c42b0a3d4c4613d8094a61f069405a517389e606948b952ab88864aaa986c7270c754b96972851aa1d30d240c590e8a61713cc0d28138a61306948445307818a489a982c16726071c3428553018aca27e297fc6cf06094bf624589a8a5f7103c68052f98d3a12a297bd0d10c814b3e01e92cea0ef059483b8c2f985e1e5a29ec49f0a7948be305922f00c92e0e2bf8b82a5eb103476c52f39b6a10346d752f18082056417580d2a5df03fc25652c584f63bc2144d2c5051209dc77852c59dfe09cc79051b9807e00f471e4e6b84f24b12095ce6b025530be40e91b8985b30bc6168324970b36a40a38d7697072e0c58185cf17093aa60af8ea89ccb057c73252ed828a3aaa668c0fb219d333e6678cd106494aae39992aaa5d7150425452e98e564aaa973c69b0c3129265258a0f0a5a2922972c4ef03013b561a081209d2b1b4424886ab0b3104be095812f001a106c1314e739daa3a540ae8e72a5c7457c09e51ff874e03ca4fbc18d13ee47fa970c38f027d4b7e18f830d024143b68768fa4a5bb1bdc1158324826304c40068262a5b7155c8d152d9886a147a453c3f708ae023c062854b02e213bc45388c0a0ab158482a4ea9828a3aa2773cee702a639ca96bc18d23fd4b5638b86b08c831ccc22186408d471a8c2484e358e6638d2969c3d10cd5)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc78b45f79502295412d8d891e362da42f7c68b0c7508761e591971666038c6ad8f5907a229341b48a590662359c10e826b05060b0c15f85ef0ede146c54e8d8f09fa28ec03f86911fe517be55a837514f90876526833107962ccc0718d5b1eb20f448cb83691ace296419d821d1cfe131c525876f14a20b1c513858180fe048a1b4c57906623cfc2c08a55148e295c5218a3f0de246c44328faf06d229aa2c0cf3f0bde160431d45ef9e7e374c7b145818d1636a210eccb503ca0cec36583010662226c52a8a4714ae227451f86bd1542289c0f9822300ee095c2f785f7149e2944323821d0c3a1602550c2c70ed62942526c0e31ab63d64599919707a20f2c75e8f3f154232d452681ff0ed63d5c51f8a2714f70b1c5284a4d94f6298c526825b05860afc7918aa30bee28ca550cf3f06620cec76b8a7b14c62aa4526825b05860afc2898aa31466193403f82570bda2a8276bd07103fe3b5c7abcdd31ec616346d4cda904da3c8a76bca55148e295c5218a3f14a6289c35e91b110ae0cba75ec3cb06622ccc0718d5b1eb2359c75e876d098a2a7275ec33107962ccc0718d5b1eb2359c2658e7f94fe2ae41ba8a5294d73d5c5254a5994b229ac1ba8a3e9ceb1adc35e8ab88cbf1bcc54f8a6115122a6c54c8a310d6e192c32f85e1065d35b655d8a69156628e416390609ab702ec7df4d598eda17fa54eca791f462a725fcca330bc62a8a512c5d50bba28da358c6b114492f7e5ef85dd21852f7e55285e51465038e19d80e30796474c1e7833b17bd2cce8e983cf07960cec0a08b3317bf0ee40904b37888e18e2599c33b06620f448cb8b370ede1d9c5998bdf02aa2e740904bdf966e1dbc3b691d3067641cc6c0807f0bfe473c76f8e9f028e3d82599c141066639c45a5866b166642d483984430c7d2d2e20f9312966f05048e983cf232e0f441e5833122c60ee459b83330a3618f483487270eca19ac599c29d16662f7c5a58bf9028e05446b64bf99ab205747334b4b84f22fe473a8b4b1ab605747344e759ad2057473a4bf984f2051c0a88d6f169635ea5efcf3f1ba62f7c5a58e971dae05146d64b4b8ce60a9c5a54bdf9b1639fc0a28ebc96672ccc7b14b378796474c1e7814122c60ee41988b370a3605525ebcbd709fe14045ef4bd797ae140c5fc4e7380ea0bf617e80db01ce0b8c11192a1086210cc052848282ab39cc0aa8edb028e3a6a739cf5d1d1e05247674b37811605048b1833106763acc59b8b9d1ce607d411180751f4d2cde0a0833b1d66458c0738b3703f64df259bd1630282039c59b937d888202820aac16102aa39b259bc7650ec60cec1e591d3079e05048b183b920e6473c2ff8b36a6eb0a948b852e3963a140c59652d9883e108c2a951d386760fca8cbc33b079a0fca81cc3cf03613e961e6822b2535033619d80db0199229645288ac9f470dd45254f678c520f42452c8a1098e2292772c15d02a239b2739c42108621462599ce7316653b4e06d81209d2711543018fa49ce3109496c4d799566132c5464d67948e29dc1ba8a90980f1d8c3b6851a970b301c5c28d64980f301c749815d1ce1301e0a881451da510062008482966f2cdc7698e9302923d9a59bcb371ce205547724b3782c2051c7534b35966e474c2e685e516692aae2d9860f08c20f4433545cb8b962aac51a85c7146d2aae2f08aaa8b9728e455985cb1559301631f8e39232d300e1e78a948d6317342f28a348907120c38186b087a31b7c1e8929a9803036c950822307ee16e259dc3cd0dc208b494d4b37a3a6301c2e88b3a952b2a540d64a259472174455645db8af2176c5124b339ace051c6bc40cd86021a740664b2f965e170c2ee85d9166d2cbe59785cd0ba22cca597cb2f0bca300a2efcfa3180a30042ef8c02980b17342e48c049f47170c2ea85d9180d2a5697181368c5308a431445db8bb6174c4714a2591ca26442eb897e8b9f173c7d18c0526ea300a314c22f04450f2e19d83cb07e514be147870d0c5114b6512852d152614d454f452d8a5e14b454a4a25943a286c2958a2490c3218481c52479496295427e8a4691b707e4838422381ce236a10fc223043d44c637883c52352144c43a826f226100b61a1802d00fe491a8d8c6f30ff2415c9a082a723614a5e01c848b252d4ca60c68d3f26514dee7dc87bf247d243e0cb90fd121e48fa991d323221943be7de90eea5ab13bc7564ebba30e057c75d5191832e4522389c1fb0e25087e10f8032a1a315bc0194fdb9516132c5524e3582fa38d26f5c2f71bd516163458584924f10fc4934f25811a11a47ed463d884a46422c2c58521a21c842c5863a8b0b18f431f858b0b0a4b5268cc03b00e508ee11d8efb1e4a342211dc23b1ea208dc699423b847208ec68c53798afe3dda8ead1d51dbd2be635586a709f11c963928e6c95c32bd4570864b15f14b0e01881e30d561a9c2ba92c2a6ef1aac34d8490a6eb172c5994ead87ee4dd2598c197031a3ab22e7d3770b9e2cc42e08b348b9f176c2e78c00a6ef17842e385d3165d47568ea8ee0a6eb115c21d51d58afe3ad28c4c5ef1fd1455e323902c9f4319147d0513d81fa34a283dc3590066100408484aca0c3192c816c73b0cfa409e4258878907b01bc091477f82f21dfa396c31906160942098c13110411c7627991890b46069c83a91568c5b) (ReplayFast.packedGroup 6 0x146c7d389710bea179c1f7875703660f2c2b584fd057607cc28f83c309fe0a8c217852d058e3b1c7448f53028a0332296caff098a2c0228fcd9d1b1e13fc15182a7085e370a27fc4ff098a2d1c47983b689ff2d1447783b687872dbc2628b7a83e707cc1e1827f04da3bca1e1cefb04e63c5a15dc51b0a0213fc1e182bb059a3c546cd82731df10f0e1e18d730292357a27ec77f0b350f0e732815f02a609cc73342f985f236c21dbc3cd1f4a1bda181c3fb084230142cd42dfa6fa02f215dca8d153213f455a416582ca35cc98d8d4e841f08246af8db1029e353a0dbc2fd036d07a60a4936c836f01f41cd839d22c6039c9be82bb00fa083c1ce839f06760b8c2c081e9036e0fbc3b6865f076e36d20f4c33b22c601f417b85810576083c16f839b073a0e7c6c18db723b607a42398d5883d314040f484fe8577458c073807d041e0c0c1cd839d26fa36c210cd35b0575083e19d820f024105960b28e5302ae3b6a0b2c15f02ca38da107c51f06060b7c03e839d07160cec07380db05ee160410782190bee14b41dc9307180602bc1e19123165e3bac0af8f928bef2f7c7c1452d9d523b9a10cc07b0bfd083e03e852d0a3e0c0c1cd839d07160e7c19d82e30b9e17dc10782190d2217fa10cc07d05f60bdc06d80e701220e741c5833b021a0b8c6628f091ea208649bc8b9f011e0ee42b58d33079e0f2a107c2e3067601f41cf838b073a0e6c16f851f0a5a0bdc2e785f701220c0c8e7820f165e16f407380db060601f41c583ef0d124a6c2cb822f07864c1c17c45f78a0217dc32fc473239d17de0a9815f1dbe39b41db83cf0771173e52984cb148d14b616f807d22c60bdc04883d081af00f406b43b78ede0eda28fcfa700fa0cec4b8812107de1dac3ab807f00ea120c2fd41b797ae06da280d2470a02147c5bf45018a0614045b544ff89fe14b428084fd145d13fe5928b2d09fe28ea2b5d307244e4302296d2e31461147e27f8b72841f1b846488c3b198e31cc13f8b82836706cc10788ce890701f417d80db01ce0e6c1c5839f05c61b8459d929b04520f0c2008703101218a446781b2880310e491b43c3886e10c401943b78bfe3eac2fc4303876e0bf47df807d073a301c181807f23c50d4603e82fb01b6039c1c5839f06760b8c1e5821525de120a181c33b1da60edc03e839d073e0c0c2b0843d108611f49904303867601f41db83030dba0c84370876f02420bdc12985cf19610c0e1db875d00fa0cec18182fb02410c0e03e839f073a0bf41c08fbf1ce20e6c1c5833b05c60f0c1a8830301ce0fbc1e543d19dea0aea1e5c3fb05c64a6c02e81e100650e0621383ca86a31a9c1fd86ab008e48041c08351079710dc28f43c3a0b6120a1dbc07d073a0e7c17e851a870310842138351808e01dc86a430185ee078c11142fd867603ac09042f9a62a3b6a16fc07d073e0e6c347863a8433370474f814902a635da0f9cd9d1b0a09a46c740d782ca024c86f80d6836f2a9c54584fd152d064e2138421043d01f619d807d06320fca071c3c306a103363258649156101f60c985bd12e2064c0718d5b1eb2033459991d3063a0f441e58331067606dc03e8219084e108421184250b7a0b8c5ef86b10da6236c7e2856b080101f62de833b04a63fcc03e807703fe07cc16f85d9115e22b401942df9152079c01942198326038c6ad8f5916662f7c19d86d320e606dc0c985bd01c6356c7ac8b330d62405486c90a8836f0cc459980e31ab63d640c9833b1d6640ac3b38765232e1b3c0db821901ce16f40f98ff300ee177c4528c008433465c59980e31ab63d640c986cf06763acc3b291cf036f16f40ff85cb1f8a15ac2db8aab2029064e0c9876303261d9c0718d5b1eb22ccc8e983b7232e0f441e581b70eca0cec091833100fe134410c421da5b22b5a10cca790cbe2a7a0dbcb3301c6356c7ac8a9b1666474c1e780e31ab63d641e88abb079629fc379919714d2064c1db81b70eca418455941b794fe2aec5348a2105f221d43fd81b70432294c142826b05060b0c6c98d950d162aca10ccabb0de61c4c3b28d6c836f3cfc9a0876504b62acc52982c70e2628e20ccc8650701064e0cc83cb07a2474c59980e31ab608740c98fa722c606dc150868f0ee106de198831d03ea3d6445282fd00c21dc40fa8f59079e08640db85511efa1a2c14e41b7863a0cc497781b71ce5086629192ef0a5906660c9833b043a474c18e83d107960cc43658cb5060207d43b5812300ea40f417e41938676087483980e31ab63d6459991d3079e0edc8cb83d107960cc43b7876d06d2064c52e8a1114da29a45318a670d821af4514832f10ae415c39e91a90a4614d4322864714be299442186ab0bfe16da0c9c33b066241cc7ed8331076e0da435d85f7156629f450f8ab703261af451b41938de20b7c36b8219066a0cbc42b87f920ae1e1c39e91a90326066473482a706a517de19883690d760cec2fb8abb0d7a28f410c8335065e0b1c42f87d5107a090235ec1fb00fe1cb22fbc61d0c960fb443c884b0cf10da654884cb157108760718d5b1eb22ccc8cb83d1079629342bc836914b208742fb876f0c761af45408a55156a096c30f8f1c8d7b1af43118b691b411af652b8a510c960fb430e90270cf517de1988d6714b215e428d8a9d0bee13f46ce8e890d7a290c1a58f168d7b)) (q (ReplayFast.packedGroup 6 0x1ab434f80db0b26033206dc5bd0d1219bc06d8c49052215fc63b91e104810a46344861b0b7a1a7c356859501b6311458641b78d1219bc65b82ad08aa180c329883f0f2606dc61a42238d121a44352422183fe1a24337831506260c2418b82210d221a3c6668c531842332c15684552106014c927879f0f4a036c3c984070fca0b5c45e8c3d019a012c2bc8c81259618ac800829106d63262110d22904421a443448ccd18a632f47848c810f6e1e043d28f9a844307fc0238217259618cc348923483ff19bc34482330d220c2418a8257044248a40ff89fd044632da0ffcc93199a314c0ff8cbc84b7012c148911e84830ab422a924e844731240ff8c9c844317b43524217808e498a100c5691062208c2c141ff80b6113c156924e83e73f242a2920a836f2f6c63841b39f9220d441d8fbb1fbe1e6c20b91f883271f6484b40e7882230e2071c5cd12fd036e999831506260c2418b8c210472305a066c04b24c501f615289f3106501de7d3807d0676456c03b40a5814a3c5413d8d9a814b09bc1438d8c80ef038c03e8077019a06dc369839b073a0e7c19d900b1302477c05280e700ea036a073c8a5040207cc47688f1098e23fa052c3fb086616642cd868b0149036e0db833b2016036c07380330ade1b4c2c0859903261a2c2cd419380ee033403e839f0ee23d9c2fe40e3836e1b4c03e839b073a0cec0458043014201d421081932016038c27e41938676456c03e40eb89e64c1a071c56f04450296210863f0b3501de17e80cd00fa0e6c1c5876f0eba03ac1a780e300ee140c24180a50dc2064c57f8b7516e22d5c5b69029078a191c93688568327140c1cd838b073e0d8c31081b318c6325c0ff815b1c72317c9838c5a814b120c075834f00ee140c071875d00fa0fbc17e80cd07360e2c1b1929b042e3efc03781930c4206cc0ff80a5162a2eec81483350bc22132052c2210d6a2fbc0528d4717c61fec59d887507da2e52110c6f10e1e1c5443583c5204a2fbc8148b2683ff05240a9814f1ade3b2c3bf8e3283670b341618b23164e2c5458486b5167644c43238b1e83272bfc5ba8b7116ae40a419a85e10dde1ad41e2885710be216482b87d510521cec12086730e1d02961e286471a8e21ec8d4407780fa0fbc17e81b7073e0cec052895112a6064c59281ff2462039c06d821f2536094435080770601064e03e8363073e0bf41a780a507162ef43ae8bf105761f4c0668bed07362dcc07183ef06760b3419a85e1024601bc120821704364a6c3708be4814b01f41cf838b014a03342658bc4814b038c3ae876f00fa0fbc066839f014a304c0c9929b0dc612d45fb419386760484190807d073e26644cd839b17120cec07380db0c52087c1db8c0d167e10bc5d48649059a096c78f40a581c60d3c075875d0ede01f41f781b707360e741b183c50de60c0c42b832f0e7621d43fd8d470292054c0a7835103664a6c05292310442039c06d842f032602846bd41b38da61a8462c8c2b05ee13f2052c07d07361dbc3ae83ef03660cec1908121024601f417b80db01ce1d743b783ef05fa06dc369839b073e0cec17183cb014a13f41db842f1af50d463ae876f00fa0fbc19d82e30dc23eac1c0432f819a01f41cf864b0c8e0d441978ba71676302a1a8c1b700fa0e7c19d835117462ce40ff822100fe09421a8c2e316763eac58843038ff2415c1a840e3869e03ac3ae876f05fa033403e838b073e0d8c1b4830310ae1fe482b80e30a0630441a88bc281c72fac5dc86f31a8e366407181270a4640e45734369981e140c5f34303869e03ac3ae876f00fa0fbc17e839b07160e7c1b1833b05c60c0c1b483c10a062c84110929b0dc612fc5e943c18ede132c5f443698782140c5c38b3d174a30445e18fab04b60da460443c196de2c845c98beb17723eac12d8be106d31934289430380fa0e7c17e876f06061adc35a8be8869f01f41ce876f019a0bf46bc807d073a0e6c06682fd0b9e0d3c03e8363073e0e2c1ce80cd05fa0f0c1b486f10c421c3c73a86b5151d0d3e03e8363073e0e2c1ce839b019a0bf43b7875d078621ac432886d204a1fe442583c1046613fc29686f120520d3c5348b3b0b96147a296c07d05fa03341ce839f15720cbc548451f859a40a43108aad1576191c33d44ff94a640a452a43c190ca415c171833b00fa0e7c1c5839d0736033417e83ef0eba0f0c27f83c114ae289c1e291a91f56191c52744ff94762af47d583c50de61cec3238aae8783219482b87f900fa0d8c1c5839d019a0bf43ae83c3090628f41e083c523522cec3238a3489070cec2c043c394ee132c53f43c1947a0f0c514434f84b60f041a743c384b64d021c0d29b045e120c090435180fa0e7c1b183c50de6038c6a38d990e76049c291903915c22bd459d864715e50cbe35b830285771bcc3fc905701c6351c6cc82bb15d50c0e2f2832e8577049c291903881d70cec09080eb00fa0bdc3ae876f07de0bf40db86d307360e741cf833b1ce2158c09188b105761a842cd42bb80fa0e7c1ce8381169639c417b80db01ce06dc369833b05c60f2c82d83510b2903ae03e82f701b6039c3ae876f07de03340db86d307360cec091807f00ea06cc24185fd166a33141e58598814b029418140cd8eda01f48b182f701b603ac07381b70da61dac36e839b073a0e2c1cf833b05c6) (ReplayFast.packedGroup 6 0x184c325438584d64a4a1bfc37f0709234e2258b0a913713a444d48cf868240d21bac3751ddd22c622d9350915f10f482a43cb88fa0f2a035c46100d522a60a291548f9b4af499247b580721ed2068c7cd01a122962ad931c913b109489c489b887a486a43dc15b1c2121e601d893e90eb050c4ca441d87ea1072319c3fb07ee4622094c1291cd9066e0cd8e6c8be717cc31981fd024921b625f8966847f171410d8365047d21ae3b78e40829b21ac0a58da3029a357a435ce4b1c5a05446a746c785ee0a6a2f8c6cd07f212422c9c3fb0d8e17c42c9486592c212cc4a5485f8d9212422cdc6c70b352166052921f1e95215e1e692d290a7187447b484d9d8a3a1c0a18e468e3f21846cd8f131e95176e4bd862313250f9e2ed83e68e231c7c7bb43d18e2221341e882b11e29213670282a71c19212e7a28f29054a386a418c3fb07ee24e47f488d290530fec1fb89771fd22372411c98b0ba625da166c3290599202e2e1898281c7170c07147fb9e861fe6793826d1b5d16861fb8f4d0b423d0a3fac3f71eb616847b247eb87ee3c9c2d08f308bb317644c547d79f0a3cb41588e1e8fab24042e688f88fa70d2c7514787a20a141a3b7c44f0c551cf63d987d91cd51cee02d82ad0c06483a37bc16f092516ee11285ba87cf25ec46e85e112fd080e19483e6825b00340048fb91f7604b20fac1f5040600ca0fcc0330dee07e40f1472d892e443238ad0f712ad19c6078929501d904b60c6812c82c7058c338815d02c205646a847138cf63f1433247119e9a0f4471146f787f64342379c061045e16e2378c45309ba423236bc673050e090415680011fc51b06877876882cf01fc2aa416382c619c46a481671ae913564ed84c909aa2dc2338c6c11c9a19c46d346c182c635c235ec4f308ce4d1235cc47909211ade08392ea8d6b027414d43a987521c4a358c4e90a39018e03180b48d5b04a40de8e6c8d4f1fac0a586a71ae508fe36181eb047d1a9e0a18d5e8d4327b425d89ea8d3f4144889467b8cca08b4335467182b605846a645738ae616e41fd80328cbf123424790208c9b1a2c986464b8d161c5c31c464987c605747f0462b850e0a948588609000a000412f8fb5241518a622c84571ed90f4615282ad1e61086610c83d11b2a214c6c3421987a20862056c4e7015917f63cc87308bef075c93c45ef85264bda2f6c7ed212600547f643b585ee0a4c1da400b9f76180c3fa800b1fa9173e74c840d1d3d052e0ab814b1cd9172e82d91368b2b1b8c37084028b07103c74c4581a27612a22b7c68d08ae46822a4d1f90a8b3ef47ea452d8e5217ba28fc30f061606d227fd1ff01dd13f6275843708564cb2241c17910cd105e27485631c26145a196c32d0d7110462f386648673401c19c833715f90da6134836887db09cc7eb43cb8a9247da1e2c4f3027109d6158827522550f0e1438fcb106a20ec7dd879b1faa00048fc43c182e213bc460913503690c0e140823706050ede22c847108750e7e063804d02fa0bdc24680f4870309b475f436b887e3f62035c06b0b66126a1b4c2a7245d0d4614a8b9c869f1a2c86443358fae1eda197c5ab26cd0c0e33992528603182413c904e85fb09b499e920485db0b741de8fc7059b1afc1bd82ec85771b2c911410982123bf2148c6c91ffd096e07780f305ee061a111c45708e908862078c9c842f030480242138abe27e2106c2b1041700fc13988ca836f030494b41b3831a051c4b940e7887a1c4204dc8291091010e04d80e7192a0834649804304ce06cc6378c7904f609e46188f3f0096096c2f992ca81cf083404d868d1925026e106804301ce026c134868d1901026e073809b041a1a3478440e78136010c073828104de31b2073c09b008606dc63a409b8442039c04d868d041a010c99c8c3c81cf010c0738091042d039e11080e70086099c18a831306120b9c18b82e3041617cc11182128417010c133831506260c24173831705c6082c111c04b266a30fa073c04304ce0c54184825701cd08860218267008e4b2c126820d00864ce405d8c3c841b010c63e820c842f0a1c8b2420d8b7a0c541898309062e06cc347820d185a010c1338315061202ec12b80e718d9083610b804304ce0c54184826f1862083463742178086099c18a830918ea30fc106c0e70176095a0ffc0bb013506ce3478043036632540dbc269190506ce0218275050231e2073c6ad0d3e0b8c2c9820c819b156c4ad4043819a010c34480b903661a4460a86a5187a417c07341b380861a2405c8c890cde1a44352905f183606cc6608411199906ce656841110160a9c63f40cd816e010e6448043044608840669229081a1a3c65f40438cde1a240ff8223044203349148291188a010c05d861b0b7a1ab434f8593193a085c2d081b68087186c2de831506260af415d82170af2010c62081b31909010e02192348577186c2de86ad0d3e165463b82390afe2c32148c223019a48a411081ff062a0c4c34482bd18a231143448c570b422c3c5a482391886085c2bc863318aa19c4897883e819b0334148868f18a90a46066822304420c5418986890cde0c2418b8291047a014c120868f199d0a46066868f1849033611182210d1219bc0668c49183608f402982411882311440540db917a3ecc7e540cd844608842de86890c3607fc18a8313057a))) (q (q (ReplayFast.packedGroup 6 0x443a25cc01d1fa1129e00e90088877007421d4433803a3eb2019c01d006510c60a98e6c885313cc97083c487b70a4c8fa41a3803a19fc2218f2509fa0f6a059c01d034602cc460422f845e16e207bc4c301ed10861ec903f05791076380835e87f71a2c85a43f9803a183c2238f250cfe13f485a43f78dc24b021f3c1151c6d0f6e14c9192878f00dc6b943bf82d2418a03bc11900ed0cd6153823704d20cd20e0c1c1158a2b641638ae48383070456082c91595070616282d115bd06fe0e081c3037e06ec4d643938da23f9a1bdc4e110d10cfe0bd8b9d011613bc17fc01d018a01242d18139226a06d428f80fb020a434c17f80ec853f3d142458e468517016c2279013000643aa128c49d2381093e00e817109de03148a0913511821114024910f0a3a45342a1824b8a3e33440da42458886438c39991f0845f0074114822f006508c600e83db25b907ee0a290ab0fdd042e02f823081c70dec3874031811a0ae2015c677209500963db8f2c803b0fec1fb8025005616f4347868900f616d400e80310466038c2f987d50216168413787ea82170094347802b0b7a00741fd83f70d1216d4018823301c63fd4239896d1316131c4a4401d805616f41fd83f7004a1a242da868f0b2600742ee85d112ed0076012868f0b2601ec344802b0216092c0fd85c30b42007446e8363050a238447b41fb804a1d7c21984310ea6010c36e810b04961b2c4048703049e1a3c2c9802b0b7a0fec1fb86890b6a01ec46f89770c4623e41c888e0803b00943af843308621d4c02186dd0d962024381868f0b261a240158421003a170c3fa83930722028442c88f6821700ac012876b0d1e164c122824f06f60ca40fd85c302162372127c0250d1e164c3af802b0b7a0fec1fb86890b6a202c4c6424b804a1a3c2c9802b0b7a0fec1fb86890b6a246c2e1891c848b16f441885c3126d07ee35f80250ed61d4c01585bd07f60fdc34485b508e61a3c2c9890300f625b4418897724ba15fc166410b804a1d4c01585bd08e620a47f5810a806300ac01885e50ba2262a018c8e50b9a237a015c02b004a0fdc348913c805700c401281fb008619bc2198431084200ac21483f70d221a3c2398689017202ec6588f6f1efa01ec7c28f491c3e36d4042805b032e23b41568287237e1e7c20e86c107c6137472b87111ec107ee0128691004a19bc1fb8f6f03f61cdc3a08f850d1e02e403d8f490e76387a0fdc02508e6238a018c0311dbd07ae75a87b71d7d00c63488025804a0fe41fb803103d6440c0fd861f129d07ee265885283d707ac26584b312c907ae4a784bf128100c60f580250eda1d543b081fb10ca09144a9892d12aa25041df86ef006218cc2b988d50b7a0b441fd83f7078e40b47d0890880632554219842907ee19940188948848b10cc21483f7096613344b389691262222c37783bf048a19944af85c90c8e455c7b982d1081e235c03f8d2c848b25a41df83fb07ee18cc2b988d70b7a0b441e3902d1f42242a0fdc1eb07f20fdc2b284a683d7108421484748217042c26284b91281042e4ac84b3128900be24f85be804b00bc012403187fe191c7b9402f884210a448c4025886610841fc83f70be2208c24883790926170434b86390d9200c401287dd1ee1009608583fb07f20fdc2ed81eb005e0914012830f067e092c4668fe903f509162ed8421086618e41fc83f7063e091411288cd120207ee1f381fa804b042c12b85f9004a224a017c10b0bb607ac0f2801d07f200bc1fb90d3220621b414f8f6b081e3492012c5db084210cc31c89010bb6027408583fb07f2009421483f70ee6198c3a080bd016a129c82e818706c6094443641eb884210cc31c801d005e09542fc8225110e1ad4869410b87ee473c2ff913c80630fe424886c9084210cc2f888230c721704018801d004a0fdc08580810422473c2ff91031e123e0c0f5897f097e2572085c3f909221b242f888230b82124c1bc8485003a00bc03f90d3084210cc1fc842907ee11d405d80b90aca129c2ef85bb02161d74473410b87ee0fec7f4824f0b7601fc012802f0ee60a2c3a1810b1f55177e2fc85df1c3e3b7c7be8db5225a3dda481c9870b86263a2dfc05b0f09094612881e50b7d24061d08b4e8bb30c3c76143e787f60fdc2ec8fe907cd23fe18483f291fb0ad4334470f8d7e0b348eb870e91e705cc99748f1a0a240d2477c34b1f3923b68a78f9b032e3bb2473d0310cd5238e218842910521532449c5ff0b7617e20fdc1fb10db21b44cb429f8e1a16fa145c433084218e421880bb017209340d78133260e0a7c2ed828b1ec5221e03f924890a71334449482387f24a2a30fc4d7110d18761428ee08ae70fec1fb85730b69171e1e780fb152917061fc86d5092107ae2e081eb123e187449045c191ce18744714573886600740158025085200bc1fb867b0ae619922dfc3fb07ee170430e897f12360fac2de8fe90b7d17061fd83f7123e26441f585bd1fd217020fdc1e50bb607ec2e3861d0c3d17662df89910b8316fc4c485c112f5171e4c4893b132225ec2ec891e8b7f208c2df85c712fd16ee1fd83f70b7520a621883f908520fdc2538621919a041c2a945d98b8249aa071c0e30bb220a230fc983126e25fc935891a8bb7176c481885311f9176e2ed86210c3e260a1e3c3c720c104b60a2812c8c97) (ReplayFast.packedGroup 6 0x3ba02cc79900b21e424edc2832092025a363c6c7075d268e15282ad1e69266e4c98f2693334af49934997899a281a4b9c04712e5142627085088cbb00fc32e49959e56264e15684550c1609b417e88cb0f3e25924c8d161012d263e0b8896c92873f5c78a428d851a250c1b947ff87c61ffa02cc7e5108a3eec02c498d850e45ba4c5cd731dca3b3a4c4c281050e360a4c3c0c525422022080c1011181260e66c818f19ad2606028808092ff1574484497b88f61e8a080c4ef011e01340b89135020125de2ae921c9213114c2738147121125ce12693709213242490a496da0da44d412481b483e707cc41a800924dd25a66178e5892cf0a9479e496580023f5209ec47d08fe04f2299c62b1e51002e299800a92ab19dc4aa490b8b56242a4b0c4d7169914ce49e8533229107be11c857f03dd257e8f292912021257635f803d21721f024adc06d006525661ac90ad01e90efe0b4920d077d25562bf91dc92a7065c717495182b2268a4a7c4dd11ad252e28f90349293496c4ad49458cd20f748064943801a3ec24a0c3071ef924fe3158f2a8ca7448c2d045c3831a4852183c57f1e0d086e247848d0b85016614386730c060ab422a83c30dae3f5449e8f9b22924914329821b1afe01641e483068a131fd42628508926f00f447d430187c60a14180883b0fce49820a7c5951985052e0a589371aa5052e0a58dc3029e35a2482c2a704da0bf4482493b82de2a623ffc111236d0e1e3ff838692731f643db8f2a925b0a9479c44d589aa24b229acbff15e214d45f949379cbe054c71844ed888610d427684eb241218e2432c41f257119ae20592a287f34a1433541a387f2068a404d2af1011004e044801290470514994464990463ba2316c58d10c90d3e221834e87271b8c1c9400b810a002a12dc04d04b516fe021862c86570a0c32442ed86520bb2056c26f015908fe195823e863b023c2df42cb86420c7415a83f6857f0b2c15f8b189263111c9b545d390ae174a496cb7d13ad24964908e1d1dba063474e4921833637b40c78dde914322b426588a0923f289c52882d1148924762ec8ed4823b01ac08e47b9944a2fe21b2ca8714fa0d9453946cd8d9a2a1c51b82c514cd1b3636682c9058e28b2366ca2905a2296a335cfcf24ca3fda2f0c0c5211604f22ebc7b9216e1dca2e9c67b056a19aa1eec3dd07b219aa267c6cd22010dfe2e9837f0bc24a7a1bfcab30bae2a921b6c99d1432133c510436786ce2d4c1bf8baf06da2ed200dc01b1c0224921b3c3df06ce2d4a2d3c0c5009a452c07a411da08a04742d3435b8e020d6a48dcfcf24ca0d6a48cc04902da0fa2485c06b112519fe33f84610c1e16ac4a1904d00d60ad212ec1d904d209720f4c18d03d2027456940cd8f2e20743e287911022057c0cb8453019a43c2484c7c10f7e1ecc7dd91c68f13065c0b089570f121efa481c045118524060228900805300a49614901a246230a47fc159247d1e363c682d291f3065c4ab48f78abe044c10b48ed87c638aa473c30d07e52396152819724b1238e258895a819b12c4066425385e2094a401c48910051bf610f825281ef13840a991c2800703dc69f80030df9238617482e3062e0c2499847b18aba1ec223dc7c5247d032e354847b019643b2068c03b01a1237e18988fe8337065c0cd41a3a0b2068a46ec15d0811236e85e920481a308dc90587590f42034403948d782be466a466d0371199235623e843a919b2be427c869d0b31031e06380c509f1230e04780c50065224e9b486688ba728dc51985d31471222e3a085650aa5095e184831504ae4b2a436c3191f8a250a432c2932145214e1368d0e906718ac72042fd8f261f6417e4831831606344608ea090530574414482d82be055c72f482982ae393a411c15f02ba3da2406ca711017123c88d4809873e4264913922a8d974504843468188861a0436547f589c24a3a388c01916a9184e30987108cab182c32a47ef8912121c41647eb83164ada3eec4ed0875040608081b48fab20347c247b98e2e1dca2edc5db0f3d1e3611982d1247602023b5c7311de11d7e8f38f628ebb05d4277844525561474318878d228104d609a80328ea70a9468a473b9a0e15fc695471d83b20104060834b1d060bac3dc87d10f0207b4163825c8027010400940f780b603da30bc4650c2d1c46278843a8c9b0a4c326470f88ce4c3a15fc2bf17191c0e149901e8c2f13c430b843a8deb1f24928452d852614b2071c4df01c51bbe0eb92328b9309ac7b141a388d2110c307867f0b7247440d18f010b911b762cf83691b19064e0c98832825f1ecc3ec812e8c7b119427488b9088a022c27e861702f6197c31e46cb8c1e42ca1fcc60f0cfe0fe423491d08d830f8c43a46bf87c64a1a35ac4e908ce10ea0c9c269054a064c3cf468b8e1a230a331c16d0c670314311d1350985187e2a990450a9917ce7cd82ad1d6d17c61f192748bbf0a9c8a345cd8b9a3e422edc7d90f6e36322e6c18b031a462c75545cb8f6e33b22e4c7330c7107d633580b125b1007600e81f483f300740fc45c3803a172a1dbc01d076d040600e81008b83007496e4109803a04222dfc01d0e39087e00e821e81f3007407c45bb803a236a2dcc01d1e49168600e907a8b2700748724573803a43121c1c01d0705150e00e86f489fb00748cf44c3803a)) (q (ReplayFast.packedGroup 6 0x62c0dd813b071a2772182c11f02ea0c14678879d1a3d09960ba864519de044c68582b10572268400c8197037a172c68d401982ea3f5c13282670692437400c91828dab341c20792c71e05172e2b089e0879b0f344734241832602ec2e58b9d04ce090436a811700763a1c0c689428dab064c05d85cb04822e7413386cf031a33da367cfd71a1d09065ce826708aa341c08b8ef9055a420c3678eff14ce1e943bf88451e1619cc49e92590e6e0f7c12045cb88aa1b5452385cb022e00ec7238e87109a25422e5c11f1a2e293c674818d22921e7c3ec85ca949f0ab40bf8645022633dc0c68143133a10844d04a4788aa341c73c8e3d120f050c4a846d58daa241c08b803b148e3cfa01dc03b00a608dc85f4a479c8e11540ac8e8712a3045c4a88642920f347c48381131a2e25ee4408cf6920f33bc674827d031a3f5c67646d5920e3be477f86cf910239e2132c4550c160ac40ec826501550c1622283050d9e1b548fd4951898a09e2486c1592249241e08b811319d51e7608989508d3f0d8c0c6814714e61a7c523419383260c0e3ce8e1f06061e7605d879d130a34a47a48f612106045c1f187a50fca220474f817521c23cb48888f8291030f8c0c68147120d1e7605d8985088a1e740ba90e11101229e19f8459025d220632282b907a225ec48688a7110125ee33a84131a3e34ac48aca6b1a1d220608f8f3f1a2e391c08b815913411e764c2879d21c205040bd8881082633dc68f8cf1031a0f8c08989068f3b26144408455055a19d42098cf71a3e1e74695490d881a3d0a483d01722911e76142818d26a517d62ae93288327064c70f8303817621520c9c0bb0bea3c247a4879d0606344c222808b0c1609a40c98fd71a5e065c0c68d37120e33f2181cd2906063e0a2fac5f51102104c52b49078ac21d7422f48818826345a432c19712f6464242ac41319c517d62098d0680b7016c6d844c185623f4c5bc405b951a016c26080bc824703e409144c19a8613042fa858d0d1a1c9c432888c8beb130496384c11b360ab46db867309a236cc8c887a50f461f94413900f1b5e10f44698da31abe14f62b392e889a3116444644c19a86011c32292f3238248a42cb82b907f61684047801f10b60ab445b834f832e0d3a1fdc4570b2a018491491c10c8a158425083fb003e0ab448684c509a6134448388810b3a245223fc5970066168423f83fb81ce158427485970d4a0edc98f8571061a0c64112889d239a10cc96f434f831a358a095c1470255016e5468d43149e4b1c527805b1b36223434680e7085610b41a7868d01ce10f42b3872707f6145c28e86e7028236cc0cb91910aba1e8c3e281d1039e0f7c168877b0bea1304594434f855a1154322842d0d1a159c393834f04ce14f46dd81970aba2bc492c8b9b08420f8c9558da48a7b3f0442a87a307be209c3bb87371b66065c2ae853c80b7293c9638d9b149e360c6db8daf0ce60a0430182ad00b617cc42a920f07be1cdc6d182418e562a7a0f7c2390cea0a040f780010481293e6da8d9b1b06293c6c64aa39b6e357c301912883df08e41568675050207ba4c7c4ef131d1e760299083022e00ec11b879c951b2a3476d4a9d881e3daa546ca8d258e2a72550ceb51a020c0c7704a9d953a35ca54fc69125912a7605d8a97a5f63b6254accd51523103c6d74a8d9ae602ec5464a8f882634020f7c24105aa00240f787e088bf117c274843a951b3404545c4131dbd16961e9813e8a5b163429642bf857e16924cac9951e8d2a1e4c98f2c95033d1472986bf1eb929de0118902870b0e1475f4a73a2be2b32533c18b031a230473c4987811e261a3e5c44509de299a0f7c7cb03dd29b624593048b4f05bc2d34a6ba01e459c3ef4a6987a2403a533c1750a3929967b9805b1c45297e4018876855f0abc0544a5b831a4a92465d25714b6232a527c239149d24ae9a189351255296e00290a6944b075c95f400b9f76002a0f9c2a503e63f222d2ca25168d076e7e4927f0d76177c89081db040308042d24a5989e610ea52bc239149e343a529c9931a1d293e0ec8269266d289688a8b6090e7289415682a51e751b6e08b86da870b39b471b83850efe3b3a230c5ab08c2424c7db84a88d0b1194342424f82ea438412746db822a38ea36cd0790399195e36c86db0cad18ce69e8872825f13bc0b8863282570d2c0c6812f0f3e45dc00480070256098a0cdc19b1a0633ec0c68ce68d0b1d04342866484631b7c11841318c1204c2009d18f0025293693380a894731074942906a84f3063487c91268263052427082790261260e1ac84a909ea04e2397c7930f6649548c246ff800e02a20cdc19b13050836305820c8d471bfc351462389e6188a147c28f14710efe14783be826304c4345466389e6198a392ce2121c237f2098c34b02611c063928ece8d471c0421d43b385ee0a4c84c816f0b4e1a8c9bb908b06aa1cbc1d945a785ee169a523cb43013a296a51ec67326960ab441d87e7201d240622f888500c2240238ac1610ab61c522f9c6730be528ee279911c8e2b065c38a9190947321c420d83be946f01644c64a3587da3c52516c28304da3c824cdc99b1c31289670482a71c5128861418de08bfb1edc3c085fc9337266c7b949fd850e016404a49eb8156245e15282ad1b2d1ae648b8f63050e3692077d0d30d72) (ReplayFast.packedGroup 6 0x341c1408d0f0d9e09d42608369032e348c028859f0c52126a054c4590639002e10680a30016016c05481f31ef220c48a4879f0fb21ecc03d82ad0146039c7bf88591e5e182c12f8101001a4a7475041f38146016c15684550ce60a1c1e186d7056202142bc8233127a167c2e281f31e5902a6051805b01523de4785883107da3cba054c0a300b60ab422a867313120f0c36b8085127a0c0c2e28f09007e02a2181c0a300b61b5c22a82ad0ce62624042893d0b3e08cc1e1857903e71a442fd4085907e211c42287930fce46d48b680968017083401d86450abe002c09d83031b6e19cc04292f308ae48a403080230b3e240c55140858ce60ab422a8645010a028c12682b91b1a07cc2bc86910bf6244c5cd859f0fee159426e8db2860700ec106813b13263cbc02cc28700b104ee4a28cd48017083401d813b001607bc6db8f0b10fe3e0a0f7c98900b2360c0f78db4801700ec106813b08aa002c6db8f0b0e621e441818fbb1f723dfc7cd89f71ee22404750400b855a1154339898900b2360c00588350fbe3f2c16a857904661a4436e85fa801711547dd8fb91026002c7cd89f71b6636bc4808d5e80b319cc156845524ae1e643c888451f76195c49e8f9b00b2167c9148c9a8277335409d8d06841b083413bc03b0176345a106c01f0076115432280a30096083402d8d17191a3d14022840707a23c5430586ef01461a342c680e70c9a3d1c79f819702ba09dc05588510f3e3a1c3ec8100880f00ec025820d0146016c68b80451e8a323400f8645080e1bbe7a4840d1e8648a4030847f2381101e77c868d01ce3d1c0cb8a34841b366c27d804b191200ec22a86450146083468b8c8d07a23c5430588cb1e8209dc74383b31e7d083677c820d1e290e1622c8a5886071e5c3e287911022057c2af819711c644b2025c6ef1b3500ee037864501462aac01d8a8d09f63b14156804b023e38dc2498115091606de15c89de8097012c01d8ec521061e7c3ec8aab1ae6033c0db90e102da0e120dbc03b1d8a420c3cf87d903d5012e01d8ec521061e7c3d58407155635cc2208a8d00de3b84550934b1d9e120c83a8e37036e39b201dc11708aa028c2078413155a294c84187a30f8a1d7c01d804b21c20a540a091250c521e9448383031ca62a044a888f31d350c0e446830295033ddc96d8a80920f1dfc48c817b1eba220474d47a58ebe2ab401d90e10282449414a804b14a6420c3d187c5022e014c03784550abe09e492887a5023e2ad44798d6b1d391e963bf89191d1d00ee3af8a5321061e8c3e2811700762ab4555806f08aa2abc782855f04f2494473c8eff02e61dfc08f8e3d0926056c97e475f94a6420c3d287e5155a1104207811708aa2ac45598abb0ebe261443390751ca605044a88e9a8ebf01bc08b840f155a294c84187a50fca2ac45598abb023e0ab422a80a3156e0c0c3af8ab91102241c725475f8c8a05d415c89a10ebe19cc34889e295770ab422080a309062adc18188a7157222049638f5a95733a3c9a48ea0914f11044534ab79ef24d247ae4ab39562294c84187a30f8a1e94422879f0fb2101c08b803b155a1104209840f00a601bc22a84fb0abe09e49288ab3023e124c55a886720ea0504716912509164c0474e4ab589f6124c2af8e4b26b2122c9b789f89567120c7b181db1e412ac652990830f4a21143cf87d9080e045c01d8413081e115478581db1de1294e5568413081e3d0c7a4845714a6468c2ab8ab121c205048928d6b1e8d2ac608b8aab00a601bc22a8ef9155e3d1413c8e871562047c2498e47053e056c4d4809d02e6275479f82711e292ac622a86450146246413383d122663c52529c40f1e86115c2098f49155a294c4468f4494a73d2c5588441022e01bc22a84fb0abe09e474390751e7e05848928a531e8e062c8c5811f09260a7c9804ab180a63be42608f1486b7028c05e413982da031409c835b1cdd2abe05184fb00252ab6051806f01792aae0378aa98146024405e46ef9e960ac478a412b825633da23dc1570ed2065c23d879682030404377854a949b045c2af8eba8ccf025c7d98666856311541588e9304f600140008a4c954f422c7564aa58abe124c08f8cf102262e0254fc641101638d2539c06f152d29ae27a84f72412464a533c4131ac901b6047806d1185295e2798ffd2111294e87c904284f3052413c493b8aca24ea527c5651a4d291e72389931c8127f684e909093c3103c72849dd9a2e25ae2078f42928b294c68b494388263dda49ec60312d5239e2098f2c815332bc05441db8ce6076a1fbc3f71289002e22a800a83eb11a40fa42e782da0b9a106c45504192226225913e849f1dfc127471d887e47ba316c43f0c591b5622d91588d2b10fc8d245b9887e16e22c9c43f0b250bfe046808f12490b9e04782fe80370b9c00d463584d61c722dfc6350b7d172e348899880db03e403644c188aa1302284cd1706a7104c7a44305882636d2132c70d0a11090634a8352827700fc68b8c19183a27f469540a9995627f47c1401987c609f41694013951a016c0c98445017609040ba84ef00262e7419f85a3226a158435883991111004e08f86d50276014c08b803b1c8e191415c817508aa3c541e880190152220c0c580130f3d04ee08f86d50c8a099418282b9055a05d46788d0f022609a400c89cf1342))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3464682af191a116c0228c890abe057c16c8f3f1cf60efc92b841509b613743c887971e8e3eec3e285650e82426c2a981070316069c0e780a7048604344c042d989f6024484c85a710b2121426d88d6859b0ac422d8aa9011e4b1477c919d0f321e041668f45087a152c277843b06923c5430082d8859b3be402280c5011e157c0af82cd024a3d242bf852f1e7e05bc73b86fd0d121ee2166c15f0abe46743cb881d0f2220447dd8c871916002c2de91ad1e860d448a78f47031613cc9668f3f077e0a3c297930309be19f42be87ef10910af62b28a568563002c7a642af9e8a10f4277812f1012185421d42ad88263e1213bcd2d081e3dca0c8c157007a044c2af848b0126472c06b87910f2a1e5c20a8fbb0f5a1f1440e819110f6073c0ea850b000e0abc176419582be157c08987690916035c3cb87c5103a07540e78a6d0a160ca4166819520a504ee0c6872f0f82296a01dcfdd24ad002e09d80bb001600ec680424f88ae018453b413b801604ec6b989931d7d04ee0058ec4827302ec08f41018aca2982042c919049e1dfc22380bb00b211640804059818a05b402482e701de36044bc81388097062c0c6819719f2462c6984013855a27e2005c03b0146002c025809102760164042811304ee13ec00990e1130a02ec0ba897b1a3d09de01d800b0096021413b80bb1a4a1594552413b809602ec01d804b00b204ec27d80910146004c4c281931a56347c2f992c71a4504ee02c804b001600ec09d80bb0226124c695811f1a4a2a94339848b055b11cc4fd4277809600ec05d81ef9a4a0a04693413b8096002c01d8085817633c202cc2770097012c6b580a30096016402d813b03de02140ab8865017a00f422a82ad1efa19d42068f6d2452167c795826d23764482156c1571e561024314897483df04ec02c804b0016059472988651ad63dd209dc0a300b2016c025843f007611543228d171e8a04ec7a384590ac20ae41e88f1523463d242068f432452088c1fd859f0cde011c9168ef88277028c02c805b0016391c0ab84550c8a065c5bb80d38f7e3eec1e880aa80b3002c32280a309f6157c2498059055a02142458281057a36cc15c8565172102160058a471a9d016600584550c8a028c6cd8e47012600f43c887951f761eb443d83d10dfd012e00580a30096016427d805b148e044c0ab8865010a01ec0738f7e810b055c01e82ad08aa19cc143898d0a9202143ca80070cae1eb406982dd146d0166025800b0146059402c805b1ca6329c6518a371ef1016602582ad001600ec22a86450abe04ec158811310ca122c10b82bd1b6e357c02c808f25e607bc9148061008e167c2cb893d006620fc42380bf0f561e9c4b2887a857b00f404987910f2a3eec3d6934d1fa9016615684550146180c3398059147a36cc6d182bd26ba3f54907879f0f461cdc46c87c50a16075438283df0aca1a443bb42bd986a48a48e084a50942167c2d785a9127a21043e281d507be15942e542b19cb201646a742818916056c089935904eb0004089890e841b4b7c15e831b06160482080c77f0cc500c60628622801700c4048800b0076028c10680bb02023492106c00b00621dfc21f820d055a00ec2af827508b202ec68f83e32432198c67b42758efe02ec68f87151a4d00c6005843f041a0ab432280a304ea016c15882b900622f54140856105fe103479684090282057435887331ec10bfe22c84e90ac222e421f8f6f193a19d43478a711222202c21d42818146083413a82b100b60a042068a868503083413a82b1001600c45ea80a30502016c22a8f6f1e4e1fec7b68675063a239414982f702fa1ccc92640318c8a0d6c022820d04ea0ac491480610062167c2cb8f771e52230c33a860b22523a6a018c35b008a083415882ad0c8a115c91480612382165423f803107f60bfc42d88b68563028c13a805b0016083434682810b1a0d6c126870305620c7418180e71ed63ca446e8f5c863b15740cb91910f461f1447689931e410c0e7958f5f11ba3db2158c58d049a1c0c51682ad08ae01842b7897312ea155c0868f291eba220430583e302ba3a6c0ea8903144a1f02140c00b04ea083414082b11ad60c0a158c0a304ea016c158820c86073db47838f9b12721e7a140c0a300b6115c1588d6b05010ac68c8879f0f26264c3b5428181463dd47838bab04fe3cac4928fd684eb002c106803b0c8a157c13a804d05620a0466a8db51b1a4bcc33a860b08ae48a403080230b3e230c8948d5e8503028c322800b009a157c106803b0502264c4ca8d0f1e5a1164206899b2452008c18e8f21052624aa158c58d0606335412687031b461c5415843038b1a01344c98d0f049a1c0c18e8f2084eb0d6c106800b0abe028c13a83031b064d742ed8fd486a3065c9384303841a002c2af835b04ea057c4c98f2706063bc218ec2ad0506097c92b80510a890a060af855f032e464489682810f461f142584303a176197213ad1c1093a09d414082b19ad636ca140c455032e25248c84275a382127422b88151ad6265212fc15f07c60a0c4ed92570f321e5c3f287c50f1904061a88012801700ec005810103e702ec695410180161104106803b020202ec2418673055a245468f41018202002c048803b155e02ec692410180161104106803b147a040424180bb1a3d040605d867308aa) (ReplayFast.packedGroup 6 0x3dc40178f7e869f057c1438097019a3df47838941047228ca123c11d03c201a405182471abe36dc6d7935d09c2113c8468d8c848f00e402281e109f6116c051808f018a05bc1728e77069e1a1c23284f3078a169c89a81a105963a442e0832507ee16b412386150945119608e825303c10f6612685770b4e426484586c90b1e17fa1a7c11d25e5094e6d9802f1b5d04760f0855f09f6116c01c8069014648a48e08061235a165403585b1073604740af834f0942094c750818d0e5e1f040e883df00f61d042b2877719661c6a129c15f008a157c27d8287012e1e5c40e83d9031a04ec1b99207021a02fc242808104b6094c07943d982be0a1c04b87990fca116c74f86770d123a2c3a08565084a248c630871a869f116c8e0849d03c2047440a815f014600e427d839b0abe01a474e84e1027613348f682871efd0476051803903c213ec1cd8069069e357c61a8db7031a028c27d839b235a157c08e8db50aca19dc3448af0823b46b48e0855f0146414408e83d90a8236d46c68677054a1a245cd434f814600e40f084fb0736470424e855f069e357c2708db308a61e1429c8007104a1ecc96b439b80d6116c2ca91c1018a05bc1728e7709be0e6c19281a707890fb6752840d1d4d078605180bd08ca078495880691b620a1c0518e9b237a1e643c88781025a3ca4425914283c34ac401c8069014603140b782e51cee0fb427983c50b4e44d40d0811d09361a1c165805d064a3a4448185ad048e0784251c59b0bf5126e24d92f2823b48a4370811c87db36c47ba84530a650e6e022922923821b842d984a309520c9427a913483f70a1c0fd8f6c84c7028c49289911d31065622d84ef255e06541f68262871b05b4062839b071a03b42e38e6e8a9308dc3ac8d188a8b1fd440d85c289bf011408c824921a6440224cc9bf15c6071450e403980720da424c4039893200e403484c3888239542ae8197017633c40298117118a44943d087a302820eec3e281d307c6392c4338e3d098308dc68c4499893200e403480a31cb2353c958849302ca394c2af86890aca1d044358e51017a0a1c11191ad084e108c21292d91cae062c33b82cd099a130225ac08f25a912ae2ae8822893300e40348e591a9e39542298832851b033492b40398932157c0348113042e122c0ad8039051a4ac42498ea10176047c79789a9013a05cc2e489d489330a34232d2b11ef100e61468039256201a47bc855f0226085c245815b0016124c6db8ea1007a472c04984150f221e543cb8fbb0f5a1f1406a86bf000e482c232428d80720da405180bd2562059401c8069093212ac14684b488cb13cc23285650e822a242a98bdd0266144c5db428d8abe044c10b8465092a36bc6af828d065112ae03492b10072059424c8493235a12ac25a44c1876e11bc5ec44b58abe119408988591b1a472c166818b0aca1d0493b44ab8916157c24a8db50d12159433b8bd8893336c401e898d0f321e443f28fbb0932126e7b5876f1e5112663a085650d120a1c23291ad04463ddc10e84250cee062c42e892305461c1445d80aa892b472c20a862a80734ac401c8f7905023dfa0f7c4091e6d00e695880690932047c08980a3092612540f78441007206bc49289bb09163dd474d8143224900e608980391eea157c0ad848b03b201ce4d481731ebd00e601c805302260a0446291250f4205641dd8f5d00e641d411b8f04893302ec9588069092b12547ba8db30abe472c20a893e892b0a0423d8db088ff02744e74455887a22bc5689168888b348c68f807d130a341a203c18d032e2cc42098cfa87f7158427484ab11910dee7b685f51d310cbe3b78f2a83b30f8c90840a5887a0cba034c00b1e9a0764052844500d20cbc1bd43ed8ac222e21e1c5610c790cbe2b0880680d30cbc0ec80a500d205ec1bd81b513b90dee197850880d30cbc0348d171e8e213489243578ace15740cb89be80d30cbc05281d9014605d4284806913b904f668b8f47121a391a034c45b08c2424c034813d25a2260a197c0bb014906d619785ec832b10f422d84ef02e20314460854b226a130c0da83570646159c0ca432f88b60cba1a8c9c3137612d44de42638ac210f422d808f04c509e6089811719a507667a280a501760294220855f01463d2c68b811706a201241bd8f4708a644944628279028205843cf8e8726fa3cfc3ec80c504ce0b9c83a80ef1df23c546c081d912f243cc1a48e6e86f7002c7a6836988823a2a1a8c0a500163d342208e4705023a2c7a340a5814a366a194d0f9229d0ac62458e54851b13cc3a0856522f109ce2278278814b02947a542638c2e0656277808f0cbe4d5a053c27303b21e043d682cd04c643a443d40a581220ac45548329014e029421e801f028a07ec04b8f430f2248a469f8f4701ce196c27e40a7814e0ac45548329031a05140488f450abe0a2c270813b06f63d0c0868e4700c246b402280811e9208cc1468ef910b20652146c57f05190ca60538e86832b0dcc0ca91ec863b10544348e5a832b02fc242825a814f029c15881951e8a391c23d8f4705ff10f47454195814e06540af855f09f6029c15891b9230a1e5c06687c5103a391c14f8f470226142c0ea870507be0bb634487410aca1dda0cac1e5032a391a166d01d012d0abe24c849484871b6c0898cf2814f023c55482b108b6)) (q (ReplayFast.packedGroup 6 0x218c3f980ab083612141649322801b00f4143800b0e56443424280d5001a451474242a180720a2e0058db884e7002c01c827308f63e02139c00b0256044c6b485f51b91078e01c800b1cb601b401c80690016044c09581e30ed21e5c3e28247839a07be0c68ea283c7002c09581131ad206340e687c10f7e1ecc7dd841913d507860c681971d5d04ae0ab81431ad101b621e853c809705842af81130916076201cc06d06d201b4025803900d2028c09580bd03c21094211806d0096116c01c804503c6176434487410aca426c49988570cca040c4b78b3b125203ca0f1c04b00da078421e84230d121d042b2909b25b21cd4083907c83c33a2c03641b390c22532095c2ff02563a2c05e842705422d7c0229229238201848d6908f0dc216cc252846f08e20474192811b0102436c1a284d5099e1dea095ce8b017a109c91491c100c2423c37085b3094a2254192811d8e8e1094211842708b60edc23783dd25b101f6344822280db01b408e81b31efe01a40258f5f00fa110401c80a303c204ac40385571d3a3cac0988f7483c301240378058836701a4025811d1ebe01f401c80a3067e06cc7bf8e9d1e5623bc7b641b3814601f401c833f035e05ec034804b023a1104045806d00de06d47af8a3902563a840d98f3682573a747be8f2b0cee4dd208ec03900da045c037804b00d215740cb88c5224a1e8c0a087c5081e074c1f184131eb606d47b0407d955a01b603680bb1a4e01b405d8d2b032e157403680bb009600e403480a31a3e254c4848d25067e33da036c06d06b601a402582a116be01f47b1811d0256371c7c5815d03dd04ae025803900d2028c0f08f79047606bc123411d8096047403ec06900960a845af81e302563d7c1f18db302ba025c3cc879710021f147ba855f0e1a01f41df92170712136c0c59318825715740cb8273051a04ac7ae42739b62254c6d141e383c601a402582a116be00e4051823b035e091c6d981fb83f63a72123c55d032e159c569423b887a116c09741e380d2012c5af845b238246b495881e31ebe3dd42af81611b66250429741e3893a15740cb81e312a607ce40a8da283c73d746d8812b82ba025c80d88ec80db01b40f9806d0255078601786b9051a36f2095c12b00963d8c03492b11ef205840f08dbd1f163ccc06687ba83c300bc0f78dc68257012c08ecf6308b601a49588f790abe1e247bf406d807201340258069014601b405d8059025609bc08e412b99ea34446868127831a25fa08ecd270c12114c0958d1e80b3229c0b6805905bd01b61ad804b00d201b408e8861024e495c0668f2a82d7495c0668f5e824f36444a98d8a823b01b49588f2880db00e4026804b00d20a94036855f015a3d7c1808677023a0c0c6d9411d80c246b412f8dc4815b0a940cb845309ba02ac7fd879e80fb0f8c3868161148a29543b38a4a80db01a49588db10c56114c7ba404b823a0da4025405180a61522025c11d0072110424180690096014402981171e5e1524785404b8096157c27d811d007205e422080bb090601a4051807d022e01b40d78925015a06d42c1823b04e63db2056c25503c24ccc0a48a0c80db05e40248441014202ec24180a3018a0e3417380ef09ea36049b9888712f20ad41dc834907223f949bb849103c61b4403690812666239c152915d145206ec583407d809613ec08e8039017601a403e8d271a1e33dc0a480ac80fb05e40248441014202ec24180a3018a0e3417380ef09ea36049b9888712f20ad41dc83911fca4ddc24881e30da201b4840812700fa0a946888d131a0a065c0b5407d95ba2e3c0dd8a628097047401c8179009202ec470804b07863de401c811d009205e405d88e100960f0c220848300d2028c03e8d251d36212c7828f29031a27cc504407d82f202ec05180c5032a03ac1e28349031634948ae8f288097047401c8441090601a4051804b1ef206540288053022e3a840c68f2f054a28243d083bb09823c2a028c1f30239012e08e803902f2110405d848306c601a402581b500a208ec7b68f2b00fa3c1a11dc11700a6231420787a11e060eec26040519a4a1114687404b814601440d7811d0072110405d848300d20954092804b022e4ccc0f0818d13662b246c0937312820ad42ae8ac1158e0a942398f2d12aa3bc20f0c4131d3d012e09280bb2562012a0b5c2391591012e12a823b0095049e39d8d2880a3047401c81790092110405080bb0906022c0488363019e028c09380c5032a0e3417384f501de04346c09373110e25e41dc83911fca4ddc24881e30d661b44461806d024642040288327047607840b587bd20760bbc56181bb1625078687e8a33060e3e3a025c04b1a6634242bf8ac8823b028c05e81e100d2047412382cb05b1098e0af826305163db216cc2d91ee20a2c75042d982be0a1c04b87990f021e4416c828b025a451479342d99d321dbc74042cb83c2091c0af811d007201142af84fb00d2028c062816f05ca39dc16c8687065e13cc1e285a7226a062c0d082cb04323a448e6810d05990cbe034803903c20474123816f01460b9416c868702be13ec16583d90432025c0668f6d065e3dfa16cc0c502de39dc047815f008a157c27d80a305b213cc1e285a7226a062c10c829b0dfa0b34525810d08e60b2c8e642d9818a05bc73b808f008a0b6409286fd069e) (ReplayFast.packedGroup 6 0x3da2050cdcb0142370a03bc051001a028c03b8045018a05c446083c1131e03b428f8105219a129c04040778072002c056800d007201a400582a1144220a403b809702261e5c7278e610f8a23e2028c00d007201a400580510abe13ec0868db91442192492b87970f8a07541f18f64814336b44a98dc880a30434006803900d2002c0518051023201e46e182cb1ed219241f180970f2e1f140ea81cd0aae0b7c0c5845914ad01e621e84ef02e2152c1e09135101e45a2028c00d007201a400580a3041a2474028818902c6034472f405180d2003448e80a30072083496f808f001610f403c807500fe014422c838501ce1804337829d0142288441482af01aa04047b183e3111a2bf47cc931f0ba22d8a080c0970f321b943138705221a0cc41b38f6481ab023c4a381348143002c6e58dad07c60a1448b8b4280a301a4006891d021a00e400580a31296014405080ad8aba3e02050c00d007201a45108077801620a41668097032e1e5c7308f5f0f8a1afa028c00b1b5a37241f1819701a9003601c80690016028c00680ad00ee04b4220848302f202ec15c80a10276157c028818d029207a40d7821f022e34541528100843f15944d641e981460ae4005899d1422045c3a94051801633fc08b80508277002c69a81170275028601c8069014604b4056804902f2110405082b904ce02ec2418077001a002c0868d8126e6355c443813b0abe01440c681e9029228442398a0d058e287a028ccff1cfa0144742413b9a6a3c3c0288f34825b01dc006803900d2002c096855f0542086409d821f04da0a1c79e421f89c2133446b421980163a8a096cf951b860b2c75591bd0f321e443c0812d228a3cd20e5c1cb0292057c6b441cba5da370a075c15f059901de056800d018a05bc03b84410092028407580ed072203bc2d140eb815a01dc024816f08820284913808f001a00e40e580eb070a0e4430c93771fc9072e0348077088202b40b7848301764dcc4438d8101460124050838d00720ae4913800d00160b7c173874912f213d4737839107323f940e58219043e0a9477b8d151e7208dc0cb8ac68433217c10c421f95b606ec5c6421988e61dca0e5c6cd08e62a1453082c5146101de05180bd015a01dc86b80a302de0314006803900d2002c02280ed05720a6c10c821f01d60e2c0e58f7b02be245c4e781c51685072e4cf8a4503961594525421f807201a405182b900160b7c10f8a3f139e2d1c0e28b430eda258210fc00b054a245c4d1828d1e7101de05180bd015a0464062816f1cee011405182e5244e023c006803900d2002c03b869726ee09d427982b9226a169c192829b0432186410f8385057e11bc7bd855f02be245c5a342bf947e289c1db8a7a84eb002c7fc91c102723dea03bc0ad008a05bc062808f001a00e403480a3213203d403b827501d60e441ca82b904320abc03a807f1206251c1c2846f057e14040e489a316850abe5228a3f00fe0b145134275815a05bc0068039014625b427a8843238207be064813980163e040178f728193002c7bd40ad8072002c72d800b0072003405680c9022604e40a580a309260b640db809d13aa09d44ef842103de26ea13ac36300d2002c15282c1058627c44fd838f0eb627a42898a008273003405681390191052e0ad81431d55032601c800b1cb600e4005814b030601a40518113019204ac0dbc49305b226a2095c14b030602f4478820d0926034416c8ed501fe15942a8875717a1032605180690072002c0a58183022602f40d781e105be267450e832900ea01fc106846b08e609d420283a3025502b6006803900d2002c04780ad019211040b99075070a0abc05d8243023e06dc7228e3f00a233ca0dbc00b05b2028c15c89a913be056c4d140c98072002c72d80c9001a00e4034800b014606dc16442cb9f2a0a1c6e141b78596044c24982d913520e941ce838f074227fc4f289e913aa06dc161837500261ff42af886f06e10b2601c800d019201a4089800b0146124c16c89f1036e0b24009855f1345032601c800b1cb6002c0348039001a02b408f80a3041a0324249807f05fe002c16c82ef0aca070217fc55f1ef507065c882c5163903264678ed5019210a2068c49305b2297454182c500fe28ba056c00d007201a400581c1088205cc83a80bb0486047c0688e5f1cc639840568e4481a3028c15c800b01a2056c140892d1341034605182b91f2234d44d18f351e1e114c029888301a1070601c800d038201a213ac00b1f1a0a047c441c180160704165811300160b7c16c82ff04ea43f217fc00b1f2e37247c884951e710bbe58b8b8b178e0b1c2398bc885bf15742af8f9085b3122c7bd42cb905a056c6e141c18016397c7318d531cc20a1c146412b83821b340cb882d1b91003621e800d02fe4a04051800d00da00e4034817f0176261400581af03c2028c15c800b0ace04ac5088adb0aba071c7888d3900a23ce2095c0a307a100360518069007200340368273001607840d7817d0ace02f46dc8f8702563a8c0a284d3143909ce0be81fb887a4a020f1c10d03961262095c00b03c205f42b391df1d4605144ce8a1d1ff215748e081fa81ab37242ae856715c5003601c800b1f0e00e4005806d03c6396c03480390016044c095827305420a1c3b4803d0f321e443ca87811f761eb4006818d063a))) (q (q (ReplayFast.packedGroup 6 0x24c24982b91cb60f4416c89de8127002c0178073012609da053c00b1a59024e00e800d088e12d42b3875c80e702ec00ec0a3003a02f2034c4ef011e10ec4058244803b00bc00e806908ae11640f74069801a35ac00e802f001601a41458f7b1f020a341418f4c80d301a400e802f001a002c7bd8f65196e04e4022808f07fa4704914814f0766194a034c00d005e007421f808f001601a427983850c023dec6dc8cb91cb6059499d855f012600f408981910f32029c3ca406980163dec7c082811cb50076017808f001a028c277806906c601cc05580c502e22304022913508b201e428f8979063e041407690cf03f2007436540ab8016115c22c828b02ba396c03bc00b0146044c7c08a6521f901ce0348363001a110c017812f1ad6002c7c0800b1cb6114c0cb80a301a623fa034c4ef005e023c006800b014601a42168073018a05c42a588c1008a44d422c83c112f20c7c08280ed03f23d941c8864080e7002c22c8073051501a6277800d0886023c051843b0c2201a40b8854b118204bc12290e705ca4aac246880b222e23ac19191c107f60f02034c02f001a002c034856125563d92034c02f001601a4039cf81001611ec72d4069805e0a2a01cc60f087e023c22d843b09ee164c34180c502da246c01c402f80d200bc006860f087e023c22d843b09de136c34191d10b26028c042849300e6058405d811f00ee39546548113091626a404e813d14d6275413e8f0680ef0584892828119e101ce0068f750aba065c01887bf11fe394a034c00d0b26183c21f808f08b610ec26d802f00d201cc0b0855f00ee3d1c1f1828323da025c050c7970f8a13340ea4077801a36cc039c16100e600060cb855f225a033401891850f7e0004258878480e7157c22d82530f12366a034c00d0b26183c21f808f08b610ec26d84ef005e3dd4006855d032e36c40ae80310f7e255c7a2403188a61a0c7dd8811015614ec15187370da900be00680a30062021401740399cde0f74125402f86b600e4018800d0c1e10fc047845b087613bc2c980a3005e3d7c1cd8f471b66057c7b684091e5500be01c803100d200bc0398f5b08b6470424e81f280e700bc006860f087e023c22d843b09de164c051839b04a61fe41464069807200c40178f3f001a183c21f808f08b610ec27780a307363d0a01cc35b001a183c21f808f08b610ec27785931eea00c4006860f087e023c22d843b09de00e47ae8453032e0034307843f011e116c21d84ef09b6028c1cd8f29054a02ac3d1882711ea3daa018c077014201a408f800d0c1e10fc047845b087613bc2c984930062044c0ad8281091601ca018c077006200342c984c2814301dc006860f087e023c22d843b09de48947ae407786b601a6006860f087e023c22d843b09de136c2c980bb00a201a472a855f239636ca034c02f0502394422d91c1093a20546a740519eea394c0b2811308a6065c2ae8b7706521efc408853904a23daa018c00d0062489479f403180720034307843f011e116c21d84ef0b2600c201cc00d0c1e10fc047845b087613bc7a24031853e3d1c140912d1a950036005806900720034028812d006205d406883e3015a01dc050855f01aa3ac44b3921881ab157c00585451d45028629183e3001634d47558f950b9a045c0a381cd0f821cf479a407787c6002c03b82df0276058c2a280a11d5d00c60288441001a05d40b680d508b200c206ac05102ea01240b6937d015a01a406a83e3025a00e400580a305be058c17384db02f234ec0508f9682f3002c4a9868b1a721bd441041758072002c72d803900163e1c06a8069007204b4005804b1ef5058e0058d3501423e42096c051001a00e4034800b025a03441f18163173a099c05182b91d460f4434f416b81460ae41f18cff1a2a0a9434f41638072002c72d8069001a00e4056812d01a20f8c005824302c614847514163801634ec67f818d028e07343e0873d1a2904ee0058cff024e34e2096c0ad00a21104006803900d2002c0518175025a45a44538243023e03441f18135134e056472d41358eca039a096c0ad00a2003401c80690016028c19f8243023e03541f1812d02b239840508cf2825b05d44d385d92046159c4c187cb135a26ac3b184bb136103560058039001a3d92056c0bb00a3028c02880bc8143045c2ae8197118a43dc0e9405180a2003401c806905162884068815d07c60284269815d012e1e5c3e2800b0b863a8a050c0970f2e1f14005824680ef002c7b18eb1024e3e5a028c00d007201a4005805100ee116405080ad1b72288432480d51f2a3d8c2af92570f2e1f144ab818b057903560058db9144213cc22c80970f321e5c3c088010f8a03441f180d50316069c0d081d11322155c2af8f891172332410a824e81ab002c84483491c1e0e243868f3481a3002c7b240ad815a28840688f951cc63d8c2af925720361afa068c1630312148c04b87990f2e20043e280d101aa157c72f8101822606da06ac3e302c61afc4ab8e5f03161c349398a3a81a33da4727855f02264dbc4d640ad9b96370c6d6804b1aa5028603b8459001a10f4097800b00723e1c005800d007201a403b8db91442028c22c88291eca025c3cc87e5111a3e1433b8a6880ef003401c8069001601dc0508a210c9202b400582df012e1e5c3e28957032e3e02056c00b02d6) (ReplayFast.packedGroup 6 0x784022856703de115c8e0922900460ae42d088c7003e079c45b85d510e5026e006868f0136003400e8001005210fc111813901921c9c005851d02fa029e7b28ea31e9a049c7c0409b88e600a400e8001001a026c05580a700161dfc024844701163ab4068862f00a6045c5ce83e90192050487d8f808157026c1ad40a781fa029a04dc001008a002c014801d03c2028c0d7809b0272159c064409b88ae470491482b90046168449a802f918e007c45b82c7116500a600688b10aca0034458800d08b610fc30780ab011610ec0008049005e1a0c00e80a30ace02b404d920301a61d3c38b86d50cf6031c15a80290636256a069d2030ace116c21f860f011610ec02486830d2a2cdc04e80d30bce448c06a873f09f2031c23c80ef247a048a06ac5d30ee5034e332866911261cfc1158227018e00ca04dc45b087e183c045843b15f21a0c04d9003052a1d3c34a40ad801a116c21f860f0156022c21d80ad08c211f484940ad801a000401780ab0ace116c21f860f011610ec0248683014601ac056836b166e02743a787170daa031c15a8d8101dd02b600e800d08b610fc30780ab011610ec000802f0ace2be402480a3035e1a0c8e888cd052a095c34a87670ec21d3c36a85d7056a11e423e8d81124a0d4426684d715d102ae1ad802f817600ba04dc45b087e183c045843b0d062be446690030e9e2cda017c02f00bb35ac006402f801a4ac4051801d035e00bc19981870002011421f86830c1e017440391ad0aae026c1b586390ec21c842ff83a900fe19c204dc01d030e0ccc05181af001a116c21f860f000216342c5809b031a225c21d80ab06520dea055c10d099a19c407780df1431026e00e8d5f1d360a24055405d8c1e1a0c21f845b0126011499f91d10b9e063444b843b15f2400c39f874309f2031c23c923d01ea034c02e85bb0c71024e02291c106b2256426f8971214a12a445088d4805f003495880a3003a183c0178141012646b4394892704ce02ac6d88e9b109621447ba4093801a00bc9588001008a01dc006845b087e1a0c3078001003a1ca4493863904ce0a4c74a88cd015610ec1f68db1004e13fc7ba810d095501de21f86830c1e470491485b10e52249c31c83a705263a5470092f90b3100be1b180a3003a06bc958800d0d06183c30d800b005e16f48d68729124e099c0558db11d3606340a28a1f144619e404d8692805f00349588001005a028c00e81af001a116c21f86830c1e1ca4493863904ce0a4c46680ab08760fb45cc8db0805b011421f86830c1e470491489590b620bec17b87290b3218e2000c01d000201dc016800b0432396c00582d911ee190c69a402d8002002c72d800b003a00040178077005a05fc006809301a2047c12180ad14e2121432140d19a3a348468a826b02d502b605182b91d1a3a1474b82a504d611fa049c02d005e05fc00e800100ee002c121811f014606bc1ab8d391d5e39847af85211ea901de05d802f86b600346b580010016396c000801d005a060c00581e1014606bc0a0811300ee115c8e092290572024c96f88430d5622342db402d80020074005802f0176047c01680ad0296396a056c1011cb500b6016800c81270f444db402f80020034005802d05fe0034000801d005e00b4107800b0146396c089810102563d4c10b8e8c805f0074000800d0016028c0d781e1005a083c2498a1905b2396a016c68f087e1c9c2b3851d005e45fa000c00d1ad60034000801d005a0354039c60f087e116c045843b0d0602b2016c0a3001a0004016845b0176047c0398493003a06bc307843f011610ec91280d10126192c27c847d020a267450d84b71431041600e80a31249024e0068001005a116c039922501a2183c341809311621d5420840d1803a0552049c0a3001a000405d811f00e6124c00e81af01a100b60068001003a024c01680d5a44a0612016c0930926028c00e81af001a183c21f845b0002022c21d868321c202ec466811f04aa0dac59b829702aa00b43b0876300a1024e006860f087e116c000808b08761a0c04980ad8a22027434a409380e60032042c8a3097e22b2028c1bf133a078c50b4001801a35ac000402d86da0dfc5984001814602f400680930e2e021405680a3003a06bc9588493041e060c21f8683100e1d843b3874f0daa410400080510bfe093401680d1924a0db2028c58d0c6e432c1b74001a5623d7c00084dd1eb9000600e92b1041e00347af80510002368a049c00d0c1e10fc3418639015a02142c682990d290216051801d035e4ac4249820f0306003422d843f0c1e024c068808501a71c5c22d86830c1e2be427c847d2382400c3a788b081a3028c00e81af041e060c08f840706da267450c87610ec6132424c409381460074958800d087e1a0c30786950c72024c103858903fa07dc06980d10179034e051801d035e083c0c188ab112e22642f18b3081a3116c21d80cd0e2621b439f84f9090200cc1be86f311f903368e085a1245102b6051800d087e1a0c307871d0e52099c1498639012602f495891ad01563d1479480511b620a9420a841b04163c12055c01d04a60a341314093814600740d792b1041e060c006845b087e183c46680858876249444b4073887e1a043938567005f147428d872308f2125a00ec01d001a028c042802f0016028c039811f0486)) (q (ReplayFast.packedGroup 6 0x37a2107c0011a85082e0008dd0840f00046f741fd8002388a0fcc00119c507ce0008e0283df00046f341e9800237c20f3c00119b9078e0008e1e83c300046f941dd800237920ebc0011c1507460008dfe8397000462341c1850615744ae41b7870e428200dc2f70422077400d41a7a6f62012096d1870f2e1f1409640ed8042005407641a18896127c2ac84dd0f221e5c40887e9103a222429b86050c0e424428383c914be46a2099c729052e18ea03cd36309961334505405b800201e427d806f024e10f423a842b0446039c02d872702761b9c2ae8bf3093e386202dc4fb00de049c0bf856700b501e600080e71c39016e21e8475085602ec07380790342069c02d8001087a11d4215813b01ce02ec22480790282088c3228083031a180c14380970f321e4437288451f964ab435d81b709c6139c27281330dce2fcc298865520ce2ffc32782ab07ae15a41ff8bc1189e0902099c525026506de0008fef1c3104ce301843d08ea1124956842b0276088c07384e309ce139429485270caa419c32782ab0ad204cc3738aee826706bc099817702e2408c3bd82bb05222ec45df82dd0481069e000843d08ea10ac07380bb00f206840a08bfd00b605542ae8df482ab0a1c0aa41a181761c14395805b000205040ce819107c628840aa89051c1506460008e1680f310f428e85190e321cac21e82230c8a06440ce8079034206f40e381a7204646645e789f50a5625f45e541a795ca27043a8897d15ee14ac57741a1979a1d4481185d9095e14d203cc00107c607240dd81c51a822bc45038dcf035e03ec03c4191953215740ce4127800205fc0ba843d0cde19cc073856708ea088c05d842b0322147428c87271bea389c7128d450e563d8c0ae86e70aba049a0c8c17502fe19bc21e856708ea10ac11180e70ce619140c68197033a06443739174833b00046f64197800238720c8c66f087a088c0ca849f032106560008e18832315740c88171035e248457641918002064450181131ba10646106807f172e0b1c594418d800238820bfc0b902f3000470641759a4a02e40b6c0011c3505ae34886eb0bfd058e355869b0b1217ba00cc237003102a635484f1015218842a640a989e21bec21d4059888241d4054805882ab025c7d991c8829f4a0c687414b887a470422b84a10006186434c85430e5904f60478aa6827710f428b4139a696207c345412f86c60d2c04989a4825b157c766412b8b3e4a22093c49f1525048e33982d71b56419a085c0970f32041615386730dca1f943c08fcb05aa213c2bc85f6800b001484241018c0619cc43840ef8ce64d2c8c6927c81bf050c0c7899c81ab09b401b845109ba431c90280111f85016602480bb00b1034e341807a81a3057c21840cda41224c201cc77f0092246414a8038819316b408540c79a2e341c69581251a5209543448954815b07045e340a3985e3df2049d285083a10ea03bc60904f620da02ecf7f12d23de2029c69d2129002e03585ab0d0e42047e685f8800710f422f4001801600040018ee2805f08e4448402d8d0e116c2d584030cca3edc2a340038002028c001860f0d0601dc547802d1dbd000e000800300ba014c75f8ec51dc200bc76d86f106d23b7203bc0bb000500b654b845b1215000e0178001014635cc76d802d1dbe000c018d1ad0179000e7628ebf1db2000c46d8409007e05a475a862d1d9d00b60008a8f000235cc0178edb1d8a3afc6338c6b015a00b476c88db081200fc0b2816902a63ad476783b31cd900b62de800107020a946b58683087e088c2ab91c1093a0184307802f00023b6c6348c6508b6002c76e845309ba30bc71b802d012e47b442880930f321e443cb8489090e39b403b8781102200c440e89031d9e14dc0ce850703ae1c241a69150805b3b6c0a08169005a3b3a056c0011ae63b141c0802f1db63afc15280a31dc2000c30486770c563e7c438841508a63ad47678edd015a121405390991cda054c04b92210f3217748bd40ad8d1201ac7628381015602b408e82b510b902b611184b90aae1e2c73640ab884a3a2a053c48b1c6d026e0bd8049078602ec470405d81763402017c00b00024ac47714029811e13bc21d401d8d06039a001c0031d8900360ca823a80073afc770876f1db1000602e80290002007400680030efe002c0534003800610ac006801d000200a4005809b06b6468c2ab80ab05163a8c7c0802f1ef6208c89684b7102902ae275850d0a1e092425491c1005d026e05180bd000610dc215801d000200a4022802f0047008c0664003801a007400080290136000c017800b0efe07842b785571d463d347c089091ec9000e1ad8029003a000c017c00b03c23a8c7b98f81229e496c46940038136003400e80010052011400580030d1a10fc0f080a3035e115c442806123820ae41ac8975039600bc0c383d1142100be39483db0c72448c20040038136003400e802900161634017856f000500be006809b003a000401480a3035e02f42c6868d008a11ac00581e101460ae4017828b1d463dcc7a6916b1e6100be44291230bd200bc066400385163a8c7b98f4d1f023c340a2827f0005026e04d8001001a0074014877f001602ec15680d0813700343478029001a026c055843f044604e406490b5085a4682055c473014602f40058029003a000405181af0136) (ReplayFast.packedGroup 6 0xa9c680803519ee05648b8866f023900d668b885303f2117421e80291a02307c0348d2b03361e649678097012a4674678815d006a341c4608d1f21ae0bdc0cf8987101215542b68d7c833701a46958d170ce634043f2819b1a1d01a6680843d03f2117460f8c1b00d233c46878157007a02643cc87e5033619bc2b3811c8337345c93e806d1a3d05660cd815919a9066e05b81f882b305640c2c56702e9056667b8d01149e05142ab8451031e1cbc3e08825235612c476089fc8143335408e8d010ace05d40af8d27023a159c0ba8cd51a02155c0998d1f07c60a0c92b80a1129d04ce1ed8d0f1d72341a097c3e3120a343a08ec43f11a2001c05e411188ba13cc0d2888a81bf495c7ee888e819b09b40eb409f8e8207d2045c45d08b215642af81e880e701bc08f4041a4d20d841ea80b480733b3c0c78e8e803302dc003c1a10322006422d84470116183c21d807309ea13dc06681790456067405d803900820bac0fc8237000e09c412440738342006422d84470116183c3418039019e01cc27e8613030a246c87081910542027c1038e6d03de0aac0ee82150c6a29f204fc447007202ec00c845b034201cc067808b0c1e13f40c290e1013e056417580df04a60a240f3824301820f8c13e834b036d037e22380390176006422d81a100e6033c045860f09fa0614870809f05d6010406f825704c608dc08e40df8072056422380bb0032116c0d08073019e022c30784fd030a10ec870809f09b621e43d487ad1f721f0c837834b03e64944123409f819e022c10b8251048a0864113811102860f8c097826b1ac2027a039c1a100321a0c05d8039019e067403980df21c215e48658133042e09440e88245043204443604133835e033c099815905d6284c08f91e9033504ce0d78f3f048209dc7af82370222050c0c787b510ea0b3c50f40df833a01cc0d781a100321a0c30780bb0072033c1b589310266047c0ea879d048209dc7af811101bd01ce0d080190072033c039818483ab089c12881d1048a1ec410c41a1a44a0062099c6830c1e0a5c14a92ff21962cda01cc039032e00642238e8a819b116c307868323a207fc0664019803207f201cc01903fa06741058179007209d43bf81910f62092204ec9cd1392191c4e54065811602341074019817607e40bc80190882191404580650efe246415c83d1049206740c8827504d646cc1a5819716821164309835e80cb191415c806502f2006405d820b07a209241158269022a047c4e7406582f2006405d86450572104c08f80650cde067408b83d10492078c4e7858d026609ac0c8406581761914209811f0572067408b83d103c61a344f14019817605e404e829704ce19140fc83d103220674124801900c9027604e80ef05590476003827081df04740774193808208dc08891531d9103be0bc81a1032206740c980ef0491068611580bb03f211042418673033a064c05d820b0222068400081e28343082c27d86910926047c24589fa83270244546816d032602ec08d411d817607e40bc8673066a092208dd2c7023303840fc40d99fe24d941c985fe815b481c40d8bac80ff05bc07840758232065c06c810d0882083c21e816d087e0634238846f084606740af855f00ea046c03f8179050e076404b91ed01d606443cb84e103161f1413a821d03aa4b343a083df09260834056411b833a157c0af8423083e07e48c3812d149a1e5c0c583df103a153c2858d552575046606c8441041e10f40b6843f031a156403a819d129e041e143817881b31104107843d02da10fc0c6847108de06740af855f02f20a1c04b8797103a0364848850b260646040cb8705032209d40838bd90dee2a62083c281087e0634238846f084a108c20f86770ce6078c0fe86850e8204742d687710dd6187a06cc43f031a067421e816d0882083c08c817902be0a1c04b808303960a14140847108de1094211841f090a122c06c820b0cee19cc02281e303fa46b40ca81a1032e426c34287411266047408185ad25b203cc30f8107067a2cec3bc4119888202f203ac0d9087a05b4245820b046205e40a08441041e020c0e5828d050a0a0421e816d087e06342388425084e107c14386770ce602f404b81e303fa01d408c811b235a10cc0ca87db03420c9408e81968463036421e816d0882083c21f818d08e211bc212841f033a057c26584b315362a4c07f8167146205e41688673150a07f43ab85d281c3103c0ca40d9887a05b4245820b0882083c21f818d08e211bc21382c30592132c2598bfb17e60364160815f0339036607f8347051e064414080d901c2059c5958179050e2dec1d083ab179a1ddc162823117350b262af819c858713144cb42c1898a2a62138c27117410afe0b18a9f073e16442b942bd879a4a3215dc08d0d690ad6137810480333f7c3ef8018800f04443e787d10f5e1e3c97880071a31027e3068a45013e024a157c70502a900060008854855b000439242ab80023752152c00114810a860008dcc851b0004626428b80023852144c00119bd0a160008c4a8503000462442778002377213ac0011bbd098e0008dd884af00046ed42538002335a128c0011bad092e0008de28493000470242478002381a122c0011bf1090e0008ce484830004670422b800237f2113c0011bed08660008dfa842f000466d42158002)))) (q (q (q (ReplayFast.packedGroup 6 0x9d400f81e3008a02ec107819d002e011c02f8229120609d40f1822502f207f433a8145008a0c6419083d1049245c41368191003637ac2bc82930cce0632023c5b300ed005e0a28179045a08ac32e87911022025c0fe85b3032a022446981968007007c0f18077003e021400b81a3008e13ec96f806f00d6000c0fe8473024e01e2023c30d063e1bb408692b10d3a1a6c88685b509524702001c4572382089402f8081008e02ec107843d06420c7c1118003095213ac21d80c90275000e22b910d09d2000c064c5bf0c0203220d1d2df010a007c112805f034506860d0816c83470204023816d0416122c0ce81e302f208ac0898239138d0686245820a802f089496f801720fd043636286ec81a31aac34d8496810b034404292de81a3089405d820f061a007c9a38319062a0c8418f91cd002e011c022849301a225bc2b38a0481a310f418f91c1214a039c22f86011ad6032633781e300f63e7c11540858192089402f80bb041e007c1148319063e01bc4818045035a02042ce80e50706109c0ba808523823fe407388c90e9a45a2042c96f010a03440a285ce81a34bd40f040c9844a017c05d820f003e08b411484fb0926240c02280d101021674072838311320214456889f12fa179403587d6803f067411280bb041e08a411680c900de043400f8175030b1a440d1401f863e16bc4b78225045a08a402f84fb02be124c022801f010217ac07280850705007e022808101ca0e0c44c801f11560b1c44f410d844a017c2d78229045a03240c28691032a07f422680a10176083c0af8197093e30bc1058903008a2494040810d11490616348805f0452068496f806f02ea10f40c28475207a10cc834418580de06120d0c06f045208b411280c902ea16bc18f84d1095a06840d1c1fd0ace016a0d0c5eb08e612f2050c565014101d603a84748337057c0964123905e415c091410f855208d416a405587ca1df40878054824719cc301812305ae0b5422692a68117155c04591a282bb103c0084159817a054e0fe80ef800e03bc0c6414f8ace477a09bd243026d04ce34c92e6805b15940168e8a825f1a8c1b0411d834a1af47e78a3a8077057c01d8506820324bc8f2843f1d5a0f2c23e8581202103ae046845d0875001622884dd0c16001461140c7892626a2060c4fb0abe09e49b089f8815702341c293550e1d028603a8ad6813f08ac04bceb9049102263a0868910ba096421784390c2a040c117408782a6099203bc40d032901a603b8837050e07ca01ac4e908b222e44578477113900be11b8200805b109404f4019831e069a008cd01012e021c00c8cd5006a34940088d2d03f2345c2dc860f087e02840348d27183e306c0af802d09ea13dc687826d01be1c1434a86390af240bc6948293005d00b60088d2d03f2021c04b801919aa00d469285b90c1e01a46938cf7031e1cbc412871d0e52476414988cd005a234c6914035812e021c00c8cd5002234b40fc85b91a2e183c21f80a1183e306c0d187331a5218e427680351a1d021e0fc80b71a0234ac66a931700d2349c0448cf7012e02840088d2d03f211740468c1f1836063c0a29047010e33c421e817d1a2e46f43c888110e56159c8ef851d043610d42ae88d30566287469181b107963572043cd2b19aa3494687860900d2349c0448cf7031e411c678855b002234b40fc8d17237a253c07583730f22121408680bf010e096c691892f018d02260fc80b71a02343c6958cd504f6182404b808900d2349c0088d2d03f202ac692894f24ae12143c887e91a46019c3f680c7213241dc67840ab80da025e0348d27002234b40fc8d1f016e345c6808cd502ba02ac692809704760704678409783f2340468f80b719aa057468b8283012e1e447dc80691a4e053c67b40ab83f2340468f80b719aa057468b8283014201a469380111a5a307c60d84dd0ab6037c92b83bf0e0a1e5c69586950f8a16e48ec921d19ee13d427b92090531028600886891a5901a60088d2d0d121d042b2821d03f200446968689016202ac49940358af200be0178d06802307e40348011006a05d468b809102d20a0c0608d2b020219bc33a8d291a02047469380df0e0a028208ec0c11a56040433785650239040668b8011025e3402060c03502ea00440808d168023343c01a817503f202dc66a8d17026634ac1438d0124ae1e643728fcb0f0221143c8815f02aa1c14339860302b203040418d1f054e213c1308905244200441ef866d1a4e159454c8b7b0eee0e9c39b8bb3047e1942099c159018200d40ba81f9016e3354680815f1a3e345c0cd92570f321e443c087291a1e04cc75c884f1a52341c0088675052642bc5278b7a833707e405b8cd510a6345a0accd01006a157c0ba40c19a2e03041538d0e81831a3c69581f91a0202dc66a803502ea345c14386911a5219bc0af86670bba4882044c0891a1d00d60fc803500d302dc66a403580d200d467b40698182347c68b80691a5619cc680927b1a1d03060348d2b0c06345c680803519ee46f43c880c1001e349a060cd0100d234ac68b803519ee46f43ca87ad028a0554382843d221a45a4242817d126e33c2034cd0f1a2e214c0fc845d011a307c60d80691a3e1ccc680803519ee051475c8d0705260afc678803d018202643c887951f721eb48838d27221a121447d40699a2e) (ReplayFast.packedGroup 6 0xce0018032811f0694000408d83560002044c1a9000102160578000810702c4000408188ce000203fc45d0001019e033800080fb1e643f8879480ef44ec0294075944e01c44cf4069800202c4116813680cb0a1c7e5867302aa0a9c925812324fa1aec0cc4061861e442202fc0030e921bec3ee405ba0be000202cc3d70772178434c919880a70004187831b033e018a028c2f100fd01262ac84dd0091012e8f28000809300dc3c3404785221dea018c49326c226a200ec117022a3522003c00b0046000400380b90022007420780311db1001e0008007003a0f9c00e8edb003a029c1048091030601bc08f80c6803b0244023801d03060014008815f0abe01bc08b811f043d0076000804702be157c04881a509e6009c05c801d01d600ec0088601093a045c0968a4d230e103c1de87990f2a1e5c3c083bb0f5a205c40e803102064c2c09f818906920d8c20980490916035c26c850b24d6064c10140499cba3924721826d235d00c6000801d009200c2023c001008e02e400e801108263ddc024c6910aca2342023c0010172394c08980910306082408f84931352131410f403b800215948b940318002019c055905e8047000424980b91b62159408f80c11ae50076000802708de1af40d2801d00ce4044319905e803b008c00080b9088210fc21e84f3034a15948b98103261604fc0c4838f072e004408f811710b20072013c1110001008e00080b9152d00764eb89b50386274a00dc3ef07e1005e037829b024a095499991d51605002e05b8000800f02e4008400581720002001c08d00030004001805b032d0006291800b0002001c1078017033a001413a892511a61cbc41240058016000c00b8007041e10fc002819d0502057c22d860f0d1a4744047843b09ea13dc028902f04ce476438280de802f05b49588005801600146b58196800b000c00b81fd00de0674002801d02e90016005819d000e083c0bc81fd02be027c005801b000605e400b81fd00020fd4003820f0b1a09341e882490e0628b40028190802f004420780008007078c20680018002078c0ca800b0cfe0654001800103c6002c2b7855702da06740ac80610016006c0bc8159008a001c107815f03fa0f44124825f1d720644296822a80070004005819503c6159c2b74001800607f4958800303fa05b40ca800108b6002c341860f23a210fc8e09229044606742d88557002e1594005843f0446155c0bc801b033a47040228281000e083c02f824904da00ec38286390c7e16441028293027a061c4ac40178016001c107815f02f21a0c307845b0b7a10fc00d822b007e1cc43cb881d1d16017c8f985050e0a121431c85990d3a1b4c70084a88007065422b80170c8a16f4005801b02b235ac022802323820184914824f004e000c00d80450016001c2db86ab26ee210c254808104b6497a00bc195082613ec2de80110092470491486e3024e19140bf85bd0d4a002c003820f000616dc0ce82750492051493d8eb90322058c115400d850e036a005c1790016005c00d81e3001a083c077817b017607f4008809b036a0382006c01703c606340058091017a06740c2801b033a00340528275032e46f402380308017002c0b64017833a002c0b6818d0b7a00042068195009209d405d820f02f2005c8de4049803600341274017800210340ca91c1093a02ec107845700361e6400b8197175600c413a40178dca05e433b843d0036005c2ee832b032205f494040318f2220442ae9119256207f200bcfc90491002e00580010062005a005c18d0096078c018820f02a6079400d804900ca02ec02c9093116a002c084805300b612a202cc0bb0231012e018820f0492067400d844100960644241822a8097157c00d81310456016413a4031833a0244041804b24ae1e643c886e5108a1e040bc818d0492182403485bd00b6065c3f48195006207f4035c7b708a2076a034c18d0c12495c3cb881d0f8a1e447dc87990dca157c0af801b03c619dc312862724260a942bd87070322013417b810503fa1a240348485129e481c0cb893b04e901a60fe868900360bdc02681cb050a157c84c8275230222a4401819710ee15943a0873917fd017e26d84dd09c210ec047824a80a310fc2c2403d80a206fc24c81c7039226e200dc03d003605b201ec05f014200f202fc20b0d1200f42b2801b0916124c0ce855f022627e410683d11721016e22c86910aca01d201ec01b007a05b2025c107019a0a2a023c49d093e47040ca403d832e011c105801b092606840ce811302b6427c40c88211f721e6c4028275007a083c02d8191009605e202dc0bb02e6047c4d4403d807a11b41244047832e156426e820b003606840c68007238a083a00cc1430031006e00d819c803b159c348805a8037082c00d8197003a05e405d820f02ae070400c819100da09d200ec01d0236078a00fc5671359007600e820f0176000200ec20b0036065c0ab801904ea05e40e0806d0321006e00d801f041600f400e818d087a158440381e300fa10f4124860902f219dc0348705082d007600e801f88b222340f18159003605fc00f826d0491007e0fe815902fe039c105819d003600f40ab856109d202643ca87ad0d1e06340aa870502761214068893704ea023c0a580768037083c9588152802f02ec107400380be08a40018903010a)) (q (ReplayFast.packedGroup 6 0x14418b883d05d20de417180f3002a0c4c357807f08de012c02d935f0d6e14fc04c80eb0cc20ada028cca509163172008c2e905c60c5c18483790022002c02a8c5d06120c5c17482e306f200440908ca502ca045497e401181e203d441e8010808f0a9c33982d50fc21f8c3ec83bb2032177a020c00b10b100ee21e80e10ac202a430c872b04e60344886400380060102018c3771db9008607f83471079004e02b803100fa00ec0188141000a0f8c6d183df0042015408b8013186e031461a805500fe104c025805b1b6a16a42d785ab0d2201640348053018e429425480510dd6426434e81670ee61ca495a403b9b6200840028055022e004c2098db30062015c6da814102c201f402d80a51b4603146dc806908a2029c066818b10561f240e9403180aa0c146d98db100aa00c46af8a91007602942288db8806336cc6d88055022e2a440528db900621144053804b03161274452403b822e2a440c788a5093a012a018c083054636cc6dc8031090a36c4010800500aa045c0098c37018a00ec3e38845081e36bc000805b025636da01dc0c5010636e402a811700fe49446d1869102de42641dc80691b060d541eb82371b3e01dc037883d013900c66d98db10042001402a8117002601fc2078daf00ce424405688211abe1f24062841324a2073c6da8da3031602940b7809900d2016a009c05509264d84039801302ca104c20780311b6a36bc0c4805b014a16a46dc86731b6e14b401ac045016900862af855d1b7d003e02a801d09e6023c0138035025e02dc088813f1192158403980210076037c023800f0a2a1d2c09d400f808e10f4070800f2219011e2b080f90e4e1a3c15e8046806b007401a856501cd00d600e808f1f9e232200ec055003a00d46b98117010236c409880051b72368c6af85f10f8223643fa80d30259020600e8d730abe36c201ac01d030e0ccc09b8081006a2692040c01d030e0ccc09b803314ea020441e8089142a35cc0e1856514f102060c38333068e0d0c19d8a7f145629bc0848d73000e033c2b2832d14f20f8c08040338bb204ca00ec13709d2015421e856101c2046400e80331ae6045c04080e5250a0214405871f053a2742042cc891866237c1f189e68103015400e8d73022e10f40708561026e0204886809f01ba02e431880850246026a05cc13700aa35cc08b843d0ac202e206ec35d1f52232205cc0810e3e0a74049809b93a22d645ab8139107a131c1a38b5c810b13a408c880d01c100ce02a8033006b045c6b94033915e007421e80e1026e021404d897d01ba03a40338033017215d401a409b887a03849428137026a15844f689a513ce07246b94085915e12342b0843d0d6213a408c80e10136046c39386f921361d343a8813d010a22742ba871f053a02844e8401d80aa158421e8137010201cc0c0801d0d62115404f814301360d7435089ee828713a42b0874b023504f61718c89185230cc6138c3f1882051c339836482771c7c14e84d48273022407f809a826b10f42b181350d6104de6d18d5f06963632099c341107904c60988d6b1b6d04c60028d731b46157c09c84e11abd04be0478a3a80df0c3418582b6804702c40368022809f19cc153826f05ad0116037804e80230114008410b8a064aa206cc26d021503069bb80d8815b15640564097812e030202cc6df00b100d62b0803480ef0c5c03b402d8d1200b2054c081015104b604b83f880a70c5c0294127887a45a2092c07f2341048e63d8c88823f01fc446411d80fe468a08dc0810a99046604088b88223023c41c4109847a0012083c0ab194101f66af8d7302920be2007c13322fa125a002c0050022003c7a2807f082622347a4400f800a00441a98005002225ac08481070c0619140058d9b1d8a001400891870f2e207403e881109f6016c02581111e8e156c8fe845121e2003c79f80cd1d0e0d6414f811382de01a2088c05b0b5216bc2cf804b0212041c301800b1b363b140028011230e1e5c40e87c502be01f44098c89094212943ba855f03360f7c0c580a7054615943488999043a3cfc39b90650cb1041e7a68107021a02947a1410d800a0572084c0050022103c7a1806702123d343f6835282133b140058d9b02be001400891870f2e1f140cd818b081e3d0c7a5881d09f619140848f471e3243c4743829f018a0d4c000c0a700b608b400084350b4904266b58f4a820f0014284407d8016366c3c88ec5230e0152004c0090016015e0028a948013002402ac00500210026004803f80fe223407e400980de3dac54b8237007e09fc8c387990f2a01f43e883bb1a32002402b81ed0d8609fc11b91870f321f4417087970f8a1e541dd803f019e29349288c9f07c20f943c18054820b1b1c1d8410385460262080c55f1b3903e62b390f50e4e4b92001c0030d4503be001812e80030004001810081d703ac000402d805a0002020c0410001039e08e800081c30aec00040a9800602a2049c0030125037e387800081b71b6400040cd92be0002064c0030435031e3358000816702cc00040c18006197a031c063000102f600180f88177234400040b9a482000205bd309000102d62318000816322fc00040af99760002055c40b0001029e8088000814b24bc00040a180060e0a04fc0030a85026e8ca8000813302d4000409788d20002048c0030875) (ReplayFast.packedGroup 6 0x10476e855908a24a2415180cc80831a440088565094a1f3201ec52d03d5009e5458054803b001400580171db6009c2b28edd003a3b8c02a8d7301aa3afa00ec01d00a9009e02a8041024a002c6b983811d9e22f43cc87970dca207401e8ee126963b8c770870d001635cc0b48049010e3b740138e6c8083005c34786891db63b3c30e8ee11dc64d2c41d879b117a00b2007c00f002500fe00b8006807b005c76d403b802e3dea018c9f500e22c6a011cf29002f015400b800b082636d49638a90803f002c6db401780aa010c00b840f08263dc49638f82802f015401d800520661e543c88fb9006e103c2098055002e05f400f817700621cac01f8023090a443401e92c71d3220147b6403d9d3e20147be403b800a0154018803b007a0f8c015840f008100ae143802a8077005c01d8171000a015481987970f8a1e643f282870062050408b8413258e3d8474f83e312ee036c0e68f7d0ce6062c3ea403b80aa00ec2078413007f39449638e56807700ec01f80548083047c7b7403d881e3d6a01dc055003e00ec20992c71ec100ee21e800500aa40cc3cb87c50f321f941438031002e05041f187ff01b6155c33780ba806301545398031258e3b7a018c41300a900b60058d72805316a402d40199d463d3c7c04017887a005c00c806d016500662b38018803b0074539401980fe10f400b802909de004428c91a701a2227403680ca802f015400580430082005c00c829d00e605344cf801f822e0f9a00cc0170016007c6b98d4f1abe00640fd8db2803f002c00b86a700aa01cc021804123d61e440fd801f1cda3afc76e8ee107ce104c207860910fa3b7c76c9299014a3b8a00fc00b002e1a9c02a8073022e00b42ae801e805b0154021804123d61e643c088450fca1b9400284fb1e563dfc207841300ca3db47be80a51f01008e3d687f3023e3a7a00bc00b005a010c00b829d0536002c02682f7021a008c6d7402d8086010402a8005005a47ac8199238805b0154016840f020d00b60058043002e0a6c14e82f700aa00c40168c8f017e1e447dc843d007600f411981090e22161c2b68edf1d3e03840a291071ef900f601880430016005c14e829b05ee00b4076807f087a000c64780c30f321f9402080050e5601fc09383af07be40e408182d2807701fc21e801100a500b60058043002e0a6c0268055007600f402b81f10059015e0058043002e0a6c026829d05ee10f4008807f0422077c029c567019100f61918311107900ee0058043002e0a6c026829d073e10f4008807f00aa07dc05e80a1107a04cc0338311061603bc07e8105013e4aca018c0430016005c0a7829c804707ec4ac804a802f010c0208017004600c408f803300aa47ac3cb87c508263a7c78c82731ef900ce005830500a900c60118017008610f4008807f0062038427485611136046406485710c2a016c01d4031800a010c020800b00aa00c47508d5f1d023a7445e840f0f323a6437288450f02104c74f80a500d63a8a018c00b087a01fc02a8043028a36cc6db8d8d031e15742078daf00ce00c41ef80030e560ec2018c117000a002c0e987c70fca013c2098db9014a36d2011c0171cda09cc02a800b1ae60f1c002804300823afc76e8ee10c124c4420787990f223b643c080231dc64d3c94c402380aa00760528a8a802f002c00b801d131601fc21e80930086010402a80530ace00f4018803307e60234011405380aa07140e481bb0ace275c0288ad2807b01fc21e80930086010402a8567006200cc2ec9039004500c65b081bd038e2b3c02889d2803b010c020801700fe10f40498a430e02159c02180411496010c020800b00aa045c4cf8005006601440d981c3141d005e03f843d0126010c020800b00220c44186830b002e13a4093801d115e1c1404f8097056e00c49958a43147e001401e8155054e3cba01ecf650fa63cc2018c00b003a010c002898b1dc605547704017861a01fc0308053002e0cdc076809925624a32011c02313a226d435689d6804706e40e38ad2802f014c185830d06220c3c02180410016015402b88e905e60bd401185bd000a042400b8a27138a071419c402380ae0bd419e82f306220c34187830b11d2014c03080430082002c02a80590062017c01e8473256a008a02fc0430082002c02a80051ae639b400b81510d0e247a018c30b061a0c3c0218041087a01fc15b805f014e12b42b3803d00610166186830f061601840218041087a01fc7af92b1056e017c05384ad00d1015e029806106160c34188830f00fe10f404980430082002c00880ed01e20dbc04c848f091a42947af82b712c60244286803d13162922029c06106160c34187807f087a024c06780430082002c02a816712520cec1a3836f1e7e3d7c02b805900a60adc02f80a725de01a62b3837680b3016411b82d116a20fac5b34059960a0cb457d4057821200e455f40539e7e010402b8b6500a606ca02bc68914a22b545ad81bb0251014e3438b8480a303ec41e40438d1e110c2b380ba805b02f40b34023970a01d200ac023001d00460218011087a02ec2b38011802205040058055002a00b461a8ca5006e27f42b28ca8805b005402a8309062e20f41bc8ca518ce045c1094015802a01541108309062e20f46448043009604949af802d196e32cc33982c2802b01541108309062a))) (q (q (ReplayFast.packedGroup 5 0x461c0cd815f0f32062c3c0841300123dbc05382a300323df44fe818f090a3a7c0b7909907723c241a4825d1e59006602a801d230e104c0048797103a057c2af8001022e001c1ef80b11d3e3b4438282ed1f0a0084347801900f5008600e8055230e104c00483df0abe1e5c40e8007000202c474f8ed10e0a0bb47c291810aca103c7b787c50f321e040af8005022e042c4b88021004a3c22010c2ed1f0a02c403380191f06000e03f843f00050066002802f1e59002600e8055230e104c3cb881d0f8a1e6442287e50336062c2078107006e157c0028001022e001c008807f07be1a4400c80091e0614b47b8828700423db42b280b11d323b4407b87050e16042c3bb86eb0e6e1d043a280631ee60a8c3398027001900860af89fd031e121484c8e9880331a4400e8055230e1e5c3e28799108a1f940cd818b081e041c000800700220f7c01a80a7014a00a4151805b0096167c2d78359007200f401081130031008600b8005050e19cc006928905aa15e41198237018217fc783802117e900f60028f7f1f0e03547974039893a461c3cb87c50f321e0420781070abe0014008852d07a644ec254869d0ad6006401c8f2b0f6e3c1a01cd1870f22204400280d522323a02000c0170016015400e83df001e00141f18f5d081e461c0cd815f1eb61e640c58845014e104c1518f61014a3d9402d804b0b3e00f47af835900724a240008f62807b016c2d7804b1ad600f2007c017001d00f67b182af008100d602d85af009600a400884a10e360102001c003075900be14380472666013417b80d8800f005c017800b003a015400283e3007a001c01f8043006a3d74296840f008a3dac01480b4806b005c01e8055006e00748c28797103a1e543d683bb005e001c005800507c600fc021811d0aae045c0b2840f006a122c8e580d70326038c28540359c96394429680290069010e00b805c800f007402a802f0d2200f40218049014a016c2cf8053002e00141438037012a1e644228007033601cc0c580a70546015c72d8c2f1f01015e00b8493000a19cc94482b113f5014e00b8049005e012c05280290156001401e8287003a015401b80950f2e010c3e283e30016059434880111eba3dec339849300e627ec4d789d900f2001c87f8183072e1ba41ac87ea809301544f0801700aa2a7401e8055081e005c0038c2f1ed9010e02a8117003900f600e800b002e001c009402f80aa104c0058db5002e3ddc72b80070145009e087860320ce194416a844d005d00760168055000a00741ef8381117a1e643c886e5108a1e04408802714e6005c76d804b00b6167c05285af1dc600f477091c90e0a) (ReplayFast.packedGroup 4 0x6001867300b616bc0258691206600343cc85790fca006c00e8233054605ac053805100220f3c00040098016103c00c80050006008400b9033003e1e6405287e5007600a4011400380060024005802d1ad6004a000c0010061005e000802a8027005c00940298002013a013c001149900460089044804b00043ba4021802e36c200fc0171eed007600082d68037000416d4019802e3daa004c0170006103c00480af1ed6250c00b8edb022e0294014856f1ad6016c0258f7b0aae16bc00c80a70002004400b83591eea3b6c08b913b00de4a341e984a9107a1a744dc92b7031e3a6a00cc001002e3b6c002818b03a61f0417e8f288013000c2078001000a29341c08ed9117a1e643f280090316029c15182d302123b7c0528d6b1dc63afc06a8edc801300040028a4d070222f43c8881108263b7c0528d6b0116012c7718edd093a442a003c011094a006c01a40039dc2005c000801f149a3de2000c01700aa002c0048db1081e3dac0008f051e52250c00b8005014a17f47bd4001802e00240058db100aa103c7b58067000a000400383df009a0bdc0018f7920661e642098f77014a3dec15a8f2880070bdc39483b502de000a004c0170002002c02a801d07be00240098c37003200d4548401980660026002800100aa001c00e8037081e)) (q (ReplayFast.packedGroup 2 0x140018007001a02940058d73050e0004771400d801a001c76f400d800e000c00b802c800f000c00687c10f2640cc003800b0609001e001800d0f821e4c8198006801b00340048027000f002c0558006801b003c0058009004a0524006400f804e0022006c013002a299a003c05b0b5e012c0098007001d) (ReplayFast.packedGroup 0 0x1540058001001229cc0138a910003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27882 : (runProg 6 (evenMask 217) (s27882,get4 s27882 0) p27882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3603,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z5028,Z925,Z925⟩,⟨Z1811,Z5853,Z1811,Z1811⟩,⟨Z2700,Z7092,Z2700,Z2700⟩⟩,⟨⟨(R Z191 u100 100),Z4066,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨(R u121 Z2109 121),(R Z6434 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u128 Z2887 128),(R (R (R Z7322 u34 34) u85 85) u98 98),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u91 Z550 91),Z4360,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1356,Z5320,Z1356,Z1356⟩,⟨Z2345,(R (R (R Z6783 u34 34) u80 80) u98 98),Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7519,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4686,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1516,Z5493,Z1516,Z1516⟩,⟨Z2563,Z6948,Z2563,Z2563⟩,⟨Z3326,(R (R Z7761 u34 34) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5070,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z6014,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2768,(R (R Z7134 u34 34) u98 98),Z2768,Z2768⟩⟩,⟨⟨Z298,Z4154,Z298,Z298⟩,⟨(R Z1147 u88 88),Z5178,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2207,(R (R Z6536 u34 34) u98 98),Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4464,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1391 91),Z5386,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z6837,Z2381,Z2381⟩,⟨(R u128 Z3195 128),(R (R (R Z7578 u34 34) u85 85) u98 98),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z763,Z4907,Z763,Z763⟩,⟨Z1540,Z5571,Z1540,Z1540⟩,⟨Z2600,(R Z6979 u88 88),Z2600,Z2600⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1014,Z5089,Z1014,Z1014⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6094,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2804,(R (R (R Z7217 u34 34) u85 85) u98 98),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z411 1),Z4222,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1203,Z5194,Z1203,Z1203⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6594,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u57 Z2954 57),(R (R Z7420 u80 80) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R u91 Z1426 91),Z5419,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,⟨(R u128 Z3245 128),(R Z7640 u88 88),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z784,Z4933,Z784,Z784⟩,⟨(R u27 Z1564 27),Z5689,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2649,Z7023,Z2649,Z2649⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1066,Z5108,Z1066,Z1066⟩,⟨(R u101 Z1996 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2845,Z7285,Z2845,Z2845⟩⟩,⟨⟨Z496,Z4298,Z496,Z496⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5233,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z6737,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7450 u34 34) u80 80) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z687,Z4636,Z687,Z687⟩,⟨(R Z1499 u85 85),Z5457,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u104 Z2463 104),Z6926,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u128 Z3302 128),(R (R Z7693 u34 34) u98 98),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u65 Z872 65),Z4972,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1614,Z5807,Z1614,Z1614⟩,⟨Z2665,Z7062,Z2665,Z2665⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z5039,Z929,Z929⟩,⟨(R Z1815 u100 100),Z5864,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 Z2710 37),(R Z7103 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4090,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1112,Z5158,Z1112,Z1112⟩,⟨(R u44 Z2129 44),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u128 (R u104 Z2893 104) 128),(R Z7337 u88 88),(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨(R u91 Z558 91),Z4388,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5331,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6800,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3168,(R (R Z7527 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨(R Z723 u80 80),Z4696,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1524,Z5508,Z1524,Z1524⟩,⟨Z2574,(R (R Z6959 u85 85) u88 88),Z2574,Z2574⟩,⟨Z3351,Z7785,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z5074,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z6042 u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2778 u38 38),Z7168,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z4168,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1155,Z5182,Z1155,Z1155⟩,⟨(R Z2219 u108 108),(R (R Z6550 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),Z7385,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,Z4502,Z621,Z621⟩,⟨(R u27 Z1395 27),Z5390,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2386,(R (R Z6844 u34 34) u98 98),Z2386,Z2386⟩,⟨(R u128 Z3199 128),(R (R (R Z7591 u34 34) u85 85) u98 98),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z768,Z4912,Z768,Z768⟩,⟨Z1544,Z5586,Z1544,Z1544⟩,⟨Z2623,Z6988,Z2623,Z2623⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,Z5094,Z1029,Z1029⟩,⟨Z1958,(R (R Z6130 u34 34) u98 98),Z1958,Z1958⟩,⟨Z2813,(R Z7229 u88 88),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z443 65),Z4242,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1210,Z5202,Z1210,Z1210⟩,⟨(R u44 Z2236 44),Z6666,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2975 121),(R (R Z7429 u80 80) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z675,Z4604,Z675,Z675⟩,⟨Z1447,Z5426,Z1447,Z1447⟩,⟨Z2421,(R Z6902 u80 80),Z2421,Z2421⟩,⟨Z3263,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z793,Z4947,Z793,Z793⟩,⟨(R u27 Z1572 27),Z5721,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u36 Z2653 36),Z7029,(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,Z5112,Z1096,Z1096⟩,⟨(R u101 Z2000 101),(R (R (R Z6311 u34 34) u80 80) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2855,(R (R Z7295 u80 80) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z500,Z4314,Z500,Z500⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5282,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),Z6748,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u128 Z3089 128),(R Z7477 u80 80),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z691,Z4648,Z691,Z691⟩,⟨Z1503,Z5462,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z6930,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3307 128),Z7721,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z896,Z4993,Z896,Z896⟩,⟨(R Z1629 u64 64),Z5812,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2677,(R (R Z7070 u80 80) u88 88),Z2677,Z2677⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z5059,Z933,Z933⟩,⟨(R u36 Z1828 36),Z5871,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u101 Z2732 101),(R Z7113 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z4110,Z247,Z247⟩,⟨Z1138,Z5163,Z1138,Z1138⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6472 u88 88),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u128 (R u104 Z2902 104) 128),Z7347,(R u128 (R u104 Z2902 104) 128),(R u128 (R u104 Z2902 104) 128)⟩⟩,⟨⟨Z576,Z4406,Z576,Z576⟩,⟨(R u91 Z1382 91),Z5338,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2365,(R Z6813 u85 85),Z2365,Z2365⟩,⟨(R Z3181 u64 64),Z7559,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z729,Z4712,Z729,Z729⟩,⟨Z1531,Z5552,Z1531,Z1531⟩,⟨Z2585,(R Z6966 u85 85),Z2585,Z2585⟩,⟨Z3372,Z7835,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z5081,Z985,Z985⟩,⟨(R u101 Z1898 101),(R Z6054 u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2788,Z7186,Z2788,Z2788⟩⟩,⟨⟨(R u72 Z334 72),Z4182,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1164,Z5186,Z1164,Z1164⟩,⟨(R u44 Z2224 44),(R (R Z6556 u34 34) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),Z7395,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,Z4524,Z643,Z643⟩,⟨(R u27 Z1400 27),Z5404,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2394,Z6869,Z2394,Z2394⟩,⟨Z3203,(R (R (R Z7595 u34 34) u85 85) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R Z773 u80 80),Z4918,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1550,Z5628,Z1550,Z1550⟩,⟨Z2632,(R (R Z6995 u34 34) u98 98),Z2632,Z2632⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R Z1036 u88 88),Z5098,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1972 37),Z6134,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2828,(R (R Z7248 u34 34) u98 98),Z2828,Z2828⟩⟩,⟨⟨Z462,Z4258,Z462,Z462⟩,⟨Z1219,Z5214,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6704,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2980 121),(R Z7438 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z679,Z4614,Z679,Z679⟩,⟨Z1470,Z5432,Z1470,Z1470⟩,⟨Z2431,Z6911,Z2431,Z2431⟩,⟨(R u128 Z3294 128),(R Z7674 u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4954,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1586 91),Z5789,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u36 Z2657 36),(R (R Z7043 u34 34) u98 98),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3495⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3880,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1100,Z5116,Z1100,Z1100⟩,⟨(R u104 (R u72 Z2053 72) 104),(R (R Z6362 u34 34) u98 98),(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨Z2860,(R Z7303 u80 80),Z2860,Z2860⟩⟩,⟨⟨Z508,Z4342,Z508,Z508⟩,⟨Z1345,Z5294,Z1345,Z1345⟩,⟨(R u101 Z2316 101),(R (R Z6754 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3112 57),(R (R (R Z7491 u34 34) u85 85) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z704,Z4666,Z704,Z704⟩,⟨Z1507,Z5478,Z1507,Z1507⟩,⟨(R u121 Z2525 121),(R Z6935 u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u128 Z3311 128),(R (R Z7738 u34 34) u98 98),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z910,Z5003,Z910,Z910⟩,⟨(R u128 Z1645 128),Z5816,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2684,(R Z7077 u80 80),Z2684,Z2684⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z5064,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),(R (R Z5989 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2748 u85 85),(R (R Z7128 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z272 u38 38),Z4126,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5174,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2168 u98 98),Z6518,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2931 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z593,Z4446,Z593,Z593⟩,⟨(R u91 Z1387 91),Z5366,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,(R Z6823 u88 88),Z2377,Z2377⟩,⟨(R u128 Z3187 128),(R (R Z7573 u85 85) u88 88),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z737,Z4730,Z737,Z737⟩,⟨Z1535,Z5566,Z1535,Z1535⟩,⟨(R Z2591 u98 98),(R Z6971 u88 88),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3378,Z7849,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5085,Z1002,Z1002⟩,⟨(R u101 Z1903 101),Z6066,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2800,(R Z7196 u80 80),Z2800,Z2800⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4202,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5190,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6563 u34 34) u98 98),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2950 57),(R Z7408 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,Z4536,Z666,Z666⟩,⟨(R u91 Z1422 91),Z5410,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2404,Z6876,Z2404,Z2404⟩,⟨(R Z3232 u64 64),(R Z7625 u85 85),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z778,Z4926,Z778,Z778⟩,⟨(R u27 Z1554 27),Z5676,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,(R (R Z6999 u34 34) u98 98),Z2644,Z2644⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),Z5103,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6176 u80 80),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2832,(R (R Z7254 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨Z486,Z4286,Z486,Z486⟩,⟨(R Z1226 u8 8),Z5224,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2246 44),(R Z6733 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7444 u34 34) u80 80) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z683,Z4624,Z683,Z683⟩,⟨(R Z1494 u85 85),Z5447,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2436 44),(R Z6919 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u128 Z3298 128),(R Z7683 u88 88),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u1 Z836 1),Z4962,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1596 91),Z5798,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u36 Z2661 36),(R Z7055 u85 85),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3519⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3884,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1104,Z5131,Z1104,Z1104⟩,⟨(R u121 Z2096 121),(R (R Z6402 u85 85) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7310 u34 34) u98 98),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u91 Z541 91),Z4352,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1351,Z5312,Z1351,Z1351⟩,⟨Z2325,Z6773,Z2325,Z2325⟩,⟨(R u121 Z3138 121),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z714,Z4678,Z714,Z714⟩,⟨Z1512,Z5487,Z1512,Z1512⟩,⟨Z2541,(R Z6943 u80 80),Z2541,Z2541⟩,⟨(R u128 Z3315 128),(R (R Z7756 u34 34) u98 98),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z918,Z5022,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5841,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u100 100),(R Z7083 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5029,Z926,Z926⟩,⟨(R Z1812 u100 100),Z5854,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u37 Z2703 37),(R (R Z7095 u85 85) u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4067,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,Z5139,Z1109,Z1109⟩,⟨Z2112,(R Z6438 u85 85),Z2112,Z2112⟩,⟨(R u104 Z2888 104),(R Z7329 u85 85),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z554 91),Z4364,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1357,Z5321,Z1357,Z1357⟩,⟨Z2348,(R Z6788 u80 80),Z2348,Z2348⟩,⟨Z3155,(R (R Z7522 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z719 u80 80),Z4688,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1517,Z5494,Z1517,Z1517⟩,⟨(R Z2565 u34 34),(R (R Z6949 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3331,(R (R Z7763 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z5071,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),Z6016,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2771,(R (R Z7135 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨Z1148,Z5179,Z1148,Z1148⟩,⟨Z2211,(R (R Z6545 u34 34) u98 98),Z2211,Z2211⟩,⟨(R u121 Z2937 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4470,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1392 91),Z5387,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R (R Z6839 u34 34) u98 98),Z2382,Z2382⟩,⟨(R u128 Z3196 128),(R Z7584 u85 85),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z764,Z4908,Z764,Z764⟩,⟨Z1541,Z5579,Z1541,Z1541⟩,⟨Z2616,(R (R Z6982 u34 34) u98 98),Z2616,Z2616⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5090,Z1018,Z1018⟩,⟨(R u101 Z1939 101),Z6114,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2805,(R Z7218 u85 85),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),Z4226,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1205,Z5195,Z1205,Z1205⟩,⟨(R u44 Z2233 44),Z6596,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2955 57),(R (R Z7423 u80 80) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z672,Z4594,Z672,Z672⟩,⟨(R u91 Z1428 91),Z5420,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2417,(R (R Z6891 u34 34) u98 98),Z2417,Z2417⟩,⟨(R u128 Z3246 128),(R (R (R Z7643 u34 34) u88 88) u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z787,Z4934,Z787,Z787⟩,⟨(R u27 Z1565 27),Z5703,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u36 Z2650 36),Z7025,(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1067,Z5109,Z1067,Z1067⟩,⟨(R u101 Z1997 101),(R (R Z6304 u80 80) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2850,Z7290,Z2850,Z2850⟩⟩,⟨⟨Z497,Z4300,Z497,Z497⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5261,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z6738 u34 34) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7451 u34 34) u80 80) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z688,Z4638,Z688,Z688⟩,⟨Z1500,Z5459,Z1500,Z1500⟩,⟨(R u128 Z2464 128),Z6927,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3303 128),(R (R Z7694 u34 34) u98 98),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R Z878 u85 85),Z4975,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1620,Z5808,Z1620,Z1620⟩,⟨(R u36 Z2666 36),Z7063,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z5051,Z930,Z930⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R u37 Z2716 37),(R Z7104 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4092,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1113,Z5159,Z1113,Z1113⟩,⟨(R u44 Z2130 44),(R (R (R Z6455 u34 34) u88 88) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u128 Z2896 128),(R Z7338 u88 88),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z560,Z4392,Z560,Z560⟩,⟨(R u91 Z1379 91),Z5333,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),(R (R Z6806 u85 85) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3175,(R (R Z7528 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨Z1527,Z5533,Z1527,Z1527⟩,⟨Z2578,(R Z6960 u85 85),Z2578,Z2578⟩,⟨Z3352,Z7788,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z5076,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R Z6044 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2779 u38 38),(R Z7173 u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z4174,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1157,Z5183,Z1157,Z1157⟩,⟨(R Z2220 u108 108),(R (R Z6553 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z7386,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z639,Z4506,Z639,Z639⟩,⟨(R u27 Z1396 27),Z5399,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R (R Z6845 u34 34) u98 98),Z2388,Z2388⟩,⟨(R u128 Z3200 128),(R (R (R Z7592 u34 34) u85 85) u98 98),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z770,Z4913,Z770,Z770⟩,⟨Z1546,Z5587,Z1546,Z1546⟩,⟨Z2626,Z6989,Z2626,Z2626⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5095,Z1030,Z1030⟩,⟨(R u37 Z1969 37),(R (R Z6131 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2815,(R (R Z7238 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z450 65),Z4246,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z5204,Z1212,Z1212⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6690,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2976 121),(R (R Z7431 u80 80) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z676,Z4608,Z676,Z676⟩,⟨Z1455,Z5427,Z1455,Z1455⟩,⟨Z2427,(R Z6905 u88 88),Z2427,Z2427⟩,⟨(R u128 Z3291 128),(R (R (R Z7649 u34 34) u88 88) u98 98),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z796,Z4948,Z796,Z796⟩,⟨(R u91 Z1580 91),Z5728,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2654,Z7034,Z2654,Z2654⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,Z5113,Z1097,Z1097⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R (R Z6312 u34 34) u80 80) u98 98),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2856,(R Z7296 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z501,Z4318,Z501,Z501⟩,⟨Z1324,Z5283,Z1324,Z1324⟩,⟨(R u101 Z2307 101),Z6750,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u128 Z3096 128),(R Z7483 u80 80),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z696,Z4650,Z696,Z696⟩,⟨Z1504,Z5474,Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R Z6932 u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3308 128),(R (R Z7735 u34 34) u98 98),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z898,Z4994,Z898,Z898⟩,⟨(R Z1630 u64 64),Z5813,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2678,(R Z7071 u80 80),Z2678,Z2678⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,Z5060,Z934,Z934⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5872,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u101 Z2734 101),(R Z7114 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4112,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1139,Z5165,Z1139,Z1139⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6478 u88 88),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),Z7349,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u44 Z578 44),Z4407,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1383 91),Z5341,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,(R Z6814 u85 85),Z2371,Z2371⟩,⟨(R Z3182 u64 64),(R (R Z7567 u85 85) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z731,Z4716,Z731,Z731⟩,⟨Z1532,Z5555,Z1532,Z1532⟩,⟨(R Z2588 u98 98),(R Z6967 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3373,Z7837,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5082,Z989,Z989⟩,⟨(R u101 Z1899 101),Z6058,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2792,(R (R Z7190 u80 80) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z335 72),Z4190,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1194,Z5187,Z1194,Z1194⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6558 u34 34) u98 98),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨Z2946,(R (R Z7398 u80 80) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z647,Z4526,Z647,Z647⟩,⟨(R u27 Z1401 27),Z5405,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2398,Z6870,Z2398,Z2398⟩,⟨Z3204,(R Z7602 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R Z774 u80 80),Z4921,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1551,Z5634,Z1551,Z1551⟩,⟨Z2639,(R (R Z6996 u34 34) u98 98),Z2639,Z2639⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z5099,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1973 37),Z6154,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2829,(R (R Z7251 u34 34) u98 98),Z2829,Z2829⟩⟩,⟨⟨Z480,Z4272,Z480,Z480⟩,⟨(R Z1222 u8 8),Z5215,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6714,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2981 121),(R Z7440 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z680,Z4616,Z680,Z680⟩,⟨Z1473,Z5441,Z1473,Z1473⟩,⟨Z2432,Z6915,Z2432,Z2432⟩,⟨(R u128 Z3295 128),(R Z7676 u88 88),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R Z802 u8 8),Z4955,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),Z5792,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z7047,Z2658,Z2658⟩,Z3508⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3881,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1101,Z5123,Z1101,Z1101⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6380,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2863,(R Z7304 u80 80),Z2863,Z2863⟩⟩,⟨⟨Z509,Z4344,Z509,Z509⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨(R u101 Z2317 101),Z6762,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),(R Z7495 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨Z1508,Z5479,Z1508,Z1508⟩,⟨(R u121 Z2529 121),(R (R (R Z6936 u34 34) u80 80) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u128 Z3312 128),(R (R Z7739 u34 34) u98 98),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z911,Z5005,Z911,Z911⟩,⟨(R (R Z1653 u80 80) u88 88),Z5819,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2686,(R Z7078 u80 80),Z2686,Z2686⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z5065,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R (R Z5990 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R (R Z7131 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z284 72),Z4130,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5175,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6533 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z605,Z4448,Z605,Z605⟩,⟨(R u91 Z1388 91),Z5369,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,(R Z6824 u88 88),Z2378,Z2378⟩,⟨(R u128 Z3188 128),(R (R Z7574 u85 85) u88 88),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z739,Z4732,Z739,Z739⟩,⟨Z1537,Z5568,Z1537,Z1537⟩,⟨(R Z2592 u98 98),(R (R (R Z6972 u34 34) u88 88) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5086,Z1005,Z1005⟩,⟨(R u101 Z1904 101),Z6080,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2801,(R Z7200 u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4206,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5191,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2229 44),Z6580,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2951 57),(R (R (R Z7411 u80 80) u85 85) u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z668,Z4540,Z668,Z668⟩,⟨(R u91 Z1423 91),Z5412,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2406,Z6881,Z2406,Z2406⟩,⟨(R Z3233 u64 64),(R Z7628 u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z780,Z4928,Z780,Z780⟩,⟨(R u27 Z1558 27),Z5677,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z7004,Z2646,Z2646⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1044,Z5104,Z1044,Z1044⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6188 u88 88),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2833,(R (R Z7255 u34 34) u98 98),Z2833,Z2833⟩⟩,⟨⟨Z488,Z4290,Z488,Z488⟩,⟨(R Z1227 u8 8),Z5228,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2276,Z6734,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7447 u34 34) u80 80) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z684,Z4626,Z684,Z684⟩,⟨(R Z1495 u85 85),Z5450,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2439,(R Z6920 u88 88),Z2439,Z2439⟩,⟨(R u128 Z3299 128),(R (R Z7688 u34 34) u98 98),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u1 Z842 1),Z4963,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1597 91),Z5799,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2662,(R Z7056 u88 88),Z2662,Z2662⟩,Z3524⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3886,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1105,Z5132,Z1105,Z1105⟩,⟨(R u121 Z2100 121),(R Z6406 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2881 u64 64),Z7317,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u91 Z544 91),Z4354,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1352,Z5314,Z1352,Z1352⟩,⟨Z2329,Z6774,Z2329,Z2329⟩,⟨(R u121 Z3142 121),(R Z7506 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z715,Z4680,Z715,Z715⟩,⟨Z1513,Z5490,Z1513,Z1513⟩,⟨Z2542,(R Z6944 u80 80),Z2542,Z2542⟩,⟨(R u128 Z3316 128),(R (R Z7757 u34 34) u98 98),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z920,Z5025,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5847,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2696 u100 100),Z7084,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z5033,Z927,Z927⟩,⟨(R Z1813 u100 100),Z5857,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u37 Z2706 37),(R (R (R Z7097 u34 34) u85 85) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4078,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1110,Z5141,Z1110,Z1110⟩,⟨Z2117,(R Z6442 u85 85),Z2117,Z2117⟩,⟨(R u128 Z2890 128),(R Z7330 u85 85),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u91 Z555 91),Z4374,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1358,Z5324,Z1358,Z1358⟩,⟨(R Z2351 u38 38),(R Z6793 u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R Z7525 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),Z4690,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1518,Z5496,Z1518,Z1518⟩,⟨Z2568,Z6953,Z2568,Z2568⟩,⟨Z3339,(R (R Z7764 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z5072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z6018,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2776 u38 38),Z7142,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z4162,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1151,Z5180,Z1151,Z1151⟩,⟨Z2214,(R (R Z6546 u34 34) u98 98),Z2214,Z2214⟩,⟨(R u121 Z2938 121),Z7364,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4486,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1393 91),Z5388,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2383,(R (R Z6842 u34 34) u98 98),Z2383,Z2383⟩,⟨(R u128 Z3197 128),(R Z7585 u85 85),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z765,Z4909,Z765,Z765⟩,⟨Z1542,Z5582,Z1542,Z1542⟩,⟨Z2618,Z6983,Z2618,Z2618⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,Z5091,Z1019,Z1019⟩,⟨(R u101 Z1940 101),(R Z6118 u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2806,(R Z7225 u85 85),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4230,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1206,Z5197,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6660,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2973 121),(R (R (R (R Z7424 u34 34) u80 80) u88 88) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z673,Z4596,Z673,Z673⟩,⟨(R u91 Z1429 91),Z5422,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z6898,Z2418,Z2418⟩,⟨(R u128 Z3247 128),(R (R (R Z7646 u34 34) u88 88) u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z789,Z4937,Z789,Z789⟩,⟨(R u27 Z1566 27),Z5705,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2651,Z7027,Z2651,Z2651⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1068,Z5110,Z1068,Z1068⟩,⟨(R u101 Z1998 101),(R (R (R Z6309 u34 34) u80 80) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2853,(R Z7293 u80 80),Z2853,Z2853⟩⟩,⟨⟨Z498,Z4304,Z498,Z498⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5264,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2290 37),Z6742,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,(R Z7475 u80 80),Z3052,Z3052⟩⟩,⟨⟨Z689,Z4640,Z689,Z689⟩,⟨Z1501,Z5460,Z1501,Z1501⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6928,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,⟨(R u128 Z3305 128),(R (R Z7695 u34 34) u98 98),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z883,Z4982,Z883,Z883⟩,⟨Z1623,Z5809,Z1623,Z1623⟩,⟨(R u36 Z2667 36),(R Z7068 u80 80),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z5057,Z931,Z931⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5868,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u37 Z2719 37),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4094,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1114,Z5161,Z1114,Z1114⟩,⟨Z2150,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2150,Z2150⟩,⟨(R u104 Z2897 104),(R Z7341 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z565,Z4394,Z565,Z565⟩,⟨(R u91 Z1380 91),Z5334,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,(R Z6807 u85 85),Z2356,Z2356⟩,⟨Z3178,(R (R Z7529 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z726,Z4704,Z726,Z726⟩,⟨Z1528,Z5535,Z1528,Z1528⟩,⟨Z2580,(R (R (R Z6961 u34 34) u85 85) u98 98),Z2580,Z2580⟩,⟨Z3353,Z7789,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z5077,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R Z6050 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2781,(R (R Z7178 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z326,Z4178,Z326,Z326⟩,⟨Z1158,Z5184,Z1158,Z1158⟩,⟨(R Z2221 u108 108),(R (R Z6554 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z7388,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z640,Z4520,Z640,Z640⟩,⟨(R u27 Z1398 27),Z5401,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,(R (R Z6846 u34 34) u98 98),Z2389,Z2389⟩,⟨Z3201,(R (R (R Z7593 u34 34) u85 85) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R Z771 u80 80),Z4914,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1548,Z5596,Z1548,Z1548⟩,⟨Z2627,Z6990,Z2627,Z2627⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,Z5096,Z1031,Z1031⟩,⟨(R u37 Z1970 37),(R (R Z6132 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2824,Z7242,Z2824,Z2824⟩⟩,⟨⟨Z455,Z4250,Z455,Z455⟩,⟨Z1214,Z5208,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6694,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2978 121),(R (R Z7432 u80 80) u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z677,Z4610,Z677,Z677⟩,⟨Z1456,Z5428,Z1456,Z1456⟩,⟨Z2429,Z6906,Z2429,Z2429⟩,⟨(R u128 Z3292 128),(R (R (R Z7650 u34 34) u88 88) u98 98),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z798 u8 8),Z4951,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),Z5734,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2655 36),Z7037,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,⟨Z1098,Z5114,Z1098,Z1098⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z6350 u85 85),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2857,(R (R (R Z7297 u34 34) u80 80) u98 98),Z2857,Z2857⟩⟩,⟨⟨Z506,Z4334,Z506,Z506⟩,⟨Z1329,Z5285,Z1329,Z1329⟩,⟨(R u101 Z2310 101),(R Z6751 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3102 u108 108),(R Z7484 u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z702,Z4656,Z702,Z702⟩,⟨Z1505,Z5476,Z1505,Z1505⟩,⟨(R u121 Z2519 121),(R (R Z6933 u80 80) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u128 Z3309 128),(R (R Z7736 u34 34) u98 98),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z904,Z4995,Z904,Z904⟩,⟨(R Z1632 u64 64),Z5814,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2680,(R (R (R Z7072 u34 34) u80 80) u98 98),Z2680,Z2680⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5061,Z935,Z935⟩,⟨(R u37 Z1879 37),Z5954,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),(R Z7115 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4114,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1140,Z5171,Z1140,Z1140⟩,⟨(R Z2166 u108 108),(R Z6482 u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2929 57),Z7350,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z580 44),Z4410,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u91 Z1384 91),Z5354,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,(R Z6816 u85 85),Z2374,Z2374⟩,⟨(R Z3184 u64 64),(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z732,Z4722,Z732,Z732⟩,⟨Z1533,Z5556,Z1533,Z1533⟩,⟨Z2589,(R Z6968 u85 85),Z2589,Z2589⟩,⟨Z3375,Z7840,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z995,Z5083,Z995,Z995⟩,⟨(R u101 Z1901 101),(R (R Z6062 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2793,(R Z7191 u80 80),Z2793,Z2793⟩⟩,⟨⟨Z352,Z4194,Z352,Z352⟩,⟨(R (R Z1195 u85 85) u88 88),Z5188,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z6560 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),(R (R (R Z7401 u34 34) u80 80) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z650,Z4530,Z650,Z650⟩,⟨(R u27 Z1403 27),Z5408,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,Z6872,Z2401,Z2401⟩,⟨Z3209,(R Z7621 u85 85),Z3209,Z3209⟩⟩,⟨⟨(R Z775 u80 80),Z4922,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1552,Z5661,Z1552,Z1552⟩,⟨Z2641,(R (R Z6997 u34 34) u98 98),Z2641,Z2641⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),Z5100,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1974 37),Z6158,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2830,(R (R Z7252 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨Z481,Z4280,Z481,Z481⟩,⟨(R Z1224 u8 8),Z5218,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2242 44),(R (R Z6721 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),(R Z7441 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z681,Z4620,Z681,Z681⟩,⟨Z1476,Z5443,Z1476,Z1476⟩,⟨Z2433,(R Z6917 u80 80),Z2433,Z2433⟩,⟨(R u128 Z3296 128),(R Z7680 u88 88),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R Z803 u8 8),Z4957,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),Z5793,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u36 Z2659 36),(R Z7053 u80 80),(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3512⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3882,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1102,Z5127,Z1102,Z1102⟩,⟨(R u104 (R Z2058 u100 100) 104),Z6390,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨Z2866,(R Z7305 u80 80),Z2866,Z2866⟩⟩,⟨⟨Z510,Z4346,Z510,Z510⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨(R u101 Z2320 101),(R Z6766 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R Z7498 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z706,Z4674,Z706,Z706⟩,⟨Z1509,Z5480,Z1509,Z1509⟩,⟨(R u121 Z2532 121),(R Z6940 u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u128 Z3313 128),(R (R Z7754 u34 34) u98 98),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z914,Z5008,Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5820,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2688,(R Z7079 u80 80),Z2688,Z2688⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z5066,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5991 u34 34) u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2764,(R (R Z7132 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z287 72),Z4132,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5176,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2170,(R (R Z6534 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u121 Z2933 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4452,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1389 91),Z5383,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,(R Z6827 u88 88),Z2379,Z2379⟩,⟨Z3192,(R (R Z7575 u85 85) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z744,Z4904,Z744,Z744⟩,⟨Z1538,Z5569,Z1538,Z1538⟩,⟨(R Z2593 u98 98),(R Z6976 u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z5087,Z1008,Z1008⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6086,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2802,(R (R Z7205 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4210,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5192,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2230 44),Z6586,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2952 57),(R (R Z7412 u80 80) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z669,Z4542,Z669,Z669⟩,⟨(R u91 Z1424 91),Z5413,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2407,Z6887,Z2407,Z2407⟩,⟨(R Z3234 u64 64),(R Z7630 u85 85),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z781,Z4929,Z781,Z781⟩,⟨(R u27 Z1559 27),Z5678,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2647,Z7006,Z2647,Z2647⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,Z5106,Z1063,Z1063⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6194 u34 34) u98 98),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2839,Z7263,Z2839,Z2839⟩⟩,⟨⟨Z489,Z4292,Z489,Z489⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5229,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R Z6735 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7448 u34 34) u80 80) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z685,Z4628,Z685,Z685⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨(R u44 Z2442 44),Z6921,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u128 Z3300 128),(R (R Z7691 u34 34) u98 98),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u65 Z859 65),Z4968,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1598 91),Z5801,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u36 Z2663 36),Z7057,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3525⟩⟩,⟨⟨⟨Z181,Z4051,Z181,Z181⟩,⟨Z1106,Z5134,Z1106,Z1106⟩,⟨(R u121 Z2102 121),(R (R (R Z6410 u34 34) u85 85) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7318,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u91 Z546 91),Z4356,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1353,Z5316,Z1353,Z1353⟩,⟨Z2341,Z6775,Z2341,Z2341⟩,⟨(R u121 Z3144 121),(R Z7509 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z716,Z4682,Z716,Z716⟩,⟨Z1514,Z5491,Z1514,Z1514⟩,⟨Z2548,(R Z6946 u85 85),Z2548,Z2548⟩,⟨Z3319,(R (R Z7759 u34 34) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z922,Z5026,Z922,Z922⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R Z2698 u100 100),(R (R Z7085 u34 34) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,Z5038,Z928,Z928⟩,⟨(R Z1814 u100 100),Z5863,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u37 Z2708 37),(R Z7101 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4088,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,Z5144,Z1111,Z1111⟩,⟨(R u44 Z2118 44),(R (R (R Z6453 u34 34) u88 88) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u104 Z2891 104),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u91 Z557 91),Z4386,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5329,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),(R (R Z6796 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3166,(R (R Z7526 u34 34) u98 98),Z3166,Z3166⟩⟩,⟨⟨(R Z721 u80 80),Z4692,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1521,Z5504,Z1521,Z1521⟩,⟨Z2571,Z6956,Z2571,Z2571⟩,⟨Z3341,(R (R Z7766 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z5073,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1893 101),Z6038,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2777 u38 38),Z7164,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z4166,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1152,Z5181,Z1152,Z1152⟩,⟨(R Z2217 u108 108),(R (R Z6547 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2939 121),Z7384,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨Z1394,Z5389,Z1394,Z1394⟩,⟨Z2385,(R (R Z6843 u34 34) u98 98),Z2385,Z2385⟩,⟨(R u128 Z3198 128),(R (R (R Z7588 u34 34) u85 85) u98 98),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z766,Z4910,Z766,Z766⟩,⟨Z1543,Z5584,Z1543,Z1543⟩,⟨Z2621,Z6986,Z2621,Z2621⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z5093,Z1025,Z1025⟩,⟨(R u101 Z1941 101),(R (R Z6129 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2811,(R (R (R Z7228 u34 34) u88 88) u98 98),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z441 65),Z4238,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1208,Z5201,Z1208,Z1208⟩,⟨(R u44 Z2235 44),Z6664,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2974 121),(R (R Z7428 u80 80) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z674,Z4598,Z674,Z674⟩,⟨(R u91 Z1430 91),Z5424,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2420,Z6901,Z2420,Z2420⟩,⟨Z3257,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3257,Z3257⟩⟩,⟨⟨Z790,Z4943,Z790,Z790⟩,⟨(R u27 Z1571 27),Z5718,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2652,Z7028,Z2652,Z2652⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5111,Z1095,Z1095⟩,⟨(R u101 Z1999 101),(R (R (R Z6310 u34 34) u80 80) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2854,(R (R Z7294 u80 80) u85 85),Z2854,Z2854⟩⟩,⟨⟨Z499,Z4308,Z499,Z499⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5281,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2291 37),Z6743,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3074 u64 64),(R Z7476 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z690,Z4644,Z690,Z690⟩,⟨Z1502,Z5461,Z1502,Z1502⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6929,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,⟨(R u128 Z3306 128),Z7719,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z894,Z4991,Z894,Z894⟩,⟨(R Z1628 u64 64),Z5811,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2675,(R (R Z7069 u80 80) u85 85),Z2675,Z2675⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z5058,Z932,Z932⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5869,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u101 Z2729 101),(R Z7112 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4098,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1115,Z5162,Z1115,Z1115⟩,⟨Z2162,(R Z6458 u88 88),Z2162,Z2162⟩,⟨(R u128 (R u104 Z2899 104) 128),(R (R Z7343 u34 34) u98 98),(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨Z570,Z4398,Z570,Z570⟩,⟨(R u91 Z1381 91),Z5335,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2359,(R (R (R Z6808 u34 34) u85 85) u98 98),Z2359,Z2359⟩,⟨(R Z3180 u64 64),Z7555,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z728,Z4708,Z728,Z728⟩,⟨Z1529,Z5536,Z1529,Z1529⟩,⟨Z2582,(R Z6965 u85 85),Z2582,Z2582⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z5079,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),(R Z6052 u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2786,Z7182,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z331 72),Z4180,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1160,Z5185,Z1160,Z1160⟩,⟨Z2222,(R (R Z6555 u34 34) u98 98),Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7390,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z642,Z4522,Z642,Z642⟩,⟨(R u27 Z1399 27),Z5403,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,Z6852,Z2392,Z2392⟩,⟨Z3202,(R (R (R Z7594 u34 34) u85 85) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R Z772 u80 80),Z4917,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1549,Z5606,Z1549,Z1549⟩,⟨Z2630,(R (R Z6992 u34 34) u98 98),Z2630,Z2630⟩,Z3417⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3835,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1035,Z5097,Z1035,Z1035⟩,⟨(R u37 Z1971 37),Z6133,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2827,Z7246,Z2827,Z2827⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨Z1216,Z5211,Z1216,Z1216⟩,⟨(R u44 Z2239 44),Z6702,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z7434 u34 34) u80 80) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z678,Z4612,Z678,Z678⟩,⟨Z1469,Z5431,Z1469,Z1469⟩,⟨Z2430,(R (R Z6907 u34 34) u98 98),Z2430,Z2430⟩,⟨(R u128 Z3293 128),(R Z7673 u88 88),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4952,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1585 91),Z5749,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2656,Z7042,Z2656,Z2656⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1099,Z5115,Z1099,Z1099⟩,⟨(R u104 (R u72 Z2052 72) 104),(R Z6354 u88 88),(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2859,(R Z7301 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z507,Z4336,Z507,Z507⟩,⟨Z1330,Z5288,Z1330,Z1330⟩,⟨(R u101 Z2311 101),(R Z6752 u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),(R (R Z7489 u85 85) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z703,Z4662,Z703,Z703⟩,⟨Z1506,Z5477,Z1506,Z1506⟩,⟨(R u121 Z2523 121),(R (R Z6934 u80 80) u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u128 Z3310 128),(R (R Z7737 u34 34) u98 98),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z906,Z4999,Z906,Z906⟩,⟨(R u128 Z1636 128),Z5815,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2682,(R Z7076 u80 80),Z2682,Z2682⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5062,Z936,Z936⟩,⟨(R u37 Z1880 37),Z5974,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2740 101),(R (R Z7118 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4122,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1141,Z5172,Z1141,Z1141⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6484 u88 88),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z7351,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4442,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1385 91),Z5364,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R (R (R Z6819 u34 34) u88 88) u98 98),Z2376,Z2376⟩,⟨(R u128 Z3186 128),(R (R Z7572 u85 85) u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z733,Z4724,Z733,Z733⟩,⟨Z1534,Z5559,Z1534,Z1534⟩,⟨(R Z2590 u98 98),(R Z6969 u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3376,Z7846,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5084,Z1001,Z1001⟩,⟨(R u101 Z1902 101),(R (R Z6064 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,(R (R (R Z7192 u34 34) u80 80) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4198,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5189,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),(R (R Z6562 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2949 57),(R Z7405 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z665,Z4532,Z665,Z665⟩,⟨(R u91 Z1421 91),Z5409,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2403,Z6874,Z2403,Z2403⟩,⟨Z3211,(R Z7624 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z776,Z4923,Z776,Z776⟩,⟨Z1553,Z5673,Z1553,Z1553⟩,⟨Z2642,(R (R Z6998 u34 34) u98 98),Z2642,Z2642⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),Z5101,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6162,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2831,(R (R Z7253 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z485,Z4284,Z485,Z485⟩,⟨(R Z1225 u8 8),Z5221,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6732,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7442 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z682,Z4622,Z682,Z682⟩,⟨Z1483,Z5445,Z1483,Z1483⟩,⟨Z2435,Z6918,Z2435,Z2435⟩,⟨(R u128 Z3297 128),(R Z7682 u88 88),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z830,Z4959,Z830,Z830⟩,⟨(R u91 Z1592 91),Z5796,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,Z7054,Z2660,Z2660⟩,Z3517⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,⟨Z1103,Z5129,Z1103,Z1103⟩,⟨(R u121 Z2093 121),Z6394,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2872,(R Z7307 u85 85),Z2872,Z2872⟩⟩,⟨⟨Z511,Z4348,Z511,Z511⟩,⟨Z1350,Z5309,Z1350,Z1350⟩,⟨(R u101 Z2322 101),(R (R Z6769 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R Z7499 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z707,Z4676,Z707,Z707⟩,⟨Z1511,Z5481,Z1511,Z1511⟩,⟨Z2537,(R Z6942 u80 80),Z2537,Z2537⟩,⟨(R u128 Z3314 128),(R (R Z7755 u34 34) u98 98),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z916,Z5021,Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5837,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2691,(R Z7082 u85 85),Z2691,Z2691⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3747,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z5069,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),(R (R Z5992 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2766,(R (R Z7133 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨(R u72 Z289 72),Z4134,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1146 u85 85),Z5177,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2175 44),(R (R Z6535 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2934 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4456,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1390 91),Z5385,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,(R (R Z6829 u34 34) u98 98),Z2380,Z2380⟩,⟨Z3194,(R (R Z7576 u85 85) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z761,Z4906,Z761,Z761⟩,⟨Z1539,Z5570,Z1539,Z1539⟩,⟨Z2594,(R Z6977 u88 88),Z2594,Z2594⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1013,Z5088,Z1013,Z1013⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6090,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2803,Z7213,Z2803,Z2803⟩⟩,⟨⟨Z406,Z4218,Z406,Z406⟩,⟨Z1202,Z5193,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6590,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7413 u34 34) u80 80) u85 85) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z670,Z4546,Z670,Z670⟩,⟨(R u91 Z1425 91),Z5417,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2409,(R Z6889 u88 88),Z2409,Z2409⟩,⟨(R u128 Z3239 128),(R (R (R Z7633 u34 34) u88 88) u98 98),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z783,Z4930,Z783,Z783⟩,⟨(R u27 Z1560 27),Z5683,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2648,Z7022,Z2648,Z2648⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,Z5107,Z1065,Z1065⟩,⟨(R u101 Z1995 101),(R Z6248 u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,Z7281,Z2841,Z2841⟩⟩,⟨⟨Z495,Z4296,Z495,Z495⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5231,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),(R Z6736 u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7449 u34 34) u80 80) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z686,Z4632,Z686,Z686⟩,⟨(R Z1498 u85 85),Z5452,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2448 44),(R (R Z6922 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u128 Z3301 128),(R (R Z7692 u34 34) u98 98),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4970,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z5805,Z1606,Z1606⟩,⟨(R u36 Z2664 36),(R (R Z7058 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3545⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4054,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1107,Z5135,Z1107,Z1107⟩,⟨(R u121 Z2106 121),(R Z6414 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2886,(R Z7321 u85 85),Z2886,Z2886⟩⟩,⟨⟨(R u91 Z548 91),Z4358,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1355,Z5318,Z1355,Z1355⟩,⟨Z2342,Z6777,Z2342,Z2342⟩,⟨(R u121 Z3149 121),(R (R Z7512 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z717,Z4684,Z717,Z717⟩,⟨Z1515,Z5492,Z1515,Z1515⟩,⟨Z2554,(R Z6947 u88 88),Z2554,Z2554⟩,⟨Z3321,(R (R Z7760 u34 34) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z924,Z5027,Z924,Z924⟩,⟨(R u36 Z1773 36),Z5849,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2699 u100 100),Z7090,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27882 ok27882)
