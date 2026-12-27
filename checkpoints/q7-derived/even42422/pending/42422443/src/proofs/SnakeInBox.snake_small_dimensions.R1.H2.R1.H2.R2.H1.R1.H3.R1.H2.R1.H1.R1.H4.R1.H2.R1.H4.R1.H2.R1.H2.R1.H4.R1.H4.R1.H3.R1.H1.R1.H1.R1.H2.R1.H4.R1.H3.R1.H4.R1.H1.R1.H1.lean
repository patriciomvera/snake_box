import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s36103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 8781641085360360095824) (lf 57349)) (node (lf 15503532199) (lf 10603986974) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 1144019866924875840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 9445399573259522048008) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110512261243017) (lf 3375481) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 125357748158536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078771784) (lf 9127223304) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023651) (lf 7674638246268285353998) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 810734803673841694) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 136353804779672) (lf 1112485875318915098) (lf 136353804779672) (lf 136353804779672)) (node (lf 141304224768189) (lf 140747421515796) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12684861589) (lf 116557561462868) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138605) (lf 7084360466799689891884) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585337444088922192) (lf 1112519962998456388) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304291885304) (lf 8117504237917893689392) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 101716705222793) (lf 138549740404776) (lf 101716705222793) (lf 101716705222793)) (node (lf 114362699776136) (lf 8486529204579442917448) (lf 114362699776136) (lf 114362699776136)) (node (lf 1135037413930401964) (lf 8781442887394336833544) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1216014783430647814) (lf 10470121500) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318524526761) (lf 17046683744) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1112473779885522958) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 120955809267726) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893333) (lf 94565516730412) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 1116978477548830748) (lf 16711622825) (lf 16711622825)) (node (lf 14698569883) (lf 1062947928685772826) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345000124) (lf 8191147086930162090010) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12819095695) (lf 13087146080) (lf 12819095695) (lf 12819095695)) (node (lf 4362592303) (lf 9371846803936382615596) (lf 4362592303) (lf 4362592303)) (node (lf 15906676933) (lf 15973376110) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 114361826410556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3260753) (lf 565253) (lf 565253)) (node (lf 499757) (lf 11677728814) (lf 499757) (lf 499757)) (node (lf 1695883) (lf 1135043453861691488) (lf 1695883) (lf 1695883)) (node (lf 1144045712696983726) (lf 129751499767816) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 1138784) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 783709905562746904) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 1152999578522771470) (lf 14832804037) (lf 14832804037)) (node (lf 2089207) (lf 9445732842930482954254) (lf 2089207) (lf 2089207))) (node (node (lf 50029859676187) (lf 864793392365174842) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 783718701655769128) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 1112503468981616688) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881521099734106334) (lf 122056126218266) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12886196376) (lf 1144040762276560998) (lf 12886196376) (lf 12886196376)) (node (lf 17114325151) (lf 95665028595758) (lf 17114325151) (lf 17114325151)) (node (lf 7584145449) (lf 1153035862406725683) (lf 7584145449) (lf 7584145449)) (node (lf 3227925) (lf 8117504248913009967172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 12483035194) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 114361222750288) (lf 7449747535) (lf 7449747535)) (node (lf 7584194609) (lf 9445795890026731372552) (lf 7584194609) (lf 7584194609))) (node (node (lf 117110136283283) (lf 83572212760600) (lf 117110136283283) (lf 117110136283283)) (node (lf 516119) (lf 9150359765465805717532) (lf 516119) (lf 516119)) (node (lf 122609976631447) (lf 936830091722645524) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980598971) (lf 7231970434992514236436) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378261) (lf 1035935129564659776) (lf 1946378261) (lf 1946378261)) (node (lf 68723839311901) (lf 963862686750916648) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451359) (lf 1112510066856788028) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889590897) (lf 9445804907121590779930) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15369314437) (lf 102265050841116) (lf 15369314437) (lf 15369314437)) (node (lf 17248559293) (lf 9298023806540972556346) (lf 17248559293) (lf 17248559293)) (node (lf 1925227) (lf 7231763262812585050120) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 122059750096976) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3440955) (lf 9445732879214366670928) (lf 155655)) (node (lf 15503581351) (lf 139648580960286) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 1144019866925006912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788193594314407980) (lf 84671522357256) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7379454317793297612932) (lf 3539321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622125) (lf 138551887888456) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 936847137911209992) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2056403) (lf 8781442890692871716878) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 1134993976845107230) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 9150485866255372320796) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 882803943590625306) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 8781587009179482718228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990895282651873428) (lf 116561319690324) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139101174472877) (lf 9297969755648862617644) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 16577593424) (lf 15504007331) (lf 15504007331)) (node (lf 141304291852480) (lf 8191345257408394657840) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1204363) (lf 1204363)) (node (lf 7181033517) (lf 102266124582956) (lf 7181033517) (lf 7181033517)) (node (lf 745539) (lf 9371972920119112007752) (lf 745539) (lf 745539)) (node (lf 69826572574823) (lf 8707709954294892953608) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 113811198697607) (lf 13087604776) (lf 113811198697607) (lf 113811198697607)) (node (lf 864788446912544936) (lf 138553766936676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 51132995625029) (lf 882803942785318926) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 140747018862606) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876937) (lf 954858787842981934) (lf 10268876937) (lf 10268876937)) (node (lf 4094124059) (lf 7822176178857304195102) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057755) (lf 1112519960179884058) (lf 68725987057755) (lf 68725987057755)) (node (lf 2089087) (lf 8117414153830718210074) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 138551552344160) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 94565516967980) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526567) (lf 990906273405468723) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195149) (lf 130854501072956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 139649654702126) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794187) (lf 1117018059967430756) (lf 1794187) (lf 1794187)) (node (lf 9372022478413690945710) (lf 8191291192222633558024) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 15436177510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950966136882) (lf 711654509474201628) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295802005) (lf 806229005626982420) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515448) (lf 84672327663636) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426501156891) (lf 963872584167505978) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311931) (lf 7379562412976084877352) (lf 68723839311931) (lf 68723839311931)) (node (lf 995415378645057692) (lf 1062946277069520944) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 9408965512754617893054) (lf 8191291202118238208026) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1859747) (lf 138551552344176) (lf 1859747) (lf 1859747)) (node (lf 11806492703664705601592) (lf 837768494254080052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121098341) (lf 1062970466325332060) (lf 8121098341) (lf 8121098341)) (node (lf 3424537) (lf 9445669822222513602628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 136351925076026) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 806225706286743560) (lf 7449731087) (lf 7449731087)) (node (lf 8657969233) (lf 81373390077966) (lf 8657969233) (lf 8657969233))) (node (node (lf 6641530511650192507012) (lf 774704902311346204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 990873288056397844) (lf 14430150809) (lf 14430150809)) (node (lf 16846250171) (lf 107762072190996) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569883) (lf 1116998270033264704) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 1144006672785342504) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 1071960077420576828) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889525313) (lf 7674728336952530599984) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 810742502202294404) (lf 117658213859356) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 17248559281) (lf 8486457139288823463994) (lf 17248559281) (lf 17248559281)) (node (lf 8255299691) (lf 8707502788712033533960) (lf 8255299691) (lf 8255299691)) (node (lf 3326251) (lf 122060555403356) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3277117) (lf 8707863122861712195676) (lf 548883)) (node (lf 3288670217) (lf 105564391079976) (lf 3288670217) (lf 3288670217)) (node (lf 5436416069) (lf 8486457146985404858440) (lf 5436416069) (lf 5436416069)) (node (lf 130307900350637) (lf 8707556831907562078216) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1269899) (lf 3391869) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 14362083414) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027440332) (lf 1112511162878771208) (lf 14027440332) (lf 14027440332)) (node (lf 1728691) (lf 107761669537806) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 963856089681149980) (lf 8120639529) (lf 8120639529)) (node (lf 8255135771) (lf 16577151002) (lf 8255135771) (lf 8255135771)) (node (lf 141304224653501) (lf 9445723839029763080212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52228882882575) (lf 1035945571368353878) (lf 52228882882575) (lf 52228882882575)) (node (lf 7084401006900703232156) (lf 9297996777246626889772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7852630117) (lf 14898937907) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 8707863098672456384560) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 1342130966160048162) (lf 117659287601196) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1695949) (lf 1117002666804641864) (lf 1695949) (lf 1695949)) (node (lf 110620845065368920025317422) (lf 8117450172732132589576) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927837191354310794) (lf 13087703092) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105564995961000) (lf 16912449648) (lf 105564995961000) (lf 105564995961000)) (node (lf 64327135043605) (lf 16577052686) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 8781587005880947834894) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268876937) (lf 864790093830291508) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 9150539910550412492830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 846775148047990832) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985967) (lf 7674728324857902694426) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10671595673) (lf 125353654616164) (lf 10671595673) (lf 10671595673)) (node (lf 12953575599) (lf 1035922479812231212) (lf 12953575599) (lf 12953575599)) (node (lf 135255904018598) (lf 999913478498795600) (lf 135255904018598) (lf 135255904018598)) (node (lf 3326221) (lf 8707863105269526151228) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3195229) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 12080382004) (lf 15906250925) (lf 15906250925)) (node (lf 14832771277) (lf 1144050653250650224) (lf 14832771277) (lf 14832771277)) (node (lf 8657969263) (lf 8191345235418162102280) (lf 8657969263) (lf 8657969263))) (node (node (lf 46731190542357) (lf 16644137080) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 756690506821730332) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 846758097833058324) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 9445426601454356086804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 1135009370007896122) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064438813) (lf 9371810772940340330536) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616360984732) (lf 1112496872717058108) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023841377) (lf 8191345245313766752282) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12148121763) (lf 1144050657881211000) (lf 12148121763) (lf 12148121763)) (node (lf 12953575613) (lf 9298023803242437673012) (lf 12953575613) (lf 12953575613)) (node (lf 8120999977) (lf 1153042462899437660) (lf 8120999977) (lf 8120999977)) (node (lf 3195163) (lf 9445723865418042146884) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205152082650513412) (lf 3211631) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458762415) (lf 12885688384) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 1112473779482869768) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 6493947546356924235790) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957683957892) (lf 900827138327379996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466535) (lf 7084387479601361141788) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 1062930883906732052) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492573) (lf 8707745989688981749780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241624093) (lf 1144019867797536832) (lf 6241624093) (lf 6241624093)) (node (lf 95509714816837451367415836) (lf 1035920280788975656) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1144036915530023070) (lf 936856480001851443) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70926620958785) (lf 8781532981377116962864) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1026919682631024772) (lf 136349911810076) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1728707) (lf 900825485033406528) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 6936642379230459625480) (lf 16846266603) (lf 16846266603)) (node (lf 3309873) (lf 129757271130206) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 9445804943405474496604) (lf 1138821)) (node (lf 97318121824393) (lf 125355600674856) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399365) (lf 109958679756872) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 7674638242969750470664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 147337511141380) (lf 3359103) (lf 147337511141380) (lf 147337511141380)) (node (lf 62126769446953) (lf 15301640288) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933395) (lf 1153019920025387016) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 8707745986390446866446) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218452) (lf 1135014319756378152) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711622837) (lf 1144000075715575836) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 1112503467505221658) (lf 14832853147) (lf 14832853147)) (node (lf 139104664395965) (lf 7231916395095520575514) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12819095707) (lf 1144031966183538774) (lf 12819095707) (lf 12819095707)) (node (lf 9298010295745849426076) (lf 9298023798844391161900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676963) (lf 15839158380) (lf 15906676963) (lf 15906676963)) (node (lf 3514795) (lf 8117450201319434911804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73733) (lf 3342667) (lf 73733) (lf 73733)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 126451354222688) (lf 1679499) (lf 1679499)) (node (lf 140203773452495) (lf 9445615746041636225032) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1812127763) (lf 13422911560) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 139654889193596) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 990890333842407438) (lf 14295916693) (lf 14295916693)) (node (lf 1040503) (lf 8781641049076476379150) (lf 1040503) (lf 1040503))) (node (node (lf 1515673) (lf 107214464221236) (lf 1515673) (lf 1515673)) (node (lf 1126004373065261234) (lf 7379472340983537303592) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839366271999406669852) (lf 12013928496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358887615) (lf 8781532969282489057306) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105563720745112) (lf 126456924340326) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 6913040457) (lf 1062963869255565392) (lf 6913040457) (lf 6913040457)) (node (lf 3260687) (lf 122058944790596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543626759) (lf 3277151) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 135801497608240) (lf 15906611405) (lf 15906611405)) (node (lf 70926084202545) (lf 8707863076682223829000) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840616371454885892) (lf 810731505138958360) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154581) (lf 7084324429206577840156) (lf 16443154581) (lf 16443154581)) (node (lf 12618104422856248672278) (lf 882786898811584532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833435) (lf 8117360107336654782484) (lf 8523833435) (lf 8523833435))) (node (node (lf 8043618172539944263818) (lf 954868683447631936) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 8486403086197690269736) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001999) (lf 16577429564) (lf 53332690001999) (lf 53332690001999)) (node (lf 70927023808577) (lf 8707863086577828479002) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11611218053) (lf 86871887822876) (lf 11611218053) (lf 11611218053)) (node (lf 106115557171377) (lf 1135006070466150452) (lf 106115557171377) (lf 106115557171377)) (node (lf 7583899689) (lf 1153057310265835630) (lf 7583899689) (lf 7583899689)) (node (lf 3490077) (lf 8781713136357328388164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (node (lf 855780697969049742) (lf 139650862661696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 846775145363636232) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7674539167076483022862) (lf 2007267) (lf 2007267))) (node (node (lf 1677910023) (lf 85769423708188) (lf 1677910023) (lf 1677910023)) (node (lf 2023615) (lf 9297996768450533867548) (lf 2023615) (lf 2023615)) (node (lf 136353804878024) (lf 1071938083161489428) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658419772) (lf 120956211920916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832345243) (lf 109960491827272) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472891) (lf 9298275998224501112872) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 1112510067393658948) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002361) (lf 122057602613296) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6912548903) (lf 94568603549726) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 9150485886046581620800) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 8117233999950018412552) (lf 1941613) (lf 1941613)) (node (lf 3506485) (lf 140753327095916) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 9445723872015111913552) (lf 155653)) (node (lf 11745419427) (lf 125354929586206) (lf 11745419427) (lf 11745419427)) (node (lf 125907840344261) (lf 1026926275673751616) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429613) (lf 6493947543058389352456) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 756688309476966532) (lf 3408249) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 126457259802696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 12013600776) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023635) (lf 8117360104038119899150) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 954849991749959710) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 9298023790048298139676) (lf 4362543157) (lf 4362543157)) (node (lf 136353670561944) (lf 846761396367941658) (lf 136353670561944) (lf 136353670561944)) (node (lf 139105067180253) (lf 8117504222524730900500) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345237) (lf 116561319559252) (lf 14832345237) (lf 14832345237)) (node (lf 106115557138589) (lf 7379508371979579588652) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 13959299123) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410560) (lf 8191291214212866113584) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 139649252048936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 647235) (lf 1026930673720262728) (lf 647235) (lf 647235)) (node (lf 9298226494919463764140) (lf 7231970428395444469768) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1216014783430770703) (lf 13087506460) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783085) (lf 126459138850916) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 792711603165724686) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 122055320911886) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 107213927350316) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 1134992876326748188) (lf 16711622809) (lf 16711622809)) (node (lf 16846119067) (lf 1112518860668239898) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513899808129212) (lf 8707655920994969059354) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14966579343) (lf 136348770959456) (lf 14966579343) (lf 14966579343)) (node (lf 4362592287) (lf 963864884700430380) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 16577839214) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 120958896275516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 7315365933) (lf 126455514972206) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 1144050653250650208) (lf 1794243) (lf 1794243)) (node (lf 1076488969238724782) (lf 130851011411976) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403111059) (lf 1597536) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 83570400690200) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 1153019920428040206) (lf 16443482325) (lf 16443482325)) (node (lf 2023655) (lf 9445804900524521013262) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 900822189384204346) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 7379508369780556333096) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 990888681219186736) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445881521099734106302) (lf 129752707727386) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12886179992) (lf 136348770959472) (lf 12886179992) (lf 12886179992)) (node (lf 1581121) (lf 1144009971320225838) (lf 1581121) (lf 1581121)) (node (lf 8121016393) (lf 1153035862407045200) (lf 8121016393) (lf 8121016393)) (node (lf 3277077) (lf 8191291225207982391364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 125356808634426) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465167) (lf 135805658841139) (lf 5436465167) (lf 5436465167)) (node (lf 70926084186193) (lf 9445804897225986129928) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339658901) (lf 83570400452632) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 9297933718055750565916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108007568553951382) (lf 936847138716516372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114816747) (lf 103364025614356) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069845) (lf 105562445316160) (lf 51129237069845) (lf 51129237069845)) (node (lf 33538661785629) (lf 1035920280117837864) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 1062952873400696883) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590881) (lf 103365904662576) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12148121733) (lf 105563585773596) (lf 12148121733) (lf 12148121733)) (node (lf 12953526449) (lf 8486403096093294919738) (lf 12953526449) (lf 12953526449)) (node (lf 7449976939) (lf 78074452492296) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 129756331606096) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 8781713142954398154832) (lf 286727)) (node (lf 15503515783) (lf 94569274638376) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 9298276011418640646208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13429788191944845590572) (lf 7674539163777948139528) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 900812294652502150) (lf 3187075) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695688749) (lf 139651399532616) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912791199944) (lf 1112503466297262088) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056371) (lf 7231970431693979353102) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 1144021518340046878) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 954848890426392604) (lf 4362543129) (lf 4362543129)) (node (lf 8255168603) (lf 1112496870435356698) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719069) (lf 9445669795834234535956) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302559) (lf 1135023663659057236) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 7084387488397454164012) (lf 139100905971885) (lf 139100905971885)) (node (lf 8634112179769926238370) (lf 14764703795) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304157634752) (lf 8707854091473201627184) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 7181131821) (lf 105564659515436) (lf 7181131821) (lf 7181131821)) (node (lf 876611) (lf 1035937872975020104) (lf 876611) (lf 876611)) (node (lf 62129856897071) (lf 8781496930589865377800) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 783713206178758790) (lf 11543273516) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912544936) (lf 15435956326) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 46734814781461) (lf 9529876494) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 8117504219226196017166) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 963865987097739310) (lf 12416393365) (lf 12416393365)) (node (lf 4228341787) (lf 7895981169550786134046) (lf 4228341787) (lf 4228341787)) (node (lf 51133398294557) (lf 1153006175592538138) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023726687) (lf 8707709964190497603610) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218076303) (lf 139647305891936) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 1135001672419639340) (lf 4228243487) (lf 4228243487)) (node (lf 135255904018658) (lf 990906279244038224) (lf 135255904018658) (lf 135255904018658)) (node (lf 3244301) (lf 140750105870396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (node (lf 1925259) (lf 9298276031209849946212) (lf 1925259) (lf 1925259)) (node (lf 7584211053) (lf 8707800026287440527368) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9371657643955939688476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 792714901700608020) (lf 16443416725) (lf 16443416725)) (node (lf 17249018101) (lf 7674539170375017906196) (lf 17249018101) (lf 17249018101))) (node (node (lf 10404369013426366930962) (lf 102263910301754) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 33539064504365) (lf 864783493874843688) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 1112518862144634928) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105473) (lf 8707800036183045177370) (lf 2105473) (lf 2105473))) (node (node (lf 11611218083) (lf 139646433361987) (lf 11611218083) (lf 11611218083)) (node (lf 11806492703664705601584) (lf 9297996781644673400884) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7584129097) (lf 1071977664975962163) (lf 7584129097) (lf 7584129097)) (node (lf 3490073) (lf 8191345268403510935620) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 138550948364346) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966989007) (lf 666607519627640840) (lf 14966989007) (lf 14966989007)) (node (lf 8657969201) (lf 7674512145478718750734) (lf 8657969201) (lf 8657969201))) (node (node (lf 7822122132367603810436) (lf 878296495806578716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515671) (lf 8412526031313100505116) (lf 1515671) (lf 1515671)) (node (lf 16711868617) (lf 990890334245060628) (lf 16711868617) (lf 16711868617)) (node (lf 16846119099) (lf 7674728321559367811092) (lf 16846119099) (lf 16846119099))) (node (node (lf 4093878293) (lf 1116999922857476160) (lf 4093878293) (lf 4093878293)) (node (lf 95507501207548606221221916) (lf 8486529186987256873000) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1144036915530088654) (lf 13153894451) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70926889394241) (lf 8117450194722365145136) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1026919682631073954) (lf 10469769244) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 9445602264933595545776) (lf 9150539925943575281722) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909419) (lf 8781289765007005958152) (lf 909419) (lf 909419)) (node (lf 3178801) (lf 129757136912476) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548899) (lf 3309885) (lf 8781650099156684619868) (lf 548899)) (node (lf 3825541129) (lf 109962437656616) (lf 3825541129) (lf 3825541129)) (node (lf 44535120437257) (lf 954873079682203720) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 9445426594857286320136) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 17985404932) (lf 3416479) (lf 17985404932) (lf 17985404932)) (node (lf 35737416605737) (lf 136353804124246) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027440328) (lf 1062947927477813256) (lf 14027440328) (lf 14027440328)) (node (lf 9224480056518695862450) (lf 7674728318260832927758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 1035935127954047016) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 9371909845535072895004) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 936833390257528858) (lf 14967087323) (lf 14967087323)) (node (lf 141304224522429) (lf 8781713109969049321492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10551960982613777399830) (lf 117657073221718) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401697964) (lf 7379562415175108132908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315693637) (lf 14899634270) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 8781650074967428808752) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 1342130966965370924) (lf 11543511084) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679555) (lf 1135017065582559304) (lf 1679555) (lf 1679555)) (node (lf 110621361578709332567638062) (lf 8191237149027105013768) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7600842271574514024582) (lf 13087752250) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105564995944616) (lf 17046683760) (lf 105564995944616) (lf 105564995944616)) (node (lf 12544308438262509879316) (lf 936826793187762190) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547829) (lf 9445669792535699652622) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 98965375418420) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 6641602578033813061672) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057693) (lf 882803945067020336) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358985951) (lf 8117450182627737239578) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12953313437) (lf 125357412712548) (lf 12953313437) (lf 12953313437)) (node (lf 12953575583) (lf 1116987273641852972) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720846502) (lf 1112511167710609488) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162383) (lf 8781713131959281877052) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3277149) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 126455917625396) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513101) (lf 1144052852273938544) (lf 15906513101) (lf 15906513101)) (node (lf 7584211025) (lf 8707854069482969071624) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622741) (lf 9150341751067296202780) (lf 12416622741) (lf 12416622741)) (node (lf 134704470204565) (lf 846775146168942612) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 7231916391796985692180) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 1144016569262653498) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 7822320299542938452008) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 12616958003) (lf 1826911) (lf 1826911)) (node (lf 70927023841345) (lf 8707854079378573721626) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15369347235) (lf 1144052853146370172) (lf 15369347235) (lf 15369347235)) (node (lf 12953575601) (lf 8486403092794760036404) (lf 12953575601) (lf 12953575601)) (node (lf 6778593321) (lf 1153057309192093790) (lf 6778593321) (lf 6778593321)) (node (lf 3277083) (lf 8707863109667572662340) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403519221903) (lf 12885819456) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 806241099449761800) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 6936669404126758780942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309060) (lf 107212853477404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466519) (lf 8412553052910864777244) (lf 1466519) (lf 1466519)) (node (lf 14295834777) (lf 1112518860265586708) (lf 14295834777) (lf 14295834777)) (node (lf 70926889492541) (lf 8781532965983954173972) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10478164998020038606868) (lf 1144021520621748288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714830349899516968988) (lf 9150620980841263448104) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1144036915261587614) (lf 936856486645727300) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 70926084087873) (lf 9445615768031868780592) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1026919682631073924) (lf 138548935098396) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1859779) (lf 8412616123096857378880) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 7231790284410349322248) (lf 16040943843) (lf 16040943843)) (node (lf 3326257) (lf 130856782774366) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 9445804944504986124382) (lf 1204357)) (node (lf 12416589993) (lf 126455112319016) (lf 12416589993) (lf 12416589993)) (node (lf 114912455598217) (lf 1117002666804510792) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598604) (lf 8117360100739585015816) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126824) (lf 917600) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150867) (lf 806225706689396750) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 8781532962685419290638) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428896601853558792) (lf 864785690951942188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 9150611967044938924060) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 990876586591281178) (lf 14967070931) (lf 14967070931)) (node (lf 139104127525053) (lf 96767358402586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966579355) (lf 125357412614240) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808193998979228) (lf 8486403088396713525292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789637) (lf 15838666860) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 8707746011679214305340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 4094042157) (lf 138550008840236) (lf 4094042157) (lf 4094042157)) (node (lf 1695939) (lf 136347495825504) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 114358336749576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417827) (lf 6346382606463792283672) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 999897533097164814) (lf 121510330785989) (lf 121510330785989)) (node (lf 974951) (lf 9445723835731228196878) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 1135006071473012788) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 8486276985408123666472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861148) (lf 11812134960) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358756543) (lf 9445615755937240875034) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10604478616) (lf 1117019164512288870) (lf 10604478616) (lf 10604478616)) (node (lf 17114325179) (lf 864786792409727022) (lf 17114325179) (lf 17114325179)) (node (lf 6913040425) (lf 1112518864292118608) (lf 6913040425) (lf 6913040425)) (node (lf 3293455) (lf 129755526299716) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472298815684) (lf 135802302988339) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856716849) (lf 8781650052977196253192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371656237060) (lf 864774700667502616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 7379472334386467536924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038163) (lf 1112496870032703508) (lf 14967038163) (lf 14967038163)) (node (lf 17114833147) (lf 8191147083631627206676) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618171440365453450) (lf 963875882702389312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 900812291967615016) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 936852081955274803) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023743073) (lf 8781650062872800903194) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15369347241) (lf 92369446043676) (lf 15369347241) (lf 15369347241)) (node (lf 12953559225) (lf 1116991671688364084) (lf 12953559225) (lf 12953559225)) (node (lf 8120770601) (lf 5460875831733246869512) (lf 8120770601) (lf 8120770601)) (node (lf 3408159) (lf 9445795923012080205892) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187370119) (lf 3506547) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176731410598) (lf 116561655005256) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53331750412361) (lf 1112492471180820488) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 8707556835206096961550) (lf 2007251) (lf 2007251))) (node (node (lf 5838675991) (lf 107212853608476) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 864776896805077020) (lf 1368215) (lf 1368215)) (node (lf 117661972889752) (lf 1153002877057654804) (lf 117661972889752) (lf 117661972889752)) (node (lf 114852675792889672658288700) (lf 122055723565076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914386186389) (lf 109964249923656) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 9372062974519473537064) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 1112511166905303108) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002305) (lf 129754184122416) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11342766243) (lf 102265185058846) (lf 11342766243) (lf 11342766243)) (node (lf 11953868501719538221060) (lf 105560633245760) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930667) (lf 8191020976244990836744) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522869) (lf 140753461313646) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 8707863116264642429008) (lf 286725)) (node (lf 15503515811) (lf 136350046027806) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 1116998268758130752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429788193594314408036) (lf 6936669400828223897608) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900803497552822404) (lf 3424633) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 13422690376) (lf 1450033) (lf 1450033)) (node (lf 1513271052884099144) (lf 16577003528) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2023603) (lf 8191147080333092323342) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 1035914785042776094) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 9371810766343270563868) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 846775146571595802) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 8191291198819703324692) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832607389) (lf 1035944471856726100) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472885) (lf 810742497369554988) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772459235) (lf 13960110160) (lf 15772459235) (lf 15772459235)) (node (lf 1157564759124410560) (lf 8707800048277673082928) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 3154485283) (lf 95669054717996) (lf 3154485283) (lf 3154485283)) (node (lf 745551) (lf 9150611991234194735176) (lf 745551) (lf 745551)) (node (lf 1135037413527748780) (lf 103363220307976) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9961593105864873598982) (lf 13087522846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 106114751783081) (lf 15301738596) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 846754799298174990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 129751902421006) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 1116999921515298860) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 1144000075715706908) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9224371956933029675162) (lf 1071941381091909658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 7231970438291049119770) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966841503) (lf 136352529055840) (lf 14966841503) (lf 14966841503)) (node (lf 8523358271) (lf 963864885774172204) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260036) (lf 17181335680) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326217) (lf 122058407919676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 892973) (lf 11677859886) (lf 892973) (lf 892973)) (node (lf 1925315) (lf 1035953266137808996) (lf 1925315) (lf 1925315)) (node (lf 1144045712696787118) (lf 140746616209416) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14161207443) (lf 15301959780) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 1134990677303492632) (lf 1466515) (lf 1466515)) (node (lf 14832803989) (lf 1153057303823384590) (lf 14832803989) (lf 14832803989)) (node (lf 2023639) (lf 6936669407425293664276) (lf 2023639) (lf 2023639))) (node (node (lf 10404224882845128286226) (lf 954865384912748602) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026797) (lf 810740299420041256) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 990890336124108848) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099733975230) (lf 130852219371546) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 136352529055856) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 1144009971320356910) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121016361) (lf 1153057308252569680) (lf 8121016361) (lf 8121016361)) (node (lf 3375385) (lf 8707800059272789360708) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 126456320278586) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 806222407751811080) (lf 7449862223) (lf 7449862223)) (node (lf 70926084186161) (lf 6493920524759159963662) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516071190661) (lf 1134990678310223896) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515699) (lf 783712104586002460) (lf 1515699) (lf 1515699)) (node (lf 14430150857) (lf 936830094340128788) (lf 14430150857) (lf 14430150857)) (node (lf 17114816731) (lf 8117414150532183326740) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878299) (lf 105560633008192) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810925) (lf 92366493712424) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424664121374) (lf 1062952874139287612) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 8707709976285125509168) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15369412781) (lf 109961632350236) (lf 15369412781) (lf 15369412781)) (node (lf 141300197695665) (lf 900822187572265018) (lf 141300197695665) (lf 141300197695665)) (node (lf 893035) (lf 8117206978352254140424) (lf 893035) (lf 893035)) (node (lf 3260715) (lf 130855843250256) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 9445795929609149972560) (lf 548871)) (node (lf 1384489) (lf 95668786282536) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9372062987713613070400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429788193594314358828) (lf 8117261021547782684680) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 900812294652502148) (lf 3219847) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622121) (lf 14227865684) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912791199944) (lf 990890333439754248) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859795) (lf 103363622961166) (lf 1859795) (lf 1859795))) (node (node (lf 14429642887) (lf 878307491728326696) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 9298113862040845713436) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 10335182874) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719037) (lf 8191345242015231868948) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 34636696870927) (lf 1144030862913814612) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971869) (lf 7379535393577343860780) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876069) (lf 14765416540) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 8781641067768174051376) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 7181033507) (lf 109962706092076) (lf 7181033507) (lf 7181033507)) (node (lf 876635) (lf 9150620998433449492552) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 107761266884616) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 927828394254614662) (lf 13087637548) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318457409704) (lf 136354877866086) (lf 97318457409704) (lf 97318457409704)) (node (lf 64327672045637) (lf 12013649934) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 8191291195521168441358) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253525) (lf 107214061568046) (lf 1253525) (lf 1253525)) (node (lf 67624193450011) (lf 774706003769131038) (lf 67624193450011) (lf 67624193450011)) (node (lf 68725718605853) (lf 1153057304628690970) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138711704186634747966) (lf 8781496940485470027802) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218043535) (lf 139651063988320) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 1144008871808598060) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846502) (lf 1112510068198965328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260685) (lf 8707854098070271393852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 7315365933) (lf 105565196386356) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478226382986) (lf 1117019159479058534) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129856946257) (lf 8781587002582412951560) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190509587) (lf 1138800) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363716797751741530132) (lf 7379454319987958022172) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134705007206597) (lf 806241100255068180) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 8117261028144852451348) (lf 16712114361) (lf 16712114361))) (node (node (lf 10404369013426501148690) (lf 107214866874426) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504349) (lf 864783494948585512) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763637916) (lf 1153019922709741616) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 70927023841401) (lf 8781587012478017601562) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12148088995) (lf 139651063988336) (lf 12148088995) (lf 12148088995)) (node (lf 11806492703664705568816) (lf 864790090944610356) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7584129065) (lf 1071977669606621276) (lf 7584129065) (lf 7584129065)) (node (lf 3522841) (lf 8707854102468317904964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 139650460008506) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730831) (lf 693629112828510216) (lf 16040730831) (lf 16040730831)) (node (lf 7583965233) (lf 8117234003248553295886) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822230220957885309074) (lf 864776894858919964) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2023609) (lf 810733702350274588) (lf 2023609) (lf 2023609)) (node (lf 14430052505) (lf 1112510064172433428) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 8117450179329202356244) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241361941) (lf 1135012668542779456) (lf 6241361941) (lf 6241361941)) (node (lf 95509714830349899919687724) (lf 1026913081534218280) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1004422578034032798) (lf 13154803780) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 70926621089889) (lf 8191237171017337569328) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1026915284316078212) (lf 125354795368476) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 565315) (lf 102262098362426) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 5682263782215928414216) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 130856648556636) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9445732885811436437596) (lf 9518817198302440767492)) (node (lf 11879653543) (lf 117659019165736) (lf 11879653543) (lf 11879653543)) (node (lf 4899512329) (lf 9371909869724328706120) (lf 4899512329) (lf 4899512329)) (node (lf 139104127590573) (lf 7231916385199915925512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 17985536004) (lf 3441021) (lf 17985536004) (lf 17985536004)) (node (lf 62125695672361) (lf 138552827412566) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027423944) (lf 1112518859460280328) (lf 14027423944) (lf 14027423944)) (node (lf 2007157) (lf 8117450176030667472910) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 107213658914856) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622761) (lf 85769423945756) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 936847139119169562) (lf 14832853203) (lf 14832853203)) (node (lf 139104664527069) (lf 9445795896623801139220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671579287) (lf 1135024763170685014) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697948) (lf 864785692898099244) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7852564549) (lf 16577708126) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8781713125362212110384) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130966965354530) (lf 125355869110316) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794253) (lf 1144024264971518024) (lf 1794253) (lf 1794253)) (node (lf 110621361578709332299202606) (lf 8707745983091911983112) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 12886040640) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 138555109113976) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 936847138313863182) (lf 14832804051) (lf 14832804051)) (node (lf 16443416757) (lf 8191345238716696985614) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393353) (lf 107214464090164) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 6862963506918730334248) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 1112496871911751728) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358985919) (lf 8191237158922709663770) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12953313433) (lf 1117018065000661092) (lf 12953313433) (lf 12953313433)) (node (lf 17114341567) (lf 1135001672419770412) (lf 17114341567) (lf 17114341567)) (node (lf 7584145509) (lf 1062963868517138483) (lf 7584145509) (lf 7584145509)) (node (lf 3211535) (lf 114362363281476) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3342685) (lf 1543577607) (lf 1543577607)) (node (lf 15906349229) (lf 12080513076) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 98416223772692) (lf 14832738501) (lf 14832738501)) (node (lf 7584210993) (lf 8781641045777941495816) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058197) (lf 6641602571436743295004) (lf 12685058197) (lf 12685058197)) (node (lf 9003002017000365523092) (lf 1112492471986126868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523849851) (lf 96766955749396) (lf 8523849851) (lf 8523849851))) (node (node (lf 6862900449933387776138) (lf 1144021520219095098) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 900812290893873192) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690034775) (lf 12617932860) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808625) (lf 8781641055673546145818) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15369412771) (lf 85772107743256) (lf 15369412771) (lf 15369412771)) (node (lf 141300197744817) (lf 900818889037381684) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098313) (lf 1112519965682810988) (lf 8121098313) (lf 8121098313)) (node (lf 3293467) (lf 8781650085962545086532) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205152083657170950) (lf 3309935) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384938639) (lf 136352327729216) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 1112485874110955528) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 7231817309306648477710) (lf 2023669) (lf 2023669))) (node (node (lf 1677910035) (lf 1026927927893983260) (lf 1677910035) (lf 1677910035)) (node (lf 1564839) (lf 837755300114546716) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 1071938082557026324) (lf 16711852185) (lf 16711852185)) (node (lf 70926889361469) (lf 9445615752638705991700) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10537361557) (lf 109960491696200) (lf 10537361557) (lf 10537361557)) (node (lf 106115557187765) (lf 1116985074618597416) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371950412022486253726) (lf 936856482619195460) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 116061638510497148659695712) (lf 114361021104176) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8486403099391829803072) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 81372987424776) (lf 16846282987) (lf 16846282987)) (node (lf 3375413) (lf 140752387571806) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 11275206696) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 1135017065582428232) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598572) (lf 8191147077034557440008) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1215997190170861574) (lf 3441023) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124835161333678124) (lf 16643981408) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698586323) (lf 693632411363393550) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 9445615749340171108366) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038683667218440) (lf 94564442988588) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711688377) (lf 1035913683719208988) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 990890334647713818) (lf 16846151899) (lf 16846151899)) (node (lf 9445872513900345131228) (lf 7674638252865355120666) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671546511) (lf 9329049696) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 900814490990870572) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 16577822828) (lf 134706081079493) (lf 134706081079493)) (node (lf 3383707) (lf 8781532987974186729532) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 401453) (lf 139649520484396) (lf 401453) (lf 401453)) (node (lf 1794255) (lf 138546787516512) (lf 1794255) (lf 1794255)) (node (lf 140203773255855) (lf 120955406614536) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 702645112269930520) (lf 417811) (lf 417811)) (node (lf 121510330785941) (lf 1062947927880466446) (lf 121510330785941) (lf 121510330785941)) (node (lf 974935) (lf 8707863079980758712334) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1144013270727770164) (lf 1269787) (lf 1269787)) (node (lf 1126003273486450842) (lf 774711502401011752) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492372788973043740) (lf 16577331248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140204578824415) (lf 114359544709146) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 105563720745112) (lf 1135033559263707238) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819226783) (lf 864786793483468846) (lf 12819226783) (lf 12819226783)) (node (lf 8121098343) (lf 1071971072536854608) (lf 8121098343) (lf 8121098343)) (node (lf 3326223) (lf 130855037943876) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 3288719375) (lf 109963645616186) (lf 3288719375) (lf 3288719375)) (node (lf 1695823) (lf 2023475) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 9445732839631948070920) (lf 8657969261) (lf 8657969261))) (node (node (lf 99516071190675) (lf 83572212629528) (lf 99516071190675) (lf 99516071190675)) (node (lf 516153) (lf 774704904257503260) (lf 516153) (lf 516153)) (node (lf 14430134423) (lf 9932529684) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 8707655917696434176020) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618172539877081226) (lf 105562445185088) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221912093) (lf 9150485872852442087464) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690001951) (lf 990895278289027123) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023743041) (lf 8781713113267584204826) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 12148088965) (lf 94568469331996) (lf 12148088965) (lf 12148088965)) (node (lf 12953559217) (lf 1135006070466281524) (lf 12953559217) (lf 12953559217)) (node (lf 13282196226605658701864) (lf 6493893499862860808200) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3440927) (lf 9445804930211334963268) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111943) (lf 3539315) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071953480082833550) (lf 117661166649416) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192783) (lf 882803942382665736) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 7231916388498450808846) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 1116978478823964700) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 8412580074508629049372) (lf 2023591) (lf 2023591)) (node (lf 136353804877976) (lf 1153019920830693396) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224768237) (lf 129752305074196) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121506572230805) (lf 1117002668079775816) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 9372080988917983051816) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313297) (lf 1071964470836232243) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969537) (lf 130853695766576) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745435815) (lf 109961766567966) (lf 11745435815) (lf 11745435815)) (node (lf 11953940559313576148996) (lf 1116998268757999680) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930565189677) (lf 8707529810309797806088) (lf 59930565189677) (lf 59930565189677)) (node (lf 3359031) (lf 8191345275000580702288) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 8781650092559614853200) (lf 548869)) (node (lf 11745419399) (lf 138549069316126) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 1135012667536048192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429734148749317144620) (lf 7231817306008113594376) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 26941189365801) (lf 136352864600136) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271053890756686) (lf 936823494652878856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056419) (lf 8707655914397899292686) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 86870747643934) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 900805694897848348) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 1112492472388780058) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 8707800032884510294036) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 116557561593940) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557073053) (lf 810742498443296812) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 13959618640) (lf 15772475619) (lf 15772475619)) (node (lf 141304291885248) (lf 8781587024572645507120) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 3959808045) (lf 98967589650476) (lf 3959808045) (lf 3959808045)) (node (lf 876623) (lf 9298185943824139583560) (lf 876623) (lf 876623)) (node (lf 1957999) (lf 8117414143935113560072) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 11275427880) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766697) (lf 136354743648356) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 846775145766289422) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 130851414065166) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253527) (lf 1144021519279570988) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 9372062967922403770396) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1071955127940530202) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 103364428267546) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 87421577519247) (lf 138547794247776) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 9371909854331165917228) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 17181892736) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 129754989428796) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 4094042157) (lf 136351119769646) (lf 4094042157) (lf 4094042157)) (node (lf 1925339) (lf 9150621013826612281444) (lf 1925339) (lf 1925339)) (node (lf 1144045712428351662) (lf 8117504215927661133832) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 7895918118056491204636) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 693635709898276884) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 7231817312605183361044) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033204142098) (lf 954870335869190202) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026781) (lf 7822257249148155150376) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703500) (lf 1062946276330856496) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445881518900173848766) (lf 8117504225823265783834) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 138546787516483) (lf 1368227) (lf 1368227)) (node (lf 96718788228421268288241712) (lf 7084387492795500675124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6912811049) (lf 1062970465587003443) (lf 6912811049) (lf 6912811049)) (node (lf 3408153) (lf 8781587035567761784900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 747680011046158471) (lf 3195245) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154436111) (lf 12483166266) (lf 3154436111) (lf 3154436111)) (node (lf 6375989263) (lf 666607515064238088) (lf 6375989263) (lf 6375989263)) (node (lf 62129722499121) (lf 7231790287708884205582) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136316053) (lf 774704907143184412) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 6862999529118679597084) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 1112503467102568468) (lf 16711868629) (lf 16711868629)) (node (lf 17114816699) (lf 8707709960891962720276) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361947) (lf 107215269527616) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810909) (lf 1134999473396383784) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612375) (lf 1071960072789655603) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889525345) (lf 107763951239216) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 15369412741) (lf 116558702215196) (lf 15369412741) (lf 15369412741)) (node (lf 17248559289) (lf 8412670162993851039802) (lf 17248559289) (lf 17248559289)) (node (lf 7449960547) (lf 8190993954647226564616) (lf 7449960547) (lf 7449960547)) (node (lf 3309867) (lf 140751448047696) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3178813) (lf 9445804936808404729936) (lf 286739)) (node (lf 2751782921) (lf 102265856147496) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 9372081002112122585152) (lf 1646665) (lf 1646665)) (node (lf 139104127639781) (lf 8191047997842755108872) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171595) (lf 3375485) (lf 1171595) (lf 1171595)) (node (lf 62125695688745) (lf 138552693194836) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912791199944) (lf 999873890375589896) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859763) (lf 8117414147233648443406) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 900812293779554344) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 963856088607408156) (lf 3825541145) (lf 3825541145)) (node (lf 6107586587) (lf 12013748250) (lf 6107586587) (lf 6107586587)) (node (lf 141304224653533) (lf 8707854076080038838292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882915343) (lf 117657073090646) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 837764096207568940) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778806341) (lf 16577691740) (lf 6778806341) (lf 6778806341)) (node (lf 3195139) (lf 9445723854422925869104) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 1342104577880981538) (lf 116559775957036) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1486246157188972610) (lf 9371981927318366765128) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 110621361578709332567834702) (lf 7674728314962298044424) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 927837190347636870) (lf 13087653934) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 105564995961004) (lf 16643981424) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995510293) (lf 9530433550) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8707800029585975410702) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715094446217) (lf 1116999921649516590) (lf 101715094446217) (lf 101715094446217)) (node (lf 8254873627) (lf 9371720695450234617886) (lf 8254873627) (lf 8254873627)) (node (lf 68725987057749) (lf 846773490995847216) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138711704186634616894) (lf 107762474844186) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140077751713934) (lf 1035953271707844708) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 1026915280557473836) (lf 12953575611) (lf 12953575611)) (node (lf 135255434215590) (lf 999913472794427443) (lf 135255434215590) (lf 135255434215590)) (node (lf 3293453) (lf 8781641074365243818044) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3178845) (lf 1613957) (lf 1613957)) (node (lf 12685025453) (lf 109963242962996) (lf 12685025453) (lf 12685025453)) (node (lf 14027432133) (lf 1135043453861691504) (lf 14027432133) (lf 14027432133)) (node (lf 62129856946225) (lf 9445669789237164769288) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 29139004497941) (lf 1597552) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685090997) (lf 8486258964412544385052) (lf 12685090997) (lf 12685090997)) (node (lf 121510330671253) (lf 1112485874916261908) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 8707556838504631844884) (lf 17249018041) (lf 17249018041))) (node (node (lf 102815008792731) (lf 1116999922454822970) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 9150449844055423057960) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 882808893070671932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023841393) (lf 9445669799132769419290) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15369314467) (lf 1135043458626453624) (lf 15369314467) (lf 15369314467)) (node (lf 11806492703664571351088) (lf 864790092018352180) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8121000009) (lf 1153042459476590643) (lf 8121000009) (lf 8121000009)) (node (lf 3162395) (lf 8781641078763290329156) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205143286557491204) (lf 3162479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015240155279) (lf 109964048269376) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448463) (lf 806229004821676040) (lf 14027448463) (lf 14027448463)) (node (lf 70926083956785) (lf 9445399576558056931342) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822230218758660702340) (lf 900805696709787676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 1062930883168067604) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 8191237155624174780436) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569877) (lf 1135014321366990912) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899919622172) (lf 9150611973642008690728) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1144036915530088606) (lf 16577495108) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926621089857) (lf 8707746005082144538672) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1026919682362589316) (lf 10469900316) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1614019) (lf 9150611983537613340730) (lf 1614019) (lf 1614019)) (node (lf 15906726115) (lf 6493920521460625080328) (lf 15906726115) (lf 15906726115)) (node (lf 3244337) (lf 140752253354076) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8781713149551467921500) (lf 1106053)) (node (lf 11342766217) (lf 11275075624) (lf 11342766217) (lf 11342766217)) (node (lf 5436416009) (lf 1035937872303882312) (lf 5436416009) (lf 5436416009)) (node (lf 130307497500845) (lf 96766150443016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17985536028) (lf 3539325) (lf 17985536028) (lf 17985536028)) (node (lf 62126769446957) (lf 139652339056726) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 1071955126732570632) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 8191237152325639897102) (lf 8389599349) (lf 8389599349))) (node (node (lf 1261021641035644936) (lf 1116999921246863400) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622745) (lf 1116978477548699676) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 936833392875012122) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527037) (lf 9445804903823055896596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671579279) (lf 1144031962425442390) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401632412) (lf 864785693971841068) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681093) (lf 15838576691) (lf 130307497681093) (lf 130307497681093)) (node (lf 3416479) (lf 107764756545596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 1342130966965370914) (lf 11543642156) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925325) (lf 9150621006130030886998) (lf 1925325) (lf 1925325)) (node (lf 140203773485231) (lf 8781532959386884407304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (node (lf 434227) (lf 139654620758136) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 990869989521514510) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 8707854072781503954958) (lf 991351) (lf 991351))) (node (node (lf 1253513) (lf 98965375549492) (lf 1253513) (lf 1253513)) (node (lf 855787295844221082) (lf 7084324435803647606824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492374438441861204) (lf 11811577904) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304358887647) (lf 8707745992987516633114) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12953297049) (lf 126453166243942) (lf 12953297049) (lf 12953297049)) (node (lf 12819325103) (lf 1144008871808729132) (lf 12819325103) (lf 12819325103)) (node (lf 8121016421) (lf 1062963873282097232) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 120959433146436) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3162463) (lf 2617319431) (lf 2617319431)) (node (lf 129754989985965) (lf 138550545711156) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480325) (lf 135800021213210) (lf 15906480325) (lf 15906480325)) (node (lf 70926084202577) (lf 9445723832432693313544) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980732527781374738436) (lf 17047249022) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702859460757) (lf 6862963500321660567580) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 882786895388893204) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 7674638249566820237332) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043492070650799079562) (lf 900825487919087680) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 8412616109902717845544) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 12617441340) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023808609) (lf 9445723842328297963546) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12148121769) (lf 10201464856) (lf 12148121769) (lf 12148121769)) (node (lf 17248559295) (lf 98963563479092) (lf 17248559295) (lf 17248559295)) (node (lf 8121098281) (lf 1153052355081461870) (lf 8121098281) (lf 8121098281)) (node (lf 3326235) (lf 9445732872617296904260) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083657170948) (lf 3359091) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458745999) (lf 138551351017536) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065200782) (lf 846751500763291656) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 2056437) (lf 84671925010446) (lf 2056437) (lf 2056437))) (node (node (lf 2080579607) (lf 85771236016156) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 16711753881) (lf 1071955127537877012) (lf 16711753881) (lf 16711753881)) (node (lf 68726792364093) (lf 114359142055956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684861595) (lf 1035937874786959432) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 1144006672785473576) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051153) (lf 1112503470323793988) (lf 53332690051153) (lf 53332690051153)) (node (lf 116061638510497148122693696) (lf 120958090969136) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 3154452519) (lf 92369580261406) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 900825486107148352) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764565946594) (lf 7674512142180183867400) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3391797) (lf 130857722298476) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 136350717116456) (lf 12416524425) (lf 12416524425)) (node (lf 14027399305) (lf 1144024264971386952) (lf 14027399305) (lf 14027399305)) (node (lf 1067481769849749676) (lf 8707655911099364409352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1216014782356905990) (lf 3309953) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333661736) (lf 16912449632) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14295916691) (lf 806229005224329230) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 114358739402766) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683667202056) (lf 94567329038380) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416524441) (lf 9150620974244193681436) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 1112511164086730778) (lf 14967070875) (lf 14967070875)) (node (lf 9445872513900345131196) (lf 8117360110635189665818) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966579351) (lf 7516979267) (lf 14966579351) (lf 14966579351)) (node (lf 4362592315) (lf 9150485875051465343020) (lf 4362592315) (lf 4362592315)) (node (lf 16443613413) (lf 15972810803) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 9445615774628938547260) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3244369) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 105564793733166) (lf 7315267629) (lf 7315267629)) (node (lf 1925327) (lf 139646433362016) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983758) (lf 122054918258696) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 774702706307989528) (lf 1482931) (lf 1482931)) (node (lf 117112149942421) (lf 1071955127135223822) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040055) (lf 8781650056275731136526) (lf 2040055) (lf 2040055))) (node (node (lf 32437673631771) (lf 1144021519816441908) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 783718700582027304) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441811996) (lf 936845484885434416) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140203773386943) (lf 120956614574106) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12886196380) (lf 1135033563021803622) (lf 12886196380) (lf 12886196380)) (node (lf 17114325167) (lf 1035923578652721198) (lf 17114325167) (lf 17114325167)) (node (lf 7584145481) (lf 1112519963803762768) (lf 7584145481) (lf 7584145481)) (node (lf 3358995) (lf 140750642741316) (lf 3358995) (lf 3358995)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 135803645329459) (lf 6376005711) (lf 6376005711)) (node (lf 7584194641) (lf 8781713103371979554824) (lf 7584194641) (lf 7584194641))) (node (node (lf 99516339626131) (lf 1035911486507892760) (lf 99516339626131) (lf 99516339626131)) (node (lf 466967) (lf 774704905331245084) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 12013699092) (lf 14967038103) (lf 14967038103)) (node (lf 16980599003) (lf 8781442893991406600212) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 9371846801737359360040) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 990895284127760444) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023611969) (lf 9445795899922336022554) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15369412777) (lf 98966515908636) (lf 15369412777) (lf 15369412777)) (node (lf 141300197728433) (lf 864793390553235514) (lf 141300197728433) (lf 141300197728433)) (node (lf 13282196226605658472488) (lf 6936615357632695353352) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3162411) (lf 120960238452816) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731410574) (lf 13422559304) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 62128917192777) (lf 1112496869227397128) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056439) (lf 96766553096206) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 1116999920441557020) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 864776897878818844) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117010369560772760) (lf 792718200235491354) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 141304224768221) (lf 130851816718356) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730843) (lf 1144024265844047944) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 6862999537914772619308) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088922204) (lf 1071964471440556100) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224751809) (lf 140749300564016) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11342766215) (lf 117658348077086) (lf 11342766215) (lf 11342766215)) (node (lf 97926681115941660810297348) (lf 1135012667535917120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930661) (lf 8781316786604770230280) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408183) (lf 8707854109065387671632) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p36103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b3419582cc87531af41d482cc892f024419f86e10dce25b43a8897083f3135c01680290892129417382e50d7a238407d81f913021a8406987cb0d0e125c4a586e12142269c3a989aa892f1a8435e84968f97024419f894b092f0e7c16642cb8f3a21dc33941f981f60ba417382e5060a1af426b80910ee607e44a9833f130e03ec35e86a101a604643e587c50e8a1e742a9884b206107e63af802d005211242528305092e1a1c16586a101a607e485089428597262c36d898c83f31dac18282b70d42034c08c87cb0f8a1b6c3ce89bd12a21ff40fc82ca892f00b40148449094a112c048802b067e1a4c2c5876b00d2125c4a8898b073e1a8406982cc892f110421c84970fee1c7a24bc4410872125c38e87f78b2e1e5e2488420892f112421c849682370c0447284f106460c7445383050d7e240408d88e0892f06142a4411b85d20b9c1728305056e1af404880fb023626043fc898b0ebe04744c687c50db61e7419f87fd128a0b2e1cf82e2823703ec15b86bd0122125c35080d302361f143e3879d0f2e212c3fb884720620b2c2598341068615e4848894a92031af44ac895d11b6125c35080d301f6046c3e287c70f3a1e5c4258847206215e425948e5863a1afc45388e50b8e0ba448049038b0616ba480c5d9136e16bc2c185d3136123964ab89750ee625e246fc81911bb224c3fb48d98dce1d123fcc1f903ee261449485b10c76261c3ae898c859b0c1415b820f20960b323fac79d0ffa0b8a180c6bf12561b4418e830109d61fd2180c6bf12561b441808323063a229c010801901121fe435f86d106320c8c014801901de2364499898111ba240c4ba48d98d7e1b4419184fb06320c7417582e70122023c46f88e5126223643af80f7127a428c48048e5803200a435f86d106320c8c077831d11ca256446d89571207034c85748e5803200a435f86d106320c8c07782eb05ce024404787730ebe252407b88e51206428c4c648e581ee034c47290af12fd239636d87450ad2241a46fc029003203bc22484390122023c472854701ee256c4c580d311be25b4484875f035e15a44e948df8ed614bc46f89569317262c3b5895892b724ec3b58930925700ac3548019120b1a940f748df80d637e2180c31d06021fe627387f592b6263c3b9899286031fd418e830112b226043b989868feb0c6418e893112661e663b98936860300a400c8319064603bc18e88a700421a843fa894901a60c042758089213a31aa180c2b70602256c3cc89048feb0c7417482e7114e023c46f87f912b624143fa81f712560a0c31d89930eba265a3fcc8a7063a13ac3fc89570bb2258a3fcc8a711be0ba435f87f912a71a1c2d749438ed61d7c3e586e113a5237e4a1802900320c6419180ef05d60b9c048808f215a06bc46f47f985ce0b94048833f1292034c350830113221f2c4d5875d13391f2e15b875f12a61e6608c83430f960b2c3cc87f893230b9c172801906321b3435f802b0e8a136c349858303dd2526191831d11b6238646e877311c1250e0fc90ab0fea250c482c2e705ca02444a4833f0dce1b844cb87531329237e010801911be264448280d309d602244bb806b214d42b6014801906320c8c0778021215a237c4c880d309d602244bb90af80d637d2856c1f921561fd44a182e705ca1124220809112920cfc373856a92870b9c172809109d6171c4ba89430ebe0cfc373897ea1570c744ad84eb0b8e255a3fac6a1056e0c041cf834305c61ff43ce87f50591412608c82e320921f123e4c7c9110e206a854c6a30da1429e048808f1bb637ec0c78dec93471b041df87450e8e1a2c13682fe92d325a43b989a2a14b1e643e550a38ad206ba850c2c10d821b9c34948e591ba23943b588daa13f04c4044509d80d622e284dc2450bca182284cc89b109509fe36d874284fb09f417a827ea12f04b484ac18303851f0e43987c28e4f14640ab47238e4e19dc391509385821b8419e509185820cda847c6ad0e490f361d083cd211b0b8c824881696a31b0c10285890b592d3e5a88b4b0eae2d3a628cc05189e1d4c628508b8306133c2a4508982be05b40b38e691cee066c843c0bf02ad218e35885a487cb0c7c11143d587ca0f5417f47958f2a218a434c869104f21fc41350858636088c841c2f507d5420618d831f038141fe1628105205d41f610085b0a0f7023c05750798412160c2d65077812a41d614d90738f5222343f650718cc241a2837c88b0fbd41b6108829aa0d70fb42c9803d07f91e4e04a87ab0f26209c1fe50698b26181a833c09720cb14ec831c7ad20c321cc429505f8f2a1f9a82ec5ed0899416e28d8692a0b311b42378282a0af17b430f47e1911a1f8282ac265014140d681a87e0891f11bc24750538a3e1132828c5eb04be08c2827c89310f141363278606a0970b8c3fa904991361ff2823c21d010d41163ef888b0f4d410e229904188da123a81fc7a7207b222c3d9503b824a0bfa81cc88b0f9d40de3e89035911a1ed2819c86b10b61eba24ac46f015d124e249843109290b8616f82e1079140c624b84d8a05f1b0c10082fea05b0eec373833aa05711d40595029839e078401a502787460f322d9c2090b6540968128c4d0b9a2dca812c5b50b762dd2811c5b50b7230c2810c2010b5930de35d86bd186d407e1818343078d40760e581d90069) (ReplayFast.packedGroup 6 0x1824435885b0f5e117404790d921aa38948558097216a059401f815f1c7a38246fa90db817e1c9a86ac08f21a943661b990d7807242aa1b9c4631d4a3e9c1e2808f1f4e0a1422e90cf111a1fb414e829f04b208340598023002e009402e8e41007202543d7885b10260dcc0af817102ca3fac3938f4286e70dcc163825703d1433e047845d219e435602e80aca0cf10940b89066a1a73eac39b8fa8a1a3109c7f88fa504921822867c7a910ce109c3048e41219b00e404a50ab884e42da851c4350862422636286c10ad5421e178868f0b59369604987a70f52222c44687cf0f42051c004807094f706140e1497182c225c223eca7b2146117c23e8461084e10d42189089210e15f47fc8ffb1b4e3fd46d281a30ae215b485a873f09be43347d55087a11229ec851845f08fa11ec2308427086a10e421890871f763ee47de8fbf034615c42b6873f09be02b46b68d6f002e0094028805d00ca38b417f813921563d9c1f181c0a15700e412580950f5e1ea442d888d10d61e84304860700e21bcc2c6820d21563e5a843d08914f6428c22f847d08c2109c21a843108aa3fa47f58fed1b1e36341228fef034615c42b6873f09be421c7d190cda172019417f813907b60702864c03900e142ae16781eea13b09641195087886a10e4379860910d6216c3d7809702be05940b58f3f210e3be2844ca7b08c63a4475484550afa3a8253dd0a308fa118c21390ab213a115453d908921923a9485a8ea0a193115453d908908c210d421890c9218e3fb2864c47d08c2109c21a8431034615c439b90b51fed42262308463086a10c47d490c71d1929ee23e847b08c2118c21390c9086a10e42188a7b211243340af816d02ce068c2b887371dfe421c7a250cd886a10c404b90c7048a3fda844c43508723a9484490cb848a025a53dc7af10b621ac21a843114f63fdc75383e1034615b412286070b1a10cc21c8431015a070400b84ed09d2102a53dc43508621cdc2b88a7b03463a9253dc245086a10c439b856b0f5e216c43586090dde14bc1f0878509d6139c53d50c988aa1184231843508623fb48638ea0a13b427485547d390e61f4a863c1a3218b1cdc2b850c380920222380c7010e1a1a4a85dc2790c912606432886b1116216c3e787af130142de8568094a157428c22f847d08f611842318427084a42ac85d90b6a18304b485fc4c901d542ee02884551b2a3fc47518ff31fd2364c02e806500c6091485d90b51c7e42cc04b8fa500721ea444687a100e208341088f7904e642f612782a8a16f11547f88ea31fd2091485d90b5216e3e9285ac6f7216942ee0af816d02ce3bec7a0812d099202fc02680eaa16f025c3d3888b0f9e42e40c58197009e3d0485b8146a17310e421880aca16f02d405b8efb025a13240c080eaa16b09340b886092066025a859c3d707ce0bfa858c2c5058600d2857c093215b40cc30450778072084483b50ab88be3ee2854c20d053d429e367878aa147428c22c84571f6e15f47df50a388ae117c8518fb88fe3216c3f850a388ae427623184350862427439b857103463a4284ec4611f79258e0208962a09706740d082fe9d8b00fc04c8c6ba066181a4e9c85b10d515ce027840a8adf15cc21e856e91b31b041dd88d88e8b1b043a249c38092107420549bd8642088a071c2bf01c60c5c16d433785820cda4dbc06f0f671ecc445879e936304b40e14839907210ba4d5c8251079269e020899d812a265e24189958f622054422433787720cda4c9c3b507d5264616a80e8931f1eac4c6c0710f4721fc3d1498b911a219a43bc74b10ed0cc615c813f0661237e15c83309133226c44c43c791be0f1a4c3c50d031e051a4c2c95d012926060498003028d25fe3da8825911a20924bac86907f925c605b809312db051c4b4d0390f4d258e04983fb12bb1ec440a882c92b706142a64959a07e027a40fc81f1042225a4abc1310109201644d880492a71aac0f84951877a09e24a5c1671d8d252610085ae875300a400c83a892830ec44a0494384aa187a43bc0fb10ee24143ce494183fa0a9413c487790ee03ea49ec137010921de18d88cd10ee24ee35f90a890ef21dc4684937826e06f2499c41f044524c625a8692925707f413c49298052006447049098a0213e409884d4920f060c2a449058d7e0c848544903877e190a3cec903133a1e744e1490392d2240c3b6895c92071dbc3b8899c92030bd417382228da31afc19086d091cb1afc36848e1825a03a243bc76d1181212e07385488ff721dc425479b8f361fea46dc6c10db61d02423c893108d221615f838506261abc16d481b8bae206a440c6c3120521de44d88809037176c4bc47fd86260faa3fcc81b0fef221c44247cb8d561c8207dc0fb11821db446647c9857e0c4c16d479d8ee2258a3cccec502ce3b92350c6af0e41125e3cd881e875304b40754301826e020a166c7c9023903ee46880fb023624cc35f82cd0da20c743cc8930859b1a8c49d8767126d07e635f86a512060ba4368411b8d7e1aa418c86d081f71afc0158019058e03ec48286d081f7229c18282c706021af435f802900320b94173831d0d9a0c8c47284f101de046c0fc895912ba236c35080d301f6125c4a083a912e20b3436d87450aa640c4425879d09af1f1408c42cd92b21a844ae8449087202442a3896d0a5e)) (q (ReplayFast.packedGroup 6 0x1d0219fc2c1067d0cf6160833c8e931b043a447438d821d0a0abc09102ad12961f884a4880f0fbc20347478d821d1a064c2c501910b6e15f82da8b5f1b0c2d745b38d8616ca2d5c6c30b55408636190208b5b1b0c2d645b18d8616c22c5c3f30b1510161f78404881b0fbc206440b87de102a204c3ef081102c604780b0815b023c0564495811e1252271c6c509c513361f784cc815f11d405746858d0a421a07dc74b01f530de35b8c3690e7129c2a4485990e621624b6c161016e25b404c518985fe04ac16980e8a30f20943d044cd809e115426685a30819453628b914ca2cb0fb48b25185825201148c1c21d0105260622a8980a1b7023c86d5181886210f42a4517f811e065c39381bf0046030c1e983e3015645f613582fe90eb216c43a517b88aa0fbc260840ca2f316348bbc5e5048a3b128bac72b0c6545ce23a917184e6190a8b7c137038545b6024845507de130420e8406a2d7103c8a95155825245528b4c3e322b1459e02581eca2cb091488c51638f421ed4037809f22c304448afc18b0375456602f9158a2bb091404a515b87a609c4158515980c20bfa8aad15501d5455e1228098a2ab008c041486987fa21a43035153826e08740455151811a12123d2c8150f49023641e87a90125022e04580170119413e1f784550982013c20347e58dee14ea1b7c2e30ce6413c3ff41f383e60a441b741f3884a1f920f5c1f3003a07aa057c08f00ca09d4057514f8d561c928a6c5150d25452e82f87d490070b8c4108802a1ef1e1c87b87888fa322343e8514988c23fda8a3c3ef089e101a89bc08f0a3e06ac89b5145842201d28a1c7a10f5322343d4514187e2113289fc23d146d44f61f7804f08113e7e7cc86f11f3d40b6160902c90a7214c4398828a277144c2a451398636070a19cc2c10a460ce289bc157004602b27a8c16502e23d4286dc19721b544d63728744a2671bdc3044da58072084404a9073053d2df601c8da496f32de45b3875716f944c61df827aa25f10d4248512d81de0622895c451092144a602e80450105449e39c82770c890cee16083b90675449634385f50b5e1922891ca7914e21d5c53a512185820cea88fc4c50a8d447609b81c0a23704b40dd510b827207023f9c8150fe543b60b88ffea19f126c349487990f219ca1b7c42506dd203e0a5800f0469108e01281ec86e700940f4436f86de052481c880e80ef0dcc8678fa700ee108c7d1845d0922092c2278f970926103c020809512ba442a211c077219e3e9c22e84232206103c12590ed223301042c98792a217108c88c50d38a721e1623d883c80ef433c7d0846108be3e947d3837300ee3e8c37890d31f56118c746808f1f5235546ac845d03461e12433c867111a20f286cc4a70a9d01de8678fa108be3e9428984631d1a023c2308fa921b235546ac8fa706e61bbc22e841b00ee3e5a20dc455221501de22e845f1f4a118c74681a321aa389401c841a80eb01dc0008074a2330fec2978a9aa22f113c2484975a0d2164c4ba510b87de151c26684bb2215444e889911581b21f0643f87c0a2271eac04b47cf8f9e222c411484d910e2132888c1fd04f5443e1608338a21b144c2a6510b889a44262fa85f30d25438e20b90ea8fcb438c19487e50fa6052220dc42708360252883c3ef0092107420450d183de0b4c17f486b90d63f942328fe090d7118422f8ff288371ebc42d886b20d10dce1b990d1219e3a347d3841b1f41441611f86088837119c7d284691f5235546ac845d084e092c30490ab21ae21ac01b8041007e389442d8f971dc61ebc1f7841b089e101c20484bf09a6166c26780970d263e8c0b3851d0bea3c9c048844ca20711442465101822203aa87fc73f0ae143f60238135043e023287dc7370c8943e612b8adea1ef1a8c392508b88aa422a87ac6e1067143ce1f98692a1e3044403650ef84ba0a72876c4191f2d43a62bc853aa1cf133c07550e3884e438a872c2d301dd437e85981c0a1a30dcc8678fa71f42092c86b90ab1c4a00dc020803f00ba3e5c771841b12ad433e123828520db095c51b485184223902408c87310211ec640a87b086e7109c23190d906e621447528e8d0c1221ac42d87af08c6117c751819b1cee419e0b28096930313042a4485186e6062c22f84250346065c7d290d110a23d023efc7df11161faa428c165130111ee446885086e7118c23090d908be11741b9847b1d4e3a947518ea91d1a43747508427216911ee23090d906e6117c22e808f08f63e947d58fa91ab2355486990dd0f0911ee047846121b20dcc22f845d21aa11ec71f8e431906321472290df0e6e1e162b8856f0a3a02b4058806500c609dc859878488f7023c86c845f08ba419c23d90d110ce22343f680b104b241b2833c46108be43641b990e90e462ac223dc46108be43641b990e908f51f9e1948a6a8f0b1b140e084ef02721e1417f867d0e4911ee047846108ba433c873888d0e6e1e842b8851f21ae3fac7a1803920ce025423d87af10b61f9c87280b300a243ae1088070a1d3117487390e921ba435c7f850e9a1ae3fe2873d0d71fed4396213825921c70ca411950e18a2615c286fce3f1c86391486ec5132189436611d823f1f4d0dce21383730c1221ac42d87af08c6436474690ab012e42d40b2803f02be3a8473b8e690122436a86cc42706e6) (q (ReplayFast.packedGroup 6 0x160c34952cf8bca08fc8e78606a20300f41fd806f094e4402966c11b09f94b2e13280a2a593097411752c78bca08fc11852c58bca08c2946c15b251a055a82ac46920a94b0e37383bb0e854b061dc815aa447010c911459d8b2e167434952bfa0c210ba826c5e320994af623287bea0e31794838517d815a45f483d52bb894a1a4a95cc31705b54ade93a8098a56b12f4939517d877a45f2959c44d02b61ba488752b18a26151a957c7a10f524672956c2450f620252955c51308994aa63d5882720d54a9e0ea8034a54b14340a350e582664392945c47501592126031806505fd20c622b928a8a23013c21a85230a4246b4206450f8a1e1444259884910614a8e22b91d8a5431324203529fa35a421a94ec02503dd4a6e2f28245046a411404b52998316027a87fc13121fd427e022909ea52f05f487f52959672175c5cf5293817e0114262813101d54a4626d84a4a51f027c81f809289a3116438a84d10a9d414e2f6809120a54a361dc885ea5171684919436f80a601ba197d27501250cae195832f06dd4a264ae91a8a50f1f0c3d65285831e224a941c02524d94a06233818f014549fe07486b501d549f60d1847321a949ee23a80af209643528ccc475233149e609b9182a4ef025493ac95d07f949ce2f892718bde1a4a937c0b702c2261a936c1e903da167c16d526b8e1e1882934c1370386499e1e983e322b2460a932c0250105498e11e85eb219a1ec441c526187de115c226525f8bd6200292ec8810c85496e02580eaa4b3119c8855257841a01c285fc04d217d459e22b9166a4ab13d40e1525381821292928c02f03d944662349118a2cf168489e40f3a2ce0b6a076c0f3003603b2927d0cd249b450c864524b8f6a49263d49247847a0252922c139038548e622c859f0b3248e2921c7030d2549060cb80b2a47f148434951418e2a1c0c8a691410d2548f60cb91c0a477012c0f6802f01d548e68a6854d0a921c0c4985237876e217a91ac167029148ce2f682510c3d48c60b684af12c5430602690c0a45f013c2d0917aa45b107404242198432020a915c45924531c3c30d501f8f5e1e9c82f903d203d489e00580a0a44b41148285223895e0fea910c25122b5487e3d48096a43b1bbc30d521b8f4e026290cc04f0b42103290bc039224a40fc04c52158f161e2436d8748a4270eec3738748a423216c3e3520f84be195483b520d8ef21c82892c4692249482e218843f0c3d482682580ad0162018c13782fea40f02b403182fea40b132420651c988d24722901c7d3085d461e108841500e2461c1fd5201808e01748ffc21d060147f62398570a3f717c42f791f9896e131c34951918a12052a8adc047043a0ab48ad82b304da464481dc135207547de41691f58f62024a8f9c40f07f947c60e38282a3b3012426491d8a3df1ab439051ed893e03228f5c7370ad547a605b8163028d0cee375833aa3cf0bfc8f2c105021200d28f1d03d013d47860cc815b23bf217c2a651dd8dde182a8edc0230109414e2389052a3b3107420351d7888e221a8eac5e51001474e0e0811101ad474609b808aa39f1efc43251cda2b2020a8e5c7e9107147260299054a38f0fa40dc51c587d207028e1c5cb0b9a01c28e0c175233d46fe3d38096a37b09bc88751bb8a0e20e28dcc259016546de2848148a36b12fc34951b387d20ac28d8c16d007e02628d7c17521fd46b62cd85a30d2546ae28f8886a11b42341e451a9895e10028d3c11500d946260259188a34740e428491a3028d469681c85090296468e00887bea307011c8c151a1864e08d28cfc0bf02ad45a61e99168a33b00e4049519b88aa0134267840ca33309cc83d51978bca1efa8cac50d1125464e029809ea32345a4041518f849643328c6c12102560bfa89bc27308ea02c2893c3e9037d4496029911984d20282885c053014143fe05f80eaa1eb025400080a0a1bb1b9c1dd910ea1b7063c4c38009013d431e01780e8a18b178c13286328443144c23885708433086411082fea0630f8c885502380a61e9c81e80a0a03f0284005823092db014c44fc25d0141226e33f91248f2701043c94893807e25b2448c3ed223122362368490911711d4893488788e2431243fc475218d1af623890fe87f70fb41fd43ff87da0ffa200c3ed08010fe61f683f887fb0fb41fe44d98d7a136243ec6bd20611b2635b86c88e5f1ae4397472d8d721cb243dc5b720450b2615b82c890f30e7c80f486f82ea436a42fc2c121e920862399136902b11c486e480d904220323e6c8210f990b8e44382e28fd320543f447d7902a1f5a3dec8150f7920064468800802b223400a484990be21223ecc85f0fb1216e449887890af224c44848079126201a05dc89b017520de42d889e9027216c409479190fe1e423dfc88b0f7d1e36445878c906b222c43748339116215a339c87d0ce520c643d8672885f20d4217482f906610ba400c831085d1ffe41b842e8f7f20bc21742e390020b8a3c7c7ff05c502ee3df80ba802b1e3c00a47918f2200523c6c78d0029462e1f684150b2600f44345087809210224e1c3ef13852526361894884ff1b0413f457387de15ca393c0910e4d41e63619078a0fb1b0c83e4159812205620aac09102a9056e048815a82bb02440ae506b882a41aa055c08f015540ae047902a8167023c05947418d82) (ReplayFast.packedGroup 6 0x3c9af542f8a0e1f92986d03920de0524117818b261950b601e841307f550ae02083faa85313042025427a0960702a12c6ef0c09508e1258094a843057c43951f5815a070403180652165215629d91f510a9507e21a848ca83b1c4430e43d987b2086c159537ba6f6025a97ec51310fb116497e42df8cda41da08fc0fd10f9045e08f82df022d0c1e18386c8a62f00e498b541b85f6088aa0cd0db0f4d505e1948b8aa82b144c4c054138826014c23187a70f5640f43d180a1013e01c49e780f7075607dca08c30f2091503e0b290daa62f014c231931700dd5036098850290832104241408d82c202324cbc9970125502e3348488a81327c44f685d113b5501e2098482a80b005c94e540388d61232a00c4610cb612129ffc45508194ff602580ef27f700bc0f753f9868a29324eac9d513be034c4f353f788c6120a9fac18f23254fce0b58092880b115420253f193ca279c1fb89eca7df16dc54153ed94fe2a341fb8a98a7d711bc05653e9830e03b29f3c6990d914f961e08746a7c746b49d353df94aa29cc1a18a66a74f013c2064ad986ba0d8c1a88bc695ab4f7c1a68ad506862b621a6d3df068e0d345c04b5da74e2d742de8b58a7c3094499c53dd80a6478c03853b9816e00fc9dc814a97230afc5c893dd17120d5456a53df95ae2dfc1ac8b8aa7bb2e441a7834d15c52e4616082bf17222dfc1b38ad6a7b738a40b28e10a7b306141cb53d7a7ae2e645c4834317214f5e9eb8b8b069e2e029ebc34906b62dfa9eac101035d040e08180ff00694f4e0c184cf009a03c29e8c3fd1356120a9e7c413007a01ba9e6c04101294f2e23180a0a793118c4dbc053136e02829e3c411082e31f29e2ca190bae2a929d8d3af276238ba9e1c18527831c4c2a550dba07240f423390daa77f164c20883fca77b378471992851be50cbe020832ea777041c01a53b98fa61eb404c53b780a602729dac89910b94ece14681f707994ec620a8fb4a75f104420b8e2ca75b118c242538f935612129c5d38f27154eae22384350c351e6e3cd8896963b171458e53a9900a223a9d3c5d70b8230b29d2c5bf0baa17645b953a3808226141fd53a188c639fa9cfc447087a4e7636186c10c7d4e6e0298070a733012c0745397817a03a29cac66120ed4e4e1f6816b12c5461e02091868f270fb43c9539191223c628c5c4132315261e9409037130d4b6602580ed01d60afc96c538fa71e4e442ec85cb16dd4e469c78b750ba631229c7c5d50bb6173c5b6538da2b202229c5d38b271a308c2e88c30a71b17342eb8c24a7172d6c5ae85c916ad4e263d38094a70f178c23087bea70b199c243495980a625629c1c4890c0e103c2c6840aa703092c3278608a6ff1ea49ac537d82da4d749bdd0630a714de6283845f100145be1f4916e8aa31eac41383fb094e152e2a584350aa14d863d4903d26c2024a9bbc72b0ac94dd61ee82aea6e705e439353718a3e066c2b651e98a1247a29b7c7d710a94db609583e303854dae1fd936990a614e29b3c19701594d964ca8486a3c347840ab42d1825e0b4407453638f5e1eec04a93618002027a9afc5e504694d7601f816d01254d6e4d583faa6b3059c9abc04101254d5623a907a8c4b046c0f4461d8c3a10dc312411d823a16043e6c7cd10c14d4e28f8158840700d4858820305fd4d4636e86df08994d3e00b802503e14d3613b934b834202c29a4c25f04654d1e1f7845508994d1634e85350df54d0e1d283c8a6830e8c1e4533f871a038a99ed33d16ba2d642db8b56a67b4cf42e885c518414cf661685bb18491fe63fc83c8a31741ac8c58827084e20fc242533b88c6121442280a0a67317b431053378db61d1299ac453091543a628390e8a5bb063c28692dd013d4cce289933188e21132997c4610ca61212996c57709014cae1e08748a65315f432b8480a64f014405653258dde151a991c5ed0c354b06960919ea643068c0e0517f82f245fa98fc4470c3d4c760bc85190a914c6e2238548a63312d42619272a36b134c8da5317a602120a093c139024e0bfa8f5c47123d5478e8f1879ea3431f843d485e5048a200404a8505000a46840ad41438fc21ea42f282451002025c04a8143000a08d298ac1750336467a989c197037549c6312861f0dba49c2988c7910f554c3e23981a301594c3612c80b0a6170fa40e15309a07e4492983c3e905654c168f1883a908b1ef4422530384520282980c7a510894bfe0c59136a5d31cdc2b751518842013c210915125d2132420685a11f4d4bf63878546a5f71684128840d23f6187a97cc5a10c3d45469748421081e3e847d38f631dc600fc2d0923322f63ea47d184610ca605b48a852eda5da466297bc4730ad94bb603292eca5d310842078fa125d21324206858d048a197c71285e525eb00e430392f3a0660252978c99501294bae2848800a5d33e8432f824525d64ba422f84611f523d8c7468fa525df068c89b51fd834647f2976d13704e6412c1f1821b05514bae7d084630cbe4ba6242883d0f5243346f892e7807e025290fc485243e20f23f5d03d0fd521a61f685930cc221a2972c02301114b8e3da92e1904a0fea96fc5ed0c894b763de8838a5b7087c10b901d25b302f417f432b8656052a96bc6e1224144a60989128a0e308fc83852d58f4a01c20d6c1ad01594b4e01180eea5a3)))) (q (q (ReplayFast.packedGroup 6 0x20be16a8d0285a3543466e882f05a2323ca9084a71ab6364602889569ab701041f682bd05761e34411841107f520be1688d5b12d25434633882f18d9356e231804107da0af415d80530f1a4c44411883b285a14c4a03482f85a201041f682bd0576321c3c6882f2711321e0298c80905f118c1f682bd05761e443db80a1013e062c8e08505045220ba168c9692a1a323c02083ed057a0aec6708d13017e36440af81711ab65404a828daf08ce141c1688c8700a61e343c887a70f6e20bc981809485a3317c15a804505a13646a868ce1191e0fb4988805100a6255c643496982ce4d644b49190991f548c647817102ce05b40af840f27ee3644a1584a719ba343402290fe9b23103c413883f29ca337468680bf1aa654046c853f7aa46323c0b8816702da057c6708d132a26356a647c17102ce05b40af840f00820fb415e82bb191e1e343cf8823107650ac29893f719c2344c64380bf2203012c8804c8f881e014c6438c6718da31dc98a8c8f025a539441e88252856129ca92c2d501d9548e20783ed2a464c449ab950d00a61e9c3d48c8718ce40e441e94e52322323c98a8c6caa47103c1f6896326ae543425387a7207246446868cdd2a43011409491aea3230af415c9190a6230af415d804126224d5a481c9030c7d52e602394b885a304a416891590109160e2c19020aa3f0af415b803f02da0362a8ec419209d546e207904eaa3304dc53d508b88aa133c84595178a2a145c9f1550d80820af415b935d095e5432a29c04b28a54a26020928926b94e3e32f938eaa2b15f42435513817e0b54a88c129273153ce23194f2aa1f417c964c23d259154360b69115a22a1eaaa10d42b28424d5aa85c3ed12c54a8602692a0a95f417ca57550985720adc0b886f706e14b2615c82bb2591541e228848eaa0b05dc199819902a9540e1bc837f037154060cd851f02ee055aa7fc50726f953f629687bea08f011c82354fb88d6440aa7cc95d236153de33693aca9eb0104923493d80ba24f2a79c65f090953c68ea883ca9df096488554ed88a61242a75c05322c553a606e8034a9cf470c24250eb8f561e8c87554e588be15dc24154e3807a504c04a54e182fa4402a6fc41529bb092c44850f387e243caa6dc03d048a4aa404a506b882a084496a906aa9b311843268484a9af450ca1151bd8a4602c48de94c6a40b013490253158a3e4c52a6ac51902f22602a69d03d113d534620c9166908314e422f90611081486622b92188677208c4168827207a1e9441f80a100e20a3c242415382a60cea08cd2230231533e233809ea5ab4b5441654cd88d61242a65c507257925d61f68974a993178c325860686fb0df491b464788e216aa320c647087e1902a17c577270e213ca1754c7817e0552a62c16d02d6389aa61c4df0ad918f63a388d9076a0e5a31bc6370c7a113237dc6d70df553062ae811ea97f1ad407392b8a97b0de484954bb8fee1b2284cd099111d4d0608581ae859b03dc18582cd268152be3d78094903f0cfc1db82aa87930c3434b83490dae0f2440f86f88d370614a5743078d360c1aa5cc21d03d952de36b88de92b30efc3a348dd8daa1cba40cc8190591220e1db864490af25648ce472d91321cb240cc8dd10320f22119d06f207208cc117842d001e052a171c857110507d60fa82e2a96b0efc99b54b3881e4e8aa26c509289a25a404b54b18a9e16342538400a95f1c4c2a650e7803200a487352af8072014c9578070a95b163419754ab80b2016c17154a98cda1212a53c0b701b103e618c82da817303e405c54a582ca0ca4408c09906e220443d640b981ee02e4212809ea9474c248ce54a18f4601b2a4fc71b0c41527600680a0a93705b48bb54998bca42baa4bc8c3118200d24c9c31d0efa264a839c29d20e602624abc04512ad525639d81a50ae1524e35286d0a8af173c54e514b8a120ca4a2b914b2691524602382cf043e07a2a47c29b06120a727cdc2471f3552361238171012d522e924883ca8cb118c029821128c9522638c8692a90f144c235857092db4d743d3903d08ce25b2a42c19702ee0554058833304f502e605c80f7028d4fd623393f4a90709743f5c89f0fd60a6aa40c69322120fcc999547f882e1212a3ec06504f54d262f59348a8f73f3477891e91e6d51e612e829aa8ef1424a2b47858f0a14eaa08d10b03ee014c04f803900de03dc1d59410a3c7478c037547584de049aa39c0530072121441e883b107e1ea481e87a3233a027c037815f28e3062c08881bca8df09047cd4bf98ebe2fe2211c017084518ce3af8632a8db2a742ed8a16a8d7160c2d55469882e519e2318053090a4c040385465882e518e24293012191518602e8494a8bf40f4892545d84ca41d404b545b8f524d7253dc3dd14f510ae21480110856515c19487d528b3417c11a5457865205a40a55455818606540ab545385aa07a2a28c18107c20e6aa27c217038e07a2a26c167028d512e8318096a893087415954478b3e1664349544588e602b2a21d36526b951062bb845f090d50fe230845f1fa94c7e21a931ea87b0124205543b8dee178c857543988c2488c4d59328a86f0e2439154358cda1222a19c4530e360614311854d0b3e16648a6513d889e44f2a18c4610909227644e872ea71f10449c793be8fff17941218329085e1ffc3e9905f0296) (ReplayFast.packedGroup 6 0x1041f6823d248e33ec3d787a70bd6417c3c68cf5045e440602882592055332e665950d1a8542e60c0804b05aa07c4017812d273134ae67f89691a8533ee15c82bb008208f4880924699a310d422386229023029c98f861d0dde33ec85c8d2b12d2543488a881119a248f4681481185720adc0208810a22b33fc91e8cca9023091c0b88810a173029c15c82bb0082116430f85e1222a373e11e82411a5d34ae15c82b7008235746a18247012a1ebc409837102d60594674923d1a3533ee30e931f0e3633ec6d489692a1a513a67dc61d0e224c7c0538dcf12d2543467d8d2b240e33fa67dc711056e05dc0cb923d02b2332c67d837b0cde42e26e7c61d0e221c6c6a18dcf240f19bc11e82b9056e2e1c1bd8b8ea17308f45c34c63a0c243a2536c0410bc20904a578d9094cb129c096925a814f08640538caa94b34d940494a5588e6068c0584a53803e00cc0f447e3859e07aa084c431087e188a053c2b52a1e029c52982ad055e0c6c0848431087e482c31081df0fc60ebc42f47e385720adc5254109857a0ad415d804107da02c483d83b30212014403282ff0f221f8c6314a53814e0ad4a87825904d609bc532907914a60acc1f483e314aa29b452c4d67811e0bfc0548063017a10ec01a4a6d8d821d1c23980a894ab217c52a4a59857229b46b34a53856a543c12c8a6520f209bc0538a5294ab42e48874a5385720adc6b381df14962954529910f0c521b9c52c4a6584de09ac05382b52a1e1874905920705660f8c53252078c3a482c15a950f04d609bc10d82b514cb2994a528681209542e633f86e920960bfc3108063217131761c980ff82ee0cfa054d04b240d029e9ba8d37056a4ecc135826f011e0ae415b81df043622c452580a7294a3174218843f01520bfc310902901fe540a053c26f04d6023c0539508a76718749dc93b3055e09ac137821b2416544ca52c2b5294a02b2a89c2b518ba412a631c2b518c6412a532c2b904d609bc2d6885f14ce298c2da8a64aa1f09cc23a85ed22e6466432282ad055e02c408483c1063640baa52c0632949542615b81df043622c4a84810520514ece15c82b7276533d66e5950d19e9542615a94a598ba0bfa8adc6c502160bfa3f1c7e322b6316aa4fc4590e360614886517588ca45d2536ca6714da18a453254658ca251663958ab29acf0ae415d80411ace090404a9045045d513e689923d19c151360b8832ea8770ff44d594e4a7ef0b540f553b985720adc15993b386f20e1452553a5848252929c4c24d28750c2618493b2a5bb119c96e463d91b618f287ac46321e9452e11d914a95b3059ca2643c98eca0f221a6cad906994a162869284a6ef05849dc532988c24ca2862c64f21894d3633694648857004c215533f80864fca833c24d20cd2d769d28b5ca4630fb491840bb857a02ea8d4c04323514c0e023944ea52311d49a651ab8a364a4286cc19b2355321e357933e905710fc310423788a611646d442199056321c15c82bb04a6086422c871b2606178422385ed1b3e18742c6823700821f8c82f88270f5e10049ab815f21b14c0e64392c98e3611641298620843308646c54c57856a315ca2352938b1a0b428c8cab714f21d9455c50ffa1fe12126d7c459293d34de1ee82b2990f321c415c82b1a6d03ce07981ea990f36bc6a9804107da0af415d8241012a1e9c643878c9b5f09446d7515b8bd6364288cd169038536be6d78d52a22b0254880d045046936be02082b505720aec62e8241012a1ebc82f822f04d236ba87fc9ab07f9411e3d785eb28b136be8ad8d9e9b230ae415d8241046934360be9292991f11aca764c81847216343114c778a3205e42a64c6782f21464439494380820af415b911526ad20ae020950f0f5e491a168c41107fa26ac997421984320b4441487c318ce337210cc2d1104640e44a18d0d05a220ac82f92c9017e31dc02282d1105a1ec49ab817102be0fb402082bd0576208c3c68051056a34dc62e8d5302520f74a828219032a06e2417c411265d0b4663b882f1902107c02083ed057a0aec6c887910f6e0b4488c8d9e905f20bc640d50d19b908de1348236905f360c63b813112d231dc02282d11b3e0104329841107f64eb4253883d0f524d5c0af817101d603b405f882e98ef0b446cf804107da0af415d8c8100a61e443db912498cf12bca8f49918af24dda4a1c16723210b461f689912622014c64082d1083e0b44a8683ed13224c44028935718ce0cbc3d7881318ee255c4a18cd098cf26449ab87af10260fb4988805300a25434168840f18ce320463bcc77048e54244ab904319dd31de8238957199531b60ba8199298e0ebc0de4c67881e26441f6931100a625a4a868daf18da31dc633817b191d36be4c883ed262201444b4950d05a2103c15b8957198e33440bb8943026e277c4f681df01152646a86815f02e22644207841519ba323e64789571901356e1ed81c2991f01041f682bd0576008c00b80510f1a208c6478401094e03ac0948c80991f01041f682bd057601443c687a7012a08e42c68c8f18ee0b549a74c8f804625a415a806100be31746868d532a0a46224c8d50d132233724a1c58d0b2633bc2f68453128526460b8815f12d2264402083ed057a0aec6408d0d00a602fc3c6879f104644024c8c0451a1a354c05f812913210b464b482d11a19)) (q (ReplayFast.packedGroup 6 0x54e61d883eaaa6f1afc2805535876209eaa99c1a1033a2cfaa65c5e3299554c6377854aaa5f00bc9cc552d876a1d1a9fec06f00e2044410693fcaa4712e4a91523f898a48faa95c3711db5520637f870b2901462e32f918aaa5300f49c746e98dd20cf2a93c54709ce1e02a91c0c12355547e0e4858aa20b1794882551389b647aaa87c04310d10fe62c683f8aa1b097c11d829caa130b4c9fe5503904a50b2978c21114154a9e59f92f0825f04bc95354f98a124e1a8efd1df090152be4e9860ca9532194002906f258d50be283942ea94b1f849625485818600d2a27c2bf058607baa26c45f1ef14fa6021938ea773164c30653698e6e1e229b2c5d1155d4d5655793278b8a2aaa978c08320764af615f82c30cfa1a3c2d281ee8247011409180bd01d52cfe10f821705fd05ee0bd815a85130a4c1448b3ea573040417f52a785a64e6292dc123017a043a3ffc50902d21ffa92bc3b704f5494601781e8a47f0b549f4521d88223622904c24922651e4623981ab0f2205728f9c9d320e1477e9c3883aa37302fc0bd9398a2fb14640ac4719a22a152438c914ca22b15342a584c32299444e047805d008e42c2823c26f01620ecc1574f5583ce4a9a6f6c01b24a1373e15f82c303e1372e028925708452a8e5518aa50b7a2a9a6d4c04102ce14ec6c5d063013106b603181ac8a7714240b3853a9acf39142bd8e3e8aeb1b0436281a30ae9350e16a8d429abb09047154d43830234fa45dc421117534fe1ee839a9a5f10d422386209a57482417d8d2580ca45f268dc19702b1340e681816502e23d52681cf2d02ce3eba67fc4af26d2488a67dc16502d637b2393c1970a3205e439381590046332c8ef4cf5813225741fd4ce98082059419490470131332e13781a10155331e28485071c1d1f3e91187cf23d13306230845f202532de2308e42996715dc2be8e5c994b117c71f4ca384e6295494885ed08ea1914a8782af0d160fa43a24c9d84a6496a633d4f9244531660208c57a5e212125a2c4590c36111c2a3482b886220aa536c4610ca612024b4c50d0f7d250e088820d00e921ce20a8e3a8a7f105472443718a0e17ac95e436d84361f8a15ec5090a0e3d2215dc53b0a7e10941fb8482845f0afc160839884330b14160815a829b118477f40a78432053462c8ca510e632cc22982bd014e08e415c82bb056e010404a8a6d0f5e417c409822f06da0dc41b586ef051a0a4430d81e503b62d121b6c45302be05c40b28cb7193a0db46d4487398ce0af610c814d014e0944651414d92d231640a68459014e08e415e82b9008202543d787a720be40e44398c671f42315c68981651285319e0538239008202543d4883d19f6109c62fc4112951316e2bd848290e7053462c8c6710e5316612a80a6829b05344b4c0a704720af415c82bb00820fb404a87af0f4e417c3c6805126ca12520a6cc5900820fb415d82bd014e08e404a87a70f1a01443d7905f057205344b48c5b20a208bc692825926a9053602083ed05760af40538239012a1e9c3c6805120721ebc82f82b919f64144117842d1b960964815818b032e053468d4c59814e08e415c82b7008202543d7905f102631646338d431a7e34ac6658d2f02e2317c91e8cff06e210d490e4c6784a2029a62dc04107da0aec15e80950f4e1e3402887af20be0ae40cb93650155316602083ed05760af40538239012a1e9c3c680510f5e417c15c82531a56332c0cb923d045e10f48dc436d85720adc377870f06da0f1466040a78432029c6554c57857a0adc020886f19c2319c0b59112902305e40cb87270f23008c0564237843e020a053c23708de44ac62b823708a611bc0538c59102216343c88cc718b625a40b88d0298b735740b28d1a8f230af415a82bb00820fb40cb80ad004601443c893110f56057c04a815702aa091c29086eb18b6511a408c0a7046e11bc62b8c5908a6204430f4c5987da34bc6a18d2b02e2065c993931098af08dc229846f057a0ae415d804107da316438d81852206152c2a6840f094e127422385050a32145c1fd8623104640e43c68051015a062c0a68c5698b308dc2298d8b0b1a3164663c32f081e123a62cc0a7046e11bc62c8cf5056e331c16a823d144d331e6638ce899eb362c2c6823708de029c15e82bb00820fb40cb8cf5015a02fc02880650f1a521441191f3208533a668d816119d1316615a8c591a56332c0bb8197017e02b4a828017004a01946b3918d07b606e26d4c5190a99360e05f817b00960b5407848118bc233ea11bcd83046e373c4084d918d6604b495c4c5f8b1a34bc4398d430822513211bc8110b1a029c15a80411b2234fc62f859f0b3248fc11b8da90e3606148a691150a9d48fe62f82b512d254346898ce1247a42e6291923e92af01744ab4d91882220442c690b9008236441fe50b9a772061438d8459217236ba9dcc0a718b2204415a8d2b199648f429193b38a42511a6e7c58d014e104402083fd105a1ec46e75115894e10046c8c95d248d33fe2f08d9090e7116415e82b9008234bc4398cff02ca024c3d787a720be40e44a1c14b085a3642439c13d02f2146488a816b10e6250a6e7cdcf01294d9612c822ea4b7116438d8185240f188c85cc4470a9926ae1fd8489935612226c5d0b919ea362c663c9692a1a331a67ac0a71996065c15e82b90576) (q (ReplayFast.packedGroup 6 0x2d12b17c2411f5558b6155830f85d20c3aa77d03d29dd587e22c861d1a5e587c2a64cf184823e82677ccef1e0e33c4a714ee79dce48c40b58fac9dcf3b9c0b88f0eac5737f49188e52844b09047144015844a0052b14d1652c4f0904773561580a6208c416903d0f4a5852b12c0d107f5588e20f8492ac43059c86d43ab86525682187c2e7050507de18780532216027c0fb83aaab6f02fc0ba815a996732cc728857b1cad56862128427101d499e17e8282a46b1314adb51558a26241a6c5c04102e2362c75f504983020f740e14ebf8dea43a2658ccad19621a4a423c70f0f0d1f1e129941c8f8b111c2a7450f88c23afa259c12924cd12661d782b0865b17acad042cb808a455205dc4990f8a1f1c3fa80bb0596211c0c6850f065a48d425943ab81ee0eac8244bf198321da45f8561f82be52b2b0ec0bf2c3705d4074561987ba26c2b0bc1312371446609480452232020a244c48907f958561b784632c2751c404f56118e361164311560f84b20834155560d8cae50c2b05cb6516d21d745a5560985fe58041589607876a191291dc3fd07f61634253923aac0309b4b005569858a55a2ad0c0412b41581619f8392ac070afc16181e8ac0309c417f544f907a4eb2868c04b289e009403190d0a9c302fca704aab857e2aaaad8c04b05aa56c4a29802f0392218c07855ff82ca0ca49af800f028957f62c68422abf70f7c15555f989be47aaafbc72922461d643af8a9cabb7576c2098e44abeb10446c255f3881e124c439c41110e557c60cb815cabdf05c40b28f46abdb57b4408521b86e205c490d55ed88621c9aaf5c19702ee06faaf4c6870e8946260ba918886db093c1b6532194aa09bc0d1954f261e0194239812701520f8c99055e787ba42f28d4c57b090125768d8895d235157968b295e3881e124aaf0c4151c79577e378879ea7731bbc3cfc79f277134a66938d2905fd318e866817118c61eb2aeec4670f7d576e20a8e4eabb3046c0f755d784b2407aa57d4af0f5d10be21795d5a0c214f2901c50d240649ba93cc21d084649e29dbd0cd0f4e1eac81e87a3276d574e10e842323090dce0258129043a0dcc8c155d188a21532ae7d5bf1f554ede029836f2192044410681b9276e0aa28f1c05323c5573636086408a6f141c29b55cb9cf2058473555c988da44aaae3c57d0a7556f616a95bcab8b16342538ded03d645241bd815aab87060c91d52e1894e4b848b155c18de22ac2adfc16b02e23c428c4c0bf231156f6a979452a2ab060c8aa55bba66e1912adcc0bf2a8556de8958183230156d60b58098ab6743348a1836eab63093c9fb559587ba565293bc58d24ed4bce8b2916b25e556be35f86c10f1156362318c56813b563411c82b3055e083412c809cab5b20b43d895ab848a4332979d2ad22ca103c20a84931c751e7e02092f2820304040e1409d80a64abc864815f0f3e06fc81e809cab1b010486680530f4e1eac81e87a300de01c4088820d2b19040608081beab531bbc3c54d43849e350a8dbc329236d569e02093bf88c64e3a956c041277e4ab441653bf80824efaad2c5e30c9a1822ad1c5e30c9a181aad0c4692b3f09a480fd01f0129567685c815ca44f02543d787a720be40f491392c4ab37129caccd35b0909565e1748282a12b04a484a5595849e0aca9c4c1712711564e99581bcab23059c957558f84e21ce4320558d83820ac49dbc18b04b24eda119c32902ca08cc90d558b8f522094a10409d83160272498c43b0866124235dc4c312611ae602085470a9a129c0af8cf48c5f1ae435d862e82ff14640bf854cab1337fc2578e54a3730b548dc511f88a2447aac3c161012556164ca919cab0719342308c56ab030584aac921aaadb0ca411953c1830e4f02834c5e30c9641a2287c5090a1d2146428956d1ee955fe8ca8f4ca2fb05e48be557d87c255ee0bb81bcaaf313142a54379875e0de442f557782f2146468d5575817a138aaa1c12d098a550aab9c16d2ae31bc4857556f9e8e46547fe556daace55b2872c04b21c955b64288fe2a4f7017493d556b87e6072401a5569857e03baab3c0412acb508c8f9d1f30f5d142e2f4850b0f7d4ed628c815c90a31044428472f8e5e4ed42bf5075a0ea508a953c131247d462e122918a90a321448b28f7a90a353744285149830a152a428c8510cda4524880c04112eb522c242485192ea19b411e80411c82025462c87ab08be1e8c7f881a310a241dc88090c895570c4c17f44ff89aa13fa4bacaab00821794122897495573deca6e92a7229204dc02e8041008e08dc041866d042e41f446784851556444c41e87a9104a024c1fe815f0b6e2abc0dd86bf20954a9e23a90d5033a02bc948805d254d25d632f8974aac701049c755618082491caafc99518bd4a9e6ce8d9907ea011c953555d8316224aaadc047127955662328968aaa7144c35e480388e6068c05941138226200a429c5772446214caa95557a166070aaaac0ad004603a418981b8aaa7142425781630a71554616980ec90d3179411f8868aa9f1b14360856eaa9b02bc9488475057e0c4c054554b84921bdc306554987da164c9675547907a5392aa2c88503dd49ee11b927aaa87060c0755541825a54960c09524a65b117c996553f8ef609faa9ec19726e554eea5f82db0d5e152a11bc047026a08da433c8670c19) (ReplayFast.packedGroup 6 0x118464a557b84820cb26e4c2511b9154ee16182bf0b4207c2a94c2452509372610e8dc8845f1c6c11754e78e6e1e1aa71c27308ea17b43214997807e265aa70c4c529111e4628f879096072c0c1a78af0a9130114098956894a32984528834314e133a628c8218801f0104120809919d21e9c007903928ed486e120921aa8e340ccad15425882238ca9fec00d270d47762c691dd0a8d41a602080990f5e274c83451c590ca213c30385390b1a129c205417b817e0cd40bd440588aa130495891c508094f6e01c841724d54f463d4883d28fd4ede2309528a74b00e4ac1535b8b1a4f425a8d07d28d62d440f653258b42115c90250c7a18e514a730c5771cc14c669bc883d26594276193906f21394c4618b953aa2f7013c8bd4dc79b8e1eaa97bc03900de450c97352e38a3e06ac97b52e18fee1f72302c455099a013c9ff858d0b3618148a69324a4d70914ac1523b8e1e116491acb452632186a8e2c58d2849458e387861ca2bf194ca21511b867e0e5a88cd2732c2143b6024841d1279429e1f7804921613ece0c591949f63465479e4fad887e10c49354f2b8d121c7a773c4111fc506b623981ac9cc3141c9b54e298b1a482a6e4c0472c05371e41384009b7305847944db5832e55ea6b2c6c509f9358e39586570af630fa3ccc79902ca05c4766417f88b205fa67dc041104a58d41fe4cef88b2144c38d86b8992b194c62b490782ba055c0bb910e90271734542417f8e3605fa1b5c70729110cae0c082d5072108d625e80c101d5084e5ae8c31185617145ad420f88b2241a0a2ccfb1c0a05846f841198f6a1edc81e88250f4620eca7383fc81772d44079409d83021c6cabc4015813a588c00a40b9828a0524007842d0469005600a9639013a459409b918300a23f8c02080950f4e40f48b284632b1a19a404f818b238a3fe204ed639013a005408c80b90176459477e8c671fd502ee8b295c9065a3fda05cd23522ca390402580cb008202543d5882707fa16542c7858d0f461e9c81c903d2746129c8b280532b664e6c9fe81110426083c16391af192a02e47a180412b66044402980950f4e40e481e87af1026417c194836b2b420f0c04f818b038102e602983ed192a4c446b28f2b01763eb428480b909520caa64acc9502ca05c47a94c959e56059c7d64119ac72027400a9165008202543d587a3104e0ff46778c952c5604640298c67238656347ff4c95802a0274b1c8cef009645946e380cb008202543d5882707fa32543d187a7207240f43d7905f2746129c6b18e4b1b7236d4ad9939b022207dc8d783ab1e95371e0658041012a1eac41383fd192a05c48768e531b92371ca094cefa2ca33bc08c8041012a1eac41383fd192a3f8c0b58d63808202543d5882707fa4594ac685cd255e390264ac0950f561e8c7148c951f4133be8b280cb19de01048b293a3094e060c6b19579025a1bbc07682c72749358e0258041012a1eac41383fd0f46358cac685cd273639026b1ce4b1e96014ca704cef9ac6359471494e31f410dce0e28dec813b027410e9594813b58e4127801522ca0104677837318ce394cad9809d01a24e8a1b9d61906e533be00a963907ba093c8b28041030a4edc7204c9580a6470cac6411999de37f207ac1811361005600a80f5065e163411c927881eb03d48b2837302d63e9c00a80f506e648c48b295191fd5005607a963922ca390400a8239013a4594066c2411f4d0276957820d1a6d005611c91650082057c00a8dfd2c563254649816b02c238a470883dd0a320334a2a81c5013a392cae48451037e579c72f85490316096423484a725c6028a04ed16519263254066851928aa07141ee8041013a209c41f93ad105e19a472f82ab0232398204ec51907fa57141fd4015a2ca027400a8ee700a6057c8b280412c5205ac0b08fa11e56572422885191f66152423492e0802b4594b13815f008205ac00a88272c2a20fc1f493ad0f1b19a47d5401587da00541fd409d87ba02721b9d1651df90b6623491e2802b014c00a4225a75a20ec41f903d0f46027ca38836e838b086c10a82fe8233580438990a6819b0664199917c802b033406893c906de00543d040f5809608e41fa80f5043a574c1b996030b1a0b6419785a502be1a0488c40f5ac7258648b2911b1f62089402080930f4e0fb419785950b1e163411c96190096032c8b28053255e0834109820f03da07143c682410177010404987ab0f460dbc07a83ed00a64c4441387a72072258c6b28fad017604627d8d1651f62394c0b88e289f63057c02591650082014c1208fad02ce04b479591af262a129c7d883fb08ce20948b150eda1da3e8288dd63922be5864025818319e2114409684c5223626c4aa191af22aa0f4c05e81aea2bf58640259165008248ec0af915f27b6059c0b88f2b025a02fc98a80eb1f62129c9ad94e4a7b745941208faca477118c8b28041065e024c3d587a90f4620f424285cd273608928afc2392c32012c8b28041025a131494b93db098a060c09680ed2af21abc23183f522be570c91d85a52c2a1a1c1f4871ea2bf08348af93dcac7f04b491f53c1898a4f02b1ec4510a3258ee2628548ac330604b0c5639a2ca3a92b1bd22310521f0c25787cf016e062c8e956358b1a1872b19c18507ba094c38d839b193a077c69b42038406081c17f56318e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3d38c9a9b9b1f5c41c4d6980ca495c0584d5f8bc6193c9044d4d8a2647ac39b84db2902549a6a2c1ab0ae134c628d851d088e11c439b93390c3e18fc38492d0915722ac3df4d278e224ce2621c16723392bc632d8461090d2b5601c80988b1308142c485ae869b2b541a68af115ce0d145744af186ae0d2c5784c0d9a4e30345fe875d188530363ad87731819349e3b7876d0eaa300268ec04b05aa07c2684c74d14ed33deafb8aa099bf52943da4cd387d23eaa664c46f2255330e1f78455266532ee83d83bd015932e6023929d0111327e22c870f2671326e0b38092820f128408380c8942311bc248480f80a6533a3f4ca1d14220a4450647d78fae1fa440742c3858645ac64bc41719050b0e1618c9b194e325c04692f3275a20f4231808d058a327c67e81431a09329e32f808c993f02342f28463058a4eb485a883d0f5233f40a18cc91a39326e04692f3057e0b1465485e51986198c64b8ca70de6327c0b5817119364f4c65c4c9f811a426c43687b10fd20914857919d000a00fc632935f19360ca44648c9e992f02342fc868b0cfa0b0415f83dd2b86093c0c2871d07250b0e04692f305860afc1f48c9719521794027865f1976327c6698ca72b86093c0af818103e245e464d4cd3848a0b0415f832902ca2f7c5e4835b213642bc432800520de4d7a65dc08d0cbe09142f28ce919be32e465d932d107a262c9bc909b12421bdc1278ca68283118c0a187b50bca09148ae8097000a0004003809f027e05048e5935e992f118c04692f3192e20f441d87a919a6050c664cce9011a0afc1628d0927a609149738cc899a7262c3d4808d058a334c67b8cfd8f52118c122915d012e001c0af91a099ef118c0468d1d048a17948ae865f012e182400394fc99a7118c04681438f5245740038142992f53cc04640f3830604b407948c9808a232264ac2c1058a065c0ba815491930afc16281292c35023604688c91ad931ce15f82c511c13156162954296ff500432d883d18ae1f844b1c00520a10aee231910a81e71314076408d9b32258c0208d4d05761044046923101e62dfc04a82b505860afc6e4825103e2012c6348c552826326a5bfc2c3057e08e40f8804b0482334a079cd9912c63534208808d24620aec16182bf04a207c4651804b19a633dc1208041192902366cc89631a9a104415d804105860afc0798d5f08b233a49198d0504a207c46b4804b265e023466940f399fa36644b18d4d04820aec2088c97008219f417282c3012a1eac3d487a3107a2dfc9978dcd04a203cc651820d273632e25bfc4110576010404a87a9107a4cbc3d58ce908b21e8c9d184a70cfa0b9416182c1057e0944079923318e6083467b8d2700ea0ca40698b7e992f010463c8c8d0482116404a87a9107a4cbc9198c9699fb36646e48962857710440208d4502be024c3d4883d0f5a41840c0825305820afc1ee83930dde34c485382bb1ba219a4b0693ad1b9a328cae342bb8082024c3d5882707fa1ea441e87ad20c248c415d857d19f935364648d9912c616346a6815f065e37249e34d4d9b32258c1288d9912c6351446490fb07d216340208dc9278e0ff441688270f6220fc04a82411f564cbc3348d69275a353287dcd9912c635142c688c900820b0415f8dc9278e0ff41978827069a20fc63c932f2c2a35a46a6cca3194d351616082bf07ba094c1c84d3184a6590266fc51f05820b14b234ccd88e243ea4b1ccdf0cda258a639c04b276a250cab44963858236644b18cdf057e31cc209803d2c9619a46a6964f276a34c466693a32462129cb188d44ac970bc417282229a630b0c15f8239048207c4698804b2c82592ab27c58d07fa20b43d8809504720904698871107c20e4a6aac71b2291337e4b18d991192355466f53b585860afc02581ee9aab0bc41728223082211e416182c1057e012c0f481ef04aa18542108bd517ca30cc1a78d5499bf366469c8411047a337a99fc2552c8133be2308da0865b08f41964cdf8082025462b958d0f5e1e9c22f8cad19be417c81c8d932462068c6c693b519de4cfa4b1c04712c533a60bc8ce8ac9b17b422c933292c7258c69c8041082219b411e8c5708be32b493e8d92a67f355468781650755258e15f82c5267e04a4074956902be129c1f6841112c54cfe6cc933f08c60b0c15f82552c8207c42c6841100820ff4413883f18be592e66692311a894cfe2088cdf1aaa4cfc3d4883d275a19b469c5649a4022142ae1c2c1057e0f7412783909193366402788c92a770bc4172953b2c92094411148c9809e2322853c2c1057e094cae14a1b8b7a175c50d48c98d1e0bc42d0921922ce592403e84f10b5e429c46888c90b6e2312b24c2c3057e16840f755c785820afc12983dd2c820e4c1c88cb90dde1c440bb8cc32b8e327ab23c19b02b959162e985cd2b19590e16082c5032e05dc0aa564185820afc38d818507311f7e828825f0fbe0a6aa7fc57729fd58a614282f105ca0b0c15f8239009e58a287ac83d10761ea481e90f4ac7309541c9563580fe01e401a455180820cbc04a815f0aa158ae02782552a7558a611181e8949b293452d834f14ed589e216853cac23104400a5603848a574e01c84170cbe315a9b0c83d26c220eaae2c3df0e494ed616082c5276908be0c3822eab871c441c955a384d217ac120901e992b) (ReplayFast.packedGroup 6 0x176c5b84aa395462c6c56785bd15a12c6e2eb8b1c95472b4c59085c1163d286e36083b5155501ee3b190148043286c55182ad004207949e2807a943701ec5518b751436175c9934a1b9436287203dcaa300f62dd458d902496eb0ec4361820915552c6e03d8aa3062e0afc58d8a1f155e2ab62e08aac96371b0cb00907881c7084c5ae8c4d0b8e2dd203dcacb14d2038c03d8a39044e291a03dcaa300420c5c15f81d103ca094446289b516364e2c8128c490d862fbc5ac80e500f616bc2d880670be611d4b044bef80422b2c5f7888518960d547d3865d19a5038e01080e30d662a9a551c1df00420c5c15f83d3205e2a8a010c317004208541e98b2f16df19d457bc12d05b521ee43d965d185a17246154ae18b1a596c95940218042163456583d3036a06dc5b78433086a056457b8ae0988b05ac3cc4af7862e07440f190250d862aac1058b59184600d2570cb6f086206d41e9858d062e0afc21180ad204a0ab436182092c020a0a1a9c56f158e2b8457b83531f4930965b5933c96df06dc0da83d3004216345658317204a1b0c5558209038e082c15681e316de10ec21e8b59006a0564611c2db0cf603225b7c58d204a0f4c3618aab04120ab40f1820b271652fc9d38b6e96e705ac77640218b1a52fc2208021003210e49d3938b16df1244180842096d72dac2dc85d30b9e2dca5b5cb6b0b86171c5b74b6b96d6176c6234c219842308c62285d5188d308e2e185bf189130866128c210b7a308ab2ec5cb0b9e31325acc20516b1596e2e885c912294ace48b89c50b9a26d2812d65b204a3124b2e8c4696db14d4299898296b3082c0724b578a6a14cc5464b1396262d5c5ac8b710b722d6a5acc5bb0ba630aa5abcb1316da308c2e38c4496272c4c5ab85c10bb230825abcb1316ae16fc5b54b138b6a17342e58b58961f18842d24ae3849a1bdc5714acb836a06dcb3a83af1596467c8484acb887a110c9594ac9875e443a563cac715922c3c2b18b189593157c2ae8b12958f2b24563855b15954fae03293eaacef019413580aaaceb0c5c1d782db0cee443ab39d67113d614bc4f3567193e62a3c2988a9ea9d301940554f9b8bc642d2586c24b1f3507fe37b816f095e2c32072c0e529d107ee0ff81faa8231eac3d187a7207a5042b37c137083a022a4b8c50d12e159b62fa844cacd71bc487452b3886a4aca954d2a9193559a63958faaaccf11b488b5275807a49d4866566588de53b2963c25f00264b1a0fdc1fb00691b8e3718740acc71164289870f25fa1534253815f2a155036264940cacc30fb41b8505d895e4df20b1c08f08ea4172021c163008551c6a388096acbf1cec1de8570a63710dc98d565d8b822dbab2dd65b2cba2db42db8b70acbb17442e28c44acb7175c2de85c916d559662eb8a66893342441db8498a567424488780bf0a464aca835c053007a41aab2bc7d710d959562629154aca7067c0d28b3eaca317b42389260ac9f191431f82090b5d43560cb90d4ac97046c281558782ea06ea966c0f3098a060c091823509c64b32a0cc3b307d540de937903727e94f3e2bb899782da265a970c44f0832500a661d109198545860298463104620b481e87a5013e45849e74bc7826e06ea5ccc45311192e2626192b09703164c6e3427784ee40aa1b1cc9b02ce50621b0c36117020da41b18bd097030d845cc836717010d861ae836106b22e225d3d3a911bd2e8e07e819325c21b22597c2bf062a0bfa1e7c77911b50f2e1e782dd07952cb61b28353178d2cae5958ba3165a158c5d64b2b974e2cac2ad8b2e974f15742af8ba697970d141af83571795414622a90509ecb09047b24c0b8e52302a684c7591a11468622c91a0aa77013ca9d43d9807e561a1e4c24f07b10e7e1cf83c8a18b11a486252c1817e4b02aa9c1a52aa555e60c19578a4b7017c92d457588e615d26dbc08d1b6d4ace04892b2a8670954a1952fb88ae4beab23c7a3104e470c1fe56418dc611325f8cbf1183958de227848eac37105400a5615882a48c2b06c053230d261e05b816304ba261aafbcc430f5220f420b94e4ab8f19b4a2155c3809a04b426491aeab3f014c13493ca82af062c0ab530588c6014c9829406aa4f15747d254fd88ea4e0e0579291015149161f39244a6f74dec3d787a9094e274c41e93829ecb091411e8f64a9af0fa43c354d388223e82a67c40f23a1529639c8786a6031c3c69791a086df1214980836ea9031ea441e9413882e53ca3efc6550fbd4f564818278a703178c9c053d3a10e01242c684070c16129cb1353c7887e186a854c3c32151451e0269146a76b103c91853798422535c9cd5333a3921ecc8a2532da9a61e9a965c4692595451620a9144a5a300e412295b2a45b0914acf481188de20428edc0492459010e0219636a0cb006c8ed4fdb82da41948d84f739ee63f6c3358f6e9ee7198432e8f72a53b53747bb52579e323db40c78e7ca44f0ef49ea5209804a00740434c5187620ef40e04c0b981631449048d0898171d543ae874f181548263b787590eca314a8fbc2a5063654e26e3c0411b8e02628e5c04123ee10028a3c419228d01c6029807103ee0dba8a3c4c9228d05ee291817a92e300fc4b851a18e1e15328bcc24d02d63b1287dc2732365429e1939348a0df092c12e92269ba301041f685091ba1414626791549ba3)) (q (ReplayFast.packedGroup 6 0xdd41c283410a96039c0ea81e709e613a40da83d107c245f427c888f0892201c37d488f8a96130444795d111de0cc652e8a7d14fe27f419889e491cf0e9c0c9488fa2fa144c89a88e703be2aac10580e28df7153421c8f5485c71fdc4f389db13e62b1c4f889e10df60b8c4ec45d58baa2b4c58485d9164117564478acd0baa2b42447c5db0bae2c1a426c041130a1002403c3f107de10cc2a684d48ddb1bb487947dd8e9a288a3edc7c51b5d19c61da87448b9f2c2c58a852f16451366372905a83bb11cc06d407f8cca198c7c0407b8b9e13d401083dd0b9e039c253807b00420e041c18375070a0d0408881dd09e613a40da83e100fd064e07e855d032501fe163807f111e2a7c5358a07152a0cc62ae813f074e03f40c9c1930fba1f6c426880709b219c4198488f8a662a64a2b8a7e80ff27b44ee89f313e227ac301876300fe3c521cec04711d507760ee807b073a08f4447439d80420e042e784f3073923fe3b18a3291e3046c9c548ef90e64ec203fc03f00fd1a5e1d983b11469173e4a288f100420e041ce802107060e143fb88f103ba01ec2e782450ae63f322e7c94511e2077403d802107060e149f693f10b9e06d41c1837506821a5c30188ef02b24d4c21e8435202212347ff83dd07c215ec11e8f8e91df0b5447f4697954e298c50187630d2e1b5c19893a911dd251601083e1023523fe78781611ea523c627b802107ba00841c2838311e213b41c08375068206d411e88fd946228ec5148a3913ba28bc51989f90dae1d8c9a29099298123c60ee88f100410dbe231836e91eb21447b748f187060e143fb8f76911f09147c543ad947628e451e89f914661d341d644498892110c01a45cf951e2aa41fb8a888ac71b0c61241dd80420e0c1ba8385062e0afc2a580e7096a13d427984e9036a0f441f0917d01924e2c0e681dd205e223c17e85630b9e162c88a488f94362aac2b7888e91d7085c61648e7aa9e223a44bc467240513e608380c9093e13e244ac0470846021a447c6bf0d8a27fc68f8dd3101b1a54288480585fa34923fbcb572ce51cbe0b381611e211a5634a869d027e27ac3b189f28d3b29ac3b18a608d2b28043b18a068a2327c4534813f14090b764f5876313e1037622b840c81b70194056407f82da4d7494380da80f700841c283810c3901e62098c5880432b2c0108079036a06dc03d81fd29d22e8c09681df03ae077403f82dd01ba14442b185cf0c463d922e7c439086607ea2b1c44b088a07ea288c8e711d607ea16ecacb062e01e40da81b700f604b410b82db0d5219eca5f82fd057e05649a98511087a138c27c912f084101fea5f854b188a2d5c0ac935319a2158a03dcba3062e01fc03d8acb14d22b2c16e8a0e875b1b542af83ad0e5d0b76565965880f7173c18b802100f20bd403d83eb0e9606d434a85350d3a0d5436b88ef112a223c3fb880506620b740da8a0486630e9c19842dd93b24f9c16e88df027e27da34aca21025a0c5c16d86b31552174455a45cfa97e2a3c0db94bf0a962a3403d8317004201e417a83eb0e9606dc0da8acb297e14cc2e78b3117d60e9c09f83550dae237c794880d298e225c16d869511dd173e03d8533062e008403c82f507d61d2c0da8acb297e1a5c2e783110ba2171447888ef29762252478d4bf062e251c4a28be717d21acc5ac82da91bb157c1d688dc91df0d5437d45cf96522d1c1d3813f06aa1b5c5d386fa80f70c5c03d807f8d522bda03dcd91036e502203cc2bf16de0be403c90b3023501e6624807b01ba06dc0108c2107ca01fc03c808103be073447788f10b9e23fc47e803491e323d4462803491df23bc4788034984306dc6248d9128112e8e0968884958f279c34c89f0946b017405549e993e627d43a689f093b30c449f3407b96de0ecc565807b088e276203dcb6f07662b2c03d843513b306dc0ac439d945a28e42e78a3480f706dc03d413d8b5e309203dc07b15962dbc1d98155298e031c9a984e3062e0b6c35494bf09f101ee5658b6f07660c5ca6382db0d661aa434a8885027a312450d84ed00f6188c0eb83b3073a2b1c4f889eb13d227644f989db0ec60c445d1407b95962dbc1d984ed02b20c5ca6382db0d5214644428c4914360084a5f83b307ae279c4f589f304ae01ea43dc87b1841334e0e486929893057c5b783b31892286c0108acb297e0f5c096888526222d5c622815502b24d4c011843d086a49046698d51091a13b44ff8fa502d63c326a8cd511e063c347368d791e2135466a8816b1f563e947d08d798af60974520456384ae158c7b18ee51f4a3a3c7d3803f08ce41ba5abc15f16ae59c26a8ce6d02d63a3a669cf6302d63b6258dce0d02ca389a54bc1711ec5282621884350ae127fe58d8a971412156c4ff4c4d9ea23e92625cfab1f4a15ec7d04a978aba157c54b4b6f862e2dba624c31707622dbe5b78aaa988f09e4945827a9847090411943538762081c55540dd862e0374611407b8ade2b1c1a9852f00f531160af93110f3130b60e381ec985735440b88d7897df04b43cccc450f3205b46dc4b7588d2178c9164b1f9f322c760b68ee08f8b10dc3e245638ac629ac1a88a3a8ac70da41aa8a28823f158c08f4b1b95422a442b18a00959f1afc36087808427084c7cf8fa684271bd43798fcc804300841f4811a81c7038c1098b5d0b86) (q (ReplayFast.packedGroup 6 0x58401f8ad102be29a419d8f191e464efc738433b807e05841258f371cf60ceca1680d106de0a2c9e44a6995a202543d48a691cea224473d4ad188f22144797481f82c200fc0af83dd103e2b4411c80950f561e8c20b8afb160229ec088806f00a246647a1926b1e892c0600a8e7495f702543d3903d08c6014cb0995b2844b118c029822495ef0f74137826b067e0e4418b81271a5249ac6914ad381360a14139919905520144106924f28c6117c5694ad195ee1c4c40f83dd08f201a420b8b0115f60abc137827f084228b45428a6f15161d745684b01802a3cdc79d8e750cc62c0257bc81f082e0f745828af7160e45943298f5c960f3cdc3268f38960b2bec00a8e751e6e197c580c0532676583ca334afb84e60aba57bcaf722ca3d74230959b22912bde79b926b1e71207e1ee82530e3634fc9ec8253259232742f881df103d2b4e1228f591cf64bbc7914ad1848a3d7a566c8250f52116428994209597183c309844c958f55a48a68459046a490c2a74aab8e361f6a554c313063607ba54cca8f0c412a5601e90fe9527095468e4a918dfa1c248794a8f8e0a1c5c8794a8d8d5e0b6a53ec0410e3636bc30d823924ed29aea9e8197004602aa534c46329d5298e28395dc908315dc28388408a67178c231824504d2407c00280010a664b12530c1c50561297e125904d10ca21b481e87b120aa0004a1146b7a24a1eec43a87b70072014c2f5826908d2105435b96470c6123fe05f8cfc8aa31c3cb0f8239274623fc2a8433b80a6118c01e84130675295e91e819702ea10f48de4a498efa1d0a523c21128d112f6060804b030e0b5425e80f0948711ac28d844c948329045808b050eae2bea520ca41164e1d7c58b4a418eb21dc458c44d1888e134495a4a3188a6415a240d0d3090128be20894dc944714a49c04a1b8b1a48aa50ac05327361ecc82a4a0f8bca090c8994a078bda4b22502c57d2815258e11e8963248d0dce02081670a124daa061c0c306e51fee83d8063055a411c0e246c993b627bc14c89e28d331de499b411f8d32047c3fd86c88ff31dc43fc4a03863a2392500c3b522691fe618687f927cd27f602580f893f70ef48f349f9877a4ae24fbc69f06b60b220fdc04903f6430a2b5c51d0ad50e361c686a081f31aa407c410d821a4eea4f6c10300410dfe1bf92d693cf3eb489549e58dc6236c31049d9882e4cba4e3c4610cae54524c2c0050131251e1f494e6928b0b0c0338d6c91cf1634426406780ce239c1d348ff894e1634b18406780ce239c6cc868f05e216bc17784532cca2234a769059195a368413486b7148523f62e48a8680cf34e447388df1926023464482f105de0bcc16288ff04a223f421d844108de41640339029055923fe46f88e7192634e4128920b11fb239c46f8c93011a53b464448eb8bc611a441c48e7a5e634e246fc2c31a72372410e804725790b0e69c83750585227625389c2911f141c2bb885489f31cdc87b42c39a7213e416148358b7a25da161c7f7058517de0b692ae89f334e4347868b0cfa0bc417784f90bee11d4139919925de005c2d794e30c86190421b874507d243ec15781db049e10249d38725101b13c43c545f7901a17e40468d85083217da406c5f709f210646db8d850cbe363441a880d1a1e059c6778c832b0a51fa406cdb70d1619f416087912c8620344358725086a454412686f70bca18244e391ce906b14142848d0f101b0b0416295f08bef203422784570bed2036247953b0bef36dc6c2865f192e2a1227ccd3919061154404845507de3614406808d0bf2023c347868b0bee13e423992aa89f3023432f84f8901b023432f92ef09f3091427c48098832123a3fbc41909251fce253950a8d6f00f420a91250f6a1edc41287a30d6e0ff23f5c4730346438237dc41727491b6681190cc8daf06240dd46b78b764e6a359ca41148e1d5c524469d89d2101a34ac26508d21faa2edc41328cd159e23085e310ca20d4317886d0fe640f413290c520aa028c14e948f074a4ff42b094ab0db222722a5c2bf058a5442299d0352795144620b831085870b0c6c244f98072105c6c983ad88be315a1d3c08d1b090e0e92487a086eb0874b37433184b240f49e543118072315a171ca57068629aa16ec7af109a274c25395310c190ae60298463012a5044927413f88260dba07ec5672269039e54e8a9f0e9a2a8203dc82b29d9008601081b501ce251403d812d01fa1b1427481df07c20f441ee838107060dd41c2834105ba04fc406838507020dd41c183dd07a20f840ef834105ba04fc15c82bf0fee08f478f815502b2031c1228523288e3e2a15cca3b11fe28e209fc7f71efe1cbc7ab935302b244d411e83ac81fb01ec0ef802107c206d41ee894507020e0c1ba8385068204fc47e82dd01fa07d611e8f7e81fb03f454f8ab5152a29ac503869511cd03f61718a9d142e29845008a910d6e0c443a6869505720e9c36b80fd1542237c50d81f510110b8e3b18a69152614444738a0485bb0b8c16e89f2827f01ec09681df00420f840da80e7128a0e0c1ba8385068213cc09f41939c3605b46f7413f866204fc4f885db13b504fe09f8a6114d229ac52f89fb0d3a14cc2ae872f1eae4d4c80a413f827e27dc2ed8a04827f04fc1d384f9032651b227cca150bb62a4a073c137128a01ec35980210706) (ReplayFast.packedGroup 6 0x40b41a68fa519a63b847928f991c4640dc4478e8b14223e82669c799065d1b2615986c91ec5290e226846d08411d0e36d86c10096006c68888db26561d2490987110e1e567466981890f322a8a26cca4308410f3e0f0859909b21d0c3bd8779079e347c90a4c89847a25721e7c0470b42184c2c685f92082322430984d90db61b040f085990c1e1aac1e7474389b21b6c36081e10b32183c30986ab0e8a0bbc1e7c3cf288d136636d80470b32168430786130d5616342fc84d908e21cfc39b93350e8632260468d731912019c4398d0089b3183c30981e10b321aac26c80e31a231de449d82e704fd1366360801f00321a1432384d908990f3e36d8d11079e236c3a48d1f99a6038a688c04b003e006468887110e1e1de40718639089a14840c485d58f321752688c6db0e860bd417385af1276038a687d1351a170bd42d789028e874cdc00f80190d821d0c26c93309a0f0f0c5bb875f2c1534161788069050a0b94111823d25e1340611e927499fb2d6c59c82971691161e2d785b10b0e1cfc2388644992f0e3c64b4cef84a21692669c2f50e7216b2653c20b0b5d32861388ccc8d2b193c125869504ca000483a4c9d87da20e24fcc31f13f1325e2a291ee99270f0c14c87e88acf193c2b395a498e31b843924c598d4a1692624c2451e0d3116048805f290930ce28f84731a891fd61d983b101610e8e07b83a30fe930b63bf8a02984b18548a7437f88c2477a0a7c14f07720dfa405c31b054e0faa3ecc41d218505cea5b81730fb2202a610c6a714053066014801901d1305e0688ecc909321240594a49949219dc5014beb86260e041f54be98d86082417f4be78c7e08243224be588ae4be25aacc1916aa170460b4ba797ee30cc1a48be497471cdc8f584eb0f112dbe22b840696b316242d783f300692d5e20c963682fb05f4b1e4b4788a258ea44fc24b04ba41bc2f28005000208c481a889e966309747454b29848a08f47bd4b278d8a54da590c199167d2c6621e941e962f066486f4b0b8bda116423a939d21e645340b14b098e220b5412a945093f307f44fc4b0784aa1872580c25f22e9134638d84d08fb7095488c44bda33612f48d6454f8a2e4d442a744d19b5e13443ed4a698a2e153a518c1a3037921c638287172432168425f8cd315251ede2c687c6867730ec61e876517f50b66260914881a303440b082d90f6e032c0a2881f02be00fc19d871b1c16452426088711c0d0cee7058e1118e231bc5188e0325e60cec7034a31945e381c4c084c10a264f0c7078b011c251ede16c87b702c23cf23dbc7b7050a25140b0881f02d6057ca8c8d0724d11ede5188a69145e05843db8a3114d20b64428803f1cf619b42088b0588c625d2534c81f02c229a2580c45f0af62bdea118995270928c63db881f05b2058401f8f2315ee39c4231938f14612bdeb248a30959b195c7bf47b782be05ac0b0881f0f6e29a253dd48b090d29a68b68f2e946345b478c47b78f6e21c47b147b790e21eda473c4a711cd21c62088a688f6f00fc208866d0f6e3e9422f89748f6f49f4566944f1ce51c66438917485b303440b096231c11040681e85e30f7e003482a40d182c2207c0688101199239da112c0a9024e356a080c0d1103e08940b0816b0196057cae58fa102021c6c8a484a709823cc416c841527450b6668c8d1504720b62080cd191a2a3d2c38c83dd25e629ec0df81011e6204e44c0904b087a201238ccd191a2a214419d8f3081a3207c1128161007e05ac0af80d11f421c6478e87b71e96508c3d789d3146245249e186ef1e9e199484d4a31894e1304b068f308f6f014ca4f8f4908ce08f499690cc8e33346468a824f05b23d2c9798f3108aa013c260836b0b364ffa16cc4590e3648e490340d1903e05840b5815f2a3a0b646838d0501a23d8c57b94ed2472094490540d182c2057c0b5881f2a3a0b647928d051a0e014c20a94dd2c1a3e9c068923926664bdc796823914610b660af8161103e547416c8f2f082a53743db436ba22a1c6425a836a8f6f2c2c6888b0685b30b640af8161007e207c228805301362c0478d824f07ba29eca0181bf0222062c913809f05521edc10694a09603117424642d982be058401f881f2a3a11442078b05128a2c04ae483dd14f606fc08884f3031644ec16c91e308ce3d6a580c40f1a022c04791824527212c162078161103e54740298b0516162c246858d23230e1c6c253914896174cfc6904b0982be058440f840f160a2c1e5808f42960b014c01f90eb28452c0638d9433088e574257dc25d27292bde7928ad3a5e63e9a568d423207e4152112c225103f05b40b08f3e844b05ac11281611e4d0cee22a89810982545a112c16102be0cec4c084c10a2a145c9e19149044a329c2608455103e198c69693e2903f1c6c22a8ad0844b058419d84c122921c6c377815f1302145c28a8513082e115401f881f044a092c0468ad19a464f8a112c161007e105c0af833b1302144c26091490dde1c6c40f85170a2a11544a282251a024f8a40fcc5708be435c7ac422587ba089426091490e36260428b851508aa08e440f8ca127c5207e1ee8ad314f60abc0808af68677105c40f8161007e057c19d85f90e36527c0468a691e323cd422f8ad10cda315a568c4590a9a342c11c923919a129a638d84590a9a111c53e433b903e)))) (q (q (ReplayFast.packedGroup 6 0x1c420792310b1a01c4207832f0b1a185411d84d904ee07d4388804b0036057c0b8879919aa1b24946427783ea1bf43888071081e08ec025801b0b42163413b8ced19d63bb4a238305065d09de11d85a103ea1c4413b80471c62078430a8f9907fe4c1c7b543ff8422091c505427780e2103c2c6832f0b1a185411d84d903ea1bf4388804b003605ac6b08305288d07d6038840f0476012c02380370b42184c377858d07fe07d43d2827707fa20a4416882520c21ec4248845d0a86252c9ab815f12fe05b4a758e6892ff057ca758ea0929737d471e816d21d238fa13bc3ff0f4a09dc2d08613092211b450047a58c2653320fac071081e08ec02581e1006e168430a858d1f7e0ff441687b1081e0cbc9e695bf1f5634dc0fa479788be46a2364c6df2765191e22f8c5a8abb3c2c2bc8f04896319a47bf448b903e252c77643ff80e2011c2d08420869b2204071430582be1e64290928c85930d3436441578cd22a12038c071008e16842fc808d05924ebc1ff8157009600dc377858d09160c141fe8827107e53949448dfa891717e4038808d05920ffc0ab804b0b42122c20b8fb90aee117c4cb8ee8891f1b0c3cb448b882e17e404683ff009600dc2c683fd104e20fca7292891df50ffe13b860f0c8e2d4a164c07102ae012c01b85a10b1a0b241ff8fbd25123bfa1ffc4170ca60b44a18883d0f524d7477442c980e211e402385a111de0b22182cdf31c6605b444742c980e2055c0258047006e16842c682c905a24cbc6f9945b10790b2671b92891bfd055e038823b006e16840ab858d1fda0b447db41578bf201c4046823b04ee012c0238037003616642d0860f0b1a0b2432393af0b5e2f9c21e84751f6e0ff4411882d207a1ec471e8ef91fd23a848ce880f02be055c40f42c98c7e190422e847504b24ebc7db83fd104640f471e910b1d4101c611d8277008e00dc2d0860f0b1a01c416483050c7e190422e847508da09644778eab1f82391c1fe897f22150c16038823b0c26122c7ef42c980e208ec13b81e70096011c0f080370b42184c30a86ab0b1a51ac0718c2d1f6e3be47ef848f280638f420a8b55059212c41ff8b4f1046135424d903d1fd23a842ae880e80e3012c2d083051dd20c1459d823b04ee079c025804703c200dc2d086130c2a1aac2c68071091e122c0718c2d0f4a10546fa47a587fa2d541648823095a40f45a784d5093615746fa880f1cd115762ae855f182901c60258047006e16346fb841507fa208c416903d0f4a01c4b308f0880e3012c0238df704ee00dc307807116b72f9c440863e80e33394670845d08ea01c47354b3b8096184c59d8ef696a711c431f4b3ba8063bea1e3cb770ab62d82182c49316750b261e38bd5173a2d6c61a8bf7060a0a4c3af82c8878f2d4c2e08b9b17a630bc5fa8295060a0f1a5a9cb3916862d2467e8b5f06060f1e3b982c986ae0e941e382c8969f30445a985c118252cee59d858d25112cee2d08fb48c8f1b0c00f80190b32183c3098647089a4d4428d94468b8f1474a23423b8b42184c11d81e10b8e038c245804711de08ec0f085c7130f284c4c38a848917122c236946a966b511c35d91aa8b8f08ec387804703c216642d0893b05d216bc59a45bf8b8e2cf42df8b3a8b8f17642e38bb0966b124c59a4b379ee2097474d4b3591de2cce5418a130b822a124c3c5d7150d1e5e35f80e284ff3eac1238f7e8477011c2d0823b1992108211dc6130c1e168400c801f008e1e5c21e8a430b3208ec00d858d0c2a09fc20787030e1e09dc4c394470d7648e48d5815f065e2802598d31d24de3822500cfbf1f7251947de498785f2499a3cbc6130b42011c3cb423b808e08ec387861503c20ab47bf871b1ec6006c13f898704ee0904359c6b314661d6c3b68bb88d672ecc5db8757175108ee00d871b047614640bc928c8a8711bc210423b850a006c2c686150b42011c13f8987081e1c3c38d827703c2005c359909305f20b9c2a19539076648e40af823a930f1c0c2cc86ab0d7e13c4a23914d09d61292359c71b0e06448430a860f050a163435586130b42006400f804704fe103c387827703c2005c2cc854307d60bb4174914d148609ec91c815f036608ee05586b304761d0e51b8a0b051e2892359cfab0d660cbc59845438e36185430786130b42006400f804703ce1c3c13b81e1006e150c7d58c0d0e86261c1498c0517f61d5c604498797662e5c3b88ba88e8730346838b4e8a870d342a18a4304761d0c4c38a0104222ccc1a18b3694032e3c59a82991715261e7318e130467097c1194743981a0f3e1e28b9684ff1c3c38d82c105ca0bbc6748945050a341411e83eb18f2326463783c5282d09de0f38047003e00642d0860f0c2618542c683cf04ee0bbc4c387430e1e1464521827e8e87011c3a149878582012c4c387110e1e1dec0c484d9069a353a4c3c2ef0db6011c00f80190e8a09fcb26874389b231f4682894489b3012c02380671a0a31a46448c8c84ef0f3c20786db0d82079c025804703c2007c01b8019002e16642d0860f0c261854355858d288e13643a18a430a42334c89a8a01229a23641e083bf04ee1c841c8804b02be078430a82ab081e011c2d094ad1a2237846f98e331c0e38544c38e309a2334447698e7d1e3240dc7b64d1184221fa2669c6ef0e221c3c3bd81890f32) (ReplayFast.packedGroup 6 0x1bb41e889ad12aa242c2b886a909c624fc4cc834f2a4d03564b0892f0546258418e83eb088610cc1c38beb0a9a03c4403831d05421f3450189170d4a03543b388fb127226cc5b685931e1d03564d088f301aa266c5b685ff1e1d0a8e3e6895f12de0f4c4b082a314910a9e0cf94c285472584222843b12ce0a8c32181f900660a9c00f95d892df27343b389ac92cf2584497c11b125d25863e688d30ec600cc00f80270062525a376c44508860be41d786ec92bf1f344af874f0ea226824afc9c90eb626a249ac3ef07e21ad426a40d5926a03544c149399312035449c494d87e60fbc62c492f8066007c49781f092671dcc3b889c4900f110c353880681e31f3400f803101d203c427a89a4925b111421d89238762581a48cc3b104f10a863e682a107de233c48c865d0ca23f64219888c923319743348fc4922b0914a374911966e09a412f8e7c921b3dac12e8e948b8b02346b945ab85d2420a150c5ab05421f3422283f307de10ec4ea88cf0cd619446998f710b8a245c174831d0d9a16bc879863f12c21b6c3b489be8b8b0fbc15087cd119e19ac69989d50b560fcc2e2896f12e62a3c5c5890d12922b844da895e921b26ec2e489ae8b8b0a841f787cd119e19ac3288f71121a27542d583f30b8a0ba418d85af15f226ea486c44507e610ec68545c587de0a8469987cd07d62a3c4d245ab922224344dc87cd0542171433585aa8b8b2754488890d0b8a0a842fc83ef136627144b385c3063625ec48c891505e202344998d729233111421981db0c41245630a89230d562a3c87991f70dc224b4113894c8b8b2c7c2e289c4921b245c4e0831d12ce170448649118f9a273c08d89c114a624544e885c10ed2244430a891893a324544d9861513921dac4d049158b6a16ec48a49cf936a26e62db85b5138926d61e182a10f9a26e44da49c18642245a4dac3ef07e227144b789b50cd625cc6998d3516a526e63e6876f0ee226824b5c6c10db643ca4a7c90511a5249e3e68033003e009c01888d50ed6525a492c30313ed244e11e8f668b570fbc7b342c989ee020a150c285054225141f985ab088a10cc164861f0c36249448989b30b6e16ec4e289051229244e2da89130b7a24144da4925888a10cc14282a1128a0b2430f861b07e616ac4dc89af1226172448289ba8593111421987cd0542249431089d5139e0fc4a238b8b0f9a0a8449289270066007c164492fa92607a2493c44508661f3415089250c421b841f985ab124e25ac4b989c1125e16f44e8492f8eaa2c0c4a782a5044e24ba4e0c9bb0eaa2702581c755160525ae3e682a1124a249c22284330c421b841f985ab138a26e44e6894d0eb2259c113892d054a1712492c3f30b560fbc67786150d4a25bc1538913138a26e42e2c5c512290a86150811b122e0c841288a52922f1114219893b11ca1a9430d42a1887611149ce89cf08660fbc5b085a70c8645c431f90dd177217042de85b5136a245c4a782a112824ce44928bb312d52ee621d8b610b4e273c222863f21ba45c4321939d08660fbc4e2894d0b6e17144d989150542250499c892312ce2ece5c583451a9d2d864e78285128a10ec222939d16c22ecc5c58b5a976710cc9194b618f9a273c142894516c210ec222939d08660fcc4dc89490b5e2b845f389b327c22e2e222843307e600b421d91410db61f2a4e7c9cf13ab0fbc6b749cf850a25144ea496f92de27244e2876512cd26964e789a513521d844d049cf971627243b689ce97171d9c3b189c4924f249c4918755124925ce4b9875d0ede27424b9c9730eaa25aa4b7cb8b12de1d844b54b8b8ede1da44e74b6191a61d8446a4b5f82ce3c925a9c6db288d2d3e19480b8967725244654ac78cb6315a489c3f307de2cec48985cd0bae26bc56389ba936f00e44db4b3b87e60fbc2de85c10b6a245c5638910963f16f4581c5c1122d2be62eb8912958f1a946774aa388223efa54cc5d711a5290e36182f905fa1b0485d4a01803e009c8ff49d5888a10cc1298a989297576c7df48bb87de23bc45d47cd87de3efc3e683f3003e009c4a583011292233c46585b50b7a231ca4988d292970fbcaed88ba8f9b588c7228433111a252c7bf87cd008210cc21d848d081e275421d801f0062009c019949707e21254056930f033a25647fa84e311ae156c45f494b92961f324eacea91ff625fe1088a14929710eca7692f31ff120b609691b88f9b0fbc7df46c9a0c614f233dc473011e1474b3641e383a2078c01a460f8cc6195c7ca457f96060d0c1ad8af889b319ec795449d8afe0ffe3e68116860b012c16a82550302431a164d4930c4909de09684c503062b1a11dc03d082650ea0fad2d3213d054e16280c7288d01c617482db260501be0fa86fd0e2201c411d81e70096011c0f0801f0032005c2d0860f0c261854182806f0a86113483d80ad1976054c9878197033a149424581890d220b243bf83e717d22a8a037c4d9060a09dc0fa871100e2103c11d804b008e078400f80370032168430786130c2a4c1c416817107fe024c4a28e7d1da634d43d387ab00a640f43d1806f0222127452191251ee112760fa86fd288e1c4411d81e700961b2424e818913a920b658f8e8b1ec61e9610892ae89b30c140fa8711008e07842d086130c2a388c9838e15048e28dc33686551c5e223471b430584ee)) (q (ReplayFast.packedGroup 6 0x7c31193510d3d05ce3f0898b220a050c8ea92c526be14b412d81729163199c62b47b78f6e0ff2457c0c5288d22b6a00883d11531ea43f08962914b1f5c64e48a3967e4732444c65b04ca4cea43cd0db1075219e33386f70b26219c62f484ba1262e32420c9c70dea15f43c2481782de2102375c6eb06791ffe21587fe8ff7103c8e247f984a21fea3f2c6c32b991f3639b8b5a8f37112c21b8d4c8e5b14c41fd46ff8a2647aa37cc3c5053d1b4e2d0861c8d6b05c43f246b195261524a29405780ae096c84646a58f5220f44ec469f83da07ac0e486b50d25157e0ba94c68a9308044404545888e286a29fc18f08ce059c94744d78d6a1f22222c6b1219d110e8d2883a887700f42004433a88610949be43f3882228121f8cf6d10a23a121f7d4c72382148c5644205803e081410580348797007c1df8202874b007c89a96410e890e8e18583a309ad0d6620b9434869b4d9455243078d4a131ca1e4303869a4e2a160c03f01a202620a7ca23270d00b61ad802c827f19846d2411fa4023d9a085c039131e2b52078c03d027d03560fe864280670bb417c83ea806314fc2098e3e805b1a7c492879b0df1009e1f0878a803f00b445b810b01aa00cc00f80270062525c22287cd0e1e042c06a83590a8a22f41f983f10f9a1c2c37f830711620c0c078834311660b040a790a10d26229446b86c50d7e22fc08f88d281e3035408586ff0e161c4c1f780f086b3042c06a844308660fbc45185490d5a157c3e687130dfe1c3c18388b106b203c60788d4f1f4e019c49888cf0cce3e82183c0d502161bfc385871307e60fc415f869305da2a3418384c5061b1afc6b24307888610cc643884a85431b6c351920c821700b406a83f307e2042c14288b7060e1afc351855f0f9a1de449888cf11ae25141d2869315221c0436986e111660a8445888bb05660c340f288c6861b233c2e688a8860f00cc018801f004e525c01688b7050a035446987710f9a0c1c45882bf0d5e25ac3c44307805a22dc469830d0ee203541838889092e409c43c88a51166053c451835907950a861a188791f423e9c40b864d0e59042e01688b7005a157c3e695af1262042c06a82a1071e10ec7b18fa1119e199c7d3808d152110ee06a810b054200b42af87cd2b5e10ec3fc8a9101aa0e3c45988cf0dc231c461286a3118e172446947f9858222ca21dc8cf05420d0c45881d703ca22a42e688c6854300b42af87cd2b5e03541f983ef07e210ec49f870115221fe43578c7105411fe621d802d0abe1f34ad780d507de24fc5488033003e1fe44a681f08ff310ec01687cd01aa0fbc49f8033003e1e244a9896a8abf1114461443b915a0a5c46742a19ec622b41a288b284330104a4c410b805a070c15080d508860fbc019801f004e00c44519497088a1f34388810b127e086446789311b6e31cc33380d119c5042e0198031003e009ca4b843b088a1f3401688b7068203541f983f10e0225ac35f88d711a60e943fc88bd025a24d40854445805a22dc3b988ce887700b445b80d50e1a1a8c49987cc854303542218031251a0a82078c0330062007c013949701aa110c1f983f1087625ac34988d7211203c47d242a197de228a085c3ef003e0fc401888e109a900b601680d507e600cc00f83f1004e00c408587cd088a1b0436d83b5292e233c150876d0d261a8c46942a1854203541728067050a0a541f583891159111646b810b11861f3406a875712be234a085c02d01aa1dfc54c88ce81e3042c2af402d81aa22a401689551332235c46588cf088a1dfc078444581aa1f343aa894e805b22a4016892d01aa11141f9802708761dec99b930f128222ba4b0c2411ec514a629487be8217154c2ad810b117d235602092b681ab233c06a88d511a5035606a85d71151157e2af88a4805b111400f802d004e10ec0188be716b218fa46ac96101ab0fcc06a899b119e234c2de8b3a8b6b1afc360878281ab03540fe88c711aa233c2da88ca91ab0fcc2d7462b90a23f1206ac43b088a03543228999119e232c2da88c7133603c62de88d281ab235406a80f10efa18aa4d4c25f04d23a02315c8cf11a618ac22283f3087622ba315c62b13330fcc81048af9292190a315c5bd119503c64cc83ef115e22dc4678291127e235406a86c107e60fc44d487370e661a4c45b88cf052203544cc8443086600cc00f802700621e2ca4b80f10d4e232c2a388bd0c5614bc7c649a9915e22dc467829101aa10ec0138999088a110c2198033003e00c4498949701e2190c46592130c5622cc7c38f93069215dc7b1869b1f192696175941a82170fc408584e293431aa47de499b888a10cc1f983ef0d4a076c58749999402266245dc21d117525864b08999926222ea4b0c01f004e0b2616480868967152c259480792c2201a307c66f0c1d262620e940c93070d7c596497bac520b0a4b9c04107f923763a888dc92df11bc9b3496788a244ea4b0cdc92a75257e3518c2c92ab0ed4a9f493f80ce34ca06ac6ef01a9046620b8118927310f4897492f82565552493c03f2b01245e21a8d30921700fcab948fb80ca4342479c2452bfd201e02792fa8ddb1164980400f82ca003a285c4650a151aa62088fe48bff372491042a399d245fa078c3f31291035606a8927116d03564b0895f08860fc421d80d505ee0bbc1da83b3075e) (q (ReplayFast.packedGroup 6 0x2df62848b7c85430a846174359932a0d626fcc1711dc537c671f90d91c89374e106806c9b93063c2bb93049b73117c4a74d8d88be55826bccf77236e3c6a6b2cf2f1f7246547744d6180124a3a6adceab12ba39aa640c04108c610442588d37190243fa6a8c50720b911ee0b6847a9a9f091c4a74d4d82e229626a2c411134d34de02084112b1a12c633684b09a6722043204d2d9ef253fc76a4cff829620f2450c1890f322282616c6ef128d228e22f84631d4514de0a98d2c8243012c16a818102424e5a240c3dd04a21f1c38881df105603fe12a85ed185a1c445ad839b07261cc407f447b8af2141c67f412f825205d40974195907a11ec29b412f817e04bc02381bb18da0654451416f8a0e05bc2404c5d98ba34fa481c0411845137e0cf84de8b0f11c41388587120534c68ac80c5006934b622c8d2582f234923f1c2550fc534a630c88bd0d41349eab78f02814b40f40524d258a324782690c4af1cd533f62868cfc9a3f04b46774d1d88b25952609c0d102ca3b2a4fdc1832a8627ec6094d11807e56d2473c4590c36239c2a34d0788b2058c28b89bf161716642cf8b0a943723bc50d4d05aaf203cc09684c50e1e592a67ec32926ed16766738ce30d25083e22c84c52af203cc096820f061a1c0c38782bf0a2a046c281859d084133be12a8355005e34722afc1970abd33b60d286bc92d727144b54ceb807214fa150c2a120491ac62c486b099cb059c76548c3a2862b522a7c8c324f5096e22b8475011e16842f68623117a486425b804f23f2153c12d43f9825a0fe2670ccd323de486245acd2724d9229e45388cd053222d2556c5af13db4f5432148fb899e44d237cc66b0df10f961288ca284eb4d542eb8aac81cb0724025808f11f655ac0f780e501be03844f640fd88ea023c45e86a123de1c8433c86a319aa24044a486430c7e09d407e83e509f933560f7858920492cbe10f81cf11c128662108a2c8b53287450c85c9143d055601181548b1700f496a83fc8a9f269448081c90b1616a459781f0899f0bd44408902846b060c096804f08aa133c11a90e7061a46042a793e299a717b412a8be49933062c12c893497eb04b45fa4c8d9be205c46fc417b812205ea115d1ad240905ee05f82850586013c12782d502f655ac2cd934e82971f443d481670a124bac64d80970456000c0a54c898b420eba58dce0902ce2c6a643c1671c1131e611e8e1e98e319a4b174c6f8be21aea635c58d1a3931a602595b898bf080c4244aa5849e56c21aac2d503024e620b9c24b0f52025400287e1131644149af835502e5227612580970f5a41843d789d3113a2a9262dc18507a206f262cc6670496487a622c21d05952dfe11e8b7e859713141654c0584a2087402385ff06020bb494144d382622fd20bdc17b236a360a0f1d21909a612fc93984570b42078a341d27b0cfe1a0a549c18115260b54094952e8d0749ec23a816324fa1a0c86a8524969b090490f4b07969a174460243af8e362c1a1ccc71b030e095416a839907360ebc19f4c2f8bda18fa44dc73d113530b612a941c984b02bc89b83e92b5e43ec10d904a982b09442f685ff043a19d433f939d260e5654390882a937f11644df4c13aaf203cc262870f0e2a0b4c47284fc8a6f15dc29b4c118e7a47f25fac4c92a49227644e954a8fb3152465387d887f30b540c0939901da00bc25383f915252fbe260860497d3012caa1433582ee0cd40ac4bd580364fea4e8c5f113a12eee2f7951e977307c44d28b2e960317ac5804bb3842e412a5acc20516b12e2e3368a9a9713115c8834b6d899201348d74b618b1a25ca5a9c13107c206040e14961847a25822cec59d24091dc63b88bce96770a1459bc94526412cb62c689c286d706141b54b1f830612cc84a4b0f84a64dd2581c47508e23a54a728e9695f340f40fb4ae186b6293a565c2a301a12a9637b962721692a663379514952305c475f4a8f8bda33324ced4e50aee20ec4ce903d05160282458c24b116127064e08eb68f0b141c2bb87852881294ea958ede902f12bc40b4a498be61aea47ac8f51d0d288e884844c89f3271427c487990f2539250dc4211425280623a930c93f708d4aba49f78cb656624f6d55125b11f3623887cc93ab51548c449c588e227124e8c51d0899273e1438bba939b09549fb49c9804a017c1a981e8938b14742fa844c938321447e649bf8bda48a24ddc4e309f526e63878acf247526d638a8b88913b163444e44df89be496a4d9c2790c8126be39189ad8dea2a7a4cdc471273e42224ccc01b25c9263e004947692d711c49ce905b0899258e0af80ea910f107439b88871412147428d929e90e31074024887092ab1a542e98a5e92a731ac973494f8cda01042088c56929b4dec04b46338c660a7249fc24f2bf524d68eb8ccc9267198c2be8a5890e3132409889c3011641940ef80ee83c709544388622803f007c0f14931803e311233dc01f0cf524b600f8aca8a9f007c2a74925803e47920fdc01f03f5238600f89fa8407007c10148d7803e27b2086c01f0219234e00f96348207007c08140e5803e03920b1c01f02c5233e00f90529197007cb2648c7803e3d52461c01f222518de00f8636917f007c85848bd803e4d4245dc01f25b522de00f9028889b007c22648b3803e407201ac01f00691a7e20e916684b7) (ReplayFast.packedGroup 6 0x2a8c7f341518bda10c45ad41098bda042422c81510c3508ee7f38fbf1fea36e47bf41518b3e1664084922f084211645fc82090bda17e40a888b904761b048a6844d105618e454281db1506170450d423b984e046c501802c82a3167c2cc858d08b2058c8a68c851ade340469e41098bda2b84084842108ae186a09ec1c1038605440c44109856e2b84104823b02120ed433886870c3a095440585ab0279042611d82b715c22fe41048c270daa17b4084856306360c4c0f545638fea1d0c2b18bc8984f292c7f38e451efe306e9a68ea884770adc5fc85f918360adc5fc820904761b5611c82551496307211dc20917f22b848b3823b056e17b408486d5184e2a1c2e88a1a985338b41088f66984f0c543a14c1f9f423e947cb8db91ec530767f38fef1fea3eac2588c1c89ff138c27f42b7856e1084366c4f124310ade08d8ae117f208248b386cd11b2307c11c825513260adc23a80af137a501483d825905c62fca15bca4f05c60adc6ab8e8d1f423e8c7d28f971ec6267471246cda2ce2b845fc8209184e280c33c86cd04aa42142d585af1502286c2dd8a828d9b17b408486cc984f046c36acbf90bf200b65448a4f151629bc36a87530059307e08d8bf103d619dc4808744983b05c422f921e97e73e847b182df1c491b3608d8bf103d61b343a1423b984e2fcc11d875318512fe6207916711dd1d36545874d1a122fe2525ca4b1511306e46c839e8e9b307c60e874d183508ee7f38fef1c8a3efc11d8ff49d7f35bc6c48d8f18763652570c2090b4210844778ae10ec13ad61c9898318b91d865448a87150a1d847f3866d1efd2b862cf8a030236168447784210b1a3ad412a8a8914de2b8462e4eb58b3e280c08d85a111de16342f6882b16b623647458eb4841317b4128882b273a17fc1044e979f423e8c7d28f970082534ca1d42099062094441585ed0c3a2d6c267859f27c21164477842111b2163474b8ebf07ba2d240ef830301c608241564ecd836e14025a4cb4918b93afe47784210b1a2d7415981df1d6b0e4c62e4e979406524c1594e8f821a138a5aec983174e077c5ae82ab04120c0a745c11b1406260a62ecfa11f463e947cb8c3b808250ea554caa92aa60faa5edc92314990e7e52e8a6f15120e7c543476f835e0702192ca71153a1dbc54d4297852e3dfa09ac21f059e0f6c09a8324824b0494010930320752bbe61d8bdb18792ad65778c5d0ed21dbc55a4c5d94ea1d8453b45c78a36171a5bdc2552c092de65bc87510ec62dea620c905179d30be4a58ab6982f3f4477a93cf1fad303e7e085791f852fc608d86d103d51cbe39780d11da11d0e48089a5044640bc0fe8648852b0a542bc857d1f050a2e1458742852b3e242bd8f80850f1fa43a18287052a291255bcbcd09161cbc60b92891da10a2e1458a1d050e2912505cab714151d3e5f88a850aff1dcc2bf874e8ebb29c454d875d15411b9e1ee839307761b9c6074ab78eda2acc3a88ab08edb1db43ad8ab6981f0f7462e4a0d882e15eca12428b852a0a2c5064a0b985e2a7a2ebca391416175c51b4b8d91a22fda5c1cb9317060d0c5c64bcd979a2f82600d0dd14992ffe1de90de97fb284c14a8a8494b7006c928434797fa0d1c1ae835114b50d1e514834714552ff64f089dd068a278a5efc9010636035257acfa11ec63eac57a866f292629cc51b829314392f6e3a68c3e97b3105493a4bcfa2462f3c3b7875d156d2f5e5ec8fa0979f2abc3ac8ab295eb3e847b18fab0cde2bbe5588aaf0eca29ca450c0911141289e4af85a886af0d5c51348fd950a23f4540434f97be2f3c1a78c0695db0ef483f4ae982e23daa573caff15ea0d0c57648838afa15ec75a8d371f951d9e86e888321210cee19d876718821dbc5ff477197b61dc45eb47678ed21d9c3b08bfc8e9f1dcc3ad8c0e8aff1d3c3b38c00869315fc5738aef06922ba2510c1bb2832070a3eeca210fba287a4f8c9e113e227cc1cf89e287830f041d24cf5808233d2525ca870e9a2a2a265c4cb01d90d5e1ab834b27f10d5e525835714b53a1648085a8803f186c30e8439003d2a9e17481c701aa07ba2d4c5a9069b0d342eb85cd154d39f61a58bde98173d3c4818fc88ad3456c9a0856917cd2f2605780a8949b2f9c13c864491a30d5c1a28bc886b715ec53f42e3949a0b8c1a4835b149523360e681d7006a10e430f48c5abde3e822e4c8c511a2172446640d5934a035411143bd87820ef432240d5a05e03525e5c17117952f868018f0b25123f225ecc17102d63c0a2aed2890ab92f4620b84111c452f2e0b28f5693072f2c9eb898317a20d2c5f04bcd865e3f5c7e88ef5170b117c9e74365981646421afcb8506be2f641ab8bfe86bf0d941af8bcc970b2e145d5835b172939ee128859f03be1f241594bcb87862f2c9eb4b49945a293c1b2834b1512217c52e40c9819200d25a1cb3916920d5c5a147b380a6119c9cd87b3014106560ca94e49ce74374441910e9ce3104470a4b67834a1cfc2b74951951e25449744b4b96ce2d2a719c3c1266d162e02993dd0b16062c7194a27944e28a41a18a2a96cf2d9c3a98b68823300f408c4a478cda291a736c4632ac138ce2c6931f238126762318053007215dc2099231280e267498b8af990762be4a334995932a310a706c053082600e493a9645249d30be54d87611539)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b45ad873d099e459c5fc933908b203fc08d802d2a4602f207fcbf90ec20aac1368302805b296c01640bd873e02067d18f9724623b8a016d50116f5007e0818ed10bda0424016861b08620d24491939d087226fc081804701fe0954086801f03962cfc03e8081006a249449880bd0dad0386a0281d2803f17b4128861b0862248c526877d273a10e4023825507ce04dc8ac81d303a2007c25084fd01c2135a0e9cbd503de2d640e389ec821b0d2408485ed01fe0944016861b0862248c526877d273a10e4081804703a6085c0e58b3f20760434280434982063b4407f82510472095408485ed005a186c22b8c1f08624e7421c93ab0206011ca528a4d18020d24398880d026e1e2c27586cb0d9e45641dd82e301f202f48d780df035e06f21ddd56b25750d2607f82510472095408485ed005a186c22b8c1f08624e7421c89bf0206011c60083bb043e072c0eb8b3f22b224c445d81890f320d221ddc04727160b8c1b3c0f906320826094938c83cb0bd41da83b11a6500b608480ff0206076c016804707ae0f9c09b8acf2399074e24783e707ae011c8ac8300810f04dc9c6402d81fe185c0e9859f0b32040c02381090bda16d4016808f08ea0174683816316b600d437290b909461492016c209021216d407f81d30b421634081804704aa0944016880d0f161e1c27586cf0e721cc48ac9447010e128c0a980c110fa1e64585408788921292016c20901fe094408485b5047209542d08c1f03b6079408180470bf243f404382e3005a0eec8ac4209821216d407f81db0206011ca528208820703fc12a8251047204242f6836703b624040eb861b0862115c5ef80d5183e0c84081878286cf17b41b3861b08ae204a463cbf903cd0d9e5fc80ff04aa094411c858d0b42079460f842114262a245278c2906ce0cba409cbf90842079e54088131425040e86e82e281ff04242f6861d267220ac9ce84cf0206079c07f8bad0872054439894470b3e49ec1f38b5d22b21f2406088c6975b03fc084861d267210e42f6882b273a133c0a88731288e079c081927b16ba23843c54b5da606342207fc1090c3a4ce421c85ed10564e7426781510e62511c0f38b3307c203fa599c047043e073c6988b3e81ff079c0238103021217b4415939d0c3a4ce40a88731099e10e42c68be5193e49ec584820901fe07541679159006a054c585815f22352c2e105832f1f6a3edc7dc8ee9114612062bb95c684170cbc7b34209881e04dc240878a83cf040c084861d2672054441585ed17ca2fe4210820903ce1df45ef8961252a2e720f3c209021218742c68c9f0bda2f945fc933902a2082c0ef81e6873f43744c141e78412042430e8c9f0bda2f942108bf910564e7499c81510e62511c21c85f903ce43741cf41e78bda20ac30e858d17ca082c0f380f91666030432182051101082e86e8eb4841304241f081090c3a17b441584cf0412077c07f420982122c24081861d193e17b45f2842117f24ce40a887311056133c21c8b0b0c3a079c2f6882b273a16345f28b330c862204105820502a60cfc1cb815f20f608241438f74966718ec5994b0b8c3a17b441584cf01fd29d6060926c91c303e418c80c122b2231a081c5ed10564e742ff810289031b3c9c641038212187499c8151020643742f68be517f20fa4210882b273a1cc4a2384390b1a34bc64f8eb51d2e077c0ea81e716ba0aac18c80f92c0212e40869252820717b40848be526722fe41f283e910564e7430e8151099e10e42c68c9f1612120437390bd03aa079c167826d2c02040c47091c702be08241978fb48413228c1978fb71f724f3c7744109821211642f682090c3611640b185171615273e7ba857b1ef11d8e7cb8fa11b723e92104c109245e273c12a8209021208e453a87630b5611642f68bc9175a19ac63b83c304721164abc8b4b012e1ebc3f8829f0c36167c4408a0304e929d6917823a8ec7042410489cf245e11642f6825504722f245d683c514ee29c43b1875114ea29e408d88d905c5320609b8500980f436c79e4b4b82ca05ac764434f98960f141a78c0711b21d4460449cf8212116499c4625996235bc6408d888513273c1448b4a821304243128ed188ea2e562f6939d24f518965ca8255047218940848209171226b611d8883175a34b44d68d459fbe2eac7db4a97952e3dda696cf751ece51346a24bad975a3d8a687c1711f6d2eb67cb8fa11757228c4a74b958c4a18724e7cbad172a1d4c5d5481f903e3b52441c88318963f847da8d8b1fbd0a2614489ce99773dd46968f76965f3dd47b3944d00822962549cfe71fde3efc7fa82b715c215dc283905d15263c02341cf7f047a08ea312c2090bda16642d0859f0c4a08e412a861703b608ec341847502c6343c5ad46838b1a2f2474b866b078a29cc50e8a030b56220413a46258212011c312808f08ea0174057907b197602b434186c120762cbc0414683821218940a886828c4b042410486248043011c17d82e9042e4c0c01091cc8c4b4ce42cc80471da2342410b83008277189409d9264869f0f141a74d0991023422768c061194e34262f6843113d9246648c86409a033f9c7df8c811d51309e5ad864108ea09e25e4cf751ece320473f4ae184fe3072551cfef1f7e4a2478048b9a9a63e5a250c4a11d1d1b5679781651f2d158e90e8d6e856f) (ReplayFast.packedGroup 6 0x108c21c839d16b227b2084c0ff00e217e41d3801f0d7e046c49d86a303d62f54a0282eb05d20b9c3f183230472186499b823b10ee042423a816324f622f421087210a2a15044dd410984f219045ac8047102503fe03885ed1062094490581eb273a046c06040718bf20e9c00f85ed0b3216842cf861300e211c44b5808f01fe24142a4864303fa27b410e8bf9084225f441a897881ff17e41d3801f00de18542f686130b32167c038896b005607a408d8471011e4e742d0858d018203fc4b0879d01a903fe015871b28a621dc55140c1855617fc1368421060501c6038854903be17e41d3801f120a075408486150b4216642c680c101fe1c0c0a9831306920e444b08357183d0e4646c83b70c810c5e4b08b83183d0c4e6b78d3d062e35620a9c40f0ac60e7a07fc6150b3e16842c687211d2e1b841ab40c18bf20e9c00f861305c604240ea8071039e16842c685ed0e361c140fc8349099e11041c880c111a654141aa80fe818317e41d3858d0b4207e4a238153018203fe55180ff06250e462fc83a7003e01c42c685a102121c6c0ef89050c2a0adc5e788d906560e4407f815f079e19ac89f43cf9eea12c4597439f826e140c2228c80869317b499b81d308822d6a0fccd6f243a3afa0e9cb33288d04d64e78d2c80e317b42fc83a7003e185408481d303aa184c17185a10b1a07e42078137026a0e7c03882f92472057c105896104760d243b140718c260b8c99b813700de18542cf89fb00e20eee44089b2873f18542d0858d18ba2b844b088831a5a0d2633583ce826b18542cf85a10b3216342fc83a70e361c1409a8305154603fc75f831302ee42e40a994552a0a056c17f837b26050c4e585881f09160344020866b09123bda0fcc5ed0bf20e9c00f810903a607e418985ed0bf20e9c00f861500de04240e981d50b3e082218bc2470f250826247830305d2082403843138bda17e41d3801f0212074c0fc85f9074e007c08481d50bda01bc0e981350b42261c043c563010d07562fc83a7003e184c171810903aa24042a49337125619020eac5ed0bf20e9c00f810903a60752171c5ed08ea058c47d8b5a83ab16840ea41f985ea0c0a0eac42117f2261a0e9c93b03f20ba41739337184d04262fc83a7003e1854a2481090bf20e9c00f89050a9216845fc81d1884205465428a870b7a2a0a084c5a117f210842fc83a7003e1854155848f04e209b44408303024e046c084885f021e312c5aa410f97062d0c5c685c117c60d2c5e941098bf20e9c00f86150236296c2d08bf908421634503835516aa03fe551802d1f6a15747ef402d8afa15ec7f4401f8bda007c238802d01fe1cdc4918b5b2756042443f8a4c81ff17b407f810f0c35040e79381671f4503fe081801f24fa168408793e1020600b400f84710bda03fc6808a430b3e16642f680fb017b11c410b85491282226c324873f0179043e081801f24fa043c21c8103008e00b400f8471021217b4491861d17d6095440580e0821f10e4081802d003e054430b86c10e7e1cf4a23810f03a249f45ae41d19666011c0ea831311ae4732087c1510d8217fc081410984a21872081c10327c217b430d8bf9005a16842cf842114061d82081c02d003e11c4084810308ae1084016801f08e217b4491810f0c3a094412a83eb063a4e2a087c5ed08e24e7421a8b5b0e7a511c26d810d834615b2081c02d003e11c408181098bda2f7c12882a5042a497430e410388ae10845fc802d003e11c42f68923020618741288255149a264c3b04103803e11c42f6939d08ae108422c8bf9005a167c5ad8a030e7a1d84a23952309b60f7476693710ba900b600f94e700590316b2981c0817b0314349402d805a007c93e80bd0c3a094411c85ed0c36115c00f8471005a0354081821713da16bc55a86790da1040e2f680bd0c36115c30e823904a2035400f8471005a10e4023810301c103567f38ea91a6e3efa05ec02d003e49f4016801f08e217b49ce8b5b099e1cf4a2380d5003e16642cf85a10bda04241288617017a25aa084c01f08e217b49ce8b5b0e7a511c016933908b21684a9184710bda4e742c685ff16ba2a8c081c11b156903fe2cf85a10b32007c23885ed089a271428d86250b8d03560ed8b3308724ce2062c21f042e2cfcb29915920761384062810e817b03ec680402d803e17b4016808f119602f421084572432168499288cf0c4613cc12a8189146102f62f680bd003e00b45fc84710c36187421a823904a2095407f820d1202075c06a81d9154e0c8443d85af0d0e443c8fe863b10060144171924f1c4903fe9c5811b280a4c3a05ec59f0b32007c016808f08e217b49ce896b16b6133c2e386170e7a328c0d180bd03be4c3c0118907067e58e44c18af4817b00b42f68599011e007c2cf896b0c2e328c238939d16b61cf42e384cf1196068c05e94452706008c1698317059e241c0c481b8817b2fe452d8907067e58e44c1896117e63d8c5ce828f167100b600f85ed0bf200b42108457243216849179325119e188c2788255114206243cc96510dd627c2016c02d17f2007c23885ed017a187412881d903ae24043b08aa7137902f600f84710bda00b45fc81db2926077c5ad87610dce43744c18ab51f5500b6463859f0b32459c00f84710bda4e745ad873d288e00b412886171792229c4b5402d88e2)) (q (ReplayFast.packedGroup 6 0x2f417a888112c22e7459c85c1173502f630a85a10bf20e9c470885f062d021e2fc83a7003e00642d080210e2201bc30a86cf010e0bd444089610b7d01c62f680190f9a17e41d3801f0c2a16842c680210e221c3c2108bf901c23a5c5378bfd06ba082a010c01907d200642f682510042482c9ce923308724c7c41885f9074e007c38880bd0e6e328431f85892972108403895f9038902f600c82510042482c2fc83a7003e1c4438780bd043a52e42c482a0817b0944010920b10622fe421085ed0bf20e9c00f80190e221bf473982510e1e28b452e8a6f14fe0d147d28fa10aee3e8a038c1eb1bda108c9c589fd16b22c4a010c0190bda1f341289449004100ae28380410aee05c442a4021803200842a4958f03be20c42108bf90bf20e9c00f858d04a21c443878b48804320c45fc84210b1a09442fc83a7003e006437e87110e1e17b4155848f04e209b474b80c1288e1a6442f888116b6043c21e831901f20bfc26e84b924a500662fc83a7003e006422b92190042023c23a8163117a15046704021803248bc00c80710bf20e9c00f883119c2334c34386db0b5616bc48c40198bf20e9c00f80190042023c46580bd00e20f9423a895f0bda3b4406a40198bf20e9c00f80210e36116403880c91196006401580fd24662aa207ec8cb005211c42fc83a7003e1c0c2f68599273a2cd2070cbf9143103262fc83a7003e008438d807108b2038491987030ce2257c2f6861f06f203f40238bdb088204244a081d70396202c32082f7076625248be868d09c6320403e80f301910426023895f026e33544fd888481fb16ac2109085060503862fc83a7003e008438180710ce21c6c0f280e10b560eea070c5f9074e007c010870300e219c42f68b5b088201bc30a871b12be03f407082cb180903862fc83a70842123c18180e3288e0ba40e38a7504090086010810924fa17e41d3801f0042023c084823b01c104262fc83a700423b442fc83a7003e008405e80e180e20f9423a895f0bda03562108bdf271502f630982e2804301c42fc83a7003e008408480d5008e02f412d80bd08e2011c2f6892302a62fac070802b03dd02f602384710bda16642cf861516b608ec9ce873d00561f2c1c280bd03d108ee2f685990b3e184c4b54109982a035601085f9074e007c038895f17f2108447e85ed0b32167c309896b12fa25e440d85bd121e15244bb40218bf20e9c00f807101aa042402380210476096e10b831b04b609548fb880b076a0a9c320425b8bda0f3c905838512460faa11dc0210bf20e9c00f807101aa0424023895f02a609542d5902519aa16bc0eac6870d4100862fc83a7003e01c406a81090b1a07940fc802106360d2438283ea804317e41d3801f00e2079499b80d50b1a07e430a8109008e0494010808311022724320410992be17e41d38bf908422a1c07f8a810ba2286c18d89a5120240bc9f740ff884205442a4898681ab305412880710bf20e9c00f85ed0842035490580ff12460a94add40d580e217e41d3801f03ca4cdc06a80fd8a920a9432040d58bf20e9c00f8071084209444af830304da0ab2038c0fd0bf20e9c00f807108ae0354047867b1196338206ac071245e01c407e84710bf20e9c00f88310bda338434386db1a162932038c0fd00e217e41d3801f0212116438d88cb24662584047887701a9042607e810924fa0752062c1370189075608481d501fa11c42fc83a7003e17b411d821704b609544f682a7929219e4343872084b701c4084823b01fa17b498f8471273a17e41d384712ca6530c35e8b3e847717e41d3801f00e203f423881d50212011c0a9823901aa03ec070c2550bda34a4070410980e217e41d38109003d076617682fd044504262108bf90212204a0eac07104a2075410e94b903d6162408d902483ab01c4128842101fe17e41d380fd08e217b49ce82150b0e071498f8471054d03fe47881ea81fb03f491780fd22ce103c90c88310bf20e9c00f80ff120a075411c825523de1b6c5e78c1c83ab03f441880ff00e217e41d3801f03aa1a7c23a88310bf20e9c00f85ed1202096c99b82ed0e8507565c49219094e2414992890119764cdc5e78fe71836391207ec07101fa116491985f9074e007c38d80ff03aa08e460f82390476076422289ce83b308ec482832483ab01c407e845920ad03f62fc83a7003e03fc03885ed03aa0e7c11c82550c320764244847502c64e7493d80fc891308ec60f88831a5a111633583c514e50e7e0ea85f9074e007c07f839f0d0611144b08489120a2fe42108901173e2e4c99b8759174111161cf8445091311d42fc83a7172911162fc83a7003e07541cf847501fe17b44d28901266e1d0c18f84210bf20e9c00f8717120a17b431f89490d621a3427f439f83aa03fc03885f9074e007c2f6920b073e011c10b83cf088a1abc39086870db616bc31f444581fe17e41d3801f00e207541cf89050e0a0e345498137179e38cc0dc43cfa41617b40f8858913d90e7e482839d97f20e4621088fc83ab03fc10e842117f201c42fc83a7003e042648288fc81ff042407f4135808e046c49d94050646020a084c0712432459c27885a881ff01c42fc83a70bda042407f8475273a49ec210938a81ff042407f80711026054c11c82550476307c09a866b078a2c1c6014153808e17b4905861f1bda) (q (ReplayFast.packedGroup 6 0x54b450540e184aa081430e859f0b42006407086d103be0e4c96183650d05038612a82050c3a167c2d080e105ce2394105cab50d05038612a820501c218742d0858d00321d1c1058365026e0c14551420b84aa081407080470c3a167c4729491004a0c02070c61d003251ac2cf85a111de10840708a89150a082c5378a0302a1082e3b48296840b095430e801928d6167c2d0858d1a860f74a2488ef084208143a3820b0da2077c1b2839b02ee2ada105c0e307ba42f4acb88e4841311644ad420587ba18742c682e711ca081415581df0dce0e4c1b28333185d081617382f707ba0edc4d1839706ca05dc61741fb89b604320f7c02101a23be2016c02d1fbe15e47f041e783ce1db455787571565079e5508a9d0eaa2a6a0f2c3b5266d078e374876683a7531464641cd82ea0fba0e3c461158d03f611780fc821b11cc08641af803612820a9c51d1821052eb1581e281ab0bc406a413d88b226d2087c41d060d04262cc8bba820f00e415c40ff88b229f207ec18709a103e6326837e81cb1d2c10940df80c207ea06ac2fb100903260b88ae28183228c7f084671d3d02f61478a3e810f03e403ed3df14a21dcc3ad8a7880e324940d7402182ce0344764401f82e2040a00cc5f9074e17b400f8019004201c43bd807d009e168404384750c7e1a7c992858917be5512043c07d0b422e2403885f9074e007c00c807d00421dec2d0895f0b520c6c4d28901128240bc320407d80fa17e41d385ed08ea4e7493d80190bf20e9c00f80710ef617b423a8b5b12be008406a407d803217e41d3801f0e1e1c44010807112be021c2f6839d008e1dec38480bd063625845ed8941088211c490586410182072c4a4868d1d1e242403e89ff11660ecc83f40bd8bf20e9c00f8a2700e1021e00c85f9074e007c038877b12be008437e87110bda07945ad84410192021c2c685f9074e074c6b7921d0625021e2fc83a7003e0064388802100e2257c05e407181fa17b40388475273a17e41d3927a80e301c407e8b89003203949b485f9074e007c00c80210e22258460f80e50f12437407e80192b5e021c10f85f9074e03943c4873922b217b40388217008e007c388903b0b9203fc0eb8a8d119a037c1a340ff803256bc07e85f9074e021c07287890e722cfc0388021042e011c1e781cb124a0702072c08701fa085c02380210bf20e9c00f80190bda1afc3bc80e5011e11d4445805d25be18fc59f8589124a311a072c5f9074e007c00c871101fa021c34f87790d8e1afc10b8047041a17b4010870f12c203942388a8f12a2293431f825909de139cb2f85a70b12245c28f81d701fe041c076815f02120004087814b012e1ebc3ca85df0cda308c78d4107820e1e642248051021103fe45c80ff000204f40a5cc231e7904f62088c231e5d03962fc83a70032007c388802100e203f4043821712c21a7c3bc80470e1e307c09e80c101ca052c1e781cb02a604c4b0e81310dde424c0e384a701de00a405a84a113fe29440c58ad90aee3cf20e3c1951f6a2314a85415383961afc02381370382070c45089251642062209ec5f9074e007c00c802100e21c4407e808712c21a7c0608779008e04f40a5c5ed03ae073430f920b0872293468583bd0d1a3a3c595413d8bf20e9c00f8019004201c404380fd0d3e1c444b08c1f0e1e04f409b840f008e5874849808514a24f7c028847f01fe3a7c12e8f74827b04dc35f8217008e1c4438780f9079e072c09e8931162e2cfa09ed09303121e6457385cb15e62bac1a18afc81fb17e41d3801f0032008404380fd03b22fe42f680710dfa1c4438783912432459c99288a123f213cc3c4951f0c7204f493040fd920226943bc8321137a40bc0fe864081cb35147bb4087810e01c42d4408780e217e41d3801f00321c442f686bf0ef2021c02380fd08ea222c5f3863f0b1216bc0f780e501f103f60388087008e17e41d3801f00321de42f680210e221c3c0a986190d3e03f423888cf151e2f9c31f825912a2162427584ef09ce07bc4cc808901f20144075815f0213258407f810f021246fc81e93cb2ada39da087cfa11d1a3d8c87a94f681ff22e407f81099f6a240c79e40ff88223edc7488f2f08c64f2c215814b0f6903f600c80710bf20e9c00f8711010e011c3bc86bf0592008c028940501f20c648ac81310116103c27880eb02be03f2060cfe101823ee207ec5f9074e007c00c870f0bda1c440108961183e314409781c10c8a062c22e80970f4e1ea481e9039107a027c6bc8e9f129e2c0a060cbab1ef1021e0388bf910261b340f340718bda00643e685f9074e007c30a85a100421bf4388807103be021c047847511164e7442f81d317f2108418b408780e215240ef85ed00321f342fc83a7003e18542d0858d00421bf4388870f03f23a5c06080c9042e03f422081d30e72021c32040fd8bda27b2064c5a117f203fa060c6fd0a92077c2f686150ef22d6c320844103fa26f40e98087876e0d5a038c5ed00321f342fc83a7003e16842c680210dfa1c4438781f9288e01c404380bd8c2a25842eb40878c2601bc30a85ed0ef213c427586cf16b610f42529253005e22d2038c5f9074e007c00c871100e201bc30a8709010e0c0c17a8208810f17e41d3801f00321c3c2d085ed0f9a00842c687110dfa07e4a2380710c2a1de45ad8441010e) (ReplayFast.packedGroup 6 0x38613e8f7f01c209b20a6c6a317e101ae13e88db02b201ac4af81e70299056613e8be10416291448889a904e101ae13e806b029b03847bf406b84fa236c5e784b1120a24ec5228a1d05420a1c09c8911029a275c02090ff00d639c20a8c241176d04960bb815881db00e40208e2e817715f40768855084a02ea076c0390082388c66388411c6d02ee2be888f10aa296428486571eb501be1288033003203b422c871b0e2a48bc0ad806f17e2187c2f7812507c649e44a580bb20420742092c25108b2187c2f7871517e248bc38d801928920652037c03300de03b4917815b04a20064109895f024a252c21089870b060542109c03301da082438d922f02b63eac128821303be0d5a109c2510565056e01982c902b504961e9821d024a499c156415b806603b438d845904a20064a24829702b6187c2f78195832a40840fcc42110f5065615581eb1bda0c3c5f48a8c82b7006412882970e36236c0378599041207e47d081950556077c3598c0d02b5065600c829711b60c3c606819483f308242cc806f0032094414b866903f20aac10d819484131c6c38190930426217a0fcc01904a219a42cc806f052e1c6c91b830f032907565fb8c310eb230d20cac7150e36006446d86b319ee312c0ad8d91151a1314186827682b71dc44688e7c81db094400c803311b603b42d09167243208ec5f2840f0dba17bc8f783dd2892056c0ca900f1d6640247278039054e09a410687b2832b006401988db01da459c90c823b0b4209445f286dd0bde47bc1ee944902b6129c20786ef03aa08340ca8653081e3914754803928cd065680d8195203107561288019054d056e0168cf681db03b415b8251006600640ea815b24f209b40ea895f07c60de4128801912960bdc05d91f7148a28dc1138a66817707ac81286af0175056e128801900de1f2c33f815b024b0f4c1f1812483ab3eac128801928920a5c4a5826d05ee056c98f81f903aa083417e9431107a20ec3d48305041256dc5e5919c8413573c8ce41d583d6075415341f98dc2424c42f86a1077207ac8e0820d2b9e0bf4a18883d10761ea48ce830482b709b44a58fab0b1a1f2c10486e10dbe56dc5e581f881db0adc12883dd2892252c0198019052e09b407682f702b6083417e8461286220ec41f83050f4601d40888cef182e01049cd8ec11cde2e1475d42fd9d863f74731804128cd056e98f8705139a07ac6f6837b071a056c397940885ef194c80d8ec320323f7473182f70082117c5c28dc90b9a3c5c2c58f6081db1c1403780ec84db403c759826d1f9103b62c6825107ba512417b8653286220ec41f87a3060a0c1c0c082d5065603b44a182fc860f118460b804105a10c1672b8e392cc2397217ec2ab03d20edc8f842f7a036406461d8fdc85c7257c0f342b780660adc164c95f00320ae646d81e6856f094400c803311b60a5c5e742a7855616cc81240ed85aa0cac9cc80ed2c3a0cfc24f82f9288d0a862be8cc105410a960968304854328346598a9504090a5e482962d12750a368008579200d09c68008e4d2c2a3c220a6c425029a417466042058afa15ec7e540fb95622acc3a88a9a81c3038407d825f148907866c5900681f7196c070cd9f20363b0c80c8fdd1bae267473140bd8fd2038464980bc81c329cc1468a448067078422c80e1003203ec2d09167243208ec25d84cd0c3a186c207927304a21b8c01983651efe33146e28dd908c62dfa07dc1e108b2038400c80fb2a5a08143418033040e151c6108a0a840f116422385170a2a511c30d4205803203ec0f080e104a20f8c1e9861d0b3e280c103946b040a2fe40a8426d8d6e393a102c251008e087490482cb24d903ee1028683156a08140f0845901c2006435f847704fa09b491a86bf08b216642cf81db0c22453407d844c84db006412d84590c3a18842cf826d04e108160f0845901c2006412894490c3a34bc4f286210b4216642cf85f117f210843a7820484db17c488786e904270be429b42059f5655e463b85470dd21aec4c182ed05b5078600c81e12a5a0384102821304da459c144c40f03ce2b82136c0e1040a25844d64213940608ec2cf82130c39081600c81e12a5a094430e859f14060812103c421026e08748c182ad040e0a0a092c21d024a4732102c2510c3a16842c682051fce3fbc7df8ff5056e30ea102c01904a21874a3585a1040a0874136420597f2108452540e38842038a0f0c0e10032078412882050512168422b91670c36103c371836515c10a261288213847226b2102c25104720812105c6510cd63e1a102c23b13590786070861d0b42084c105861d0b42512421088ef04260064a35858d01c6077c0f0820524263ad2102c61d0b1a0d947d582050412260c096961d2121084e30e859f0032524c47282e905ce0a5c00c861d0b3e2394173874705d2524c08d85a105021a0c109828906be3d8a14bc283055509c6a498e8b1f563d8c625828884db09d43ee425b8e8e1d04173867711c908ee3669166845f10c49e342138afe0d3c14a4209ab9e2f32102c61d0b1a34bc00c8fab1296260c1b083b9179a47040fc8c0b201e09a475941f9865e3a747eb8fd110f23cea070c2551a5e038410482550c3a16842c681f881c3095430e859901c236bc0c28c6f0f89038612a861d0b42081434180e104aa18742cf8a030032)))) (q (q (ReplayFast.packedGroup 6 0x3f2c90086f5017503f6015801901fa19bc0a881d5808219bc11e92470f5e1ea43f88875107a056423085eb04be18cc578415987e6404a0a8d43f040a3f2c79a944302ce3bbc0c089ee81fb03dc2f580f708c219a42fc808d005603b47c48f6d1ba23c82076c0ed02b503de33485f9011a00ac0ad80191f2603b690080f681c73e841e2828504be07e44ac8c090b560a1412f9535178900ae01580e30cb20542071c0ed01c63dd2076c0ed01fa038c015872b02b61d2c00c92012c6605647d040ed81c603b47ba4195857a14347a34159884223bc61a92132a5a236c5d340ed82b600ac0718fb5240203b40ac8fa107da486c7ef415982b600ac90080fd0e561d2c00c8b0f12b210844778c3481fb194401540e380561d2c00c857b0cae038c07e895904be2f020a8c5eb04be22a438c40fd9ac600aa07bc15b0e9600641ee8b0f0412256435f8bf908420752071c0f701c600640ad802b0e9603f40a8826b1ac505467b184590e5611942bd865704161d2c61f81952426380c1948bec81c7054407b80fd1ec6038c11c8d8b1eed038e015815b0e9600646b18747242654b43a088db12b20bd40d086770d0e18744c185ad146a3a2c0ef80e281fb00ac32b872b0e96006412880fc82a300640ad802b0e5611942bd865701ee082c3a5815908b2054470a8f63042608e42f5823704d71d1c4ac81a1146908de11b8ed310de060c78c8165164908de4e5816b124e2c940bc8f18842711644f28ab282a348041288e2313ca0542105c74b0072121c52c883d10861ea441b8095047203f47b1836906ba1dda0acc0f700321d2c0ad802b0e5611942bd865702b2082c08f8e148417119490082511c4638c42f582410a0e2a4449092be82b300e42438a59107a1ea404a823901fa2ba47b140fd956654b44ac82ae81ef00ac32b857b0e561d2c00c825501ee11640ac40f781ee010401585f9011a056c00c80fd0416084c9498d1e84270fb410982372ab63b64207932914a620ea109c2131bdd08deaad840f28723dda109c57b1aa2386a105d2010277321410440fd84aa010432b857b08ca1cac209879721fe20f4421883f0b1a209443a88370f4618749058dcb0dde41ec12c813a81ef095401586570af617e404684650e56056c3a5801901ee047c70a8c7f041103de01c8a5902be18f4559402b805603dc07e80191b7e36f4142815b0e96084c726805d008e08dc105813703822ecc180421380323e8412383c5050a1d2c05e8da481fb03dc015815b003203f4146821281fb095400c8dbf1b7a0a143a58185075e36bc07e8aab0b3e49cc78480bd047a127c56f953d01a1084e07b80191f8e00ac800850700324004109905d1e1206044f78167025a46e47a6421380320a143a580bc84171a5c1f5414d881e556a07bc019005615ec22f866f1f7a010453d402b803225140158f8704163e8400c8fc702b64804726803d0e960944120841501ee11644f2814d1e1221bc0c18f4d0652308c0b28ad704b22b6c19b8543016105363a5816b11aa163430e814d0d65082e00c815b1b7e0826587826f04d6094c1ee82b3011e0f240e280a900c6482c41588b70e0a22ba0abc413134d00ae0ad815700560064104820b00323df2105c45f0af6056c90080190416357412886691751082e22c874b0826501c4d3883d0472209467d89e512e61c542c68bf103cd07360ba81cd037100ae00c820904163e347b186f50055082e900845f0af6082c72a8e2b1aba362a105c413134e09047d442099ee23e7412882410cd228da0abc15b0032055c7be874b0032094c1ee8b0f056625642088647107a20943a589730b1a310430e415780323dc4900842117f2055a0fccbc52a5a2ef20adc1f90412056c105874b065a32d4019420b8e9617e42e2803282b71d2c0ad420983f21d2c00c8dbd006507e63a585f9011a00ca0f5c27d148907863f8950c83a309f45724195987e236c63b40ff81fe129c3e2415b928a00ca0acc9e5187d04ee32887750c6a170c2db83fc826b15f46a640f783c24002070c5091fb501be07b83a280d748645f286dd23dd00ce019806f00d61a7c3414033803200cc03582b901c2241409a40e1808e1854a49813b127502f6258820a80d701bc019806b0e3602f40c180f3025a0b4c51040bd80d648bc019806b0e3601bc00c827d11b6038430a815b1efe09b47d5866d02b202f40eb890110be4f7a0adc01911b60b8c38d8459179e241449d811b17aa0bac17383231a4a1dba070c71b01c23dfc13f828b146e289484282911455038638a871b01c22fc45e78885210a07aa070c71b04120b8c5e7890502360a1c1ab8f62810f3f24807832d1d6501f64ef89e106962772035c06f006601ac04382550c2a4c9400c827d11b603840ac8bcf0d46241408d8721017a1b8403e8f62810f01ac037801904fa00cc46d80870b42115c90c823b0d5a12fc0f392711efe0764145408780d601bc00c827d0066038400c88db05c62f3c482893b02360a1c17382a51ec6217c1ab406b80de006401988db00d6095430a808722ce08ec144408784fa236c070808702b3257c84285a8810f2f3c35189050e4202f437080871ec501ae037801904fa00cc46d806b243208ec5f281e71efe0a2c0ec91fa80d701bc00c803311b601ac2c6814d01c22f3c44281eb1d0a269418d902f03f1) (ReplayFast.packedGroup 6 0x4ffc2c6859b016903660da8fe6806b00d406c81c91f423f7c37b8249007205c4a4c41c9806a38ea06fc03f293103665fa8e3b1fbe09b411f8da5231e41dc1e187af0f4e09647f38d851b123bdc4e99039220a097c3778fe50f161e1c23a86cf0e7221240c5819723d23cf201ac6610069035e0b8944b0d6902d66c28d89229a422c98e85471dee1bbca5782c0804f1c4c013408983320ccc0924035847e10740e79087086e10e411990ed01be129c26484b7098e01240448dcf112a2ebc10f80b50392547c0f88e8f05b600d464040b585162e72044c41d039e421c21b8439046643b406f84a7099212dc263804903961a3c0e4951f1d1e320412b8137164e00d40448cb900c2017c08d82cf07020e2c2d894a505fd00d613886c7086e10e42188137164e1b4483e8201043e00d421b8431026e017c5ff9158806b00fc1f0820d0682169c01a80b515da4b9c49b87af0f56057c3f887950f820a6c14f85dd01b2035c1d0830b0b2220620e5c1cf0466037c12b841d026e09dc8438437087210c4589841d026e09dc8768b27096e131c02481d7042e072c4f68e8f10d6320436883e10512227c65a4289843e08342648271068212dc26384a7009201a48fc87010f0e1cd48508b3f22b20e54498803502be02d401f92e70f5e1eac3f887c105360a7c06b89a9059a55fa13bcca71292430a0e7c23f026e166c3ec841d0466037c25b804904ee2e745d48921123e16342df81cf1d1e2e942aa8559259d09de06f8233026e012420e859b0fb216348b690ed099209c413b82890bc2254a144c1db01120184144427788ba09da145c5d30b722cf44a48bb081bf21c44e1841d0092101c21b8439086204dc876916d0466166c3ec84fb035e037c144c58d13da21ac1388277a936227c7554271846e39aa136ce9f04b7030444f423788ce227a0d7c02f035d08ce7bc8fe104da08cc11b8fd304e2396211bc25b04673fc47f0826d04663f8413682770496199c71f8237042200e483b8475249e22c412c8051084a01dc815924117ea062c143cf4111263bea13bc4171c7d09b613b8fe1050e3f4c336826c850f09dc12dc25b1fc109de7f08ff1041609da13fc66702e2227213bd0ed1d4509c6428803d148e3af2136c851082201045828ebc84b728bc7dc42379c7e1bec7f942339c7e4d34751421386b2463a105c463113d081625393c31f4d07e632785e304ca11a452f86950b7618c20f0c7af0f5a274c83093d2836b1c4c16c40e38b26010412594af284501ae12585e5220a0974a5490b68063078400c874b00d602f40da81f90e5600c43a58295003202f4102874b0032095407142058036115c3a5801913ca08f45db41f980321d2c03580bd036a3e1c800828d0a0e07e43778019051a400400d8457047a3f6c5d48f090c2a48120fcc0190e9602f40188729003608ec577406b80d60786917801a80d700643a581e111b6519400c874b03c2236c0da801b051a09443a5875d07ba01aa0f0c2510da6006a018c74b00610756a968ab4839b0f4c06a80a8836b19a42bd8a9a82b709045a74159807a104c87f40ffa6ae1ea407ec83d105d03ee295925e8177116402093cd26ae08e40af861d1a5e52c2018cc3f2a5a236c12d833a8057091c119401b80563f840ad8031017621bc00c95772a7a05fc07d802b1f4a006c07f866f048e3fcc2308fb9008201e40e380fd081e24f207fc74b258605fc7d2817908b23e4c76d865702d62c9463b8b150e061d7c5648afe81f7116439340bb8056056c00c80bb1f4a03ec33783c5048e3ee402093cd0f5e1fc414f829d041a09647f98461038e01e420780fd146a29cc0da808a81f73e942fc808d1f7201047f9865701f603fc9008f210173059412083291846026412c87af0f4e28d482f9039031602e207fc0411c3a383c64882410652308c12c82510ff20abc5c794bd105503ee230865702b103b60b2919c817700c4015815b0e96006438d818501da19bc7dc8ff308c202ec07e826b01f503f6230942516fd03b601881850e360064b19845900563c847b68f930cae118405d8e1d0a9a1414697809d178e08e4aae8eda8177010438d841301fe5662018c02b02b6006405d80ed1f86401c7fe804101fa3e940b880311f060f141238659013207843d740319f4a065c90080310482319c782812d039903f67fe8019200e36cc6d8819701fa3e0c11e81d51c92435421e923d024a3c1419391b1208a4d220eac23d0032483c80340fd832e0f74587967728ea36d2076c15b00563ee40768fa501fa3fa20acc24100f103f6020857d0dea05c407e866f026a0546212885481fb15f402080fd0cae118409a40fd80323e4c90082411cb621ac0ab40ed8032056c01580bb1f7203dc07681d51f1103b600c802b1f72075407640f782ee065c1ee81be81db03dc23080bb0cd215f42fc808d005603b4a21882d1db502ee015815b01763f0c7fe8f49057a3ff407e8fa50032003c80340fd9ffa0fb40208019200e059c07e8f83047a17ac04c87a710d61efa07ecdb31b62082205dc02b02b6006407e8fa5189a02ec12380970f5220f40a88159138e3fa20a8d43f15323f2a05dcc4d1f4a02ec0a8865708c201041f682410bd6026403c87a70f7e07e47c492011ca107e60078cc724023c820a8d0131eb615f437a82411b5102ee6268fa51eda)) (q (ReplayFast.packedGroup 6 0x135439281fe833b3bdc293800f021e08bc7ba410f808a04dc20e91d9099226242058437033a043c3e688e4845f003ca91899b08e204dc93e8fe70e6e08bc1f08181126e152c0b781a504f34424526422f801e3f9c22d9315008a04dc2a98069118a3e8412b8279048e08ba13cc99b026e49f41458c5104f20bc417481fd23990a2e49a8ccd0366112c27c422f95ba2aec0fac3ff0b0106760228319064207d20b7c2d70995057628485071e81052e243883d0f52368c7f6948d02963ea20a6c4630a1d04be13284690bd608f4454901f0f6a0a2a007c0350d3e003a08bc11716e63e6208bc1711639036606c8f9902ca3cca06cc17116bd02ae2089230801f1a0c0078035003221ac05580d91ece04dc0ae8b091f723edc2408ee881b300d400780ab0e220f8400c8787242604dc0ae80d904ee045c09781771ef23b547bb88531e35045e58480aa81b302ac38883e100321e1c909886b025e057c11740ab81563d9c055801910d63ee47cb82470cda036477482a5007e487c52c85771f6e11643878c771e5e4a140a68e9081b335bc7dc801910d6036479786d5012e487c3d3840f21b6255c74840ab815610442a840ab81563d8c13b801910d6045c7bc8ed51eee3df43298577095e05ba08bc0a7008202ac13b83ed026e006403480cb1ef234ec7bb8f7d152e194c2bb850726322b0c9b581170bce17a425684a9242102ae00c886b0082067415c80ab059e196c17185771a9e3e92171ca59288637e2167cff30d523bfc40b8fa88573067400f822faabe4d5a0cecd4f1f4506562bb801f14b102ae00c886b2a420364253856313ee368a007c0351fce04dc00c800f0156057622c869b07c2061428b9593108d02ae0078fb51eea3e8422c870f18ee55e45678c13048e02acafa923b0b1a371ca6784a70a8e076c69740ab8e1e116435c854511a9003e09b800f015605741f087110f161e1c365819d1ed23f0c7988eeb032a07040c5823d112506767ba813702ba0064909812f02be08bc09b80190382062c0ce932b0d12138c26a84fb081e0ae477b87cf1e790ae611e8d26845f3a7c15c8fe082bb06240dd818b1eea3e841238fe11f623bda055c01901560f840bb87110f0e484c097c255072d02ae0078fb5026e0064091819700ba43540e080ab029a3dd45eb8fa1087a02441238cf511aa129c2c6822f24161dfc1be84fd035e0572091cbd71f423dd41238e9f1fbe3bdc7f2865524624a242e9945c820b3484755400f826e04bc082800f1fc1041668c8d771b5a3504567830d164e059c38884a7081e3e841238cf4801f2d4c0978045026e0064082800f011e44a402e88bf024654cc0e0412387ae06cc88880aa820b011409b854b0376070c92283d722b2473459f8045020a048c93f80e90972077c93988cc801f3ed44628fa105723aac73c800f1d610ae69ab8c070f4d04be00c817501b21b143608dbf1b5a350456787111f4219540b882891b650366464812e806b00d406c8f7a854f090c3ff427788223d9a119d1c30c15036613b80351efe036401a82a704660ae422f82cf2c06386a167c5770cbe2a6a153c233057209dc01a82cf22da0a9a167c2a7059e117c7bb8ed50aee197ca2142cf83020b3a16ec6010a750b6eb0b8f1a859f04a420e84c9217e0ea40d784fa854f117cab18f6684ef00d41198277054e3dd4122845f2ba6385a153c2a722da3d9a153cf751ec60a9c7bb42c98c964e2213bc23304ee0ae601a8f74856f0b749e642a7848a141c2bb80d684ef117cab140379ec63ddc54b86f70f0900d601a8277006e3eea152cf9702d63ba210fc87503f100de10f8277006e00d406c8fbe8543092c973429d913e3a4210fc03504ee087c586866720d9087e13b821e852f503c3d39066852300f42ed42778466363413b4205882219b44a78041048e0814acc428d82f24dcc0de90a913310a2658a8b110ab62c9213bd5671fc500de01a8233006e09dc7e682891f8909de01b803504ee27047368ffe8517000482a4277846609dc144c577171509de01b8fe28403140c280849b1d1d00de01a823304ee00dc144845f1f6e38b42bb8200806f09dc01a82330512199c22f824b1f6e15dc283944128862bdc06b883d1dd200dc7cb87a902520b54b0e809702ce3cba144ca2f04ef3f7c10f823304964f341f688510f62179428380c11071087e01a8fb48203087c080426d8b26356a0b9c593251100d6136916d04da08cc01a817308be3fac2bb85070cda09da136c173046600d422f826d1c8109de2439443107a20ec3d48833291a3e9c034813704ee2fd478a427787c22fec56182cd022e0c2c2b290a5103a4d0a138d48d1f4d09b601c866d082e25d210fd0c50ac24b2a10bcaf7107a001c8ea41b59dfe02fc7a24173846600d40da824b0cce117c0b990ed22da117c2bb889f1d4105ce9c28af7107a001c01f87a902e6025a100c03915ed06d601a81b50466117c722803911622bdc2078577209e3fba0f8d2c113a9073e0c090c0836b08cc0da8034839700fc6fa41b5809e072ca6a904f036a103c0e78c550469073e333845f090a20f43d4824b219a051404b41cb8cce117c0e58e3d049614420e5c6670393117c2bb85072882267ca7840d9830a0f840139255278500d601a8fe2816b08f4a3c40358cc200d406c8fa1049213042668455009e) (q (ReplayFast.packedGroup 6 0x315c9d6819b2afa091c41e80811f2e1ea4412870f0175022e77f927d1cd20cb47744087801e4c5402c8021003249f402d80870cda01f2043ce911d4e39dcb3194011d424dfc41e407da75a20f441d87a9207a01f41328889259643d4000818b0472091c049815f0dda24dc1f0810280fb3ef47a2855126b23fb202dc00f00b2008400c927d134204bc2088e90804300847bd8021010e01640078f7f24fa01a409b8ed51cfe00fc231805b22da3ddc9ae87a72072022c7be864d27123d8c17083e100fa3c6a045d16d1eee4d743d39039007e49f473f90d91e3647a40c582450bca575c49a405ba4fa39fc2318ed527d23d9a010c087001e008402d8db71dfa49f47528ff9011604bc7fb408ba2da3fac9ae87a72072367486c8f4323d2062c443405b80b20084043800f0cce49f4034813722da082c6568ea91d4239a413f935d1d1a016c3d382e107c23a9c81c8e7700fb53e48f488e3059a259202dd35d02da04dc20e8b2722da092c93e84710e6e436404583e129ce1bbc38681e1019210d45048be7292a08bc8f5402180b2003c010805b1f7649f47fc807d1fd5016e02c800f24fa016c74884630539016e51780588043021c02c80211dfa02ac7dd402180b2003c93e8123001e04dc02c808724fa016c1f082050042092c08780970f5e1ea443a883d023a199c9d6841103f23ef2102c19b2af9043e125866721b2539c01086ef012e1ebc3d689d30fe241843068609084e10b42f08c590a7a33341fb82591dd23a4414d803f2c89016e33385270496016c045d0d903121e6487c405b8cce01dc293805b1172020202dc24b00b5021e0078087011641447bb808b17ea021c7bd8087001e01640458f63021e3df432f8f9a8117021c7bd8087001e016493e8e7f2b4e3d9a043c08717ea022a0ffc3db07a20bfa0c6c20b1d4104f60b38ad900063582045c08b1ff20164045800f24fa048e1058ea881170164043808b02464f047f54123a78228bc7db408b801e021c02c808b025206041f081bd03164c5493e8fbb1e863a94208816708c619b49b084848117022c04340a788c64a3a045c00f025206041f081bd034a062c02c854b262a49f40b7808b014e04765178e90814f092c231936313a6029c0b38a2f1e5d029e125866711f22c5404b8c590f4e053c4d0408b87c256bc93e84710e6e03245264087801e01640458fab010e41447f7827f1ff1022e0078087014e022c007808720a249f408784c91d4207fc7f6408b810e003c04580a79b6e04a4022841d23b2137c4c48d9d086210d43679495167e4e32045c059001e021c13f866720a24c5493e810f02063a3403b8fa912aa3162043c087001e01642a9866d0252032c03489d7093a2a6a043c00f262a016404385271f4e092c33381031f2e01dca69921e810f003c02c808724fa091c7dd8ea508c6253a043c05902521bdc1248667008a52340b890b5146e1eb4213842d20c2487c29e840f094e419404581d701dd01f675284630409016e02d894f1f75016e37b88671ad63a442b38fbc80b33dd403e800f00b2057c02d949f0a263e848d082ce80b7016403e8019001e49f402d8eb3200605b40b382b91e9d016e16b83e102be016c0cd893680b703445848ce51e05016603e800f24fa016402d916d0032021a02dd16d293e3e8497e8513027a12d43878acf048e3ed44738d8524e5016603e8019001e49f402c8eb3025e403a02cc00f00b201f41f0927d0aa604dc74f80191fca0d0403482650caa09f408e405980fa003c02c869f003249f40918fb480b33e84123807d2546003c065807d05163ed493e85530082029c04c87af0f4e1eb443a903d20c20bac02d8fdf0a12016429e8dc719ea14e42c0885d11323a7c13292cb11ba19542dc863480b349f402d804101321e9c81e87af0fe20fb428484ad095201643df405b88d23a7a02cd27d1d3e17a42f3826520aa4b2c6c3805b00b2063442d8655291e1e3a175c0191fc90b9e22a91dd27fd0b860cd81372af90b5e462931517ad0b3e0b2816b1e9e4c5478542b9a62a04bc784428b9e7a087e98a8ef683a3164c46a419d8cc2038a03ecf75033a01f4007813724fa154c03481d1068209f47f38fe507c226a432a811c83a33f8c007927d1f423f9409b85531d3e091c0e8815f012e07d610f87ae83a3099432781f502d607420fac64f00d207d40b28ef71e7a34347ef419d9eea003c93e8fe700fa04dc2a98069033a0d041f0827d1fca26a408e864f025e3aba08ecbc1177a2b042c0830b10c2047424b82e0833b01f47d08171048e06747f241ff965a297a0facb1503ea2af20cec0970f5e274c6af8fe280fb003c93e8471133601f47f38d850e6e3f7caa9879b149901f6007899b08e249f40ce8fe70e6e01f41f0936929ce1b2c3778d850192293414587cd077a1af45b3815f14121414275908726ba1eb4830853d095e3ed2064c4472a26442203ec00f1fce43640ce80cb0a4e062412b8fa1033a149c007807d201a1c8c064407d84ae3e84293899b08e249f439b828b0bea17cc03e84370092107420391f9211e09045c8407da4fa11c439b828b088e544c2fa844b21b2078c12b8fa10196149c5eb899b08b613e41f381ff22121b2c3c08a8d00f90a2e5268bdb077a24da117c19f133611c42b490b30d9e4da20ffcfa10196149c33e8db71ae6) (ReplayFast.packedGroup 6 0x11e47cb88ef1a1e01f2071c4791f7a006448a90cd0f5e274c23c80191f763e5c37b865f21350376326938881a7034c4a280dd049e11e46a183dd0dde0cac193882d01c63784703846302ce041471a8019161238dc71c85eb0886271a082c5e5048a4a6c32f8005216d038e07189d9107a20ec3d4903d18860412071c24f07ba0cac1938d430dde0604065847901c60064552820d0072105c08392af28ce059c32f8f36820f00e474c82450cbe42acae940e39afe35f474d8f3908c6105c0b38c430f4e40f48d2810704520aea06ec0dd08f223bc070c4210ca62a1206ecd6f049e0372069c9450296034c774935d0f5220f44ec8e2c81a7093c0698d6f01bb4bb47de40d381a60f74091852709164d743d4883d0f4e00fc06e80e11bc238d470384630bca0914499850923464ef480f8c991c71038607080e32c063a62071d35d0f561e8c3d3903d00a6038a0a5c94501a6093c0bb8fbb1dd204d6122816d13b9048e7788e671be60476122810388c6574a070c4631d2103767ec8e3728263a6a069c0e101a605dc06e810302da399c6f9810fa24a21144ec410382064d743d4883d138e1e9c2f5846113b238e43888653288623e42948b2281c70aec12c84172192083485e40e18a4e122c06985eb08c20374081935d0f5e1e9c3d4905f207a20f4082850901c61efc009823104d20382082ce07224a39d2081ce67294637ca071c5090bd611849ae87a70f5240f48d287bf107a089c00693cb01c327646f040dd9ade0822069c47900323ef2067d4431da903168cb87a722ad02eea3585b116b2037417d91ec817342d421680d6815707d4150408b87da486a043c4611d11020622f814c80d7092c4264049849607d404a40218b8e24b2007c0210d3e01240108019001e006c035927d1ece39fc7be84630cae01040408f77293e55ec7b140818afa510c09a8a591daa3d8c0b382da80d701247ba405f9fda052c2198efe80b7091c01f816b20e50126010869f00420064007801b24fa0124337827d148a097412f8ea680930084007801b24fa3a7c010812f05d500860248f7b004245b4007805b0092008433790ed1d4a3fac231857d1532510c41e8efd0f52134c138405b9fc60126010916d0092008400790ed00b6198c7bb8e7f0afa118ca2184871daa20f426987a9152e432a02dc0490042016c0078f810de243b47408d41083a04dc69c887123b659bc8328ed700c2017c59f816d00d607fca8280c51e3a3e0c874936f24dd01ae378874b0e4609145628bb500d6075c0698bdc80b71974007404980b6003c01090ed00921bc40c64049804259bc00786650e962ac44828665156208fc20e81370091016e00780210e9604dc20e966f00b6241411f804880b7003c33295c11fbd01263a58503098e1c7436d86b3286e2f3a010c0491ef601247b380490042569cb248e7e809301247dd80492c920084007866f1d4a118c208910080930084024800f0cde016c3a58d6f1d2249f42a78fb904d651647de405b8416008202cc6d518d20a92024ca2f004300847c2800f0cba00847c2824500423e147b4805b0092003c76b80811f02061402c40818cba12bc122806b82da1bc48d8890b0f5a10b4aea405b8042003c7b48f85048a1974aef8f81277255e2024c021001e3e1432e800f00423e147d086f3048a1e7c7b4402d8e562c92010c021005a18ac757402d8042092c0168049030a4a9c74f813710a249f49898eeb1e623f0c7d98bc680930084016824b001e199422d8049001e016c035885124fa303c7e08eeb1e621bc4070406b9d263aac7358e792b96041437885090d9246c202dc137001e05dc02d88511f823bac0438db480b709b474940498496003c3328137030205bcb0b804910a23ed2024c74b1d263aac73c80410de2059c6d490af164623dc2bc85e30e3a3ab44e28eb0805b003c7d086f304920f1433280210e9600b4024805b182608647498eeb1e6200fc05c405b826e14640bc9455262602ac7d08ead1cd605ac5918aff09b20794271828880933e84007874b0092060c686927d1cf2059487c402d801e3e843a587230de630f4016927d1d3d00867f1808b0042003c332805b0176061403586ef221a45242188081049604dc0cd821f26e20a8427287af0fe20a3205dc00f0cca01ac3788fde810f1bc404340ab826e066c0bc81ba8117003c3328fa10de601aa010c05b026e008491f800f1fbe199437880e31f69008698a8045001e19943a58fa1078a0924379802129c25954abc80f30862428c357871f0db615ac87081a50ffa2f3c5cb81d709d60d9a010c00f0e962314010405b80b63f8a043c0870712221455f8adf019e2e1a043cac5176a2c8c067838117b9020677b866504960a8406887af162a1fc43b590ee80b7026c12d40598b260ada024c045026e4b32010c9ef15620604391400f801e0084024869f24fa00647fd8f7f1f7e0cb4754404980b200842fc808d001e012402d407d8ca62d3202dc05900b6008400c800f24fa39fc7be8f67008209dc329882f05a2598cac6883d0b1a08e43d4861d26ae1c4454b405b801e016401085f9011a016c024c41d08ae0124204859716de04dc59391f90e661bf43c087870d9e0f5c8ac91da80b701640108019001e49f4043808b00b619b403e8e912462598c750407d88c6022c01f813700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x40e23194d50982115423c8019219a1e9c81e82bb232609640c581031b3a3d0c0c78ff122764ac449a8221030a136439e93e2827b11e400c8ea11fd6091423184790032574c7f54081a332005c057845509824ffc4409173088e17d498d8547030a1aac612871e80b3001c23c808100b200e47db8fbd11de10844ec883d0f5246749358fbb1ade34145658ee880b302047de8007010204f40a0845900b2094c38d81851a5e153202cc6a500b246720a0c417007205049358e988283194c01c846102820f74a39414188c2194c48a8c56827b3a540878fce8103001c4a28081028248bc23c932110d604f4b018ff6827b535401c8235209e04f40a8cf431dfa0f6432993d0828300e47f6841713b220f43d4919d24d63fac0af916724324c94279931303dd04d690983928247118432b8a588103001c040812302a204d40a88039028105460a8810f245e3fda0a8c5131302057ca40919c8257066c8be4081800e25140918039025602040a0cea7209e04f6207926a810302044a2813d1fe6178c3268d95098253547a082350c0a3bec43687b107b104f64a294d5027a3d1481b82351dfd04f601c845508f21934827840f2b0651cc12683dd22a104ae091812b026b48bc752412b824604aca6a922f046a3d0c81b8efc825748bc7f841239fda3a8409185331fd5048e6c7880681bb120c41f87a3107640f401c82bb2736096410683e90555035e909863d0e220e5a01bc71129ad001e0038e17000e035c06e80371ecd01f6a808134806f00e423c80191ef634f44a280371e36059c64d81230f523dfc41e807d03461cdc07cc87f02a64ba450480e38a36033e02793e3235a1394204407d9ef63de403e9440806f00e423c80191ef6149c095944d1ef201f42bb803701c6033a06ec0071ece001c06b8f7d007203747be808f01f211cc28f813d27b63dea09ecd3d128a49848fd921881f33df4ae18f790aee118407c40d7800e11e47b38e7f01ae04ee00c811d1ef504ae23c80191ef6436498a8f7f02a23b5206bc0391cfe4e847be812b01ae037606e8f1a81af4c5476a935d01ae1e9a095cf7d0072014c7bc85770a7e3c6cae180f98ca6033a06ec6a5193502267bf86f102ce3c8a043c30921e101f623c8663006900362318086800f01f4044800d128a001c23c80191c8232148cc913725de53f4011818b032e32940ae8e09048a0a9c4498e251bea04ac1aa4007801a251465b8e43000e3824006894501ba04ec720804f049e03e42bb93211c7d03e61228167123a178c326850929f21fec07c413b8276037671280c982ce14240ca4007800e32140a640079c8638940b880c91c820374003803f285e37d498a8e3e819338940b88e4308f2090404b87a9107a2fe4997400d83ae078423c80191bc63824720800d0afa15dc7228e3f128e1bbc0a082450bca197c856400d9c12142423184790032390409e8e3f02f6198c72281410bca1ec441c8007001a03220bdc17b1c1104f6231818f2c4204f40e441e183ae07842be85771be1078623c81d7003239046f1865f08c611e400c8e412886121c6fa88ff1079075e72181e103ae378a0f0cc85100d075e2998e4082f705ec243800719fd06562f58241065210ac6e6413d827a213c16e418d861e080a0bdc487107a1ea464d8e08818f40f4134949d06e1022603e8089018d038e05f81ce811325140718088829b0f740cb8db52cee049c66580232a0904d628f879121ba47f2071d3db01c6276441e87a9233a4d740b88ee3264a3e9a071d32101ee053401c84610a4e04d47a086530aee4c940f78a588113022401c80dd01c63a344ec883d17ea1ea49ae8e6881c700e406e864d0bc611840718bf5082e2764a33836f107a210c41d87a910ea40f49ae862f19ba07da071cd571aa6038a06bd03d2b3d02264a280d702f61a94621919d26ba3b240b88efb01123b8a0bdc04d025a13248d79325029b3d0c09ac99513b1035e01c84610aee035c09a814d0ca60b8a0a6c62708f2094c027921922ce16845fc8b5109ca13c43e38b85186e3c047348cdd018504d6230915f1df9035e01c804d025a13248d793251d4a014c29f8f42818f01f40638945029a06540c6803908be15dc28380d71f52093c09a8f4502ce310c4478a590f4e18042fd88aa826b093c6d1817b02ee04d477f41959fee486499284a71dfe4c84a7f8ff2831b4c847f9414d928a041e89b81972332018c02892ef252209cc083814d21f61f940e2414d8072105c32f818d1fea05347a0418d8072149c22f9463032a0834af34107a26e065c977847900323fc4afb8f42818f01f408380c7023a3fdc6d1880681931794122915d203e1e9c12c903d253224d2063c945023a00e423c801900a6105c0638ff10aee14fc5c293171e863bf40888b6c818f11e400c84631b2e36746cd80c31ff20fa44a390d926d23d0c3518c4301921e9ca778ccc8187105c01c84630afa19a45029317132e2be2044c19b0a3e5404aa78335018e46b4127851f0112030ca80410788f2034c0838ea682a305b4091414d82ce048a06bc24d01ad052e12795bc824715f437881511265041e01c865f0bca0914ae990b711461bbc37889471d51041622f960281c700e40298463082e504c32f946306de20f441d87a9207a4d740fb40d39d4e0064752407d81a638b407184610a4e) (ReplayFast.packedGroup 6 0x10422c82510256048c707824101321ea4070883d0c8e384a095c25108f200640208e5b1aba026446a87a90b1a20f48b186471cc5048e1288459023211841fa84790652090408e85050d721084425411982ca382207ec0dd01fa04640bc819b02564374504856f263a31dc2748379037903f606e8513003e003400383f508f22b4c00c84591c562f44ac580fc8233001c00f92f301ba007c0068007023238440208c2304b22954b08411988f2006468e81450185037606e801f001a001c087d2f31c81037600f800d000e104406e40ff82ea26c2078d307261656bc15789f9037d037608c80f1024611e400c810f008211e400c813b1c563e94329857701fe03744d5815f017e299209dc479003205c407f412381e204640208e3d14ae074c23c80190276048c712413b9cb65624730412387da486c71f40f1823211e400c80f0823b0ca412085eb1149046658d84790032030a087ce271caa55ec6f240ffa6ae03fc3d48e552a8e396a078d31501bb074ca8580ff2b11030e07f8e4281134c3c3f58a5500ca44c200fce17001b001c23c80c3001a02247bf88511ef6198c9d0801e814f11e442893a1271e3dea044c74b001a11e40618035000e11e4061800d10a202244a280a7094e037437f849b0a2611c48448737102a554c078870b04f103c624d90d90e6e11c4a73878107ce1a9c884856881bb50b4413883f08f2214420983f52a16057c8b088f529b23a22053c00d01124f0c7b1800708f2030c428803d128a037440a90d9031603c473f8b4b00a6029a078c815033e266c39b955308e245540c1843717ce4634aab40dd800e00340618f7b276e3df2061c00d01860224003847907ea03cc00d8f7e818711e400c800d1efa11840068089293e3d8c00384130482598c56680788113003423c810f1efe022414a8007007a104c0618f8908be501c41e882507fa03c423c81191efd030e0068479021e3dfc0448295000e0fd408e8123280e030c06e412388f2118c22f83f0818700f420983f507da11e40ab9407107a1ea4412935707fa14ac40085fd11ea35246a380c2823b001c0068479021e3dfc044811987ea006a078c5931f1502260068f77001a043c7bf800708260fd423c92310afa0464428845b118204744e2808901e23b72044c123262a04b40c0816f13d61c740448a9e82473dfc4d78f62823b183c54d411988f2006400384132462003476a800d000e00f498a8f7d0afa048c0b38f1a821f043c0068007082604647bb8b0924623b5208cc00d1eee001c0068f6302e24d5c3d4883d021e11e400c882f1ef9043e006800708f221447bd811d1cfd03c608e8e6481c31c3c8b186211a5e2b3c2a3858518dd0036070800d000e2514078932108f2006420983f50aa210840878ffb06b63fca087c41308f20064435855108b2194c2428079107a08e43d48cfb26ae1c6c38188db0e4e0cf45458a5d06a259a47d2410783064db48c08d2a820b09bc9a540f388261542078c0e1001a001c4a280f101e6462c7f88d9d1dfa117c15181511e863fdc97f897081e7060c262812d01e6425c8c0830d05a6073207dc32904865682078cb3701c30034003894501c2104c00a84790aa200ca070c00d000e104c00a80e108b211e400c85132b1620f44178ea681c3104c2318e0d002a598c22c8513293e562c41e8c7109090376a81883c80b31b041e5401f8b260562006c007082611e44a2800d0032005408384790032462c7f5400d80b20034003894501c203740788413246200f49908eff1fe650eca72858d107a1ea468f935714ae007a078c03d08c2104c1f6882f107a1ea4412935701f60fea06ec0dd1fed03867f680dd88260fd423c80e080b3001c082810f1d4e104c6cf923108c6014c08c8e0d047203c43348ffb08c6104c0298119057609647068239007a0fa406e82ab00b20834412872d255d03c6231803d0826121487f9599052203c441e858d094e083408881f70f5237b467c93570096258a087c4131d72383400a82411f5e08e401e83dd021e19a402c9019104a1eda087c463082651ca082c007007a104c1f68461105e194c41e95990f524d5c07d810f1d41016602987a10f6a4e6cb0793ca801b462c003c0591c2e01647b3800d00b2001c08284cd08ea11e400c808f128a34f47bd917b0cbe166c8a68245027a574a082c00700b23df49ed815c800f01640038f76801b01640068e7f08f204ea006c059001a0414b01815da45e3dea0a0c1852275041623c8059000e3a0c23181050032580c7c54105800e0164741810f1f19016602c8e2d000e016471e8945028211e400c8e410cbe1794a6a81048283001c02c814102ba38f20a0ce43128a38f40a0864d0bc608d41228df522f616348bb860701a22194abb909d14d505060a0815da45e39020a0ce430a66378a082cc851c1208d46fa83d90f5e274c5f74103849a3442040ccdf0141016623c8059003202047dd8103020a3ee2081c05925de040a040c0590206001c4a2803908f2006497780811fd63fa420b865f048a0eb209ec24521ae1bbc20d410380b2040c23c80191d223eeca408479003256ac7dd410380b2001c4a28479003204f40818ea5048a11e400c8ea5219a1ebc4e981411146574a0a0c5e50982144c02782e68207130422a84790032040c1228d9d04824e9c7d3859b06d5)) (q (ReplayFast.packedGroup 6 0x1c72340b9800e393a046c0071c31017e0038eaa803f3a7c003c479000e01d423c808d003e017c2fc80d2811b11e4003807508f2001c05c808d01ba10440038047003e017c23c800f026e08741288083260e108c2c68973104e20fc5368ea10afa3aa206ec01f01b90236003804700be11e400c800f026e546410e825101060b2c012926d07c658b200fc479000e02e40468007008e118c23c805f0032007c7de8f7d0822010410e825101c24c1c1808fed1ff6108c2be935a811b038c02f801f08f2001c0078251043a011c2fc808d22a6103c18086531ade4eb4028916910760cc415440e38082017c23c8007001e094410e804708c6454c20783010ca657f487f40e180be001c10e8251008e0c04211802503d20b2ca8c8e7a814f0fa4078405f800e11e405396492c22017a053c0a7003e3eea061c07707d210d427c40a7a55a030c05340df807e308a053c0a701bb007c003811f1d21029e105801f01ba3d9c02080a681bb001c46f84632ac6091400f865f1ade001c10e804708c60c04028916922a6103ca79921f1076057c81e9299037d030e003847901730a1400740b3877e282203bc3e91745015e504805680eb4804007405f88f2003c003401f800e11e4006c375001d001e006801f1c5a007c02f800d000e199c2fc824b016601d42318077194a378c05c8e3d08aa19ec6428c83097a072c06140b9803e003403a84631bc632946428c83016602e423e857d034619ec06e8e448173007c03a8ca501c2013c03a8427084a0034003805f0496199c4a64075801a001c02f824b003e199c05c8e3d098201d4a6a8e0901be359c9e18e2502ca546c62c40df898211548288101256237d437780de81730034003801f00be02e444f8de28173007c05c85771c7e02cc2be8e450e6e321464181a301f102e602f800d000e199c125801f288602e46fa8bf51c4902ae6f380ab1bf502ce059846101d502ce059800d000e007c142805f0bf211e407580fd0202038c71f410182be0384a0a8e3c81c3059c0b680e11c1103f6006800700be092c00f8c5928e2103c2c680fd1c7e15dca148e3c81fb017c00680070496199c2f180970f5e274c82f87a718b2103c00f84051c7a4b1c0a740eb803e390a071c57b006902ce00f8cb700eb0034003805f0496007c333938500ea20f421685050f52262c30480970a5a057c4c08e3c80eb0034003805f042e4e1202bc5710ade146c0714055a07a040200fc05f001a001c3338479003e23bc12582110a224d3416f924f08be3a4412c805110063ee200fc00d000e017c33385f90166092c01c918f0f561ea43d18211082e3694288934d0426438c00f8075215632bc655805506820c2c3b5805681c7147406740b3801a001c02f86670422105c125918f0a22084c16f924f0f5e1094213845d08be11f412c805113a6181c059858d031648140d19241050d037643f80e325d1030e2608455011e11cc28992b113024d1c377815f0bc242ba02bc05f001a001c11f82110cce1e843f690e30536015c14f40bb86521f5a044c0171005017e02f8e4108f2006402f8e43001a38b465b80dc80bf0034003805f0cda105c108934d1d4a08f428882df249e117c12c805110063fc200fc077003d017e02f847900320034044922f1f79017e23c8019001a001c0619219094e02ec43580eb1fe63fb42bb866d00bd03ae23c8019017621ac061800d01bb001c8b3840f16fd02ee06191672432013c22b847900320034003808d01123fb46d18039264a4d3477f84e501a64d74047847325c61eac4e887a323f2438c0848051017502260619167081e0222061c00d000e11e400c8fbd08c2196c1428bf912260c4203cc2110076285200fc03912e9003600f8e6d00f2003423c801f050a21445178de8801b00f40068a47018501c60c19097098a04b402583a901d606ec94b802f076601c2061c00d018600f42098868818701e40068479050a214406180d280f311e400c807901ba390a079c0ad002e24ba06ec07908f2006465b801f10e62dfa02dc3c500b5030e2088089915a007a03cc00d007a11e400c80790186291c7534079801a08f401e8413001a071c06e847900320224435807901e619bc7fd4089801a11e400c80dd050a022206ec00d047a003406184790032104c7f692311dfe49d42c68d1f001a030c23c80191fda104c9188eff219a1ea441e94e51fe61e9c81c87af20be3ea40b893150cda3d141d580788187104c456401f81ba007c006800708f2030c087818507ba0fd400c8253013a116438d949f0dda05fc6aa80411a7e153406b84a7058e33442c688ef0842046c1fe874d1052380470987c301a2529a061c10f008211e400c8e4301860b4471e816d0b1a347c6fa40e1a62a37d206ec01f000e251406e80fd01c2104408395ed0029041e22c87270a3205e48d084790065038607e80dd003e00340038479128a03847028fa515a6117c28680191c5617ac64e87bd020e377c1349280820f0fd45e88479003238ac7d28e0507da17acaac883b10461e9c0208c7b285625cc253858d023202640838144823308e48b18fab0f1a1e5a070c0fd01ba007c0068007128a104408c847901c20054128824111aa16348b1803281c30464979804101c2384472c845f0a1a308c1948241023a229404c8e5f045a28043d340e18232) (q (ReplayFast.packedGroup 6 0x9f40bb8039219a1ea404f419d807603a6a6a95c30143037407c831301d5027e02987a10f6a027c050818b04b2471c49f81111ba5030e0c5885680ef1ef4048403b85ae01dc6b680c300ee00ec0338285037a06746cc40c380ee0afc162803b008a04c4a4480e9094e057c06196230399030e8e585931b3101de06181c5035e38b403b8fba838b030c01d81af037a07140cec1d90b2607c40ce94dd0cc241ac03586ef2bc2129c29a86f70b9e060471241f1a9b6385a0ecc46d2206103c2c994dd12e656b470b41bd91de06f47bd82f5045d07160b98e4105ea3dea0dec0f120d6038a0d7c0c30297588c00740c38076026c09681a5035e06f423695c90926412449c8491081e10e421b82cb1c5a3eec7cb89150dee05c495781f7041a3ee40a5849901863cbc39187e6837b026c0d281f4835f026c18b81a5a5e6005420784931dcd05ce20a8e408183026c06040218096060412a82d51a3e31cc0d78929004105860c184c512cd052e9ce81f12b6e43745f34125850a25140c083dd0242052c0de81a5038903ee0ba812d0966070a055c0fb054d02461f691ba80df05b43d2403b85ae05847dd81611dd205cc01d816100de01de12290cd0f5e1fc47b382110cc202d2037c1f5299a124c21a807706020c4c7df403b82c205cc029803b19b2335c777803901223b4c8c7824b042219846d287a70f5641dc81e87a304c2203c037806c812300ec0b08eef02e600e40e980532b9202ac29f8eec807705847dc817302c200ec81b80ab01220bec7b3409188ce091486687a7207a203c0fc818b0122026c36c890d02da141c3d587a30f5e274c029840f113e09142f2919720820bac00984351ec64a6c19381248123024406881f910ad0246228806919d2024498e86c30d021afc0ec8d3510c62dac17d41f98136227c92b40ab88ce05840b995c90926103c0558117122a07de957820d08ce433436c87ad04b241848d982cb2cd63efa055c3dd010e05dc7974087815606fa01dc46702e6058401d889f1ecd00ee81b814503ee07e4233803b00a617948ae8245046e1ebc3d387ab0db207944e9903d14c61e8c0b6831305d6203c0eb827d031606441f481772afa021c476423782f2119c02985e522ba09143d787a70f56417c81e87a3101e062c8be832726be004c8cb85570ac208dc8e3811125a201b42ec85d325e908de46c8aa0846708cc84d416182e6014c04d803d046e058420a83232c3643241c18edc82c30b7c11b8173082a48c47f5809b2c36105417081610f4a3dea191c4150422005476e42e18136586c22882e106370844b0692af094e4c7406842e180ce352c0488f2285bf08b411bd4db02e50246228846d012231dc98e82e1117a29220b9c2df1c5a0b7c72080412aca08dc16f809b063637d470b8015081e53ec0b98e3c86370b7c078423785be0c6c11b8e3e86370b7c9798e1685bf0b7c18bd62303e90c4e2f2824505d10b7eb11800f013600549798ee6831b02fc0ba809104a2012c16f81f128aa08540c64311a9ba3e32187cb5b099e0e92185c66500690c1e3308053060d082e37986f704150c1e10883068613003c1024307847e520a182c5e5048a42da0a1c467027a050c9fa4301ab920b2a055c0ab03850bf60c0814a85f700e49bc42f5a9ea014c17a42f780a633aa17ac21124990bae01c86f7046642d2174c65d1215050e0a187b485c70fb496e42e18122146422642c780820b1a0f5c65503d502067bd800188d209a45ba8245000a000404042b3aaf609f20c6c2ad05660ec40c642df8a42148ca23931e8507208ca15406180c20a0a15bc2b7007e37ca067c6c5019d031e23480c6829b590c0a6415b82ca056a018c553006107ee28d81fa81ab0ba406a41af85764ce2014c029035d058e15d816285bb410c00c42db8576233a16bcb99003107c60ba81f085a74c2464d4049844e01240ae42d18a460cd2167c2690db10b367dd82c91f2d0b2e7db92f31fd50b1e0468049045d0af60b38144856f38540248e34815704440c5803923c50156a1187af0f4e21d481e8469218a01549658729056e02aa15dc45300310ae620a897e856f062ca434007800e2312155c00717ad0a9600382bc8547001c2ce42a1800e312214fc00719e10a760038d16852b001c6894291800e3182146c00720150a2e0038c8a8513001c68c4287800e36ea13fc0071b5909f60038fa084f3001c6d84277800e3612138c00719c509b60038dbc84d7001c6e0425d800e370a12dc0071b8909260038dbe8463001c6d9422f800e392a116c0071fc508a60039004844f001c783421f800e3e0210cc0071a81085e0038ffe8427001c6d5420b800e400a104c0071ff908160038e488407001c71741f9800e35c20fbc0071ae907d60038fb483cb001c7e041e1800e3f0a0ebc0071f91074e0038eea839b001c6b941cb800e35da0e4c0071e09071e0038f08833f001c781419b800e37da0cac0071e1505ee0038ce682bb001c76b4159800e3f1a0abc007200d05460039000829f001c8074145800e3cc209ec0071d9504ee0038f4a8257001c7a64123800e345208fc0071e9104760038f468237001c7a74119800e382a087c0071e79041e0038f1c8203001c7f240fd800e3f8207cc0071ded03c60038e3a81d7001c7ef40e3800e3dd2070c0071b1103760038fe681a7) (ReplayFast.packedGroup 6 0x81401680a3031e0464ae182032af6020a051c001045e17ac134801d033611a405187bd264a080c048957b01a6027604e827c812b38fc05a809500820fb4016809b025a04bc70b8071209238f490d8e24816b00746fa40a5800200b204ac01d1bea451c716407788d217ac03b9124805b003c0168fed001e025404d8070805b003c0168095803a3bfa041c82d04f901ee2539540805b00b4041846700f6003c00e8f45036a04b4636817506aa3ea40b888570316467c19c94c68107003c7f9407b805a003c01c80530a7e3fca03cc0c70f4d00ee20c94fa803b01e41348079003a00ec000822c80f300ec030401d80760064080803b003a11a488587b50f524d74075801d08d2442c3da87a9007600fc03c93f304f901e6a4f803b003a05fc64480d126ae051481b81e0807700ec249406f80a641543dd87f10422195405a4047859a0b2a01dc03b00de011c20c807900de3ef201dc46d222e00ea03cc0011f7501be023840f003a026c1fa803b002a01bc22880790d6e45947ca407986360072037c40f0136005491883f5007601bc188901680df103c04d8015246201e494e8f8a808f103c00e806f08d201ec134804680f701bc20c8453081e01ec0418c8f29da10fc1428945003a094430f8d6f1f7248e481b81791e5d020e041801c80f701bc20c840f003a01ec041c0791ecd01ee0378419001e00740658095010601ec11c8253022e485a04ac40f1f6e17dc1a6946b04e9020e234840f09ee257c04381c102be030a037c419001e114c207806f29da24e422e8fbd003a014c918804704b23fb4ac587a12192083412882ac80df1064007840f003a020c03792311fd901be7b8806f1f9d020e20c800f1f7a003c207801d1efa020c207817f1aaa03443f940839f5208440b592ae808f00fc88589b70f6a1ea4412962526ad0076023801d01e200340fa4061801e0402023d623003a124c20c8e2c80873b142c6913c805b003c721401d803a010c9798e41003a020c01680d308b20184253931d008d0186041801d005a034c030942b104640e404a827d293e05fc102926f023102560309392805b010c00e8493005a057c0b5809509e6070c1ee8e24812b00b40b5815f0086114c2488c8f0106018400e80952302208c713897304a638a2016c4530922323c0418061007e00b425380950f4e208c04c8973047238a204ac01d207238fc5988e3c805b114c647808300c2007405b83f5007650ac67a8823047240e471f8e3d24de279c7048e4513ca05e4328802c810748c4030c01d2be5011e05b801d0bd609a41f680cb012a046413e8897293e0812021c01d1c2e0cb405b401d82960a144a280b72c4604dc00e8047043a4744207918301d6038408791690085011e10e8137008e0f740bb81b903320fd401d809b23a2103c00a8253055201848c14047ac464bcc04d80471dce0052023d16b019604dc234803f04a2011c10e9183004a029200ec137043a037c012801d0105037ea8c91530136103c00a821d026e11a401f80cb04a2011c8c180a5a97207a4028858d0b3e1f241fe911d0552208c0c58259014902de05b83f50076588c08040b787ea00ec72140ab82da059c09e409fa61e008c03e40958336037c08c404da0be429a005c08f18bd0016108800b000a1f7a005c25f0caa084414d87df0fde002c4c6400384be452c0018c22802708f401c84650a0e498c92380132449003e01d9667003208b401d809504fa0934007804d000e003408780f1219a1ebc3d3905f207202ac0754095848a027c04a8afb01c5025601d8bf5001e013404a800d013e07643d587a30f5e274c01c8053035e30b4050409f807600340784095816e09f4126800f009a001c04b87af0f4e417c81c8095023e02ac1044095816e09f414b803b013e02dc438827d049a003c026811d02321bdc0298039012902de04f8bf50075027e026800f0076027c13e824d020600340ec87a7207202dc14b81c8816f02dca9494770411040e04f827d001e04f401f81030f5e1eac4e987a304fa003c026811d0dee093401d800d0232014c0d7409f809a003c01d800d013e05040e4819b05ee067a0a0c245250a03f204fc11f027a047408c824500a6034401f850708ce0a5414e82c10f4e1eac3d6903d0f464184b35811b07c2203c92c819104b20c1c13380c5020e093cafd891b041a469c1e6404d807645b4026905108aa13040a0827d049a003c0ec87af13a609f41268513009e07c2026c03b0982027c026812d2ad20c34845409f807613048b6800f013e09f412681d90f5e274c0e2803b033a115402784cd274e166c8a681f18bca0b9a0ecc2c1219a066a04fc00f007645b40e2819d0982115416c81850e0e027a0e2c28b051208c481b817a833b09c44bd8279250a048a074c9ef071e2ac2060cbf504f9027e4c0851527c5003e00c822d001e43640ce400f813e003c01d94d52b860064074809f018106f6378830481d308a411382171ef625b411740c18182227c071409f803208b401d809f21b203a204fc019045a00ec04f841d081e5354ae180a101e203ac060803900a609142f2915d25a21ebc3d387ab0222274c81e87a32326062cabe82eb04f9025604a87ab0f461ebc4e981af8bca08ca04fc019045a454c01d94d5048a17940ce80f1219a1eac3d187af13a6014c06080eb05d6)))) (q (q (ReplayFast.packedGroup 6 0x81209ac32901d904c623793eb016204bea9a81be824b0efc1d24119a402007a083c4150009040eb11801e81f708f400240ed8bca283c284965681bf006c0eb40d7802210a40a34001800232f2069c0011bd1032e0008dea818f000475b40c380023a9205ec0011d0d02de0008e82816b00046ee40a7800232a2052c0011d4d028e0008e76813b0004734409b800232b204bc0011bc502560008de481270004746408780023a8a041c0011bcd02060008e7e80f30004748407780023aa203ac0011bb501c60008e9480bf000402f406f80023192030c001197d015603a801e80a7168c2018a22809302f400c80478cd619747bd403b943e0a4c51c401f8002007a01bc7d50fa6417c3d6898526bd00ce1259068805f092c023402d9c7a052c0008e3d2402588c02f401d80023a8200ac36b0d1a19e42cc87da801f0fa498380a703121f1c01b871103be04d2006c18105aa306467789d1288d0006000800d005a323c006802d005e000468e80eb003a03e4006801500660464145800f08d200b409780c9011a09f40968124802b00ec00a800d005a4c54144812d001e11a413486d90482049413e403b8072326c3d3945f001d005600a8039001e00cc16981068067003498a802c802b04bc0074001806608b4019801500020034016801d01361144b2a8dfd00923b7200ac001001e11a4006802d003a026c1428265002a092c36c8053033600ec02a8041056d014e00a800f08d2099412586d914be1634142800d005a0004289919b00a60b1c101405384962d1c88f815f0dde011e04b903327010056000800d005a007400a822f02c237f2000c09b001e000402382650c4e07aa023c0010102003a00ac039001e492c8e44001801a007404d8001002a00cc7298f0f228e586c7e64015800202740074001801e011c000809b001a00746fe822f228e38d40b98014808f00cc02980470072003c006802d262a0b4c09d404780a600e4007809b228e5864b0d804680a700cc006802d003a026c024c22725c201ba019c001001f003c0068e4300c20034016803325c23ef2019c00d005a0184235809b006653b4b0d4033803a3bfc019800d005a3fb47be9315082a0844ac88f4480670184006816100590036b11801d001e00340e3803310e20562019d623003a003c00681c7026209240a5809b043a2c7c17e918501f61aa46818048801b588c00e80f9003a052cb118053001a00cc10e813705fa09f40b8810f01f605d4a90867f0d7e1b048b791ef13d2096a019c19f023a09fc07d400d8296014c234962304d200cc098821d001a0bf413e8c23019201040f24053806631140a54049802a0cbc12895fc8067588c017c01d01f100b6052803300e2451c0298049005e020c01680791f223dbc791817d00ee3e2a03cc03300e2451c029802f010600e4016809b2c363cdc0be9619008d01c6029801d014a3bf2037d61b1de1014e01994d100a6020c35b802c80a701240178083007200b400e80531e323b1cb0c84692b463c92029c083005a11a41678083007200b403c801d00a620b4774405380922514019801d00a605f46158241009200b4313809b031a3d8a029c2411dc10126016806f010500be01780330106014c016808727ea14343da87bd0f52209402483ed219a4d5c47592dd047205942f08fa708a6187c2c6841512e50126041808700720d8c01980490136451c0388fb6810f020c016802f261203b47d24049805e020c0168469003a01240c78ee302ca215a024c033005e020c0168469003a3e9406486b71e1a5474777402f810600b49848033010600b4234802f00920f740c295e3010d01260179619010600e464d801d1df100be0418039193600cc016801d009200bc76c8093065a3bb2049c01d00a600e476c8ad129a23c3a017c02d010600e464d804901261ed44128033005e451c7db402f825a020c86682392a820d54253802f18d610ea049d1c927ea3e22024c033010600e4029802d003a0614a8e963f0092024c38d8d5504aa4cfcae884a7096a145c6689447199e461c66d40939dba0ae47784049810600e4029802d003a178c5688edb05c63b4a019c0490066020c01c8053005a0074049813d02860d8c11385eb033e48bc17181d2812701240198083005a024c04a84c929465504003409d8002085a04ac03908d202549fa850d06c61ef40f285eb1939025608e80770289024e019802d098a0254000813b264a024c1598144812b1314024808327ea063c3da87d10fc2056caa0827c812711640c383990e3629a2024c02d003a07240248209000208a499281e12af60272024c033023e020c01c82d3005900ce00e80330392012413e8083005a360c26486b703c1012601980490412020c01c802d02e201e69848092806700cc024c083007200b400e94d518d2074c024817f0565012600e822725e60122019c02d003a00cc0cf95c303ca0acc00e882d033d00ce0418039005a00cc13e817100f2024a019c033005a020c416801d00260572019c02d003a026c1428945012a062c051882d000200cc11340a3810600b42348627003a05dc8e3812d059e05dc1ef823901690256016808308d2203c3dc8859012a028c1ef87b50f52433411c885702be189c00e882d016b0a8406b8036814700740ca95c300ee075a04ac5071321020e00e80950336) (q (ReplayFast.packedGroup 6 0x129c01080331cbe092c5c080cb01e200b402b816d190e012c6ff403380423904005803300e200b4078800700ae023403e80830096321a046c071005a02240af80f100ae321c0cb8130811305b403a407d88ca00b4283800b0c9e5522025c46f0abe25bc0cb8d68801701c4253800700ae00840468e1d016a31d469c8e1f1c4211bc03e802d012a027c716808902be064c0b8804b017e3d8c0cb9505024203cc005409f80ae023422788090169025600380571c3a008470f80b5011a321c044809196ae38b2044c50708ca178c1f680410122532c21787b110460264301840080fb129c02b80211c3e01c471085e3000e387423284c11c5a0fb402b80b5000e387404688112a0e380c2078969050501c625380f12cce38b403794b3092501be02b8021048a31e202fc4c11c59015e0108e4100be03c4227880900ad017e07895e51c59015e02b87f7003d0166a8e801e80af01bc010c0f12cca025a006c4530e1e019a003c00700fa01e4003805900be003404482dd081e266c16d8071012a11ac02b809d0146025c9ac821100421e9c3d5809320721e8c4c790c88113001c0448007014a02e402f409580ae0164006845308d64ed4246405f800e017c040405980be001c0408059000e02260a1800c80fb4b84006405f801a11ac88b800d00be323c003806f00e3588c006406f81a64bcc716405f800e0034647846b222e586c03c4059800e030ca6f800d08d6001c0a24057800e015c02f846b29da001c02b805f018e016403892f3016e537cb11809480b3001c02b92e100bd015e0068451299900be02080391c59003600f80079676001c52a81a300b202cca66400780fa068c23980071676036c8988a54800f2cec071807d0202001c3f591fd0a3a068c2b781fb141201bc06784471866553c59d8057001a171c017861b0c3e0e341c78c970312012c09680ef00464c3a017c07d03462cec23980db025e2952006c85103ca075c7dd86f1005d001e3f591fd0a3a068c2b781fb141201bc0678c332a9e2cec2398007015604b40068851057a0792037c945050a0bbc02cc07d034611cc03740578346553c239808f0112015c664930f27d606b452a8023002e00048fa90b3037e041c8fe949500b2463405090812b2a027c0c4410789da2c62050ca5503464fac03e827a80af022402b81a32a9e09dc23984e923e9015e04481a32a9e01f493e8473014248640fd8b3b01e209dc02b8733235a15cc275822d0202038c2f18039049619846d290b7078656a2050d27d00fa09dc99081f501e2038c05c810081132cec98781a30ade1cec03e947d14a901f608681a32a9e4bbc03e8b5700320224099930f004611cc02b873d0e7e051c05581070236085c10f80a10239046e03e8b57003208b4977813900fa2d5c00c927d011203c459481330156053498781070142179409e82e9023505367bd8f7f007201240ae41478a3e241a09cc07d034611cc39b954f021a015a099c139086a15d403e8457261e0194012801700464bbc93e81fb02a604340e78ced04ae46b4099413980fa19ec0a381390aea07ec086822a828f202403e41398a3619ec03e92ef0272251410c822a827302240a3813901d5051e98a810e827349f4078803900fa4c3c0288c9b0f561e8c10890c9081e4a8203ec07d0032053203ec07d086a284203ec089261e005c01181a30aea051c0ad807d000253f409c81bb038255341ed912c82bb1794ab8415b82c60536977885103e9051e0d184730ada139c2728575261e019467680630926058c9778851039a0bfc0d1908106050226977808f11963324428808903e902ae06880ab033d04ce5dc81ec811304340d1954f03f6023c289822108aa04cc31b8088826711cc04785130982330c20d86ab27fd028611f801903f6068caa78153021a4bbc050827d04ae0cf41948ad7235a45ec0c440a180c601940d1954f08e607fc51881852a9e028439b8056821b000413b410780c6005c01181a32a9e11cc09c810704ee002a083c73f16ce2824276869c817308f4083403f80aa02e2015c03f0055029e09c81b880df02c40ee827a80cf587c11c93cd0d721eac223882716c2186a030c1332a110006030846b09222514229962300c24b8400082f105ca588c14282230cfa114c347806125c2169421a85af204a2c4c275810c800301bc05394df00010186030846d222e588c033828500c211b434782f1028e01bc053841529ba00042f68aac828f0bc41728067050a588c111806108da1a3c345867d05de284421b82bb092616942d7964f0c861d1412c840f204a13dc3be81c302be3664330824b20ee074463e40678d1e0bc42d78d3900c20b0c03380a722e610dc4464061928a3684178828505de09ec3428061050a0bbc345874905e20b94a308223029a056c0a3828f178618a45df415b96ca2d8c3148b68829b364c03094610d220bcc27182ef0d161d2417882e5050a088c32a83c70422320a0a3cc39187e18b45e04061850a0bbc178828100c21a2c3a482e52c4601bc34282230caa08445bb8b710c5a2d020a2d11700f1022e3fb80a5012e024c03c80390115050eb1180968283004c040413b883201e209bc0e10a4e015407880390c960b2413e80f5029a03e409b810f03de1eac8ca90af0f82062c29791d2826f46c404c817b029a02aa08cc3090232) (ReplayFast.packedGroup 6 0x4654779961900223e72011c00b003a4804001803901321e9c01092f3001e11bc06a911700960a144a2801f08ca178c6b780a92062062c797903901ae25a2010c00b003a4bcc007846f005e035488b804b000e0a144a29201000600e400f8d7b1e6a3f54054812707c640c40e1818b02be02643d787a713a6417c81c94c911e616341b68fa4803b002c007846f29da001c7f8800b001e11bca769201000600e401180990f56209c00a802f01aa012c1428945003e00846ea8f5d01521054286942b12e640c4253818b11260072011c00b001e11bc06a94ed00960a144a2801f02be03440118fa702ca348c767936d0151008e005801f01a2057c007846f01aa53b40258285128a586467982248043002c00a83ed001e11bca769201000600e400f80990f4e17acaac8f42803b002c2c6800f08de53b401780d500960a144a28dd51e26007405440158016003c23794ed222e3eea007c00b001e44dc0c5919900460f94003801f002a0a2411882870a1a4bcc12280111126072c13e81cf02f500560058285128a003ca7e83e32332018c948827314c100460b28329006e0522007c101001e001c435800b003e001c00a80212402000c01c822d0bc603f408780eb02ce0b24062827d048a00441ee824f026e2472010c2a50412143408e4015802a002c9008003045a536c0fa4015850a25148bd823508aa16342cd80e1045a03e41b5864b0bc645e413e400f800e03f4128800710d6007c02785eb021e1434007827d02ca09040648cfd017603ac07c8839030623a2007c00b009e03849008bf9050a251400a802101d6003c0fa966101ba11ec41183f901f1013e005920117f2001c00f8003049204ac0358151001e053c02f857904fa00840ac847b06e601ec0e34021850a25140278705004101ae005801f025609241428945240248bc2108d05038e005413e8067848233f2007c00b04a2001c1428945003e0fa4ad7800f260e04b410a821b284d013e142894504a2013c90c8b51021247e2025c00b08de0412017c00b050a251413987e523324a44a7e806307c6298200fc00b009601bc00f806b2bda0aac90088ef000e09f4017806700e207d2033c1950482019a038c07104823442038c7ab104e488c075406f8016012c52b406bab865354025802f003e0aac06e800b000e007c025827d2402019c00f804b053d019e0018039013203ac37a87ad20c243a407e405f82a2055c37a824118c5016632e86510519012e07b800a805f002c017819702f2449a017c00b009600bc142801f128a48040cb83e9037e59dc47795af038205d4093826f055e08e412882171f76319c113404b801600bc142801f128a4804001819707d206fcb3b88ef2b5e0704af5815f0222049c13e826f1996090c1588051041a012a017c00b050a25140cb83e92cee56bc0e0812704de0abc15880b1009e076c218840d09e6102200fc00b005e541c00f805916ae017a017c059003e103c20c802e80bf002c900800329b63eda017c00b08de44ac8b28fb6803f149c003802f00be007c3a380590082019c33a867f0e3a1afc6d3865d0de2313c61e875718a5019e005846f00860354000802f00ce0bfa030c31f064213f202fc00b000e00042378043008200bc06a806b00c2017a035c6750cfe56bcae28ace80cf002c0cb9030803f002c2378491086e00bc06a82730c8a007c05885af035657a2030c00b08de124421b8001008600bc06a8273273a0f54530405f85fe0f54367921480b3002c0008041005e11bc06a81972062015e6ce80a8809700e446180728087002c03181a701590106b32800a805f002c237826f035202c200fd1710015007610d8060801b023c005c00d00160b5c061400d803e0914249801f081e224409d400b801a002c00f400d801a0072005d6230015003602c800c805b079c46d81d4801b007c016800d2b92007a016c079034a01e401680c3005e007c2c98bd92c46000a019c65507da43345ec84151b4a41dc3d387ab0b2a163c9d183a104c6142c3d184ab228a19cc08a8112805f08f412280bc805b020411e81030006026c86687af0fe210541088bd92746163425389b91aaa01dc37c8092802b116400a400d80f2588c0038087000602942288415001a019c03b88db28c9002e0168003014a0504005402d805e103c052800b003e00b420c80792cc2208c9119619013900be249801e805b007c045800a8043115c12a85a1243247ec311400b800e021a001c09701e2015c0208003190a11bc0258c95032e05d407994fc800700b403780f108de015c010800b04ae00bc70f8e111f4e0ca40018e5f03c628a2017c04101e2451c005802d190e17940378e2d005e02643d789d300661bdc2c9860a8067015c8388f62801701040059540805b00cc02b80211c36394c0168e2d23e600b4716806f279901060788091006601bc07880210082394c6fe95e318cd01066fa8041006601bc02b804301321ebc4e9859320e2257470d40438bca37d4019806f00ae05b40c995e12a1d00ce66480f0805b2d5c078400b805a017c00580211c82129c2c9806a805b00b402180f1006638b4227880909920222021c0f1006638b4227802100862024069404380e203c40198e2d089e002c2f1864f049620242648419008601d2038c07101e200cc716844f1012032a019c0710016))) (q (ReplayFast.packedGroup 6 0x5e002800f003a027400d87f7002e00ec1bb80310916008201bc0070d8200da01dc01b0e96003c00f809100de202c019831d004a039c04e805f16f10096003801f002a114c0354017801e007c048809d000e006c3a5815f070e06cc0db806f005e0c7400b802500a20254207805f021500de044809e806700140208722805b52d47198036805700ac53c8a770ea229c2015c02b15721dac550402b8ea61d7c54f400381620114001401b800a003c00087f7003e1d2c003801d00aa006c51e86c111b2027c00a807d0112114c99b8a3b01ca0f6c1c98a2b062a0c643b2803a80371ca4015400f800e003c00c801b047600b2007c0050066085c02b824b00fe003c51b4033845a015c378824b0bca026a018c0230061003e019800f13de00fc035800f00ae0164332807500f636dc143807d012500c60aa8030806700cc01f809d00ae00e40b680a10cca06f201fc005007e0954054403f84aa08e404e8ad50f5a418400c8033001e015c13e8a91000e27bc32c81568067001400780570066006412a827d01520f144f18007000a05443a582090e5654b44fa4033800a01cc007874b042e01fc019827d007e05444f7808500f20824051872b0e822aca01fc0050e96003c0398217006609f413f821300ea01ec01f8085008607fc0448023014d00fe002800f042e01fc4f74033800a0d040b5820b0e4627ca007c005013a08e40af80070066082456a87af10ea003c00280570032054432c8b008067003c00c800700ae00cc03b81570cb2097c12a805b04f900ce11c809d02be2b543d69061001e2a4412a827c801f01ac1c3815f001d00c60408023087a00ba007c049001b29cc074876b1535001604e808d001e020c029800d03ea413c2078005020100ae5198a3d0eae1d7c3a88a391456257c51d400d801e00343fb8046801b00ac04e803d000e00c400794d5001a36dc03282790246199401c830500ce1bbc16c827c801b130422a800700621d2c9d38097001a4c6c17682f90d7e1b040c2806f179d00362608455274e166c82784cd00621d2c007914d06d6017426c800c8063003c01587f7000e00d2015c00f008d009e125813e804301a402f89da801f0234003802100ae003c0258ff5047a322401940218032003c38d84590056001c01393c30d3613d428b878700421d22015c3e1001f0234015858d001e015c13e8007014a091c5ec922f03c100ae007806108b218749918239011a09f402b8007014a01dc0ab803902d600ac04c811f0f5e0134043400f811a48bc02b827d048e00c400c8061001e00cc567803f0b1a116410392390a8e057c2538dc703e900fe0318064806700642a9803f00e209ac12e814f0066037a007c0310032116430d8b450be217bc25a84c3001e018c34989b904b5018e15a81cd052209b4019809c80c3023438780dd009700c400380fc8053023400ec041013a1054031800700960074034815f2a16129c030802921ca3fac9188efc8097010404e805f082a018c00f808f065e4d5c2c687ab0f4602ac8648feb1b3a0444028804b005e3d0c0c58b7c811f027402f8a170082018c7f584150a62014c9d14069803a0c7c89c4063a9b60272025c01f011e008ca02803700c6070200ec01d0095011e046804680233cbc0088f96809f0ca437b80af03e60a9a025c069009d000e02580028167107c00140b18252000a04ec09d000501160228002806700cc01e400d80ea003204bc075012d026e04d8056805b1d2c01640af82d203b2008c24500210016002803c815b08f402a40218042316a007c00f054502ae8a2803c8153003c1554085801e02aa031c06306a5012e0258084814b001c08c40a380460b42024c74b00910286007822680ef003c0e44073801e067a038c00f03290196007827080bf084401e405d80ea01da01ec05d00be015c02080a100aa00f409680a300e6019495480708147008cac340a1811a015a02ec05700ba0234032409fa7ca256401b405dac2a015602e87f700ad003e04f8055000e014c02395c3001e03ac116810f02ce04d4060400f801e00d202ad32500aa000c00c8057020223bc07d409f84ee027c041823503e9027e02a820e813701540018039000e026c85b4047810607d2005d5eb0015003e007804680a7003c594400d801a014a04ec00f0295026e007830a812f00341874095801a080201ac00f0069012600780488127089400540918fea002a03fc00f00fd023e4b7800a811b3324005408b801e3dca044d4fd0015021eabb800a8107002c00788508103346c005407da522002a03dc0af001501e6410800a80ef003420d406380c6002a03ac475001501ce0078f1a80e3003c7bd406f801e0faa035c00f04ad01960078f7680bf003c76a405d801e3d9a02bc00f01c5013e00782228097017400540378162002a017c0ad0015008e0cb800a80430684005401f88de002a00ec00b00ca07f424a4015801a002c1e081250161003e005801525e60074007846f29da0334005801525e6003c23794ed01aa012c14289450792015a00ac01d048a005200ec00b001e11bc88b801f003a4bcc010802319920362011c00b003e0084068815f003a4bcc007846f01aa445c0258285128a586466d82248043002c00e802125e6003c237802f01aa445c0258285128a007c0118d811e7202a428690310316) (q (ReplayFast.packedGroup 4 0xc4d8800500021fdc00e80411f76001400380010fee007402083c3000603fc005818b02be060402a823d233a1e9c81c800d00223ccc9528009001d0046002800700021fdc00e80410786000c07f800b0316057c0c08055047a00342838010801f0014000801d0082057c8ce87ab0f4601540018181047a124c035840f146e0a64864400d800a01547e58fd31e6a013c7d2400b825a0702001c005000200743fb83c3001a008c00581c1022e000a006c0050002010400e87f70786122c8ce87a72072000c0e0818b28f60014000801d00aa092c3fb83c30916000c0e0818b000e3592001c001233a1eac3d18039003e044400181b1005e014402f806c80070084000c0030002001c00c8034800700140758007013a015c080801301f90006002800f003a02b4007874b003600540008003071200ca000c001003e00941ed8036800700543a5800f001a04b4001802b030205bc5018069002d00ae00a801b0e96003c00f8091001a000c037880b063a005e02f87dc802b0034007801b0e9603d400a40038166000a006c01b001e1d2c00b800d002b00cc012802a801b001400b800f003a001c00d87f7003e1d2c005848b001a00b41c7800f0386290427b8492801b001400787f7003a005c005801b0916001c00f874b00560054229808b0019) (ReplayFast.packedGroup 1 0x9d007a000c00280410001000e0018026800b00040148fbb0fee0002001c09d0786)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36103 : (runProg 6 (evenMask 217) (s36103,get4 s36103 0) p36103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h38 h52 h72 h80 h82 h85 h99 h108 h112 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s36103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,Z7806,(R u1 Z3 1)⟩,⟨(R u91 Z971 91),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),(R Z5737 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,Z6763,Z2768,Z2768⟩⟩,⟨⟨Z187,Z3858,Z187,Z187⟩,⟨Z1199,(R (R Z4862 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2032 u38 38),(R (R Z5993 u35 35) u99 99),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2936 121),Z7110,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4202,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨(R (R u108 Z2274 108) u112 112),Z6248,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3188,(R (R Z7264 u35 35) u99 99),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z709 80),(R Z4594 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1537,Z5432,Z1537,Z1537⟩,⟨(R (R Z2460 u16 16) u44 44),Z6564,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7661,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z4797 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R Z1867 u99 99) u116 116),Z5774,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2803 u120 120),Z6827,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3978 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1228,(R (R (R Z4888 u8 8) u72 72) u112 112),Z1228,Z1228⟩,⟨(R u121 Z2106 121),Z6108,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),(R (R Z7139 u35 35) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4355 u120 120),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1429 91),(R Z5187 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2320 101),Z6282,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3207,Z7338,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4660 u112 112) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1558 27),Z5472,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2586 82),(R (R Z6594 u35 35) u99 99),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3352,(R (R Z7697 u35 35) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3692,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1897 101),(R Z5850 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2854 u120 120),(R (R Z6853 u35 35) u99 99),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4975 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),Z6165,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7166,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z622,Z4470,Z622,Z622⟩,⟨Z1500,(R Z5336 u120 120),Z1500,Z1500⟩,⟨Z2361,Z6464,Z2361,Z2361⟩,⟨Z3258,(R (R Z7365 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),Z4708,(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u91 Z1598 91),(R (R Z5568 u112 112) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2654 52),Z6625,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3415,Z7742,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1154,Z1154⟩,⟨(R u37 Z1961 37),Z5923,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u52 Z2872 52),Z6882,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z495,(R Z4106 u120 120),Z495,Z495⟩,⟨(R u27 Z1372 27),Z5099,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2209,Z6201,Z2209,Z2209⟩,⟨(R u121 Z3138 121),Z7238,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4536,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1516,(R Z5393 u120 120),Z1516,Z1516⟩,⟨Z2398,Z6512,Z2398,Z2398⟩,⟨Z3275,Z7397,Z3275,Z3275⟩⟩,⟨⟨(R u82 Z925 82),(R (R Z4756 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u80 Z1648 80),Z5661,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2700,Z6738,Z2700,Z2700⟩,⟨Z3519,(R (R Z7771 u35 35) u99 99),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z7811,(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R (R Z4783 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,(R Z5749 u120 120),Z1761,Z1761⟩,⟨(R Z2777 u38 38),(R (R Z6770 u35 35) u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z191,Z3864,Z191,Z191⟩,⟨Z1203,(R (R Z4866 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2037 u8 8) u38 38),Z5998,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),Z7116,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4246,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z5154,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z6254,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,Z7270,Z3195,Z3195⟩⟩,⟨⟨(R Z722 u70 70),(R Z4608 u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1541,Z5441,Z1541,Z1541⟩,⟨(R u121 Z2529 121),(R (R Z6572 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R (R Z3315 u112 112) u120 120),Z7673,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1046 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1882 37),Z5778,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2811,Z6836,Z2811,Z2811⟩⟩,⟨⟨Z345,(R (R Z3988 u8 8) u72 72),Z345,Z345⟩,⟨(R Z1248 u72 72),(R (R Z4892 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2122,Z6130,Z2122,Z2122⟩,⟨(R u121 Z2976 121),(R (R Z7144 u35 35) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4386,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u21 Z1455 21),Z5199,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2332,Z6288,Z2332,Z2332⟩,⟨Z3211,Z7347,Z3211,Z3211⟩⟩,⟨⟨Z764,(R Z4668 u112 112),Z764,Z764⟩,⟨(R u27 Z1566 27),(R (R Z5490 u112 112) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2633,Z6605,Z2633,Z2633⟩,⟨Z3373,(R (R Z7703 u35 35) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,(R (R Z4825 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1902 101),(R Z5857 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z6858,Z2858,Z2858⟩⟩,⟨⟨Z455,(R (R Z4030 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1329 u18 18),(R Z5066 u112 112),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2158 108),Z6170,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z3075 u44 44),(R (R Z7179 u35 35) u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z642 u5 5),Z4482,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1504,Z5363,Z1504,Z1504⟩,⟨(R Z2377 u112 112),Z6483,(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨Z3263,Z7372,Z3263,Z3263⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4716 u120 120),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1629 u16 16),(R Z5594 u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2658 52),Z6663,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3434,Z7747,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u21 Z1164 21),(R (R Z4846 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),Z5962,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u52 Z2876 52),(R (R Z7044 u35 35) u99 99),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z506,Z4131,Z506,Z506⟩,⟨(R u91 Z1380 91),Z5116,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z6209,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3149 121),(R (R Z7248 u35 35) u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z681,Z4542,Z681,Z681⟩,⟨Z1520,(R Z5402 u112 112),Z1520,Z1520⟩,⟨Z2427,Z6526,Z2427,Z2427⟩,⟨Z3279,Z7644,Z3279,Z3279⟩⟩,⟨⟨(R u82 Z930 82),(R (R Z4760 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u80 Z1652 80),Z5675,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u37 Z2714 37),Z6745,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3525,(R (R Z7782 u35 35) u99 99),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3602,Z7834,(R u1 Z16 1)⟩,⟨(R u52 Z1008 52),(R (R Z4788 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1830 52),Z5756,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2786,Z6776,Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3874,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1210,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1210,Z1210⟩,⟨(R (R (R Z2061 u72 72) u112 112) u120 120),Z6012,(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R (R Z2061 u72 72) u112 112) u120 120)⟩,⟨(R u121 Z2944 121),(R (R Z7128 u35 35) u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨(R u27 Z1403 27),(R Z5168 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2296 37),(R (R Z6260 u35 35) u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3199,Z7282,Z3199,Z3199⟩⟩,⟨⟨Z742,Z4630,Z742,Z742⟩,⟨Z1547,Z5452,Z1547,Z1547⟩,⟨(R u52 Z2552 52),(R (R Z6581 u35 35) u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3321,Z7679,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4805 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1889 101),(R Z5783 u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2829,Z6842,Z2829,Z2829⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4000 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4899 u8 8) u72 72) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2137,(R (R Z6136 u35 35) u99 99),Z2137,Z2137⟩,⟨(R u121 Z2980 121),Z7150,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4426,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨Z2342,Z6450,Z2342,Z2342⟩,⟨Z3239,Z7354,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z804 80),(R Z4678 u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1584 91),(R Z5499 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6610,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3380,Z7724,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3743,Z88,Z88⟩,⟨(R u82 Z1134 82),(R (R (R Z4831 u8 8) u72 72) u112 112),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1933 101),(R Z5870 u120 120),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2864 52),Z6869,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z472,(R (R Z4038 u8 8) u72 72),Z472,Z472⟩,⟨Z1345,(R Z5084 u120 120),Z1345,Z1345⟩,⟨Z2162,Z6189,Z2162,Z2162⟩,⟨(R Z3100 u116 116),Z7187,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z648,Z4506,Z648,Z648⟩,⟨Z1508,Z5372,Z1508,Z1508⟩,⟨(R Z2381 u112 112),Z6496,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3267,Z7383,Z3267,Z3267⟩⟩,⟨⟨(R u82 Z914 82),Z4728,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u80 Z1635 80),Z5606,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2662 52),Z6670,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3443,Z7758,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3820,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1183,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z5968,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2924 57),Z7056,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z510,Z4152,Z510,Z510⟩,⟨(R u91 Z1384 91),Z5127,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),Z6223,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3172,Z7254,Z3172,Z3172⟩⟩,⟨⟨(R u6 Z691 6),Z4550,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1525,(R Z5408 u120 120),Z1525,Z1525⟩,⟨(R Z2432 u112 112),Z6537,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3283,Z7650,Z3283,Z3283⟩⟩,⟨⟨(R u82 Z934 82),(R (R Z4765 u8 8) u72 72),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5710 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z6753,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3550,(R (R Z7788 u35 35) u99 99),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7842,(R u65 Z20 65)⟩,⟨Z1021,(R (R Z4793 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u108 Z1855 108),(R (R Z5770 u112 112) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2799,Z6821,Z2799,Z2799⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3880,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1219,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1219,Z1219⟩,⟨(R u57 Z2074 57),Z6026,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2949 57),Z7134,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4308,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),(R Z5177 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),Z6264,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3203,Z7333,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z753 80),Z4648,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1551,Z5462,Z1551,Z1551⟩,⟨(R u82 Z2574 82),(R (R Z6590 u35 35) u99 99),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3337,Z7691,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3670,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1095,(R (R Z4810 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1893 101),(R (R Z5843 u112 112) u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2849,Z6847,Z2849,Z2849⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4010 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4903 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z6146,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7161,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4456 u120 120),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1495 u85 85),Z5317,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2351 u38 38),(R (R Z6458 u35 35) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3246,Z7360,Z3246,Z3246⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4696 u120 120),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u91 Z1591 91),Z5507,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2650 52),Z6619,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3386,(R (R Z7736 u35 35) u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3754,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R (R Z4837 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z5906,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2868,Z6875,Z2868,Z2868⟩⟩,⟨⟨Z484,Z4070,Z484,Z484⟩,⟨(R u82 Z1353 82),Z5091,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2193 u44 44),Z6195,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3117 57),Z7232,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z668,Z4518,Z668,Z668⟩,⟨Z1512,Z5377,Z1512,Z1512⟩,⟨Z2387,(R (R Z6500 u35 35) u99 99),Z2387,Z2387⟩,⟨Z3271,Z7389,Z3271,Z3271⟩⟩,⟨⟨(R u82 Z921 82),(R (R Z4751 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1643,(R Z5636 u112 112),Z1643,Z1643⟩,⟨(R u52 Z2666 52),Z6712,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3456,Z7766,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨(R Z1195 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2011,Z5986,Z2011,Z2011⟩,⟨(R u121 Z2932 121),Z7060,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4175 u120 120),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u108 Z2270 108) u112 112),Z6227,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3180,(R (R Z7259 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z701 80),(R Z4574 u120 120),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1530,Z5415,Z1530,Z1530⟩,⟨Z2438,Z6548,Z2438,Z2438⟩,⟨Z3291,(R (R Z7655 u35 35) u99 99),Z3291,Z3291⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4769 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1733 u38 38),Z5714,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2753,Z6758,Z2753,Z2753⟩,⟨Z3569,(R (R Z7795 u35 35) u99 99),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,Z7807,(R u1 Z5 1)⟩,⟨(R u91 Z973 91),(R (R Z4778 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1750,(R Z5739 u120 120),Z1750,Z1750⟩,⟨Z2771,Z6767,Z2771,Z2771⟩⟩,⟨⟨(R Z188 u72 72),Z3859,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z4863 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z5994 u35 35) u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2937 121),Z7112,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4218,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),Z5146,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6249,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3192,Z7266,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z710 80),(R Z4596 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1538,Z5433,Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R (R Z6569 u35 35) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3312 u120 120),Z7662,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),(R (R Z4798 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1878 37),(R Z5775 u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2804,Z6829,Z2804,Z2804⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3980 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1229,(R (R Z4889 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u121 Z2109 121),Z6121,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R (R Z7140 u35 35) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z593,(R Z4356 u120 120),Z593,Z593⟩,⟨(R u91 Z1430 91),(R Z5188 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2322 101),Z6284,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3208,Z7340,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z759 80),(R Z4662 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1559 27),(R Z5481 u112 112),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2587 82),(R (R Z6596 u35 35) u99 99),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3353,(R (R Z7699 u35 35) u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1104 21),(R (R Z4821 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1898 101),(R Z5851 u112 112),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2855 u120 120),(R (R Z6854 u35 35) u99 99),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5038 u112 112) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),Z6166,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7172,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z628,Z4474,Z628,Z628⟩,⟨Z1501,Z5342,Z1501,Z1501⟩,⟨Z2365,Z6469,Z2365,Z2365⟩,⟨Z3259,(R (R Z7367 u35 35) u99 99),Z3259,Z3259⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R Z4710 u120 120),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨Z1606,(R Z5571 u112 112),Z1606,Z1606⟩,⟨(R u52 Z2655 52),Z6627,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3417,Z7743,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R (R Z4843 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u37 Z1962 37),Z5946,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2873,Z6883,Z2873,Z2873⟩⟩,⟨⟨Z497,(R Z4107 u120 120),Z497,Z497⟩,⟨(R u27 Z1377 27),Z5100,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2222 u99 99),Z6202,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z3142 121),(R (R Z7239 u35 35) u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z678,(R Z4538 u120 120),Z678,Z678⟩,⟨Z1517,(R Z5398 u112 112),Z1517,Z1517⟩,⟨Z2401,Z6521,Z2401,Z2401⟩,⟨Z3276,(R (R Z7634 u35 35) u99 99),Z3276,Z3276⟩⟩,⟨⟨(R u82 Z926 82),(R (R Z4757 u8 8) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u80 Z1649 80),Z5667,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u37 Z2703 37),(R (R Z6739 u35 35) u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3521,(R (R Z7773 u35 35) u99 99),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,Z7815,(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R (R Z4784 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1762,Z5750,Z1762,Z1762⟩,⟨(R Z2778 u38 38),Z6771,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z192 u72 72),Z3866,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1205,(R (R Z4867 u8 8) u72 72),Z1205,Z1205⟩,⟨(R (R Z2058 u112 112) u120 120),Z6000,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,⟨(R u121 Z2941 121),Z7118,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4252,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),(R Z5161 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2290 37),Z6256,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3196,Z7271,Z3196,Z3196⟩⟩,⟨⟨Z724,Z4614,Z724,Z724⟩,⟨Z1544,Z5443,Z1544,Z1544⟩,⟨Z2537,(R (R Z6577 u35 35) u99 99),Z2537,Z2537⟩,⟨(R (R Z3316 u112 112) u120 120),Z7675,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1051 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1883 37),(R Z5779 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2813,Z6837,Z2813,Z2813⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3991 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1249 u120 120),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2126,(R (R Z6133 u35 35) u99 99),Z2126,Z2126⟩,⟨(R u121 Z2977 121),Z7146,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4390,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u21 Z1461 21),Z5214,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2336,Z6289,Z2336,Z2336⟩,⟨Z3219,Z7350,Z3219,Z3219⟩⟩,⟨⟨Z765,(R Z4670 u112 112),Z765,Z765⟩,⟨(R u27 Z1570 27),(R Z5492 u112 112),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6606,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3375,(R (R Z7704 u35 35) u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3716,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u6 Z1111 6),(R (R Z4826 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1903 101),Z5860,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u52 Z2860 52),Z6860,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z459,(R (R Z4032 u8 8) u72 72),Z459,Z459⟩,⟨Z1330,Z5072,Z1330,Z1330⟩,⟨(R u108 Z2159 108),Z6185,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3090 108),Z7180,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4486 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1505,(R Z5366 u112 112),Z1505,Z1505⟩,⟨(R Z2378 u112 112),Z6484,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3264,Z7374,Z3264,Z3264⟩⟩,⟨⟨(R u82 Z910 82),(R Z4719 u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1630 u16 16),Z5596,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2659 52),Z6665,(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3437,Z7754,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨Z1180,(R (R Z4847 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1986 101),Z5963,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u52 Z2877 52),Z7045,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z507,Z4132,Z507,Z507⟩,⟨(R u91 Z1381 91),Z5121,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2257 108),Z6210,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3150 121),Z7249,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u6 Z688 6),Z4544,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1521,Z5403,Z1521,Z1521⟩,⟨(R Z2429 u112 112),(R (R Z6533 u35 35) u99 99),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3280,Z7646,Z3280,Z3280⟩⟩,⟨⟨(R u82 Z931 82),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1654,Z5677,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6746,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3545,(R (R Z7784 u35 35) u99 99),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3603,Z7835,(R u1 Z17 1)⟩,⟨(R u52 Z1009 52),(R (R Z4789 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1831,(R Z5757 u120 120),Z1831,Z1831⟩,⟨Z2796,Z6778,Z2796,Z2796⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3875,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1212,(R (R Z4880 u8 8) u72 72),Z1212,Z1212⟩,⟨(R (R (R Z2062 u72 72) u112 112) u120 120),Z6018,(R (R (R Z2062 u72 72) u112 112) u120 120),(R (R (R Z2062 u72 72) u112 112) u120 120)⟩,⟨(R u121 Z2945 121),Z7129,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z567,Z4296,Z567,Z567⟩,⟨(R u91 Z1421 91),Z5171,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),Z6261,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3200,Z7290,Z3200,Z3200⟩⟩,⟨⟨(R Z747 u16 16),(R Z4634 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1548,Z5454,Z1548,Z1548⟩,⟨(R u52 Z2553 52),(R (R Z6582 u35 35) u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3322,Z7680,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R Z5784 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2830,Z6843,Z2830,Z2830⟩⟩,⟨⟨Z352,(R (R Z4004 u8 8) u72 72),Z352,Z352⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R Z4900 u8 8) u72 72) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2140 u44 44),Z6137,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2981 121),Z7151,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4442 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1476,Z5314,Z1476,Z1476⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨Z3240,Z7356,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z806 80),(R Z4680 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1585 91),(R Z5503 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2646 u99 99),Z6612,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3382,Z7730,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,(R (R Z4833 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1934 101),(R Z5871 u120 120),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2865 52),Z6871,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z475,(R (R Z4040 u8 8) u72 72),Z475,Z475⟩,⟨(R u82 Z1347 82),Z5085,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2163,Z6190,Z2163,Z2163⟩,⟨Z3105,Z7228,Z3105,Z3105⟩⟩,⟨⟨Z660,Z4510,Z660,Z660⟩,⟨Z1509,Z5373,Z1509,Z1509⟩,⟨Z2382,(R (R Z6497 u35 35) u99 99),Z2382,Z2382⟩,⟨Z3268,Z7385,Z3268,Z3268⟩⟩,⟨⟨(R u82 Z916 82),Z4730,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u80 Z1640 80),Z5612,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2663 52),Z6688,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3446,Z7760,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z165,Z3823,Z165,Z165⟩,⟨Z1184,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z5982,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),Z7057,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z511,(R Z4164 u112 112),Z511,Z511⟩,⟨(R u91 Z1385 91),Z5132,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2264 108),Z6224,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3173,Z7255,Z3173,Z3173⟩⟩,⟨⟨(R Z694 u16 16),Z4552,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1526,Z5409,Z1526,Z1526⟩,⟨(R Z2433 u112 112),Z6538,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3284,Z7651,Z3284,Z3284⟩⟩,⟨⟨(R u82 Z935 82),(R (R Z4766 u8 8) u72 72),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5711,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),Z6754,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3551,(R (R Z7789 u35 35) u99 99),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7848,(R u65 Z21 65)⟩,⟨(R u82 Z1026 82),(R (R Z4794 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1857,(R Z5771 u112 112),Z1857,Z1857⟩,⟨(R Z2800 u120 120),Z6823,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R Z1224 u8 8),(R (R (R (R Z4885 u8 8) u72 72) u112 112) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2093 121),Z6102,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z7135,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4327,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1425 91),Z5180,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),Z6269,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3204,(R (R Z7334 u35 35) u99 99),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z754 80),(R Z4652 u112 112),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1552,Z5468,Z1552,Z1552⟩,⟨(R u82 Z2577 82),(R (R Z6591 u35 35) u99 99),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3339,Z7694,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1097 21),(R (R Z4811 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1894 101),(R (R Z5847 u112 112) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,(R (R Z6848 u35 35) u99 99),Z2850,Z2850⟩⟩,⟨⟨Z429,(R (R Z4012 u8 8) u72 72),Z429,Z429⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4906,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z6150,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7162,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4462,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1496,Z5322,Z1496,Z1496⟩,⟨(R Z2353 u38 38),(R (R Z6459 u35 35) u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3247,Z7361,Z3247,Z3247⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),Z4700,(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u91 Z1592 91),(R Z5535 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2651 52),Z6620,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3388,(R (R Z7738 u35 35) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1150 21),(R (R Z4838 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z1957 u70 70),Z5910,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨Z2869,Z6876,Z2869,Z2869⟩⟩,⟨⟨Z485,Z4078,Z485,Z485⟩,⟨Z1356,Z5092,Z1356,Z1356⟩,⟨(R u108 Z2197 108),Z6196,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3132 121),Z7233,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z669,Z4522,Z669,Z669⟩,⟨Z1513,(R Z5378 u120 120),Z1513,Z1513⟩,⟨Z2388,Z6501,Z2388,Z2388⟩,⟨Z3272,Z7390,Z3272,Z3272⟩⟩,⟨⟨(R u82 Z922 82),(R (R Z4752 u8 8) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u80 Z1644 80),(R Z5647 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2667 52),Z6731,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3462,Z7767,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z176,Z3840,Z176,Z176⟩,⟨(R Z1196 u85 85),(R (R Z4859 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2016,Z5988,Z2016,Z2016⟩,⟨(R u121 Z2933 121),Z7065,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4176 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R Z5141 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6229,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3181,(R (R Z7260 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨Z703,(R Z4576 u120 120),Z703,Z703⟩,⟨Z1533,Z5416,Z1533,Z1533⟩,⟨Z2443,Z6552,Z2443,Z2443⟩,⟨Z3294,(R (R Z7657 u35 35) u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z4772 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1734 u38 38),(R (R Z5734 u112 112) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2755,Z6759,Z2755,Z2755⟩,⟨Z3570,(R (R Z7796 u35 35) u99 99),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7809,(R u1 Z6 1)⟩,⟨(R u91 Z977 91),(R (R Z4781 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1759,(R Z5747 u120 120),Z1759,Z1759⟩,⟨(R Z2774 u38 38),Z6768,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z189 u72 72),Z3860,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1201,Z1201⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z5996 u35 35) u99 99),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2938 121),Z7113,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4234,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),Z5147,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2276,Z6250,Z2276,Z2276⟩,⟨Z3193,Z7267,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z713 80),Z4602,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1539,(R Z5436 u112 112),Z1539,Z1539⟩,⟨(R u121 Z2519 121),(R (R Z6570 u35 35) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3313 u112 112),Z7664,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1043 21),(R (R Z4799 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u37 Z1879 37),Z5776,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2805 u120 120),(R (R Z6830 u35 35) u99 99),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3984 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1232,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1232,Z1232⟩,⟨Z2112,Z6125,Z2112,Z2112⟩,⟨(R u121 Z2974 121),(R (R Z7142 u35 35) u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4360,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1446,(R Z5189 u120 120),Z1446,Z1446⟩,⟨Z2325,Z6285,Z2325,Z2325⟩,⟨Z3209,Z7343,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z760 80),(R Z4664 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1560 27),(R Z5484 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2588 u116 116),(R (R Z6598 u35 35) u99 99),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3359,(R (R Z7700 u35 35) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1899 101),(R Z5853 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2856 u120 120),(R (R Z6855 u35 35) u99 99),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4026 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5052 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2156 108),Z6168,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7177,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4478,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1502,(R Z5348 u120 120),Z1502,Z1502⟩,⟨Z2374,Z6470,Z2374,Z2374⟩,⟨Z3260,(R (R Z7368 u35 35) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z830,(R Z4712 u120 120),Z830,Z830⟩,⟨Z1621,(R Z5583 u120 120),Z1621,Z1621⟩,⟨(R u52 Z2656 52),Z6628,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3432,Z7745,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R (R Z4844 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1972 37),Z5958,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2874,Z7041,Z2874,Z2874⟩⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,⟨(R u91 Z1378 91),(R Z5111 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2251 108),Z6203,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3143 121),Z7242,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u6 Z679 6),(R Z4539 u120 120),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1518,(R (R Z5399 u112 112) u120 120),Z1518,Z1518⟩,⟨Z2406,Z6523,Z2406,Z2406⟩,⟨Z3277,Z7640,Z3277,Z3277⟩⟩,⟨⟨(R u82 Z927 82),(R (R Z4758 u8 8) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1650,(R Z5668 u120 120),Z1650,Z1650⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6742,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3522,(R (R Z7774 u35 35) u99 99),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,Z7816,(R u1 Z11 1)⟩,⟨Z989,(R (R Z4785 u8 8) u72 72),Z989,Z989⟩,⟨Z1763,Z5751,Z1763,Z1763⟩,⟨(R Z2779 u38 38),Z6773,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z193 u72 72),Z3868,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1206,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1206,Z1206⟩,⟨(R (R Z2059 u72 72) u112 112),Z6006,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u121 Z2942 121),(R (R Z7119 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4272,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z5163,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),(R (R Z6257 u35 35) u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3197,Z7278,Z3197,Z3197⟩⟩,⟨⟨Z738,Z4618,Z738,Z738⟩,⟨Z1545,Z5444,Z1545,Z1545⟩,⟨Z2541,(R (R Z6578 u35 35) u99 99),Z2541,Z2541⟩,⟨Z3317,Z7676,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1055 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1885 37),Z5780,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,(R (R Z6839 u35 35) u99 99),Z2824,Z2824⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3992 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4895 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2134,(R (R Z6134 u35 35) u99 99),Z2134,Z2134⟩,⟨(R u121 Z2978 121),Z7147,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4408 u120 120),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1463,(R Z5215 u112 112),Z1463,Z1463⟩,⟨Z2339,Z6292,Z2339,Z2339⟩,⟨Z3233,Z7351,Z3233,Z3233⟩⟩,⟨⟨Z768,(R Z4672 u112 112),Z768,Z768⟩,⟨(R u27 Z1572 27),(R Z5493 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2642 u116 116),Z6608,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3376,Z7720,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u6 Z1115 6),(R (R Z4827 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1904 101),(R Z5863 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2862,Z6861,Z2862,Z2862⟩⟩,⟨⟨Z466,(R (R (R Z4034 u8 8) u72 72) u120 120),Z466,Z466⟩,⟨(R Z1331 u18 18),Z5078,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2160,Z6186,Z2160,Z2160⟩,⟨(R u108 Z3094 108),Z7182,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4500 u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1506,(R Z5369 u120 120),Z1506,Z1506⟩,⟨(R Z2379 u112 112),Z6490,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3265,Z7375,Z3265,Z3265⟩⟩,⟨⟨(R u82 Z911 82),(R Z4720 u120 120),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1631 u16 16),(R Z5601 u112 112),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2660 52),Z6666,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3439,Z7756,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3817,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(R (R Z4848 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1987 101),Z5965,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u52 Z2878 52),Z7047,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z508,Z4147,Z508,Z508⟩,⟨(R u91 Z1382 91),(R Z5123 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2258 108),Z6212,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,Z7251,Z3155,Z3155⟩⟩,⟨⟨(R u6 Z689 6),Z4546,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1522,(R Z5404 u120 120),Z1522,Z1522⟩,⟨(R Z2430 u112 112),(R (R Z6534 u35 35) u99 99),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3281,Z7647,Z3281,Z3281⟩⟩,⟨⟨(R u82 Z932 82),(R (R Z4762 u8 8) u72 72),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5689 u112 112) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),Z6748,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3546,(R (R Z7785 u35 35) u99 99),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,Z7836,(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1016 82),(R (R Z4791 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u52 Z1834 52),Z5767,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2797,Z6819,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3876,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1214,(R (R Z4881 u8 8) u72 72),Z1214,Z1214⟩,⟨(R (R (R Z2063 u72 72) u112 112) u120 120),Z6020,(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R (R Z2063 u72 72) u112 112) u120 120)⟩,⟨Z2946,Z7131,Z2946,Z2946⟩⟩,⟨⟨Z579,(R Z4300 u120 120),Z579,Z579⟩,⟨(R u91 Z1422 91),(R (R Z5174 u112 112) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z6262,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3201,Z7291,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z751 80),Z4642,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1549,(R Z5457 u112 112),Z1549,Z1549⟩,⟨(R u52 Z2555 52),(R (R Z6584 u35 35) u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3326,Z7685,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4807 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R Z5785 u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2831,Z6845,Z2831,Z2831⟩⟩,⟨⟨Z406,(R (R Z4006 u8 8) u72 72),Z406,Z406⟩,⟨Z1254,(R (R Z4901 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u108 Z2144 108),Z6138,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2982 121),Z7158,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4444 u112 112),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1483,Z5315,Z1483,Z1483⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨Z3241,Z7357,Z3241,Z3241⟩⟩,⟨⟨(R u80 Z809 80),Z4684,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1586 91),(R Z5504 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2648 52),Z6617,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3384,(R (R Z7733 u35 35) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3749,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1139 82),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1936 101),Z5887,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u52 Z2866 52),Z6872,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z478,(R (R Z4044 u8 8) u72 72),Z478,Z478⟩,⟨(R u82 Z1350 82),Z5089,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2168,Z6192,Z2168,Z2168⟩,⟨(R u57 Z3106 57),(R (R Z7229 u35 35) u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z665,Z4512,Z665,Z665⟩,⟨Z1510,(R Z5375 u112 112),Z1510,Z1510⟩,⟨Z2383,(R (R Z6498 u35 35) u99 99),Z2383,Z2383⟩,⟨Z3269,Z7386,Z3269,Z3269⟩⟩,⟨⟨(R u82 Z918 82),(R (R Z4733 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1641,(R Z5613 u120 120),Z1641,Z1641⟩,⟨(R u52 Z2664 52),Z6704,(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3447,Z7761,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3824,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1193,(R (R Z4856 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z5984,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),Z7058,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z515 27),Z4168,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1387 91),(R Z5134 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),Z6225,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3174,Z7256,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z698 80),(R Z4562 u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1527,(R Z5412 u120 120),Z1527,Z1527⟩,⟨Z2434,Z6539,Z2434,Z2434⟩,⟨Z3285,(R (R Z7652 u35 35) u99 99),Z3285,Z3285⟩⟩,⟨⟨Z936,(R (R Z4767 u8 8) u72 72),Z936,Z936⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨(R u101 Z2740 101),(R (R Z6755 u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3563,(R (R Z7790 u35 35) u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1027 82),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u108 Z1859 108),(R Z5772 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2801 u120 120),Z6824,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3883,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),(R (R (R Z4886 u8 8) u72 72) u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2096 121),Z6105,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),Z7136,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4343 u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),(R Z5183 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),Z6270,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3205,Z7335,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4658 u112 112) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,(R Z5469 u120 120),Z1553,Z1553⟩,⟨Z2584,(R (R Z6592 u35 35) u99 99),Z2584,Z2584⟩,⟨Z3341,Z7695,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1895 101),(R (R Z5848 u112 112) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2852,(R (R Z6850 u35 35) u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4016 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4917 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,Z6158,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7164,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨(R Z1498 u85 85),(R Z5323 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2354 u38 38),(R (R Z6460 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3251,(R (R Z7362 u35 35) u99 99),Z3251,Z3251⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4702,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1596 91),(R Z5538 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2652 52),Z6622,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3390,(R (R Z7739 u35 35) u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1151 21),(R (R Z4839 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1958,(R (R Z5918 u35 35) u99 99),Z1958,Z1958⟩,⟨(R u52 Z2870 52),Z6877,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z488,(R Z4094 u112 112),Z488,Z488⟩,⟨(R u27 Z1363 27),(R Z5095 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2200 108),(R (R Z6197 u35 35) u99 99),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z3136 121),Z7235,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z670,(R Z4526 u112 112),Z670,Z670⟩,⟨Z1514,Z5379,Z1514,Z1514⟩,⟨Z2389,Z6509,Z2389,Z2389⟩,⟨Z3273,Z7395,Z3273,Z3273⟩⟩,⟨⟨(R u82 Z923 82),(R (R Z4753 u8 8) u72 72),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u80 Z1646 80),(R Z5648 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2669 52),Z6736,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3463,Z7768,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z177,Z3841,Z177,Z177⟩,⟨(R Z1197 u85 85),(R (R Z4860 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2019,Z5990,Z2019,Z2019⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4178,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),Z5142,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6230,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3186,(R (R Z7262 u35 35) u99 99),Z3186,Z3186⟩⟩,⟨⟨Z704,Z4578,Z704,Z704⟩,⟨Z1535,Z5417,Z1535,Z1535⟩,⟨Z2449,Z6561,Z2449,Z2449⟩,⟨Z3297,(R (R Z7658 u35 35) u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4774 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1735 u38 38),(R Z5735 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2760,Z6761,Z2760,Z2760⟩,⟨Z3572,Z7803,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7810,(R u1 Z7 1)⟩,⟨(R u91 Z979 91),(R (R Z4782 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1760,(R Z5748 u120 120),Z1760,Z1760⟩,⟨(R Z2776 u38 38),Z6769,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z190 u72 72),Z3861,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1202,(R (R Z4865 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z2035 u8 8) u38 38),Z5997,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2939 121),Z7115,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4238 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),(R Z5153 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),Z6252,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,Z7269,Z3194,Z3194⟩⟩,⟨⟨Z716,(R Z4606 u120 120),Z716,Z716⟩,⟨Z1540,(R Z5439 u120 120),Z1540,Z1540⟩,⟨(R u121 Z2525 121),(R (R Z6571 u35 35) u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7665,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1044 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1880 37),Z5777,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨Z343,(R (R Z3986 u8 8) u72 72),Z343,Z343⟩,⟨Z1238,(R (R Z4891 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2117,Z6126,Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R (R Z7143 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4368,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,⟨Z3210,(R (R Z7344 u35 35) u99 99),Z3210,Z3210⟩⟩,⟨⟨Z761,(R Z4666 u112 112),Z761,Z761⟩,⟨(R u27 Z1565 27),Z5487,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,(R (R Z6600 u35 35) u99 99),Z2594,Z2594⟩,⟨Z3372,(R (R Z7702 u35 35) u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3708,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u6 Z1109 6),(R (R Z4823 u8 8) u72 72),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1901 101),Z5854,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2857 u120 120),Z6857,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4028 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5065,Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6169,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3052,Z7178,Z3052,Z3052⟩⟩,⟨⟨(R Z640 u5 5),Z4480,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1503,Z5354,Z1503,Z1503⟩,⟨(R Z2376 u112 112),Z6481,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3262,Z7371,Z3262,Z3262⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4715 u120 120),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1628,Z5587,Z1628,Z1628⟩,⟨(R u52 Z2657 52),Z6661,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3433,Z7746,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3811,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u21 Z1160 21),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1973 37),Z5961,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2875,Z7043,Z2875,Z2875⟩⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,⟨(R u91 Z1379 91),Z5115,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),Z6204,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3144 121),Z7245,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u6 Z680 6),(R Z4540 u120 120),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1519,(R Z5401 u112 112),Z1519,Z1519⟩,⟨Z2420,Z6525,Z2420,Z2420⟩,⟨Z3278,(R (R Z7643 u35 35) u99 99),Z3278,Z3278⟩⟩,⟨⟨(R u82 Z929 82),(R (R Z4759 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u80 Z1651 80),Z5674,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2712 37),Z6743,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3524,(R (R Z7775 u35 35) u99 99),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3598,Z7817,(R u1 Z15 1)⟩,⟨(R u52 Z999 52),(R (R Z4787 u8 8) u72 72),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨Z2784,Z6774,Z2784,Z2784⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3873,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1208,(R (R Z4874 u8 8) u72 72),Z1208,Z1208⟩,⟨(R (R Z2060 u72 72) u120 120),Z6009,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,⟨(R u121 Z2943 121),Z7122,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,Z4274,Z560,Z560⟩,⟨(R u27 Z1402 27),(R Z5165 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2294 37),(R (R Z6258 u35 35) u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3198,Z7280,Z3198,Z3198⟩⟩,⟨⟨Z739,(R Z4622 u112 112),Z739,Z739⟩,⟨Z1546,(R Z5450 u120 120),Z1546,Z1546⟩,⟨(R u52 Z2544 52),(R (R Z6580 u35 35) u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3319,Z7677,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4804 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5782,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2827,Z6840,Z2827,Z2827⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3996 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4898 u8 8) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2135,(R (R Z6135 u35 35) u99 99),Z2135,Z2135⟩,⟨(R u121 Z2979 121),Z7149,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z605,Z4412,Z605,Z605⟩,⟨(R u21 Z1467 21),Z5221,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2341,Z6449,Z2341,Z2341⟩,⟨Z3234,(R (R Z7353 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R u91 Z1580 91),(R Z5495 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6609,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3378,Z7721,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3742,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1132 82),(R (R Z4828 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1932 101),(R Z5869 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2863,Z6862,Z2863,Z2863⟩⟩,⟨⟨Z471,(R (R (R Z4036 u8 8) u72 72) u120 120),Z471,Z471⟩,⟨(R u82 Z1344 82),Z5083,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2161,Z6188,Z2161,Z2161⟩,⟨(R u108 Z3097 108),Z7185,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z647,Z4504,Z647,Z647⟩,⟨Z1507,Z5370,Z1507,Z1507⟩,⟨Z2380,Z6494,Z2380,Z2380⟩,⟨Z3266,Z7376,Z3266,Z3266⟩⟩,⟨⟨(R u82 Z913 82),Z4724,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1632 u16 16),(R Z5604 u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2661 52),Z6669,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3441,Z7757,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3818,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1182,(R (R Z4849 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1988 101),Z5966,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2879,Z7052,Z2879,Z2879⟩⟩,⟨⟨Z509,Z4150,Z509,Z509⟩,⟨(R u91 Z1383 91),Z5125,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),Z6221,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,Z7252,Z3158,Z3158⟩⟩,⟨⟨Z690,Z4548,Z690,Z690⟩,⟨Z1524,Z5405,Z1524,Z1524⟩,⟨(R Z2431 u112 112),(R (R Z6536 u35 35) u99 99),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3282,Z7649,Z3282,Z3282⟩⟩,⟨⟨(R u82 Z933 82),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5695,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2732 101),Z6752,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3547,(R (R Z7786 u35 35) u99 99),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7840,(R u65 Z19 65)⟩,⟨(R u82 Z1018 82),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u52 Z1837 52),(R Z5769 u112 112),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2798,(R (R Z6820 u35 35) u99 99),Z2798,Z2798⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3879,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1216,(R (R Z4882 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u57 Z2067 57),Z6022,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),Z7132,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4304,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),(R Z5175 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),Z6263,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3202,Z7292,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z752 80),Z4646,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1550,(R Z5460 u120 120),Z1550,Z1550⟩,⟨Z2573,(R (R Z6589 u35 35) u99 99),Z2573,Z2573⟩,⟨Z3331,(R (R Z7688 u35 35) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5829,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2847,Z6846,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4008 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4902 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z6145,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7160,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R Z4454 u120 120),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1494 u85 85),Z5316,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2350 u38 38),(R (R Z6457 u35 35) u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3245,Z7359,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z815 80),(R Z4694 u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1590 91),(R Z5505 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2649 52),Z6618,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,(R (R Z7735 u35 35) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3750,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4836 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1937 101),Z5890,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2867,Z6873,Z2867,Z2867⟩⟩,⟨⟨Z481,(R (R Z4048 u8 8) u72 72),Z481,Z481⟩,⟨Z1352,Z5090,Z1352,Z1352⟩,⟨Z2170,Z6193,Z2170,Z2170⟩,⟨(R u57 Z3112 57),Z7230,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z666,Z4514,Z666,Z666⟩,⟨Z1511,Z5376,Z1511,Z1511⟩,⟨Z2386,(R (R Z6499 u35 35) u99 99),Z2386,Z2386⟩,⟨Z3270,Z7387,Z3270,Z3270⟩⟩,⟨⟨(R u82 Z920 82),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u80 Z1642 80),(R (R Z5634 u112 112) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2665 52),Z6711,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3449,Z7762,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3833,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1194,(R (R Z4857 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z2009 u99 99),Z5985,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u121 Z2931 121),(R (R Z7059 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4174 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2269 108),Z6226,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3178,(R (R Z7257 u35 35) u99 99),Z3178,Z3178⟩⟩,⟨⟨(R u80 Z700 80),Z4570,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1528,(R Z5414 u120 120),Z1528,Z1528⟩,⟨Z2437,Z6540,Z2437,Z2437⟩,⟨Z3288,(R (R Z7654 u35 35) u99 99),Z3288,Z3288⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4768 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,(R Z5713 u120 120),Z1726,Z1726⟩,⟨(R Z2748 u85 85),Z6756,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3564,(R (R Z7794 u35 35) u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1029 82),(R (R Z4796 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u108 Z1862 108),(R Z5773 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2802 u120 120),Z6826,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3891,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),(R (R (R Z4887 u8 8) u72 72) u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2100 121),Z6106,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),(R (R Z7137 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4354 u120 120),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z5184,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),Z6276,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3206,Z7337,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4659 u112 112) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1554 27),Z5470,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2585 82),(R (R Z6593 u35 35) u99 99),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3351,Z7696,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3691,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u21 Z1099 21),(R (R Z4815 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1896 101),(R (R Z5849 u112 112) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2853 u120 120),(R (R Z6851 u35 35) u99 99),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4020 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4962 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2152,Z6162,Z2152,Z2152⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7165,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z621,Z4468,Z621,Z621⟩,⟨(R Z1499 u85 85),(R Z5333 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2355 u38 38),Z6461,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3257,(R (R Z7364 u35 35) u99 99),Z3257,Z3257⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4704,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u91 Z1597 91),(R Z5567 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2653 52),Z6624,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3401,(R (R Z7740 u35 35) u99 99),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1152 21),(R (R Z4841 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1960 37),Z5922,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2871 52),Z6881,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z491,Z4102,Z491,Z491⟩,⟨(R u27 Z1365 27),(R Z5098 u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),(R (R Z6198 u35 35) u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3137 121),Z7236,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨Z1515,Z5381,Z1515,Z1515⟩,⟨Z2392,Z6510,Z2392,Z2392⟩,⟨Z3274,Z7396,Z3274,Z3274⟩⟩,⟨⟨(R u82 Z924 82),(R (R Z4755 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1647,(R Z5659 u120 120),Z1647,Z1647⟩,⟨(R u52 Z2672 52),Z6737,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3517,(R (R Z7770 u35 35) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,⟨(R Z1198 u85 85),(R (R (R Z4861 u8 8) u72 72) u112 112),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2028,Z5992,Z2028,Z2028⟩,⟨(R u121 Z2935 121),(R (R Z7109 u35 35) u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4180,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),(R Z5144 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2273 108),Z6245,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3187,(R (R Z7263 u35 35) u99 99),Z3187,Z3187⟩⟩,⟨⟨Z707,Z4586,Z707,Z707⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨(R (R Z2458 u16 16) u44 44),Z6563,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3303,(R (R Z7659 u35 35) u99 99),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4776 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1736,(R Z5736 u112 112),Z1736,Z1736⟩,⟨Z2764,Z6762,Z2764,Z2764⟩,⟨Z3574,Z7805,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36103 ok36103)
