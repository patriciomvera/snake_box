import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s28992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300893853155356) (lf 57349) (lf 57349)) (node (lf 105015240155279) (lf 8412724189696705167388) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586587) (lf 1466436) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315284664) (lf 96766955749396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980732527781374738436) (lf 105564660129856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 900822191598796858) (lf 3825639449) (lf 3825639449)) (node (lf 70925010329681) (lf 8117206980551277395980) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002361) (lf 891797393983979546) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1946378253) (lf 900827140743299136) (lf 1946378253) (lf 1946378253)) (node (lf 12953526449) (lf 8412616123096857378880) (lf 12953526449) (lf 12953526449)) (node (lf 66527500738601) (lf 9445624755439914237964) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326251) (lf 999895880608284720) (lf 3326251) (lf 3326251))) (node (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 7315496973) (lf 693635714461679636) (lf 7315496973) (lf 7315496973)) (node (lf 17248919729) (lf 8117360104038119899150) (lf 17248919729) (lf 17248919729)) (node (lf 3539303) (lf 1071965570347958342) (lf 3539303) (lf 3539303)))) (node (node (node (lf 2483134469) (lf 1134992877333479452) (lf 2483134469) (lf 2483134469)) (node (lf 97318524526761) (lf 1026915283644481566) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555816989) (lf 1044943977214443590) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 8707754996888236507156) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 837765197531136046) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 1144031964640034902) (lf 16711622825) (lf 16711622825)) (node (lf 57731139264581) (lf 8781316788803793485836) (lf 57731139264581) (lf 57731139264581)) (node (lf 17248821441) (lf 8560289133987883630618) (lf 17248821441) (lf 17248821441))) (node (node (lf 990878240020267148) (lf 1008916280780783688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 9298194964217533874272) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712016041) (lf 8781641047976964751372) (lf 16712016041) (lf 16712016041)) (node (lf 3440961) (lf 1153018270220681264) (lf 3440961) (lf 3440961))) (node (node (lf 15503515811) (lf 6420223628153316507676) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 806234503587856410) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 108861181181966) (lf 2007251) (lf 2007251)) (node (lf 3359091) (lf 14898937936) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1207006483456303108) (lf 963857191004717086) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 123709890928797) (lf 16577691740) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 8781641052375011262484) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 153935386189846) (lf 1144021519413788718) (lf 153935386189846) (lf 153935386189846)) (node (lf 8389140533) (lf 8412616113201252728878) (lf 8389140533) (lf 8389140533)) (node (lf 130307766132901) (lf 90169349013516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 1071946878650187812) (lf 3162383) (lf 3162383))) (node (node (lf 10671595673) (lf 1008923973604081750) (lf 10671595673) (lf 10671595673)) (node (lf 876621) (lf 135799081926668) (lf 876621) (lf 876621)) (node (lf 1639370194860933196) (lf 666610815545278478) (lf 1639370194860933196) (lf 1639370194860933196)) (node (lf 3244363) (lf 13288128580) (lf 3244363) (lf 3244363))) (node (node (lf 11879653541) (lf 1026915283510263836) (lf 11879653541) (lf 11879653541)) (node (lf 8043744303020015894674) (lf 1112518860668239898) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 129751902421006) (lf 8121131061) (lf 8121131061)) (node (lf 3416479) (lf 1071986461069115472) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5436219405) (lf 878307491728326696) (lf 5436219405) (lf 5436219405)) (node (lf 1515687) (lf 9298113868637915480104) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 1153042462899437660) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106334) (lf 792718201376342042) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10404369013426366930962) (lf 878307492936286266) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575611) (lf 8412670162993851039802) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 9445525676248111906828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326235) (lf 127554355527716) (lf 3326235) (lf 3326235))) (node (node (lf 303139) (lf 1035953267949748324) (lf 303139) (lf 303139)) (node (lf 1695883) (lf 806234502782550030) (lf 1695883) (lf 1695883)) (node (lf 13503584176538449985582) (lf 8781343811501069385742) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3195229) (lf 17180917828) (lf 3195229) (lf 3195229))) (node (node (lf 96768634421388) (lf 8264979100320919928860) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641470535) (lf 98418102501424) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040562678857908) (lf 693635711844433940) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 954870333587488792) (lf 8707908158857985982556) (lf 954870333587488792) (lf 954870333587488792))))) (node (node (node (node (lf 286739) (lf 878307490923020316) (lf 286739) (lf 286739)) (node (lf 131404458745999) (lf 8486529180390187106332) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853203) (lf 122057803939908) (lf 14832853203) (lf 14832853203)) (node (lf 8523849851) (lf 8781442893991406600212) (lf 8523849851) (lf 8523849851))) (node (node (lf 99516071190675) (lf 117659288035414) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120705081) (lf 1135009372222488634) (lf 8120705081) (lf 8120705081)) (node (lf 1585337444088905808) (lf 8781289767206029213708) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 17249067257) (lf 990876586591518746) (lf 17249067257) (lf 17249067257))) (node (node (lf 51129237020685) (lf 1008913531800387648) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 9298167925027583557696) (lf 1597507) (lf 1597507)) (node (lf 15638257893) (lf 1044912086343876620) (lf 15638257893) (lf 15638257893)) (node (lf 3506485) (lf 108863462883376) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284316102818) (lf 774706007795548188) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1695823) (lf 98416223354900) (lf 1695823) (lf 1695823)) (node (lf 130857723297968) (lf 8781442890692871716878) (lf 130857723297968) (lf 130857723297968)) (node (lf 3244397) (lf 127556637229126) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 1144021518205829148) (lf 4630814725) (lf 4630814725)) (node (lf 12953460911) (lf 7896044219945569435678) (lf 12953460911) (lf 12953460911)) (node (lf 53332555767837) (lf 1466448) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 1044916484390387732) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893331) (lf 900827139535339566) (lf 10268893331) (lf 10268893331)) (node (lf 138001528610971) (lf 1144037462198173792) (lf 138001528610971) (lf 138001528610971)) (node (lf 57731139018789) (lf 693631312992616460) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293443) (lf 9445777885523826507802) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 1117002671837872200) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 9298276031209849946212) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 7449976939) (lf 9445732841830971326476) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 129754184122416) (lf 3178821) (lf 3178821))) (node (node (lf 57727649128485) (lf 8486258964412544385052) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714383) (lf 98416626008090) (lf 16040714383) (lf 16040714383)) (node (lf 2023603) (lf 8707754993589701623822) (lf 2023603) (lf 2023603)) (node (lf 3539315) (lf 17180917840) (lf 3539315) (lf 3539315)))) (node (node (node (lf 918828892453707914) (lf 1026927928028200990) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 1035922483570327592) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265136760400524181660) (lf 15838576691) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153060609606910172) (lf 9445732846229017837588) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1253527) (lf 878307492533633076) (lf 1253527) (lf 1253527)) (node (lf 1423205656265441308) (lf 7822257255745224917044) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 1062977070778040484) (lf 8707601870102859120652) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227925) (lf 8117459195324550135844) (lf 3227925) (lf 3227925))) (node (node (lf 15100797081) (lf 1117010368419266646) (lf 15100797081) (lf 15100797081)) (node (lf 745539) (lf 16577036300) (lf 745539) (lf 745539)) (node (lf 16980484331) (lf 8559955861018387841038) (lf 16980484331) (lf 16980484331)) (node (lf 3178833) (lf 655428) (lf 3178833) (lf 3178833))) (node (node (lf 12416589993) (lf 7822203199355556839452) (lf 12416589993) (lf 12416589993)) (node (lf 51132995510293) (lf 98417297195044) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 8560280120191559106574) (lf 7852564533) (lf 7852564533)) (node (lf 3506559) (lf 129757136912476) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10134659219) (lf 1008913530189774888) (lf 10134659219) (lf 10134659219)) (node (lf 1466535) (lf 9298275998224501112872) (lf 1466535) (lf 1466535)) (node (lf 140202699612375) (lf 1112518865231642718) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 8117360110635189665818) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102814874558611) (lf 963877535123947578) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 9371900854828492554298) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 990868890010025996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326245) (lf 8191345250811324891172) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 1135032459752079460) (lf 1351717) (lf 1351717)) (node (lf 1794187) (lf 98415820800014) (lf 1794187) (lf 1794187)) (node (lf 17114718415) (lf 7305649321597894688782) (lf 17114718415) (lf 17114718415)) (node (lf 3318163) (lf 1071977664975962180) (lf 3318163) (lf 3318163))) (node (node (lf 129753983254668) (lf 9371783744745506291740) (lf 129753983254668) (lf 129753983254668)) (node (lf 122609976631495) (lf 16577331248) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 9445426601454356086804) (lf 974935) (lf 974935)) (node (lf 1116999920173121560) (lf 8781713150650979549278) (lf 1116999920173121560) (lf 1116999920173121560))))) (node (node (node (node (lf 1204363) (lf 954870333855924252) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410574) (lf 9150620974244193681436) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846151899) (lf 130853897093188) (lf 16846151899) (lf 16846151899)) (node (lf 8523833403) (lf 990873288056537108) (lf 8523833403) (lf 8523833403))) (node (node (lf 117108525703317) (lf 125357413204068) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 1144019870012129344) (lf 12953526453) (lf 12953526453)) (node (lf 17248821469) (lf 6493920523659648335884) (lf 17248821469) (lf 17248821469)) (node (lf 17249050873) (lf 1071941381092147226) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361549) (lf 1116998270033264704) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 120955675049996) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 8707755012281399296048) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 7895918118056491204636) (lf 1368103) (lf 1368103)) (node (lf 5436465167) (lf 16577101844) (lf 5436465167) (lf 5436465167)) (node (lf 958563) (lf 9530015758) (lf 958563) (lf 958563)) (node (lf 3162479) (lf 8191345269503022563398) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1638552) (lf 878297595452440606) (lf 1638552) (lf 1638552)) (node (lf 12953460905) (lf 9371783745845017919518) (lf 12953460905) (lf 12953460905)) (node (lf 105180088500219139439820828) (lf 127555362160720) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389501021) (lf 120956211920916) (lf 8389501021) (lf 8389501021))) (node (node (lf 14429642899) (lf 1008913530592428078) (lf 14429642899) (lf 14429642899)) (node (lf 137451504287898) (lf 1144039661221429348) (lf 137451504287898) (lf 137451504287898)) (node (lf 107598678076773038304280644) (lf 8191048000041778364428) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 792723699739787300) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1008922874092453972) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 806225706555179020) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8781713105571002810380) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 8560280138883256778800) (lf 3293509) (lf 3293509))) (node (node (lf 10920940896786378440740) (lf 783720903631814684) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1728595) (lf 16577151002) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 990869989521752078) (lf 1859795) (lf 1859795)) (node (lf 3424633) (lf 1071977664975962192) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9961593105864873598982) (lf 1134993976845107230) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9002839869819446395028) (lf 9297996775047603634216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298167940976408625308) (lf 17181892736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023726687) (lf 738675005847797786) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1515673) (lf 1008913530995081268) (lf 1515673) (lf 1515673)) (node (lf 4362592287) (lf 7822320306140008218676) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 7305703363693911605260) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 990882084149657636) (lf 3424537) (lf 3424537))) (node (node (lf 15101075613) (lf 1026943873429831776) (lf 15101075613) (lf 15101075613)) (node (lf 1695949) (lf 1044933529236733964) (lf 1695949) (lf 1695949)) (node (lf 16980484301) (lf 6051225688587089690638) (lf 16980484301) (lf 16980484301)) (node (lf 3293521) (lf 129749620490308) (lf 3293521) (lf 3293521))) (node (node (lf 163831125229602) (lf 9297942725255005323292) (lf 163831125229602) (lf 163831125229602)) (node (lf 12544308438262509764628) (lf 1112511164757819428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114389) (lf 8560289127390813863950) (lf 16712114389) (lf 16712114389)) (node (lf 878288798956634136) (lf 130856782774366) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 14161240211) (lf 1135014319756378152) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 837768498280611892) (lf 2023615) (lf 2023615)) (node (lf 8265145767599913156766) (lf 5460875833932270125068) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 891797393312874522) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8043492070650799079562) (lf 1026927929907249210) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 8486511182484352008250) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1152998479011282956) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 9445723847825856102436) (lf 3457321) (lf 3457321))) (node (node (lf 10773348921001831055364) (lf 1117019164512288870) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6241787981) (lf 1044913185855266830) (lf 6241787981) (lf 6241787981)) (node (lf 16040960233) (lf 8560027918612425900046) (lf 16040960233) (lf 16040960233)) (node (lf 3514795) (lf 1071984262045827140) (lf 3514795) (lf 3514795))) (node (node (lf 7449485359) (lf 9298059818845317169180) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553951382) (lf 1062947930162167856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 90169885884436) (lf 2023639) (lf 2023639)) (lf 878288799225069596)))) (node (node (node (node (lf 1597587) (lf 1026927927893983260) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 6862945487022662680606) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675162) (lf 13289021510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 891794095449096212) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848893111279762) (lf 138550008963196) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12953526441) (lf 1008922876307046484) (lf 12953526441) (lf 12953526441)) (node (lf 15504007331) (lf 81373255860236) (lf 15504007331) (lf 15504007331)) (node (lf 17249050817) (lf 129752707727386) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312397) (lf 1144019867797536832) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 9298276022413756923988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241449) (lf 130851279847436) (lf 15638241449) (lf 15638241449)) (node (lf 3178813) (lf 999895880608383024) (lf 3178813) (lf 3178813))) (node (node (lf 11342766243) (lf 9150296715071022415900) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 1112516661242298388) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 1062927584633323534) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3285391) (lf 8781650087062056714310) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155211) (lf 864777999202385950) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 9298167906335885885470) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 140749501890640) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180253) (lf 130851816718356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1261038683667218452) (lf 1116988374428614702) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3959857181) (lf 7822230230848925761582) (lf 3959857181) (lf 3959857181)) (node (lf 107598678076773038304034852) (lf 6493992581253686394892) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244301) (lf 8707655926492527198244) (lf 3244301) (lf 3244301))) (node (node (lf 14966579343) (lf 1117009268907638868) (lf 14966579343) (lf 14966579343)) (node (lf 57729796874309) (lf 1112485874379390988) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 6051198666989325418510) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 8781650074967428808752) (lf 3227975) (lf 3227975))) (node (node (lf 11342766245) (lf 900814493943660572) (lf 11342766245) (lf 11342766245)) (node (lf 14698586323) (lf 999883787658313754) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1152999578523009038) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 1071978764487606352) (lf 3539321) (lf 3539321)))) (node (node (node (lf 927837191354310794) (lf 107213927809064) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 319511) (lf 9150449844055423057960) (lf 319511) (lf 319511)) (node (lf 53332690001951) (lf 1112516666074136668) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 8117306067439661121562) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 50031738740763) (lf 1116999922052169780) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 9298167918430513791028) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 8191147079233580695564) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 1071946878650286116) (lf 3162395) (lf 3162395))) (node (node (lf 123158188507292) (lf 1135030260728823904) (lf 123158188507292) (lf 123158188507292)) (node (lf 1679499) (lf 1153019920293822476) (lf 1679499) (lf 1679499)) (node (lf 9298226494919463764140) (lf 693632413309550606) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3359063) (lf 14898937924) (lf 3359063) (lf 3359063))) (node (node (lf 97318390243469) (lf 8264952078723155656732) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963860) (lf 98418102403120) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549813) (lf 9445804900524521013262) (lf 16980549813) (lf 16980549813)) (node (lf 837753102903230488) (lf 140753327095916) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 46731190542357) (lf 98967589773364) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361316282518) (lf 1116991675178090548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371950412022486253726) (lf 639588117464072204) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 999883785980379162) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1286173) (lf 1135009370007896122) (lf 1286173) (lf 1286173)) (node (lf 8657575985) (lf 9150611983537613340730) (lf 8657575985) (lf 8657575985)) (node (lf 66527500755017) (lf 8191246158425383026700) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195179) (lf 891809487940780080) (lf 3195179) (lf 3195179))) (node (node (lf 99517145063587) (lf 1135043458626453624) (lf 99517145063587) (lf 99517145063587)) (node (lf 7315497029) (lf 1062947927880466446) (lf 7315497029) (lf 7315497029)) (node (lf 16040927409) (lf 792711604306575374) (lf 16040927409) (lf 16040927409)) (node (lf 3539301) (lf 990900775847329862) (lf 3539301) (lf 3539301))) (node (node (lf 7449468943) (lf 9298113862040845713436) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 5369266227) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 9445471637450629873684) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107213927710748))))) (node (node (node (node (node (lf 155653) (lf 837755301926486044) (lf 155653) (lf 155653)) (node (lf 131404458762415) (lf 9150593952646429409308) (lf 131404458762415) (lf 131404458762415)) (node (lf 8255135771) (lf 2023492) (lf 8255135771) (lf 8255135771)) (node (lf 1121531563521933496) (lf 8117360107336654782484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840614172431630340) (lf 107215270019136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 1008908582655885370) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313297) (lf 8190993956846249820172) (lf 70925010313297) (lf 70925010313297)) (node (lf 17249067261) (lf 108861986488346) (lf 17249067261) (lf 17249067261))) (node (node (lf 51129237069837) (lf 954870336271843392) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559289) (lf 8412670166292385923136) (lf 17248559289) (lf 17248559289)) (node (lf 57731139051561) (lf 9395896332) (lf 57731139051561) (lf 57731139051561)) (node (lf 3440943) (lf 1044931877553078320) (lf 3440943) (lf 3440943))) (node (node (lf 125906229469349) (lf 774704908015468568) (lf 125906229469349) (lf 125906229469349)) (node (lf 15906611405) (lf 806234503185203220) (lf 15906611405) (lf 15906611405)) (node (lf 17248886961) (lf 8191147080333092323342) (lf 17248886961) (lf 17248886961)) (node (lf 3309929) (lf 1153030364848586822) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 1134992876326379548) (lf 4630618117) (lf 4630618117)) (node (lf 11879702701) (lf 1135001674701570078) (lf 11879702701) (lf 11879702701)) (node (lf 51133398294557) (lf 1112516664597741638) (lf 51133398294557) (lf 51133398294557)) (node (lf 9372081034554964132026) (lf 9932767252) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080579607) (lf 878304193596047406) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 1026943871886327904) (lf 16711622809) (lf 16711622809)) (node (lf 59930162520133) (lf 9445399575458545303564) (lf 59930162520133) (lf 59930162520133)) (node (lf 9482770506747171569856) (lf 8707863086577828479002) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1302559) (lf 1026930672914726979) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 9298276029010826690656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638012073) (lf 9445723834631716569100) (lf 15638012073) (lf 15638012073)) (node (lf 3473729) (lf 120958090969136) (lf 3473729) (lf 3473729))) (node (node (lf 15503581351) (lf 7822176177757792567324) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 1112479278249050138) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 8117459183229922230286) (lf 2007219) (lf 2007219)) (node (lf 3391859) (lf 15570108496) (lf 3391859) (lf 3391859)))) (node (node (node (lf 94568470126730) (lf 1008893187278503966) (lf 94568470126730) (lf 94568470126730)) (node (lf 3557072917) (lf 837764099965665320) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218653) (lf 16577708126) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 9445723839029763080212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 153935386189844) (lf 837768496066019380) (lf 153935386189844) (lf 153935386189844)) (node (lf 8389140509) (lf 9150539919346505515054) (lf 8389140509) (lf 8389140509)) (node (lf 134705812644005) (lf 8117306059743079727116) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457297) (lf 1153011673150816292) (lf 3457297) (lf 3457297))) (node (node (lf 12953313437) (lf 1008923977362178134) (lf 12953313437) (lf 12953313437)) (node (lf 647235) (lf 9395658764) (lf 647235) (lf 647235)) (node (lf 1639378441399517260) (lf 81373390077966) (lf 1639378441399517260) (lf 1639378441399517260)) (node (lf 3260747) (lf 990900775847247940) (lf 3260747) (lf 3260747))) (node (node (lf 128104984289445) (lf 1116987276057837596) (lf 128104984289445) (lf 128104984289445)) (node (lf 1744981) (lf 806241101328810020) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 130851414065166) (lf 8389566565) (lf 8389566565)) (node (lf 3359103) (lf 1153051255569743952) (lf 3359103) (lf 3359103)))) (node (node (node (lf 149536802717708) (lf 900827139132686376) (lf 149536802717708) (lf 149536802717708)) (node (lf 1515671) (lf 9150593959243499175976) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 1153057309057876060) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 7305703371390492999706) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 87421711769747) (lf 900827140340645946) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575599) (lf 8486457139288823463994) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 891789696731480076) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178789) (lf 129753378816036) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 1035953271707844708) (lf 11208532131) (lf 11208532131)) (node (lf 1794243) (lf 806241099852414990) (lf 1794243) (lf 1794243)) (node (lf 17114718443) (lf 9445426598155821203470) (lf 17114718443) (lf 17114718443)) (node (lf 3244381) (lf 999920069864292420) (lf 3244381) (lf 3244381))) (node (node (lf 129754184655012) (lf 8412553052910864777244) (lf 129754184655012) (lf 129754184655012)) (node (lf 12618104422856248672278) (lf 135801497845808) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991351) (lf 8117261028144852451348) (lf 991351) (lf 991351)) (node (lf 963877532842246168) (lf 9445777921807710224476) (lf 963877532842246168) (lf 963877532842246168))))) (node (node (node (node (lf 548883) (lf 900805696709787676) (lf 548883) (lf 548883)) (node (lf 855780697969049742) (lf 9150611967044938924060) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846135515) (lf 127555362160708) (lf 16846135515) (lf 16846135515)) (node (lf 8389615707) (lf 891794094777991188) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516339626131) (lf 117660831809622) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 1008911881190768704) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490653) (lf 9445372553860781031436) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969537) (lf 999883785980477466) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6241361941) (lf 1026926277485690944) (lf 6241361941) (lf 6241361941)) (node (lf 565315) (lf 9371954901322555981888) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 1062926485121794060) (lf 16712016103) (lf 16712016103)) (node (lf 3522869) (lf 8117459201921619902512) (lf 3522869) (lf 3522869))) (node (node (lf 1026919682362613922) (lf 6862900449926877265948) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5436465223) (lf 98416223453204) (lf 5436465223) (lf 5436465223)) (node (lf 140753462198448) (lf 9445525677347623534606) (lf 140753462198448) (lf 140753462198448)) (node (lf 3260781) (lf 129755660517446) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4764852231) (lf 878294296917508126) (lf 4764852231) (lf 4764852231)) (node (lf 106114751766697) (lf 8264979101420431556638) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057693) (lf 2023504) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067565) (lf 1062930883168305172) (lf 8658067565) (lf 8658067565))) (node (node (lf 10671562903) (lf 954870335063883822) (lf 10671562903) (lf 10671562903)) (node (lf 104466155454618) (lf 1035953270164340836) (lf 104466155454618) (lf 104466155454618)) (node (lf 64328745918533) (lf 693631313797922828) (lf 64328745918533) (lf 64328745918533)) (node (lf 3318163) (lf 8781713113267584204826) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 1135017070347386952) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278210) (lf 639588116323221516) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 8255283307) (lf 8707908114877520871436) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 130853695766576) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999397) (lf 9150341751067296202780) (lf 57728185999397) (lf 57728185999397)) (node (lf 6510223439) (lf 135800021352474) (lf 6510223439) (lf 6510223439)) (node (lf 2056419) (lf 8781541969884674048014) (lf 2056419) (lf 2056419)) (node (lf 3252619) (lf 999920069864292432) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171471) (lf 1035935127282958366) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 7822203205952626606120) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298167940976811344028) (lf 15839158380) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1139548161054703836) (lf 9445777882225291624468) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1253525) (lf 900827139937992756) (lf 1253525) (lf 1253525)) (node (lf 1564735) (lf 8264979113515059462196) (lf 1564735) (lf 1564735)) (node (lf 1099005867797004452) (lf 8781388846397831544844) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277077) (lf 8191246171619522560036) (lf 3277077) (lf 3277077))) (node (node (lf 15101075615) (lf 1135024766928781398) (lf 15101075615) (lf 15101075615)) (node (lf 876611) (lf 990890333708189708) (lf 876611) (lf 876611)) (node (lf 16980484325) (lf 8707529813608332689422) (lf 16980484325) (lf 16980484325)) (node (lf 3211601) (lf 120952453726276) (lf 3211601) (lf 3211601))) (node (node (lf 15637815465) (lf 8264925057125391384604) (lf 15637815465) (lf 15637815465)) (node (lf 12544308438262509879364) (lf 12013830180) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852433461) (lf 8707854072781503954958) (lf 7852433461) (lf 7852433461)) (node (lf 123154631229507) (lf 130856648556636) (lf 123154631229507) (lf 123154631229507)))) (node (node (node (lf 10403094675) (lf 1026927928699289640) (lf 10403094675) (lf 10403094675)) (node (lf 1466519) (lf 9372080988917983051816) (lf 1466519) (lf 1466519)) (node (lf 122610245099679) (lf 1071984266676387944) (lf 122610245099679) (lf 122610245099679)) (node (lf 2105473) (lf 8191147086930162090010) (lf 2105473) (lf 2105473))) (node (node (lf 120407060603027) (lf 1008908580441292858) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 8265105217603160948794) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 999876089398984716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375401) (lf 8560280132286187012132) (lf 3375401) (lf 3375401))) (node (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925259) (lf 12013649934) (lf 1925259) (lf 1925259)) (node (lf 17114718383) (lf 738668409583337486) (lf 17114718383) (lf 17114718383)) (node (lf 3375457) (lf 1153042459476590660) (lf 3375457) (lf 3375457))) (node (node (lf 1062946280693858444) (lf 9298023790048298139676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 118211661586583) (lf 990890336124108848) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 6493992585651732906004) (lf 2040055) (lf 2040055)) (node (lf 1135014318682636312) (lf 8781713156148537688168) (lf 1135014318682636312) (lf 1135014318682636312))))) (node (node (node (node (lf 1335435) (lf 963877533110681628) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 9298275991627431346204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967070875) (lf 140749501890628) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 1044916484390289428) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136316053) (lf 126456924831846) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 1026930677746794568) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668572) (lf 666609715228344332) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751841) (lf 1153006175592775706) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 14832345243) (lf 1116999922857476160) (lf 14832345243) (lf 14832345243)) (node (lf 1859779) (lf 9371954912317672259668) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 122055186694156) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473719) (lf 8781541988576371720240) (lf 3473719) (lf 3473719))) (node (node (lf 3154452519) (lf 8264852999531353325596) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 990890334245060628) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 990869989521653774) (lf 958547) (lf 958547)) (node (lf 3211631) (lf 8560280150977884684358) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1638568) (lf 878300893987373086) (lf 1638568) (lf 1638568)) (node (lf 864788446912544936) (lf 9298113863140357341214) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105181121531399715726917660) (lf 135805256138832) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 114852675792889672658419804) (lf 122055723565076) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429708439) (lf 1026916381881040942) (lf 14429708439) (lf 14429708439)) (node (lf 4362559541) (lf 1135043457082949752) (lf 4362559541) (lf 4362559541)) (node (lf 107598678076773038304280612) (lf 8559982881516640485388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 96768029491236) (lf 3383707) (lf 3383707))) (node (node (lf 10671546511) (lf 1008922877850550356) (lf 10671546511) (lf 10671546511)) (node (lf 44535120453701) (lf 806229005090111500) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 9445795892225754628108) (lf 15906726115) (lf 15906726115)) (node (lf 3342661) (lf 8707854091473201627184) (lf 3342661) (lf 3342661))) (node (node (lf 10920940896786848227366) (lf 810742501396086812) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5839167571) (lf 990890334647713818) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1044913185855504398) (lf 1859763) (lf 1859763)) (node (lf 3449251) (lf 1153042459476590672) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95668115988618) (lf 1135014319085289502) (lf 95668115988618) (lf 95668115988618)) (node (lf 466983) (lf 9371783751342576058408) (lf 466983) (lf 466983)) (node (lf 1826911) (lf 999920075568562268) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 7305649328194964455450) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1269787) (lf 1026919680415924276) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 8412616116499787612212) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 792710505600253964) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473689) (lf 999889283538616356) (lf 3473689) (lf 3473689))) (node (node (lf 15101075609) (lf 1035951072684589152) (lf 15101075609) (lf 15101075609)) (node (lf 1679555) (lf 1071955127001006092) (lf 1679555) (lf 1679555)) (node (lf 16980484269) (lf 6493947546356924235790) (lf 16980484269) (lf 16980484269)) (node (lf 3391829) (lf 130849266335812) (lf 3391829) (lf 3391829))) (node (node (lf 163834346455074) (lf 6862999529118679597084) (lf 163834346455074) (lf 163834346455074)) (node (lf 121510330785941) (lf 1062947929356861476) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114357) (lf 8707908115977032499214) (lf 16712114357) (lf 16712114357)) (node (lf 878294296514854936) (lf 140752387571806) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 7748434236364146507923) (lf 1144021519011135528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1368215) (lf 864790096044884020) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194654) (lf 5682236762817187397644) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 84667764604954) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8043618172539944263818) (lf 1035935129162006586) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 9150593969139103825978) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 891789697402585100) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506473) (lf 8560289139485441769508) (lf 3506473) (lf 3506473))) (node (node (lf 10773348927598900822020) (lf 1135033563021803622) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7315529805) (lf 1044933529370951694) (lf 7315529805) (lf 7315529805)) (node (lf 17248936173) (lf 8707601871202370748430) (lf 17248936173) (lf 17248936173)) (node (lf 3375461) (lf 1153049056546455620) (lf 3375461) (lf 3375461))) (node (node (lf 61026184060967) (lf 8265096193911231774748) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108003719927611542) (lf 1071955129416925232) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 8117306064141126238228) (lf 2039929) (lf 2039929)) (lf 756690508633669660)))) (node (node (node (node (lf 1597603) (lf 1035935127148740636) (lf 1597603) (lf 1597603)) (node (lf 3288719401) (lf 9297915704756752678942) (lf 3288719401) (lf 3288719401)) (node (lf 1810525) (lf 16577511494) (lf 1810525) (lf 1810525)) (node (lf 17114816731) (lf 108861583835156) (lf 17114816731) (lf 17114816731))) (node (node (lf 954862087250813074) (lf 138551552737404) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 1026937274816561236) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 8117234002149041668108) (lf 15772442787) (lf 15772442787)) (node (lf 141304224555201) (lf 140747824168986) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14832345237) (lf 1144021520621748288) (lf 14832345237) (lf 14832345237)) (node (lf 97926681079912863791333380) (lf 9372081013107238862932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899593) (lf 140746884644876) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244349) (lf 1044931877553176624) (lf 3244349) (lf 3244349))) (node (node (lf 11745435815) (lf 9297870667660967264284) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 1062947928283119636) (lf 6375989263) (lf 6375989263)) (node (lf 2023669) (lf 1071934784022282254) (lf 2023669) (lf 2023669)) (node (lf 3309935) (lf 8707908146763358076998) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1171595) (lf 878307491057238046) (lf 1171595) (lf 1171595)) (node (lf 1532083) (lf 9371954882630858309662) (lf 1532083) (lf 1532083)) (node (lf 121510733455517) (lf 140754065293392) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719085) (lf 140747421515796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 153933305790484) (lf 1116999921649516590) (lf 153933305790484) (lf 153933305790484)) (node (lf 8389091381) (lf 8264952088618760306734) (lf 8389091381) (lf 8389091381)) (node (lf 130307766132963) (lf 738667309266403340) (lf 130307766132963) (lf 130307766132963)) (node (lf 3260685) (lf 90165322743844) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 1135023663659057236) (lf 14966841503) (lf 14966841503)) (node (lf 15638012103) (lf 98415686483980) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478821) (lf 6493920524759159963662) (lf 68726792478821) (lf 68726792478821)) (node (lf 3293511) (lf 8707908134668730171440) (lf 3293511) (lf 3293511))) (node (node (lf 11879653543) (lf 954857689472204828) (lf 11879653543) (lf 11879653543)) (node (lf 14698602707) (lf 1044933530176258074) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 120955809267726) (lf 8389599349) (lf 8389599349)) (node (lf 3187075) (lf 1153043558988234832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 3288457229) (lf 878297596123529256) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123072213014) (lf 7822320299542938452008) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 1062970470351863900) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 8191093043734633545754) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404224882845128286226) (lf 1135014320561684532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228243487) (lf 8265006138411358617658) (lf 4228243487) (lf 4228243487)) (node (lf 108203214755541699262988326) (lf 8560081960708442816524) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244315) (lf 1153011673150914596) (lf 3244315) (lf 3244315))) (node (node (lf 123158188507288) (lf 1135030264486920288) (lf 123158188507288) (lf 123158188507288)) (node (lf 1695939) (lf 1152998479011700748) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 84671925010446) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 15570108484) (lf 3490135) (lf 3490135))) (node (node (lf 130304007577765) (lf 9297969746852769595420) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 135801497747504) (lf 134154714497172) (lf 134154714497172)) (node (lf 16443547861) (lf 6051225691885624573972) (lf 16443547861) (lf 16443547861)) (node (lf 878304192119652376) (lf 8560289170271767347292) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 46732801155093) (lf 107214464712756) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 1135006073687605300) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 7305550241306580729868) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 1044919782925172762) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568816) (lf 9298276008120105762874) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500754985) (lf 8560181039900245147660) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 96762392510512) (lf 3244331) (lf 3244331))) (node (node (lf 99517413499043) (lf 1144050654123114616) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167947789) (lf 1071955127135223822) (lf 5167947789) (lf 5167947789)) (node (lf 17248936113) (lf 7305703364793423233038) (lf 17248936113) (lf 17248936113)) (node (lf 3359079) (lf 999907975236288582) (lf 3359079) (lf 3359079))) (node (node (lf 91277957943850287122137102) (lf 9371900838335818137628) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376104027) (lf 12013142084) (lf 6376104027) (lf 6376104027)) (node (lf 13872496543863466164280) (lf 792714902841458708) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 783712106397941788))))) (node (node (node (node (node (lf 286725) (lf 878304192388087836) (lf 286725) (lf 286725)) (node (lf 131403519221903) (lf 9298167905236374257692) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584825608357357961242) (lf 120958292295748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 8191147083631627206676) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980840616371454885892) (lf 109964250415176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 1026922981165400122) (lf 4362543145) (lf 4362543145)) (node (lf 1585337444088922204) (lf 8559928838321111941132) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304359002337) (lf 8191246166121964421146) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6241361947) (lf 963877535526600768) (lf 6241361947) (lf 6241361947)) (node (lf 17248559281) (lf 9298113881832055013440) (lf 17248559281) (lf 17248559281)) (node (lf 66527500509225) (lf 990868890010124300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375413) (lf 1071953475719954480) (lf 3375413) (lf 3375413))) (node (node (lf 125906229502117) (lf 9298167903037351002136) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832738445) (lf 1112479277846396948) (lf 14832738445) (lf 14832738445)) (node (lf 140753462198504) (lf 8560081961807954444302) (lf 140753462198504) (lf 140753462198504)) (node (lf 3178861) (lf 120959567364166) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 106114751783081) (lf 1144008873956327454) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718605853) (lf 1112518863621029958) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 990873288056635412) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 864786795295408174) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 1117015864433901664) (lf 1531963) (lf 1531963)) (node (lf 59930430971973) (lf 6051225687487578062860) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227907) (lf 8781650062872800903194) (lf 3227907) (lf 3227907))) (node (node (lf 17044242358287) (lf 1026930679290298440) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217785703672605851654) (lf 9372063005305799114848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835670185) (lf 8560289126291302236172) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 122057602613296) (lf 3522881) (lf 3522881))) (node (node (lf 1035923583082487970) (lf 8264898035527627112476) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 16040845519) (lf 806241100657721370) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 8191246159524894654478) (lf 2056439) (lf 2056439)) (node (lf 3424627) (lf 15838576720) (lf 3424627) (lf 3424627)))) (node (node (node (lf 112160656171146) (lf 1008913529518686238) (lf 112160656171146) (lf 112160656171146)) (node (lf 93091568007182266614972436) (lf 1008900885806055464) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 15570722920) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975724) (lf 8560289130689348747284) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10268893333) (lf 878304193998700596) (lf 10268893333) (lf 10268893333)) (node (lf 8389042205) (lf 9298113871936450363438) (lf 8389042205) (lf 8389042205)) (node (lf 134706081079461) (lf 8191093036038052151308) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490065) (lf 891802891542118436) (lf 3490065) (lf 3490065))) (node (node (lf 15100797085) (lf 1026938375871692886) (lf 15100797085) (lf 15100797085)) (node (lf 745551) (lf 12013633548) (lf 745551) (lf 745551)) (node (lf 13429788191944845590604) (lf 8117234003248553295886) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293515) (lf 999907975236206660) (lf 3293515) (lf 3293515))) (node (node (lf 12416524453) (lf 1135001674567352348) (lf 12416524453) (lf 12416524453)) (node (lf 51132995625029) (lf 98417297096740) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 140747018862606) (lf 8389566549) (lf 8389566549)) (node (lf 3383707) (lf 122060555403356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204243) (lf 954870334661230632) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 9298167911833444024360) (lf 2023609) (lf 2023609)) (node (lf 123710025162911) (lf 1044957171353976926) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099733975230) (lf 792718202181648410) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008792731) (lf 954865384912748602) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 9150539925943575281722) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 76971183210508) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 130852890460196) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 1117018061242564708) (lf 15235063971) (lf 15235063971)) (node (lf 1925315) (lf 98415820701710) (lf 1925315) (lf 1925315)) (node (lf 17114718439) (lf 6493992582353198022670) (lf 17114718439) (lf 17114718439)) (node (lf 3277149) (lf 1044956066809086020) (lf 3277149) (lf 3277149))) (node (node (lf 1062946280693858444) (lf 9150422815860589019164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104419007622332438) (lf 11811577904) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040503) (lf 8559982885914686996500) (lf 1040503) (lf 1040503)) (node (lf 1008913529116033048) (lf 8781713149551467921500) (lf 1008913529116033048) (lf 1008913529116033048))))) (node (node (node (node (lf 548899) (lf 900827138327379996) (lf 548899) (lf 548899)) (node (lf 1071961176731410598) (lf 9298185919634883772444) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832853147) (lf 135805256138820) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 81369229721620) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108525670547) (lf 123158389948512) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 1116998272247857216) (lf 8120639529) (lf 8120639529)) (node (lf 15101321437) (lf 5682263784414951669772) (lf 15101321437) (lf 15101321437)) (node (lf 17249067233) (lf 1044919782925271066) (lf 17249067233) (lf 17249067233))) (node (node (lf 6241361933) (lf 1026927930309902400) (lf 6241361933) (lf 6241361933)) (node (lf 581699) (lf 9298113886230101524552) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 1071933684510752780) (lf 15638257865) (lf 15638257865)) (node (lf 3359031) (lf 8191246178216592326704) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631049378) (lf 7379409283991684235292) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6376005711) (lf 135799618797588) (lf 6376005711) (lf 6376005711)) (node (lf 140753462165680) (lf 891790796243107854) (lf 140753462165680) (lf 140753462165680)) (node (lf 3309933) (lf 130855172161606) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13490266265) (lf 94568604327966) (lf 13490266265) (lf 13490266265)) (node (lf 11879686313) (lf 9150422816960100646942) (lf 11879686313) (lf 11879686313)) (node (lf 68725718556701) (lf 120958292295760) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067549) (lf 1071938082557263892) (lf 8658067549) (lf 8658067549))) (node (node (lf 14429659287) (lf 963877534318641198) (lf 14429659287) (lf 14429659287)) (node (lf 137451705688242) (lf 1117018063457157220) (lf 137451705688242) (lf 137451705688242)) (node (lf 59930162274341) (lf 84671790792716) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326211) (lf 792723698934480932) (lf 3326211) (lf 3326211))) (node (node (lf 10671579279) (lf 1144024269602144328) (lf 10671579279) (lf 10671579279)) (node (lf 1035945575462789314) (lf 806222408020246540) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 893035) (lf 8781695091172493295628) (lf 893035) (lf 893035)) (node (lf 3227973) (lf 140749300564016) (lf 3227973) (lf 3227973))) (node (node (lf 89464347826477860678582308) (lf 9297915703657241051164) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6510223433) (lf 98416626106394) (lf 6510223433) (lf 6510223433)) (node (lf 2056403) (lf 9445624756539425865742) (lf 2056403) (lf 2056403)) (node (lf 3375481) (lf 1044956066809086032) (lf 3375481) (lf 3375481)))) (node (node (node (lf 3154239495) (lf 1116979578335592478) (lf 3154239495) (lf 3154239495)) (node (lf 1098979476296319140) (lf 7822257249148155150376) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811278492) (lf 16577822828) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609204256988) (lf 8781713109969049321492) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12416393365) (lf 954870335466537012) (lf 12416393365) (lf 12416393365)) (node (lf 4362592315) (lf 7822284277342989189172) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 9445471633052583362572) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375385) (lf 8560181053094384680996) (lf 3375385) (lf 3375385))) (node (node (lf 12953297049) (lf 1144031962425442390) (lf 12953297049) (lf 12953297049)) (node (lf 876635) (lf 999897532962947084) (lf 876635) (lf 876635)) (node (lf 15906676941) (lf 8781316789903305113614) (lf 15906676941) (lf 15906676941)) (node (lf 3244369) (lf 122052099571780) (lf 3244369) (lf 3244369))) (node (node (lf 15637881001) (lf 8412499009715336232988) (lf 15637881001) (lf 15637881001)) (node (lf 12544200348022960848916) (lf 990890335318802468) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980582645) (lf 8781641049076476379150) (lf 16980582645) (lf 16980582645)) (node (lf 702645114081869848) (lf 140752253354076) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 14161191059) (lf 1035935127954047016) (lf 14161191059) (lf 14161191059)) (node (lf 1564839) (lf 1026916384095633454) (lf 1564839) (lf 1564839)) (node (lf 140202699579551) (lf 1112519965414375528) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 8560081968405024210970) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 120407194820755) (lf 1008913531397734458) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325179) (lf 9371909862027747311674) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 1044912086343778316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408169) (lf 8707854084876131860516) (lf 3408169) (lf 3408169))) (node (node (lf 10773132748219717271556) (lf 1144039659006836836) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8634058124478226382986) (lf 16577052686) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773452463) (lf 90169483231246) (lf 140203773452463) (lf 140203773452463)) (node (lf 3440993) (lf 1071978764487606340) (lf 3440993) (lf 3440993))) (node (node (lf 1433647) (lf 7822320292945868685340) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 999897535378866224) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 738671707312914452) (lf 2089207) (lf 2089207)) (lf 1144021517937393688)))) (node (node (node (node (lf 1597579) (lf 1008892087766876188) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 9372062967922403770396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569883) (lf 108863664291910) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 1071938082557165588) (lf 16980599019) (lf 16980599019))) (node (node (lf 117110136348821) (lf 136350985707640) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 1035937877001551944) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 120956614574106) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 86322065875085) (lf 1135012668542779456) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 9298185950421209350228) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016101) (lf 127552744914956) (lf 16712016101) (lf 16712016101)) (node (lf 3506487) (lf 11811815472) (lf 3506487) (lf 3506487))) (node (node (lf 6912548903) (lf 8412426952121298173980) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 1112511163684077588) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 999877188910612494) (lf 811091) (lf 811091)) (node (lf 3244399) (lf 8560289158177139441734) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13423149208) (lf 837756401438113822) (lf 13423149208) (lf 13423149208)) (node (lf 434227) (lf 9298122870339612098590) (lf 434227) (lf 434227)) (node (lf 105181121517887267174711324) (lf 129754385449040) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224768237) (lf 127553281785876) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 963857191877664914) (lf 1026927929101942830) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362559517) (lf 1144050656337707128) (lf 4362559517) (lf 4362559517)) (node (lf 107598382910851810972958756) (lf 8781343810401557757964) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178765) (lf 8117360116132747804708) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 1026937276360065108) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 806234502648332300) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 9445804899425009385484) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 8781641067768174051376) (lf 3162439) (lf 3162439))) (node (node (lf 10920940896786848227364) (lf 837764099160358940) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6107603027) (lf 999883785980239898) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 1062927584633421838) (lf 1728691) (lf 1728691)) (node (lf 3473785) (lf 1044957166320730192) (lf 3473785) (lf 3473785)))) (node (node (node (lf 113260302033034) (lf 1144001176099864606) (lf 113260302033034) (lf 113260302033034)) (node (lf 466967) (lf 8412580081105698816040) (lf 466967) (lf 466967)) (node (lf 69825498701915) (lf 1112511168515915868) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457138711704186634616894) (lf 738675006653104154) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32437673631771) (lf 1026927929504596020) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 8412670159695316156468) (lf 4228341807) (lf 4228341807)) (node (lf 61029808365639) (lf 96766418878476) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490073) (lf 1044925280483409956) (lf 3490073) (lf 3490073))) (node (node (lf 105563720745112) (lf 1117015862219309152) (lf 105563720745112) (lf 105563720745112)) (node (lf 1794253) (lf 1112519959240359948) (lf 1794253) (lf 1794253)) (node (lf 15906480301) (lf 693632412504244238) (lf 15906480301) (lf 15906480301)) (node (lf 3473749) (lf 140746078945348) (lf 3473749) (lf 3473749))) (node (node (lf 163834346553390) (lf 7084360458003596869660) (lf 163834346553390) (lf 163834346553390)) (node (lf 134705007206549) (lf 1071955128611618852) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 8781695092272004923406) (lf 16980549861) (lf 16980549861)) (node (lf 94568201674776) (lf 129757942218856) (lf 94568201674776) (lf 94568201674776)))) (node (node (node (lf 1220629) (lf 95669055479854) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 900818893063913524) (lf 2023591) (lf 2023591)) (node (lf 9371954918371161129118) (lf 6051171644292049518604) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 10335322138) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618171440365453450) (lf 1116994971498381370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9371810785588751483038) (lf 9298167921729048674362) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273498697) (lf 108861046964236) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522857) (lf 8707863092075386617892) (lf 3522857) (lf 3522857))) (node (node (lf 10773348927599102173188) (lf 1144040762276560998) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436448781) (lf 1044913186862333966) (lf 5436448781) (lf 5436448781)) (node (lf 16040960177) (lf 8781388847497343172622) (lf 16040960177) (lf 16040960177)) (node (lf 3391845) (lf 1153051255569743940) (lf 3391845) (lf 3391845))) (node (node (lf 61026184060943) (lf 8412670146501176623132) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553853078) (lf 108863664209988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515496) (lf 8191093040436098662420) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 878294296783290396)))) (node (node (node (node (lf 106663500726410) (lf 1116978478823964700) (lf 106663500726410) (lf 106663500726410)) (node (lf 4362477615) (lf 963864888861179934) (lf 4362477615) (lf 4362477615)) (node (lf 53332555817045) (lf 999907980940656710) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816699) (lf 8117459186528457113620) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087519248530) (lf 139651064365182) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711688377) (lf 1135023665873649748) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 8191020978444014092300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249018081) (lf 8191345245313766752282) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345229) (lf 954873085252239432) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943859833552900) (lf 9298167937122211463254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136904835899561) (lf 8191345237617185357836) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 1062946276331094064) (lf 3350935) (lf 3350935))) (node (node (lf 15503532199) (lf 9371657643955939688476) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 1112518860265586708) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 1152999578522910734) (lf 2056437) (lf 2056437)) (node (lf 3342703) (lf 9445777909713082318918) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1269899) (lf 900827138461597726) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 9298185920734395400222) (lf 1466531) (lf 1466531)) (node (lf 139103053766813) (lf 14764703795) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 8191345242015231868948) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1261038683667218452) (lf 1135002772938129454) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8389091357) (lf 8264979110216524578862) (lf 8389091357) (lf 8389091357)) (node (lf 130307497681061) (lf 7305649320498383061004) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293453) (lf 11006410788) (lf 3293453) (lf 3293453))) (node (node (lf 122606218043535) (lf 1135023667417153620) (lf 122606218043535) (lf 122606218043535)) (node (lf 15570903238) (lf 1112497969007476748) (lf 15570903238) (lf 15570903238)) (node (lf 13429788191944845590604) (lf 666610814739972110) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162443) (lf 8781695110963702595632) (lf 3162443) (lf 3162443))) (node (node (lf 15637749927) (lf 963864888726962204) (lf 15637749927) (lf 15637749927)) (node (lf 14430134419) (lf 1112516661644951578) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 122055320911886) (lf 8121131109) (lf 8121131109)) (node (lf 3219847) (lf 1062977062656868432) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5435940877) (lf 878300894658461736) (lf 5435940877) (lf 5435940877)) (node (lf 1515699) (lf 8412616109902717845544) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 1112518865097424988) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204578824415) (lf 8707601877799440515098) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10404368998033204142098) (lf 1144021519816441908) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341871) (lf 7822320309438543102010) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 8707655913298387664908) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277083) (lf 120957285662756) (lf 3277083) (lf 3277083))) (node (node (lf 123158188490904) (lf 1144037459983581280) (lf 123158188490904) (lf 123158188490904)) (node (lf 1794255) (lf 1153057303689166860) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 8117261024846317568014) (lf 69826438291503) (lf 69826438291503)) (node (lf 3490139) (lf 15838576708) (lf 3490139) (lf 3490139))) (node (node (lf 130304007577741) (lf 7084387479601361141788) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 891811144321777712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547829) (lf 6493947549655459119124) (lf 16443547829) (lf 16443547829)) (node (lf 878307490654584856) (lf 8781650099156684619868) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 46732801187861) (lf 102266125246522) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 1144013272942362676) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 639588118269378572) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 1071941381092048922) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1946378261) (lf 1144016569262653498) (lf 1946378261) (lf 1946378261)) (node (lf 12953575601) (lf 9372062984415078187066) (lf 12953575601) (lf 12953575601)) (node (lf 57731273269289) (lf 8707754992490189996044) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260715) (lf 11811717168) (lf 3260715) (lf 3260715))) (node (node (lf 125906229436579) (lf 1144050657881211000) (lf 125906229436579) (lf 125906229436579)) (node (lf 7315628109) (lf 693635709898276884) (lf 7315628109) (lf 7315628109)) (node (lf 17248919785) (lf 792711605111881742) (lf 17248919785) (lf 17248919785)) (node (lf 3408231) (lf 1044943972181082182) (lf 3408231) (lf 3408231))) (node (node (lf 97318524477583) (lf 8265105201110486532124) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869851) (lf 16576544836) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284712) (lf 7305703368091958116372) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 878297595318222876))))) (node (node (node (node (node (lf 286727) (lf 864776899690758172) (lf 286727) (lf 286727)) (node (lf 131403384938639) (lf 9371954881531346681884) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 135804450734148) (lf 14967087323) (lf 14967087323)) (node (lf 2056315) (lf 8560081965106489327636) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237060) (lf 116561320181844) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362543129) (lf 1116994973712973882) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922192) (lf 8707502790911056789516) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304359002305) (lf 10335420442) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1946329101) (lf 1008911878976176192) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231119024) (lf 9150593972437638709312) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282128667113555558440) (lf 999876089399083020) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473717) (lf 891809488611885104) (lf 3473717) (lf 3473717))) (node (node (lf 810742502202319010) (lf 6198817663272125448220) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15906480269) (lf 806241100255068180) (lf 15906480269) (lf 15906480269)) (node (lf 1153052362330144944) (lf 8707655914397899292686) (lf 1153052362330144944) (lf 1153052362330144944)) (node (lf 3195245) (lf 122059079008326) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630683653) (lf 1144000076588236828) (lf 4630683653) (lf 4630683653)) (node (lf 11879702697) (lf 7822257243650597011486) (lf 11879702697) (lf 11879702697)) (node (lf 68725987057749) (lf 1071965574978715718) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615725) (lf 999880487445594132) (lf 8389615725) (lf 8389615725))) (node (node (lf 5838725143) (lf 878307492130979886) (lf 5838725143) (lf 5838725143)) (node (lf 483355) (lf 1135030262943416416) (lf 483355) (lf 483355)) (node (lf 59930430971941) (lf 6493947545257412608012) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260675) (lf 9445732849527552720922) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915351) (lf 1035937878545055816) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 9372081019704308629600) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150634525732254580904) (lf 8781650055176219508748) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567))) (node (node (lf 1384489) (lf 8412471988117571960860) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 1112485875318915098) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 8560181040999756775438) (lf 2023635) (lf 2023635)) (node (lf 3506547) (lf 15972810832) (lf 3506547) (lf 3506547)))) (node (node (node (lf 112161729912970) (lf 1026907585788018718) (lf 112161729912970) (lf 112161729912970)) (node (lf 101716973625493) (lf 1026915284315570216) (lf 101716973625493) (lf 101716973625493)) (node (lf 9298167940976811344076) (lf 16577790056) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609606975708) (lf 8707863083279293595668) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268893333) (lf 864790093830291508) (lf 10268893333) (lf 10268893333)) (node (lf 1423172670513905692) (lf 9298167915131978907694) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1099008067021611234) (lf 8560027917512914272268) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178773) (lf 108862657576996) (lf 3178773) (lf 3178773))) (node (node (lf 12953313433) (lf 1035945575126450262) (lf 12953313433) (lf 12953313433)) (node (lf 876623) (lf 9396215820) (lf 876623) (lf 876623)) (node (lf 1639378441399468108) (lf 8191020979543525720078) (lf 1639378441399468108) (lf 1639378441399468108)) (node (lf 3342667) (lf 1153030364848504900) (lf 3342667) (lf 3342667))) (node (node (lf 15637749925) (lf 1144008873822109724) (lf 15637749925) (lf 15637749925)) (node (lf 64327672045637) (lf 135800692441124) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564565) (lf 8191345238716696985614) (lf 7852564565) (lf 7852564565)) (node (lf 3441023) (lf 127558113624156) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812111379) (lf 963877533915988008) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 9371954888128416448552) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 1112516666208354398) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881518900173848766) (lf 96767358402586) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 120407194837147) (lf 954870335869190202) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341567) (lf 9298113878533520130106) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 9395798028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 140748495257636) (lf 3309861) (lf 3309861))) (node (node (lf 1017911383462019235) (lf 1117018065000661092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925339) (lf 891811142040076302) (lf 1925339) (lf 1925339)) (node (lf 16040911023) (lf 738668408778031118) (lf 16040911023) (lf 16040911023)) (node (lf 3277151) (lf 1062970465587003460) (lf 3277151) (lf 3277151))) (node (node (lf 129754184654988) (lf 9297996768450533867548) (lf 129754184654988) (lf 129754184654988)) (node (lf 12618104422856248573974) (lf 12013928496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974951) (lf 8707556838504631844884) (lf 974951) (lf 974951)) (node (lf 1026927927625547800) (lf 8707908159957497610334) (lf 1026927927625547800) (lf 1026927927625547800))))) (node (node (node (node (lf 9518817198302440767492) (lf 954848892238331932) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071953480082833550) (lf 9371972895929856196636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967070931) (lf 129754385449028) (lf 14967070931) (lf 14967070931)) (node (lf 8523833435) (lf 9932668948) (lf 8523833435) (lf 8523833435))) (node (node (lf 99516339658901) (lf 125355869429860) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639513) (lf 1135012670757371968) (lf 8120639513) (lf 8120639513)) (node (lf 17248821471) (lf 6051198665889813790732) (lf 17248821471) (lf 17248821471)) (node (lf 17249067201) (lf 1062934181703188506) (lf 17249067201) (lf 17249067201))) (node (node (lf 10537361557) (lf 1035935129564659776) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 1152998479011381260) (lf 15638257833) (lf 15638257833)) (node (lf 3408183) (lf 8560181059691454447664) (lf 3408183) (lf 3408183))) (node (node (lf 1026919682631073957) (lf 7822131141761518780444) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7449747535) (lf 12013699092) (lf 7449747535) (lf 7449747535)) (node (lf 140753327947952) (lf 78070694838286) (lf 140753327947952) (lf 140753327947952)) (node (lf 3342701) (lf 140750776959046) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1376408) (lf 107213927727134) (lf 1376408) (lf 1376408)) (node (lf 12953460909) (lf 9297996769550045495326) (lf 12953460909) (lf 12953460909)) (node (lf 105181121531399715726983244) (lf 135804450734160) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389566573) (lf 1153002877057892372) (lf 8389566573) (lf 8389566573))) (node (node (lf 10671546515) (lf 1008901983371526190) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078618) (lf 1135032461966671972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 64328208785445) (lf 8117261023746805940236) (lf 64328208785445) (lf 64328208785445)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 963886881576763476) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575865442498) (lf 639588120886624268) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 909419) (lf 9445777877827245113356) (lf 909419) (lf 909419)) (node (lf 3260741) (lf 8191345257408394657840) (lf 3260741) (lf 3260741))) (node (node (lf 10920940892388331929636) (lf 9371702679952213475356) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396644407632502292552) (lf 135800021450778) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2056371) (lf 9530114062) (lf 2056371) (lf 2056371)) (node (lf 3408249) (lf 1062970465587003472) (lf 3408249) (lf 3408249)))) (node (node (node (lf 3154370575) (lf 1116999920575774750) (lf 3154370575) (lf 3154370575)) (node (lf 1098979476296319124) (lf 8264979106917989695528) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298154428528259072156) (lf 16577839214) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089087) (lf 6493992588950267789338) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 963877534721294388) (lf 12416393365) (lf 12416393365)) (node (lf 4362592303) (lf 8265006135112823734324) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 792710504794947596) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408153) (lf 11006509092) (lf 3408153) (lf 3408153))) (node (node (lf 15100780697) (lf 1144031966183538774) (lf 15100780697) (lf 15100780697)) (node (lf 12175328519692063703106) (lf 1112511163147206668) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 15906676909) (lf 9445399576558056931342) (lf 15906676909) (lf 15906676909)) (node (lf 3260753) (lf 127550328799300) (lf 3260753) (lf 3260753))) (node (node (lf 8560118009301034123428) (lf 9150368772665060474908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544308438262509879316) (lf 999897534573559844) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 9445723835731228196878) (lf 16712114405) (lf 16712114405)) (node (lf 878287699444989976) (lf 129757271130206) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 10403111059) (lf 1116999921246863400) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 1144009974407479342) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194702) (lf 1153051258992459884) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 8781442897289941483546) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6862900449933387776138) (lf 1026922978950807610) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819226783) (lf 8412724206189379584058) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 1071933684510654476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424553) (lf 8781641061171104284708) (lf 3424553) (lf 3424553))) (node (node (lf 10773348927599102173218) (lf 1144039662764933220) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5436448837) (lf 990890333842407438) (lf 5436448837) (lf 5436448837)) (node (lf 9372022478413690945710) (lf 8117306060842591354894) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3490145) (lf 1153043558988234820) (lf 3490145) (lf 3490145))) (node (node (lf 3288719375) (lf 8265042150715703230492) (lf 3288719375) (lf 3288719375)) (node (lf 1108007568553951430) (lf 1044933531652653104) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 738671708118220820) (lf 2023655) (lf 2023655)) (lf 711654512359882780)))) (node (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 9372080982320913285148) (lf 1450033) (lf 1450033)) (node (lf 16846119067) (lf 135802974240838) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 1153002877057794068) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733705035423890) (lf 136352529481848) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16711622837) (lf 1135017068803883080) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (node (lf 17249050849) (lf 122056126218266) (lf 17249050849) (lf 17249050849))) (node (node (lf 121506572230797) (lf 1135014321366990912) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926681115943860034904130) (lf 9298194957620464107604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241481) (lf 129751768203276) (lf 15638241481) (lf 15638241481)) (node (lf 3522871) (lf 990888681219424304) (lf 3522871) (lf 3522871))) (node (node (lf 6912598055) (lf 8486213928416270598172) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 1044933529773604884) (lf 5302181903) (lf 5302181903)) (node (lf 679987) (lf 1044913185855406094) (lf 679987) (lf 679987)) (node (lf 3260783) (lf 8707863110767084290118) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13423149208) (lf 878304192522305566) (lf 13423149208) (lf 13423149208)) (node (lf 483379) (lf 9150593953745941037086) (lf 483379) (lf 483379)) (node (lf 105181121531399715324264476) (lf 130853897093200) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224768221) (lf 129752305074196) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1253401) (lf 1035935128356700206) (lf 1253401) (lf 1253401)) (node (lf 8389140539) (lf 1144052855360962684) (lf 8389140539) (lf 8389140539)) (node (lf 107598678058756990325784612) (lf 9445426597056309575692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195149) (lf 8191147092427720228900) (lf 3195149) (lf 3195149))) (node (node (lf 12819095695) (lf 1035944475614822484) (lf 12819095695) (lf 12819095695)) (node (lf 57729796874311) (lf 806241099718197260) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846282987) (lf 5682263785514463297550) (lf 16846282987) (lf 16846282987)) (node (lf 3211591) (lf 8560289146082511536176) (lf 3211591) (lf 3211591))) (node (node (lf 97318121824421) (lf 864785696924631068) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430150867) (lf 999897533902471194) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 1071934784022380558) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3506553) (lf 1062971565098647632) (lf 3506553) (lf 3506553)))) (node (node (node (lf 113261375774858) (lf 1144021518340046878) (lf 113261375774858) (lf 113261375774858)) (node (lf 516135) (lf 8486367057400671240232) (lf 516135) (lf 516135)) (node (lf 69825498701911) (lf 1044956071842349148) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711701987074490430) (lf 90170288537626) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738724379) (lf 1035935128759353396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 9298113875234985246772) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798918) (lf 8117360102938608271372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522841) (lf 1062939679261327396) (lf 3522841) (lf 3522841))) (node (node (lf 123155906789528) (lf 1117015865977405536) (lf 123155906789528) (lf 123155906789528)) (node (lf 1925325) (lf 1152998479011143692) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 7305604285601620901902) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490133) (lf 14764703812) (lf 3490133) (lf 3490133))) (node (node (lf 163834346553378) (lf 7379508363183486566428) (lf 163834346553378) (lf 163834346553378)) (node (lf 134155184283858) (lf 1112519960850972708) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549845) (lf 9445777878926756741134) (lf 16980549845) (lf 16980549845)) (node (lf 107213927677976) (lf 130857722298476) (lf 107213927677976) (lf 107213927677976)))) (node (node (node (lf 29139004497941) (lf 107214062059566) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023575) (lf 1008905284121002036) (lf 2023575) (lf 2023575)) (node (lf 9371954918370892693662) (lf 6493893502061884063756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 990876586591420442) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8043618172539877081226) (lf 1116999922454822970) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 9371954898024021098554) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 8117459182130410602508) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162411) (lf 8781695104366632828964) (lf 3162411) (lf 3162411))) (node (node (lf 95119098552483) (lf 1135043454868357240) (lf 95119098552483) (lf 95119098552483)) (node (lf 6241755205) (lf 1112516660839645198) (lf 6241755205) (lf 6241755205)) (node (lf 17248936169) (lf 9445471634152094990350) (lf 17248936169) (lf 17248936169)) (node (lf 3457381) (lf 13288210502) (lf 3457381) (lf 3457381))) (node (node (lf 3154436111) (lf 9150539909450900865052) (lf 3154436111) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 135802974158916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 8707601874500905631764) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 94568470110236)))) (node (node (node (node (lf 1409392645) (lf 1116999920441557020) (lf 1409392645) (lf 1409392645)) (node (lf 4362477609) (lf 1008900885134966814) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057755) (lf 1112511167039520838) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 8191246162823429537812) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087519273109) (lf 878300895061114926) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524441) (lf 1008923975818674262) (lf 12416524441) (lf 12416524441)) (node (lf 1876069) (lf 8559955859918876213260) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 8560280126788628873242) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572181645) (lf 963880284506996808) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 9298185957018279116896) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 8560280119092047478796) (lf 16712016073) (lf 16712016073)) (node (lf 3375425) (lf 1071953475720052784) (lf 3375425) (lf 3375425))) (node (node (lf 11745419427) (lf 774711505353768988) (lf 11745419427) (lf 11745419427)) (node (lf 14966972615) (lf 1071955127537877012) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 891790796914212878) (lf 2007267) (lf 2007267)) (node (lf 3482023) (lf 14764703824) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 954870333990141982) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 9298275992726942973982) (lf 1466515) (lf 1466515)) (node (lf 139103322218709) (lf 14765416540) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 8560280123490093989908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1261038683667218452) (lf 1135014320159031342) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362510365) (lf 7822320302841473335342) (lf 4362510365) (lf 4362510365)) (node (lf 134706081112293) (lf 738667310071709708) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326221) (lf 990882084149559332) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140077751713934) (lf 1144030866671910996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 647245) (lf 98415686582284) (lf 647245) (lf 647245)) (node (lf 1639378441399517284) (lf 7305577264003856629774) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195211) (lf 108857020432452) (lf 3195211) (lf 3195211))) (node (node (lf 101716705222821) (lf 1008900885000749084) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698569875) (lf 1062947928685772826) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 127552879132686) (lf 8121131093) (lf 8121131093)) (node (lf 3391869) (lf 1153049056546455632) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5436219407) (lf 878304193193394216) (lf 5436219407) (lf 5436219407)) (node (lf 1564857) (lf 8265096200508301541416) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 1071977669606621276) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 9445471640749164757018) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404369013426501156891) (lf 864793392365174842) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523341855) (lf 8265096210403906191418) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 8781442889593360089100) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293467) (lf 122056797306916) (lf 3293467) (lf 3293467))) (node (node (lf 1335331) (lf 1144037463741677664) (lf 1335331) (lf 1335331)) (node (lf 1925327) (lf 806225706689396750) (lf 1925327) (lf 1925327)) (node (lf 13503516619794991923246) (lf 8559982882616152113166) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3178845) (lf 15972810820) (lf 3178845) (lf 3178845))) (node (node (lf 130303739076749) (lf 7822257242551085383708) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283796) (lf 1112497971423395888) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443416757) (lf 693635711039127572) (lf 16443416757) (lf 16443416757)) (node (lf 900827138058944536) (lf 9445732885811436437596) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 83417800140907063963435012) (lf 107214867365946) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 864793394579767354) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 78074720927756) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 1153006175592677402) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 51129237069845) (lf 1144021520219095098) (lf 51129237069845) (lf 51129237069845)) (node (lf 17248559295) (lf 7822320312737077985344) (lf 17248559295) (lf 17248559295)) (node (lf 66527500738633) (lf 8781541968785162420236) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309867) (lf 990888681219326000) (lf 3309867) (lf 3309867))) (node (node (lf 99517413531813) (lf 1144052853146370172) (lf 99517413531813) (lf 99517413531813)) (node (lf 6241755149) (lf 806229005626982420) (lf 6241755149) (lf 6241755149)) (node (lf 15906709681) (lf 96766553096206) (lf 15906709681) (lf 15906709681)) (node (lf 3457383) (lf 1062958370958999622) (lf 3457383) (lf 3457383))) (node (node (lf 131403519221927) (lf 9371909845535072895004) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376087579) (lf 557107) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 792714903646765076) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 810733704162213916))))))
set_option maxRecDepth 524288 in
private def p28992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40042a1506d81a200c2835c133026e09e2828c1951fd91e361c0801f008240042a044778ed21e32239c47706ba11ca4bfcfa112f736f402e8d1292ef02c41f849558bda0bb483b46658bda1992498c6190c89246611c808f052a093a488c03d055708ec155490791f219ec47a4851a0da214448a866d1231214633a867b12fd07de0fb9050909b2444483906b12a920e641c88510cf62132450c48d08991d1e3a3834e8fb31cac3a542ab85d60aaa300c5eb0c0109363ec90cf126205440a9802f049a00e401d8c77007a354c84682a70202200a126c9770296054c0a8803d0072423418382672126435400880fd217e025c04c85df049a05fc416804f01aa22824bbc03b2161158e2f585629263433c3ec8ce106d20d644bb85eb212a11344bd80cb217e18042e8893121c2436a4bdc5eb12f524c601c8cd319ae333c24183c91261438601e805d1cca3c5c77d80fb21bf0f24407509592ee17ac3ec814d12f700c42b1802e92ef433c3ec8ce112ee437484a4977a19e1f64670897712aa19bc4bd90dd85ce0c1a86dc03b1afd434e2f5851f0e0518162f586048fb342343ec88f921a300f401c803b054e43423ecd08d00721f640a1814721ae078486990d7002200bc0bf8097217e03f440182bb0ffd1f6635087d9211a0da41ac8039089a434c86c8101020a335a86cc2a71005435e3fb82bd10f943563f7804f0ff5434e01e8039007643423ecc03d007200ec0a687d921a3354c849cca700ba39923ecd08d054e1f6434f88f48fb3423484985bb0fb1424e15388348fb3178c846866b054e1f64051828f212617e2867c29b213b0a6401747c3a13a1f0a866c7bd0f0d40662f59018a1970a8c80c50c98a4243223e2c7c50f8524464838910a19317ac15085fe9e430ffc09480dc9b17019c06e472b8f7a1caa670c03b1b1600e47908ce0a18f037480186b48ac714942b150c581660edc1f950c38d7e1c743994f2180ba3c82860c03b211d42fe01d80391a7637fc02e8c90a17b040c6ef50bb99da42e66cb805d1e9d42de287819ca16b00f482c4f0f9e363c3c1998f02833b067427550b185c642c2859c5d5053208e40c1824c897712ec2db50738bd60a8483950b18336089410550af8bd614742ff50ad8bd641ca855c5d50a96190a10ac2f10ad6066c10a50a98bd60a842e685210bfd41fe2ea907ea14f0a641738231060d42960e785230061428e0498448a137178c2df8ffb0bf61d6684e8758a01b096c80686ea995f042c65748bd8cf622f2385c2ed21351ac6358870aa1431f043a9509f84720a442ec824ea13b1f143d65089851a178c84446f18f3e1bc284dc03d1feb08ec7fa50998aa6192284bc7210f631ecc3d85095a12a25743368958a12b19e4339897ea1270304848c6af0f6d423e2b5820ea11b00f483dc23b20f5422e3098644a11306cc2fd90878de21e7c3da508584720a4412750838aa6079a840c54f031541fe2a58644920f41fc4ac867b120d41fe33c867f122941f62ec86468e4b1ac439246d18f661b4283dc2e105551dfe3cf877e8f4317ac2e982970bfd1b3e3e086ce8d671acc3d08598a0f3418c36650778c3a1992386c6b30e1a096a377c7210f661bba3bdc7c50ef541d636887b30e4141ce2e685fe8da70a2c0d980c10de21e7c36946d58c26191a357c6af0da941c611d85ed0c3a16da837c2390499094611c8250a0db25dc4bd8671122141ae33e8976a0d306cc833c77b0f8a1baa832c52d0a85418e3e287588423184c331420f841e09b410850618236057282ed05d0101417e0b181a4a0bb1cbc365c7990d95416e20680f08c9b04bc09580f504760ab42d28278849708e412546498c9a167432450598476186415850578bd6173c81f505584760aaa827c5eb209d414e2eb864aa0a30b3c17d825b201a1c7a81cc5eb2071133e2f781a1093213a2264c4c90b3e133a827c2a10ba2180a826c06b01e1412e2ed84c68f070464355c0390089141e39885070d561e0a824c03903be0e1c02350478f121cb63d5872ca08b09b418343e78bd20f9a388c385023e0112381c29d0c0907ee0fd825b0e061ecc388432b861e0caa330c5eb0ac70a8430244698cc209bc33343df8be2158c1b683bb08d2186c1f8826f0cc90f661ec85a107bd410e2ce85ad07ad41060ec80468cc317b41f885ad0cc140fe1508602a07b024c1ed503b8546181281cc2a30c0540de01d8056a06b173c2fe5033816611b417983f10b5a19927fcc03b00aa015c019803101660bbc14f8ff8a0631eec37b502f86f212942a0502d8d7640ae3cc8764a0530c2c1bc84ad00520c6a813c6ab0dfd4096298836ca047032c04b502180520c2c18d8173203f1cc4373c7690dcd1be63de86f8a03b104c1b6501b8a5e07c40e950198b9a180280bc029035212a40b85015839600ca809c29f039d40463e087a28e6b1eec39a500f8a5a1502382c25b0e0a40363e2870ca017070401950098dee1eec35a5007838e00ca342c2f30c261a12360c7bb0d8140160648278a0071eec36c50018f1a1da435e4fff8d721b963d586e49ffb129c2a0476f8ee21dba7fdc3b307c51a162f684670d0a19927fcc5ef033a09e27fbc2ed1feb18741574ff385a20bea2b6c5ed0ada3fc60d184ee8a270674289832709d53fbe05683f09fdb125426c417782ee00722fac5e30be9) (ReplayFast.packedGroup 6 0x1eec38947458f761e422ccc7a90b311d0e3d385988e831e942cc44058eba10121a7c743069d1cfe3a0834e8e7b1cfc1a747158e8a0d3a389c73d069d096e38a825a8d4f1c4c12d400f8d4e003a356c6ad001d1aa6354800e8d4b1a9400750b786f243ea857c1110d560d5407850a98bd6432a853c69f21a506762f7819ca0b717bc85b4977877a25da108c5ed0421415e15090aea07f1a3c8535035807a416a819c5ed20653fc62f590348e0717ac3814fef8bd640fa079c03d01e503be01e80ee81eb00f407a40f7807a03da029c03b00a50cbe187832e856308ec15846698bda19a2331c5ed0cc503c601e80f087830c441e0404980720122021c0390085180e2f586028bff17ac2ff45fd8bd617f2333c5ed0ccd01ce11f8072849f08e412744eb8bde13aa3ccc5ef1fe113be2f784ee89cf17bc27344e98bde13a2276c5ef09d90cb6187832c86530c3c194449d862612720b3c23d02cd144e2f88512808f00e402347978be23fba1f7c5f107dd0fde2f883f687e317c41f843f58be20fd202bc3a900ad16a62d490e08ecf1a44854451d8a3a415a230c56108c21e5c3cc8766a18f03ec03390c7008144761238096a2370e841b64fb988163ee288cc12f025609e288bc0d1039200ba881c0cb005e07240dd906b22060552535c03b14d544561a8835d0891444e0fe905e8f3707f413c47698ed21e6a888c6510ac1440e835803b044a014a87fc0cb005d43f62948560a1f70c6c87cd0470a81439e01c838521cd40460e580368e1f096c2cc90110e1d015e01d820700ad43c62ea864aa1df0a4414d80969f7310242db4f999f320e4c1ca8fb8a18b073413c504da04e1b7a81dc24301091c5e12d87270e2d402600b809a8d6f1ef435b4ff786220db274ece9d020a042c69b4e9d9a8a03f46ae434584763fda1a1c909123619cc489433f804e0d141a1833f079210d418c87658eca1e643974cb19d3a34740828cb09d3b04040868e9c94d704b4878461b8c361992534c6310a851bde5348a650ce629aa02ac0550ded3f7e31586311fbd0abe11d82eb055d36961a38345067e18c46d24f978bd640ea70fc23b055d0ab611d82ac808b01141cb838b1b5e01141c9838b1f2e387c87c8139025a3a2c87481051f55387e7cb804507260e2c1a38345067e43e40918139025a3edc74590e91f5618c470f43f38be20fca7cbc03b008a0e4c1c58389068a43e40918139025a341c745810100ae07b48894f9182b2055c14d83069f030a6c0174f7b819e00ba6d2d0fd0a851e8e3d1859899ef0a9c7494787868e0d14153876d81c200240eb471180721c423b0c7610e951bfe3c387bd0e951b660cd820c8d9317c405983f28cb31eac364448b8f621db208fc6d900ab1eec3944045808a189467b80551efe440c315811f1ef60e6c8748d9e823f3e0c1c28389080e122c223844d01f2047c08b8e191d0219648799037024607b482686df0ed21bfc87d46598916101c60b83891b3e0e747c090ef0cb2402202accf7008a0e241c8838d1b4a43fc7c88039027201527c8cf910c623e5a6d2c38d072233dc0228625070a047445090e91b49228620388a0a01343142374cf7808a402467b806122073dfc3188f7880b300ec02c50ff9b5218c46d14cf799fa18c467b5009808a0e241a29009222243fc6798f7b0736367c8769037024604b40f691031d02444e87d82a70dfa1b7406f51118c4a0d1419f8407091a113422380f90236044c1e1911319e63864740801f00ce444402051138722445488951118d6a1ae43dd87ab0db21b2407082bb010940261c4833f222243fc6798f7b1e7e0e6c0118d9f21da40dc09681ed1d02440c020900921f543fe1c690fea22344448879115871204e48765111a222018467e511187224444889c06118f54446022862b071e0d541c4813900c2340486a8cfe9f331d4c7c083991ef51d4e1c7838d1f311b3e3678752a21f33cc02d8d9ea1ab123c86a510d8cbe11d2885c0d1038a00da884c6190559441e18985b6808b01147bb510588fe10ca881c1011d0143ee1a390faa20340c43c2504d868a362a70fc5430f0a1eec36c82a701bd1afe065803087571c7435f4045868e0cfc1c8838d209a048c70f8da91b4a150c3c2878b0f761e6436c87650756018463d80390262355c88080f9020a01141c28da2a20300e41a2833f01ba10cc0338da30e2234fa875c0cb0131387e8268123071a04e409690eb1d0a1e143dd86d91c3e43fe0308cf89c3f00ec1a282a701be041407e8f910e22387a3b0c7bd0ec141361c8838f071a0e241a38345067e413487c8dab1b5236946d690ef0cb2150c6d1878b0f321d9424784750826355c08283ab086543f63c5902b086543ee15381d4a1ef101c23a50ef880e19642458474a09b19ac1c6838f07220e241a38345067e43bc2a1878b0f321d941d5806121f236ac6d28c7b21ee00e46d18433021603e40828d3f008a355c1aa904ca1f30e2487650f7891a0e1408e840708ea1124226865d21eb175c32250f380720152878c06b20b543be1c883891b5243b601d8054a1d70d1c19f85431f2d43a61c2803b21cf047402250e586aa0d44871c5f10bda11ba870c2690b6613a2283c5070635436e120818a8dbb1e6436e50d58cb211d285fc4a71d79425617f830304f1424e1a9835920ef08fc11e801ca003)) (q (ReplayFast.packedGroup 6 0x112e225835508a148ce0558030a46318648f85013806200cc0cd901285d703d417580f0a0030e048008040a45f04ec09a87bca45b044c81a522b80560c8a042d041010a0aec21a52298c6210d289ec3fd2279489e3b28434a44b1ad4020522386321d94218515b875e47243a5430181960bf4180917900d2456a910c3870d5544e689c80f0a43f0dbc18c521d867a00da90dc52d03ad14ee29d831ca25b44b481b4617850a185a0eec38703b948661d49036a42f065427b81b09fdf061c0c485150f4114962928feea42b16f42fa52138ace068c27452118a0a4222907c41301e51bbe00e9077033e09e230bc1b30dde0bea30ac6150c2e0db2906c517098d0b7616e8652a41713cc3d14209841204dc02c520983e2075226ec33b09b9481e1c2811d089148162e085faa4070b8470f52018c12194a8ffc68305e215ac10851fd8b7e02f48fdd0910bf147e62ce85a108c60fc41378664a3ef159433351f58b36169c1ed49198bb224628f9c07b017947c607282aea3df184c332510587f644128f6c407074a0db28f5c47d075d47a624183ae883f107c29e51e7889211441fc862523731c4c3c285428e0f1bc43834597a3723e62175c2eb0ea50f8e2cb83e2a3cb044c2068448a3c71894226442f869e40ac21751e1821e04c47cc50db82620562041d0db0105477e38987488d5b019c1fe86ac8dd31ba43c7417182c205c28a8c06722a1477601484a9202e407c18d51db873e0caa85bc30b216d472e2ee91caa3b307140dc817700d209e28a9d15301c1475e30c8e1ea38300a48e0512b8a5244ac8db51c38a5a1d1c37087012385475680f8170a2df0e548b751d38f3604f609e90eca387470c06e51d18a5a44ac2a051cf805212b418e51cd8a5a1c4a8e5c18520dd4726296873ca38f43cc1779036a38b14b40e94ff987463fe28e1c00903a5045e1c281170d5547063ca901f202d42de25290b6a37f015418d51bd86f20c628ddc61d05da198a8dcc2eb01e919a6013866883bb0774023400f8dba003a8dbc4ad23213dee3cd87bd1ef546d67bd8278a36702cc1fa50c5837a4312894d003225146c6296902ea35f0ffc8d6c3990e253fe61948ff906551e6e876879b206d46ae19e900aa3530a54127517ba2f601023cdc2ef0f35469e1de83f2a34b07b481b461f86da03d430f82aca34701b48d0c3e90781467e0be801ca33b0ffc06e519b8a5e074a8ccc3a921d93fee1ca8ffa8eaf100420183cf0eae1d0a3aac7770ea9465e176861d0559465638686eb03654636187918ca327031c13c51918a52150280ec03d203913761d084dca31f0e1c0ef8048a31b14c488d518b870e077402451898d961aea8b6c5d322d9461e09487baa30b025c2ef8098a30704e41d390eca3030ea402b917fa0d643b28bec491089908161d48204a2f7430c18d45358a6a14cc2db5179812e02648bbc5df20dd45d603380fb1e4145ce0c38189098a093a032c01700ca061c1208082a21b14bc0b0910ca2e3127c18d516f8a5e1cf28a4c395229145b614b8600a2d7005c0c45169825a01628b3c4150b6d3fde32086391f723fdc2db516585d21d4a8b1c52f0e25362e07d8d8a8cd30ddc3345161875243ca8afc3a3206d1e5619a9158864b157c3c987950df21ce480d8007064945760a081370266456e3de802ea2b312a418d466987920c6225fc2ed0c3a19a225dc4bf0975455e24b84e8a2ab15fc26551538dba0d3a8a8c3ff0e8e1b8406e514f805e40160689004a29b0fb405a514989520cd48a4514b8e6a1ca28a4c31b09a61ca439a8324a28f175c3235135a26a44f28a2c1d90085450e0e3802ea28312b40b085452202074a893c027224d44fe23b86a8a27b019c07f80dca27702bc00e5139825e03d415687530b5a44de2ce83db089d14ee29d8434a26b047c865513382c2074a898c72907fa1c4a80ec3a520391ab629681610d5a1d1a897c0b7010144b61a886aaa2571c4c3c25125a24a074a894c75f0861449e2a090472195449638087468e3b1c743e351238f221df2890c10f1f31447e1988032a21b07e40e9510982c6007287dc3fd01bd4386084801f00811efe08787bea1ab139482f50d388261eca865c3c90639431e06487bca0a3400c1fe80e100161c4a820c3fd207b019c0704ffb89a60c9239dc3250abe1da439d4fed838200ba7ccc06b01e10816102903694d70ffc3dd40cd818a033413c47c187420ca23dfc06b0131137e26f81a489bb137419547bd8376072413c464d874643b22b4c03d0c99141e185850687bf15a41ef47bb803e431a3d9c3a521a91eae1d2910c8f53179c82847a78bbe40f2234c5ed08d11e9601c90408f47179c7f644db8bce136a26bc5e709ad13662f384d886330c2c18c431d86160c7218bc30b062d0c6e185831a87c717a41f1479f8bd23fea2fcc5e30bf117de2f185f68bf7178c2fd43e58bd20f9232ac5e50ca9195e2f286568ca717943294325861a0c92122c23504890c8e18683228ee3043c5354753847644223a0cf990e4f0e2c3a946f58e4e1bd236bc7270dad1c763d987408d5b1c7435647018e3a1c02374c71d0dd11b8638e86e08e7b1ef439e44058ee210123adc7710eb51d5e3b887568d8b1dc436247778f3e1dda361c79f0d851e463e087a28eeb1f043df475d8f821dd2352c7ab0d491ce63d587388e27) (ReplayFast.packedGroup 6 0x4940fb4361807200f44408cad007631fc5a18b4701b20d843fb87cd0a4a208401e82a722c6200c3f9870b211a4154488828b104e201c17487ef0ce21fec09290de8a4b0d8401c803d110232b485a90d886c300e401e8881195a03640088361106a20e484f8099020a14946884839906a03640ae483586c200e401e8881195a036400880fd020a326449d8d1086c300e401e8881195a00ec63f80d906b248bc964866b22da04141538d111142344c0948361211a052c41a43618cd60d8441c52c9a59248ba83ad07501754b2601c8881007a32b468d810509223442917c039007a2204656836906b211340828d1094ff00ec53f50c181b200ba45ed22f005d22e67ff8172914b214486088a5117a22e2963c6110ca94b06308845b0ca947ee2e991faa57f0a5c12751fb852e180a8bac2970ba641ba49dc43f0131220649d80d9110245d48fbd163005d45d68ba82a710f945d601e891120aa20b4174804f10e9220649d80d9007a00ec153802f0526458c43e908d20aa0ac444082e90b3a21d4837821d1fda35fa8b1c03902fe08b40f05141a0aa0ac412f859d20dd437e0f781f6a167177c04a908486c30d8495f8031005e2144291903305e647dc197833c8a4b03641b48359089a055c1728011052245e403a85df006200bc7f6852521be42cc18387d5112a223c335828f017616f48fd50df852200440bf9178927700f401d8d5b00ba3a1a06cc0cb01b122be29781f9228120561749054901f00f401c814f258d1b1e2418d1a81b302dc120803d007200ec06c8d4318fe356c6d7801f00ce03ec1ba807f0d961aec02040d9901e02dc120803d007200ec06c805d1c463a1c00f806701f601fc36386cb20061aec8ba897f00820dfc7cf848d258220523e5c3810081036649d8039007a32b464c880f19ce03640a080fd1029036601c8d0306de009c3e5803b14fe33541c8803d195a019c5a480b7048208e41b48361108604a4027897f115e11d438582f111d6401406a80d903fe01fc68c91630d8d24ee01c803d195a32640a792c9091a24ec07f8ce707b2437a964c14f029200e401d803d195a32644bf812901fa1fba407c47b101e00f401c808f258f4b0409052c59b5e016c78a52c382c24082960c08f06d20d6414a824f1232177c223480f86d20d6414a80cb101e11242ef824ea57f00e401d8fa91a3601746e2480f92760a541ec880f257b1764127493b807200ec7cf8d1100ba36ea407c80f085210ac49d480f901e109c41052bb8a5a400239fc72d0e7d210622b845b10814ae6187831124d11a2e14e868b21b94ade09681110d564ad61a890eca46700cc91990c48cb7196c09d8474a5670ff4153928f209a4822958c27304194abe2b192ad9f2e00ba955c12d22c14aa60188523005d4a9e0b0901aa54b0d942b742c985f20b22904c52f24114a8e34c815ca5430a5412541d38a5e05842af879d03a511461b88450a53f44b40a08052a0a30a9c2979050a53b1d8421951dfa3be0eba890c06b2242105481a929ba30a0f5c04c52998ed215823cec7010f39125e24b84e6a52f409c8865295816e11ec0ad529386a2011a1a5c1c9037641ac02942c98c5a0b221a4c12f02a9002e1a4800b06964a3c15386df8dbe4a4681381d6a51f0a9c08280e0a51b01bc09580f0a5170a4c12552898372058c0c3528780d2031c04d5285898a12f42db4461a1da40dc09181ed08c13db61c7838d1ed94a0e318852920014a061c7836f0cd21f648f4527f846e0b5c38b527d892a136a1a7c52d054e0d3c38a86dd204e0384004921aa4f71bfc2a0512386f6008c18c452b892a129429591230f4549e6171820ca3e71cc43cfc4770a79164e05983f087a304e432643cd87a2164c1e64255850247ca061c0a70f3d02ee0618255017549de14185f8a4eb1ee42fd5009a0120632939c1ad24e3421c2fd526f87660f3a383c707048949b62809088a2370c3c88d470f892a1c3a935c3a3065149a605683f2a4cf005c0c5522b872e48aa932c5bf0bf1498e21f85d70c85366623382f30ccd35c66cc8d671ae212946b94d999b3212a42568dd29b3336642538d96a3b70fcc8ed83f094ff31fc02f8d0294e729fc53989b3056626da539ca7f056a0ae4539526186f20dbc6854a8986f60dd45fd4a7b84722a249308a7b057a26ca53fc9b514e20afc53f526195120aec15c89c4a4bf2e1c1218bc2951308ec11c8a8914e20b144da4f8b9f163d741998fa4a4bb49745478a7b05662a2292ed25d14fe0aec539525d856e0b04538509b814e426a128c09304a1496e1908f88a4b3065c0fd45478152007229fc53f0682151a926cb2d2499495e2529240a4ab05fc2f05253895a129c676474f8dba1d3a928c379094a0ce418d524f80be31d2926cbe116c6017459b4b2d965a016c0308b68965b2cfc02f8b2ca497339402f8c78a4930c6c80fd01f02e9491e37392458d7a0102921c4e3065d09462ef82509e3b31c402f8c969b0f361c66e8c8700be342a6c3d2431e3a01746c3524380c236d602d8db4a483331c2568d2aa47f01846c24617859e08640c986168d633e8c6df805f1e4d166635885988ed71f143b54d8f80b6363a4ecc9d913c20aec502523d872235ea91dc337066a3d2281dc067207548e619c83371e8148de294838f0e2548d63a5872b0cd111461fd838d0e79))) (q (q (ReplayFast.packedGroup 6 0x38a2067c0cf22394da60b1818aa6cf0ff48fe5307a60e0eba9b2c52926954d8e8379286a6c30f5c04d52b184de4ac29afc73108ee14fa9aac52d26aa403a9aec03122860cf29add10920514d661ff88d2a6af0ff48925355a1f21e149a9c005206247129a8c031269f4aa419e406f80de00729a0c35126814d3684385f6a69700a425690f8a69319a476e5347847208f40c54f9587160e34786438987120e2c1c6903726623e529a2c17f25154d0e3348fc8a683078c023533f8052456299ec353008d4cee063806901314ce60e281b904f14cde0f6932ca66b34646898cad0a524b82055c0ab04f13fee39a8ffaa667031c03480b4a66307b498f532fa0521cc4813932d8a5a44ca98fc4a50a5a4c7c00290f8a65740a42569320a65314a487c532787fa4c96082834ea64711dc8d85321a62e1cc298fd1b12202471298ec2e904194c6e19d830f25f23fe298cc3a3226d4c5e23b900ea62b0c5421a53138c56150a988cc15066a30c2987c03b261b0c3c83b530b8dd21512984c52923714c0e2969302a2570c2c8955307a3fa1d22982c06f01ed4c0e98192fea36f07c48db5303a20244ca980c40d01e546de8cd9101236d4bfe2568540a1bf193486f915ea5fb440480d52fb9a120cd467952f9807641da97bc239047a063297ad02d00814bce768919b1f611e6e32681330f3544de2f785f1065d40d609680f28ea704b43b8840d022640d4079807104020ab43a99136a5e301048618318a3ab0dec0118101054e4754020420184024bbe09b8052a27b498401b411f8cd2047c89e4fdd871e0e347ee43d1a2be08040fe83d10746498419d832b065200dc2f787970b6a40127c9c33906663e4a5c7cc3f07922e3a976c66921864382975c4a902c2241a974d26122be08040fe864d07460c3c01d9237005e41dc0678f7b251e17bc19752618392072c8af820103fa19341d1830f040a00ec83b928f065e17bc2679260a5cf0cf4019519b82c2466a972c38f075d4b8e1c692e187fe1c4a8d6c3fb0a5e46b296fc3fd07f63a2a8e9c3a723a54b7611f823b01e94b6e1c78e38a5b302bc0558096a5af043402052d5825a43b2969c1c5005d491e1bd8023248e405a8b3c41722cd4b461aa92cf86ce1562966c3a702720162965c01b030d4b26249815886bf0d441af8558a58f0b843a952c18bba41ba94dc32f251f17c40598278a4ef1d143a4511187324442930c03b22761ef2922d027248948de063802e87d702c41f549078052241a890c10f224141460829050a26b009c89a512786fa449a457c379115d461e1ff9186a3fb0dcc91b5149851e47f27f8c0292291196e1fe928e86c33fc41b0400d891e196a005c00d00151e560148794a36f0de48db50cb804e432a3e6c2d30f99490e16c92c6a45f0e84921520586f649828e7c379239d47de141920484130ea410450e186fe4382869c13121a5410607f90408f5313dc3d450f986f243e418d46938d2642a2128c29504a125de2f88976a0af173c82b51e18a5e075a8eac6bd0a5e4a428c4c40d022611328b1c1c7006d0fae05683eb2535454e2ee84c68f7f032c3df5141825e0bf40ac513f8662405203fd18900fd44263ec83aea18f00c48638032a20f032c7f650df85de083286cc4c10311433e15186008a0f134c28350c1819600bc0e29180a16b0e7c1b64ce1866640a25a1c6e50df529fe044801c92db0db44b4c311220d25960ef855892c317442fe493b861a0fec1c987129223119c332490b88264782483d1d5063523f61db83ee91f30fec8d648ef866e3fea469c2a70a5e454a459c06b01dd223e187910890eb116406148478bbe024c8d4480f811e203a3f7c5bd0a021c2e14685f68c070a3c932452585b24b02274c55303d107de01e87ef11a607dc4b284e912161c2c29288ef20aa0ac412f859d0afa180a292c5730a4a4342385c1f710ea2592274c1f712ca1a7c43a41f78fde223c4b488d309d223e4485870b11de00ec86788470ae6083c45981f103ed211e01e803b060e0b9c17282e312da211c459866d009e0a9c6b148f98e160adc477470ba11a1fec485821d116513a64b4803d00760934485867b19c215f42b990d1041e23bc459870b12224154158896d108e09b42d5804f09d236242ae8960911f1fbc2a9888e91eb4aa42c6487590ea237e290866090eb00bc43a803291a7223c3f7803d03b6237c4b4822f12160adc16088ef2282234a46fc5530fdd230e14888818bb241ba43ec695053a406243ac51f1f2d1fbe01c888f03ce004c3f781c101b2062a3f7c7ef111d20e62968161227e150241ac5c124ed209e0e08188902b110c32447fb807a20523f7c03903d11f5617886668f9b19c436ac6090ca91ab60f3818c8a4b00ec10b821d041e22ca1b0c01322da19840c541f78076370c01c8d1900ba3e9a0e8c0250d59049646f88c3058223e206cc881007229fc01c8881007a32b41538361024a346c8b680d903a21c2c85a885083a3237c47a89070cea19fc2ec88fd11d6110c36a40d98072220401e8cad054e036484691f710f9049601c888119aa00f465682a706c203e401d8c7f04820494163871901c207e42bd8d1881c340c480181d503a20d3400480e0824b036401c8881168e2d0c01d8c7f007a32b4153866b024a458c8604125807a1f5443e828720aa2444174882d10ea) (ReplayFast.packedGroup 6 0x3ec429482a703e2482481390310df21c543c2879307f20ffc83285611f5618ac32783a718823eca09cd0c522c204de8ad90c521d20c8c0918139185e04dc62c8fe721812e361bc8ecf1f423f847d3413782460c8c86290e922b630bc09b8fcb023e015c1d48133206e07b40f18043008e04648498b8d1c4244727e5c37926563b4274bc37926563b3a617d0c5064630bc19190c5026604e4091915b06f243a41858e9707fa047c08286311f961e0c7fc931921be424c130938c985f015c1d4812321d24d7496980cb02821aac849917f185e047c5c6515b86463e92895c06d07ad1eae24684070f5543161918d02a1833b449b28fb09ff31cfc78f8f07072a0d3a39fc045069d0cfe8748e89175a2ebc1bc852d0c620cfc8608de0867f0c2c334810b067e1cfa62cc37906163c647588f1f073231627f3c3fd06f20c2c9b8852926963b4c1cc88f903e24c2439491c3224a10b400283189fc30e648954fcb9c4e38b41cc93089d2f0de41858f171f563ec41ff852907321c548138c4b854e482260dc009224923f62948669208e29a2191c8fd06460ccc8c18c1b06624adc8748c4b00761afc74b8eeb861e41dc7fc4e9786de0c2c7c38f851f1a3a0c70d847d26ce1d7c1a34c4b86623e2c6258ff89c6714a42af4c1b86660cc48b0803101a20504355909323023fe460d4c5987fe14a49c54c41891e11d260fc47d172b19a43b283468e6f14b487c4389823205721a3c3fd079203fc218432391fa0d1c60f918321ce4adc1918f231e4a0dbc18591eb0e92399c9b38f2a86474adc1919183172a3f4474b838f03e20ff41c44323a56e439c62c830b06de31048c18fdd1f9630fc74a852907fe46dc0f892e32392449476e87490e6e1e4c003935d25a60ebc87e80c9271a115c1918f8498b3439c8c18fc4983f0d1c8738c1e98af00a41d787d9243d307e8c18fc91f9e11f41c6836f075e0dbc1858749235a3f5a60ec1ed265d2efe2548906868f0d1c5df4bb78dfe0eba1c4c52d06de0c2c8e48713224a1d2c3c28729000a0ebc9d69064868f015c10490e722c204cc1a38b950712310461f8e20972b0e341b7830b26f50e2690c81ed21ce0e2498f8c568713439c90c81ed18b2015c104900526ba0dbc7754347a2c204cc90c81ed2306015c1048b9507160d1c26e8c1f183a38821a3c3472696460c1c4939f26324e34969931f1de52e5610480572306439c90c81ed22c204cc7f0812325560dbc1858b95188638848498bb70d560ff407c91c2972b082402b918321ce48640f6916102663f8409192ab06de0c2c9cf93a1023e0ff45ca833d26324e34802802f0532456c23d815d023238ca5cad18300ae082435f8031172a40127f0cc5518a64e74710d005184b43140174bbfa1ce4584955812302662efc6124c6982324daa612cfe106de31a423e838d04120ebc3a5872b26863f9c9d884dd184a388486290fea7630dbc634838d1fc211f41d7874b0e564d0c7f3918300ae08249d89319271a4014969802f034e3b8c9cb8fd4a76338849d7c33d0d7d3f9e02b8209063e313471b827921fe1afc0e6c1cd067931a68c18057041231a4802827926ba00bc77a81a7039a4bac7f34fe180ae082462e900504f24d740178eed034e07349cb8fe0a75b109c90f53ab80ae0ea411c829122fd4ea61ff91d0a74f18c429f53a5a05212b4318935ea74705fc04f4c59a63e3162775d31f26063baa9d0d31f1d414e7e98f8c64a73b4c7c7ed539b8786112a9ccc1f10a5e05848924bbf977e316c849811f0f062e6a9cbc36f25d523f647e833106720ccc5a48b451a2a33d49cac3a3065619342708137026643148028036a71f1cf43c948fd91fa33529c5c73f20514cd615389b4a66314b49a551eb871a47aa663c68704212d36096922c91fb460c68b88fd27162d349ca933521fe1afc5a48cc7039a46049aa4cc7998e0cf4998915ea71723f48c192d326ba032c5a4938f038e00cc19d938b168a46029c5c727266944268848668a66b0dbc92bcc991a263444835d38b0cd123f699a811b01962d2447e823f0472025a47ed33501964d7435f90ff0236345c8c19257039a06f419d906b00a6055417190c5266623f499d53359a2e0dbc99a9355075240dc0f6930319814d5668c93651981495e92b84c906de07ac549833d22be07b49aa5395868e0e349a58cc4a66b345c9ae938f038e00cc19d8045168a071c019918316920324969803b23024e4c876805306b6079c99a90050dde4a248b585dd049d4cd61ae836f06160b8c174939508f6053c1d7903526694e560ac93950a2e063a9cac35d06a2211c48c8446a7274b4c835814902824e440f39288a723211c12785d908954e3e5a48b45271d4cd699a8748a71f4b4c8c08588a71b00ec18783a322be193409b906b0dde068c9c4c977065d4d76969935d005e0c3c1d1931903724be48bf52d381a24b4a5a6c36f166a2d349c48b4aa71711f48844d258336073a663c36f198e347c6929389a05211f41c69108a70f0b8c1835385a1fe032c0dc81c526ba41ac326538386f247cc18d5381878646f29bfd1ad0e514df63189308a6f711f41fd915a880b10143a153138a5a4c4a9bcc4e5065d4dde2948542a6eb197431153738efe1ed23bec7910efa1ea29b8c37926563b629b7c3ff069d4db6187833ca6d7078c021511da63e)) (q (ReplayFast.packedGroup 6 0x460c1e881cb21fe1d0439e8ee51fa240a4396874d06f6157c7d3473d800e460c3a0802306f64ca42568edf0e7a157c9af473d8ca2008c99484ad0a52001c1bd830b0e961d443a486b7219a1cac39e8769235e01049bb91bd07f2158407c8625078607b481b805306a204b42278e588d8309b4277455f89020eba2a0c37b21c2430c865442f895a129477b439b98aa314c802431d895a449a06bc399085d01463d0818a800f2dc400380511d16157c19886bf00460dec9128041262e1af2028d13f0abd001e2af833926d2157c003805d09ba4aaa003cb71063a3e9c185837b00460e6c18e9363000e14a41bd8daf0a824c043c240078a5235ac76d839d03f215043c2878f0d8240c43a28713075647140ea91110082001c15280d71da603e40288e550246483a9b1d371063b4d8c1cd85390b0a157c198802306f64dec25691910f121e3c372872d07560c74020805d02c243540b9807d1a854dee02e8d6c810f1cbc3658086a6e314a42af83310736008c2568e8b1db643546ea8deea6d301746df536380ba370a6ebc5dd23512dd6815843496e32dc42af48f983864692217c6290a520dec185847f07f623e42178785062a4da22afc02306f6157c252831b0e6211dc252837b201d157e9b18b750736008c35c8dd70abe3522898d1310cd10fb61f6832ea6d702dc0435363a20e4d8a9b4c5290a794d8e5ba80230e6e4cce25684a51dc1450609180da9c87041c0868e4296eb4ccc5ba839b22814cce5ba805d2666072c87f935f8c56008c1bd93370e660eac0208107218237ba99bd0291d9d479e011837b061614a42a190010f1203e4396938123cd4cce5ba805d07363ea40e18b750af243fc011805d1c463e9c95dc5291ba947268b6818aa28301747d450d581964042860c4ad26be40a26eac62b020e40025bac4a30736008c6e28d430abf18ac08392ba8947072c87f44258c560404800439b8946160c5ba86b9067212942bd833100460dec7d385290d7e402c8178e231d9e1e242af878d07361cb47cf80f9063a43549cd439b9c46008c1bd830b091e12447d08f9f26660e6c87081090792109229dcb7706663e22212c53b08492dde7d183351eed2dd62c184a31b7e0ce46d74b718662402a3a1d0772009128e2c184a30e86008c02e8e8b0e6d1d0e01185390946160c6b887368947160c251802324121ae602e8fa2894715ec2c18023094636cc6db860b894a4ca2251c023241215ec2c180231baa43042c183051b9212448308d49020e160c1828dc90922008c99484a30956127c1c7852916ee2dd45b88b730cd60dec185804120021ad435c86b723fa1cb43a5860b237a0ebc1da874322821dbc6af92e3090945060e09061022605748a080d1200a4e449b450d58c4a15148e4878e83ff07fc86a4be997d20c6a20fc52925ca107c8fe5333a39e4cbe7cf83c91c454cae7d892ed1c594c06818910c884b1cc4394873308ee1c4c1d58545084a010296bd16701ed4aae6d783331b414a0e1a88470a44b041c71151a5867600ca830c0cb20c14306086928297d31ccc1d592d697cf0a9c08080e12449157e01181090792449c870853b869a1aec81586b90e5a0de429d41378046111c22683c301f24bc2041c0831e52020c09b837b1e2a2f9c75984ad17d20cc419c83331e4e3c241d184dd06563cac268838f0a5215043c28745234a157a5f4c4ad00464ca48148f2b0e620ea481390c097cf020c78a8be706620ce48038f2697cf020c09b81391c024bb47918be917ce0dec011803f0616460c88e8f251e5614a499490b72452127c7938e67038e2d340f3916aa4df193409991aca41314b485b413981964d72041c13901063e9274bd33307de16841db93628107460c09c813706f6008c7d080831d2e388c904926f075243b4091812d14d63a1a937cecf236e3e9a904cc2918564d7488e80c91f4e46b42948f7721f20cd419890071f453a5e6148c2b270a1afc1988e96810704e48c18fa1185230ac09b837b004600fc185849f094a12b47d18ecf200e44749c283311f4e388c29492ed1f3e4824876805306a20d7404183c324523a1c089903522ca113a914c0fb235e4892904d393228547261d591c3820e01028d6d2d323060c3c98c92f92719020e0e3802322461cc43979143204e1b2c05b901b0012057c041515b854e038289ac48d21ed44769699180a1d33f542548ee2a18b14a4817475787fa1d5a860d337206d419608993009ff30f241fd92289fcf044c20690349fc3042431490009f970e4c9704eeb82c24772748c31302ca0072745c4ad094a3b52719c5d50999316632a876b8ed6121239fc38f1c651b3e05e86cf24dd0c8e14882788273018409bc137066200ec77583231e2a0c8c09b90c5256e3a1c62c8fa5230604e47d28379066200cc873830b038e1cfc19a8fa298b3431402b83a9026e0cc41919161006203440a086ab212630ac8bf4c4187fa44d239fc73f1ef130be1d1832b067f457c0d190de826f0c8c09b833f218a4adc7478baf175a3a441bc8529269639548748e8911fa4e146f0433f826e0c8c61792b71d1e0de419f932b1ca90cfe95b833f21d23a241fd91831d1530be09b832319562e361d492d482732e341ff8fa0826f0c8c78a81390646431409b864d22b60de4874830b008a30bc39fc3fd020a1cfa617c3790616) (ReplayFast.packedGroup 6 0x1cf41e891450f4a3fb40a092b487a31cf495b90e72306015406e830b040a234c1bc83d11bde4b6c6fa8ddb1be60ffc99243d181ba01548c1873d21ce4adc46983d1083d0d2e0dd81c904d609dc1a5917f04424a4a20fc3790616107c99b8ed126fe3b4a20fc37906160e3c9a48bbd0e621ca43968ef31dd211dc3a684a5083d0f4606e805523061cf487392b711a6080410281cb07a200bc3a0929f03fa2e745dec52906f20c2c9a4872925c2395a5cecbcf17a24012469ced71bee3bd472e80811dd91cf639e8fed019246b40e082010ea64b9c39f8b451692388239fc1c120161434889473d80aa407a39bc5831a35015606e820500521cfc8c190e7256e1cf402a88d3095a1cda469cfc11c9a3f947f48eab01030dbc60f4055a6ca1cfc95b90e72306037418580551c563edc7d78e8f01fa0e641bb83fb00ce234a02ac055040200ec1b7808103fa2e74187931924c22f5a5cec22725cd020639f92b721ce080401480dd007644b481b915f00a603e40a1835b25ce04cc83b81c903760d2c5cd8c5d01022f0202ac73f21ce080406e81cb005e0344064929f03da07f402a8b9b973a2e6c13c4aab95563ef419a8f7e95570ccc19c8f9a80ab01549a1473f884608143a98d188847108c9b280dd0ea6345a2d4d21b20420aec9c144238ea6340c06e8753066633d41d1915f03da0cc41998cf51a2e0cac99684d10f3a1cfa06ec57f01ba07743a984231981037606e92e918ce1afa06ec1dd0ea6081406e81a724c2072c5bb85a91a1a4e5c69645a981ba2ef40ee8753155616a25dec12d044e014a2d4c0dd039649843a981dd23062ddc773872906163f2c2978cad25c6344a06ed14121da04b4091903703fa08048c181dd0ea608142bf85a921f632846868b5516a6349c6968cb500ce047c1b78c6b200a0ffc99f8d210e521cb4801874d01ba157c07c8bbd1a6943ee2bf85a9228240dc0f681dd0ea62aac87d45a983ba1d4c19885a916ed3f2e5bb830b19e634246838cab0a5e3f2c394933ea2830e8c89fc57f25cd141e2548506a27b00a48df919aa22b4ba43a98331202a2dda632c16118c9441619c8d1496ef4bec199833919f505ce12181728a772ddc19c853aa1f70154773504d86de0ddc682501f8ea633027ebc1dd19813b9e99f8d1498db41348994c6b871e0e346934c65977e34525ccd2a1006d2aae1b78d02948f2aac52384fb15592e1699f84a9203d1d4e3a990ff25d22e645c247538e7a001c6328ee70ea6319400382051fae001c632837b00463a6408082a723aa2f9c020800903da1ad402990032281319e5cc90fe98cb15fc5c2833d24c200ec100830f2632457c0fe8bd78e8600ba21ec43d0ab12ef6182849102b92eee080810d1bc52e8e91b91b49733072c19e4b9784864b0a5c2d0150066089c10281a70d7e460c805873d06f6008c1858053025a2e5c5c28bbb06952e16096837b00460c2c9758b8517ae2e8c8618bd0972f014c0969183040a2e5c1a58c67177a31b48618b9897774bac5c18bd5179e430c5d04b9797762e5c63590c318c943d602a933ea18714bc914505f858227127f8c35d06a2445487a844c9fa307a41194769937e262422c89bc8e7b0cc43b48331202a1cf260cc33318313e1e07b81208e7b0cc439e476989e20ce43b440df81b6037c004834d03ad3bde02790fa9dcf38dc9768fc89d170f247e4434780563fc20dfc1c1031e3fb4120936a836f06fc0db8278810319a4397902b0d960f2408f8067068e048c94a80808d733a2c6ea86b89d1737546df4e59a06244ca4ebc24313ad37562bf8c4698ab17343234c5380d6043c07a45698ad203c2628d33b013a08fc13c4c4f86f6008c08692f50c5a4412623cc4f188d0c060658fed0601313e003805d1f49311e0038dc0886f18b421b4c2180d6043c04b442188421c4a2d3c5a707ad1d268b686010b9e062a217c1cb23490c8e80c86010ba2113a06bc2390645001e003842f01ae0cc42d4874896e34c4419c833318411d263a48b76885f44fc06bc0d7000e108c003820501ae008c5b8842e81af001c10080d70396313c81b835b0b06311c803914325f2143482f8c512009311e06b8c46989f001c0fe81cb0402035c2c18c47200e450c969851701924d1c6288278988f008c29690f9095a3b9a622c10d02023a225d6c41906d92dc62948023266643e23a9d2d506a21d4a3cdcbe71759015602a919a8ed32ddc2d4c201040a0e8c98c915f227a0cac0fe85a92009035e06b866b000e14e41028584885f10bc39b474986620ce439ec53b188e31141d1913d01a21e6a211d00b26ba0cf406491ac82730a3493940d7884604e4003874901ae001c1e882050e791d261e891830735108e09c8007230608141e881cb21fe1d049768e390c52008c1bd830b0a524ddc80087850f121c4c3968423237904e689f81388e7b3e9c212c3331f190e6e7d083331f0d04e6003820500461cdc39e81c3000e127c8c1900b07a24d74100874101924d1c28681392226313c7104139800e1cf409c935d004614a41cd874900a604b4212474983861da21cdc39b06f61d221cdc73d000e08048059183038614343b4903700a6417c1a8835d029205041cd91e323cd1da6100822303fa063c97b90050b3646a23a4c55f0e9643343a2c62b26ed10966ea84251bc11cf60038205000e)))) (q (q (q (ReplayFast.packedGroup 6 0x116c5504ef58cea3bd2766c3831d99000619a8000a03f0dcc8c84ffb86e64dda5cac377172931061b891ea977b0c348b744bd86ee31020b2c4bd02c91df614e8bbc8b2f01ac2cb45cb8b961df20fec36f03f93fa620791a29173008c45c4bc186ea2f023d5c13b0f553f961bb90ca816302c48d34c35801e30d2230c39908c114ae255852a8c3f00f430f473f98da04c4088841306a21cfc9074fcb84060bf41194fc5a0da4602271c1c7234912768248ce082cb0594271849c9f8304648a24fbd8232010a211c1a90845371e2b582f10cc534766e38f2f00b634724f5cbb30419169e2d389eb26713ede99990e89f37089c36c4f7b85c60bbc0ad4f4585de084a77bc2ef251d3bd6336867316113bce7e68f61079238ea776cefd1e460f24700426b84d616d41f84225844a0a649c34ee599c600ac63c4cc99992490276accc91eba129c65d4cc9894a12a46644d25844e3492769c38718d93b3631f917c9d57104c01e830f21693a5e294837d14d139c6098922c9cbb0a9c0708719058d31be02a86b8977b1a7c28a85fe8efb0a0403d82448773179c24a877c81270f6403580cf007a169c4f590430772024c06382792672058c0c5801d0bb625a21dcc3d900d6410c8c283d707722ef22d3c59b0b4d316e0808c0f820e34da5e6cbcd1f9a11f47d44bd39e2a335402e8d7e979b11fc2408f9e8a673f4c7d084831f891276299849c976740dc17790ec80df0624037933897430ef405880728edb174430046e18dc21c043b64b9b86ae0d541738b8f85c2188a1a5c00f000e39c2007c00f00ba2dac02a834b16f309a413392f9041a2b361ad90368697015400780610696303c011836f075240dc0f68be71749003e0078b4495933974394400f981e2de402f90e70e2216bc2d1826904ce09742da826b047608e41ee800f17362fc462d80dd07922f4c325824315ae2b2431682b718de0c14566400f801e07745c3400f804e41241c38c1f03ba1aac5ee8bc3022200ac0b0800e96f31c4401c8c0f0b4616d45bc83872092439c1ee86ab02222e3c5e6823917422ecc12183c9119a41da5e6c23b054e3a5c5e683c911ce41da74bc23d047608e411f8243054e231400e4b8f807208ec5bf82a720ee2e3c4734b79981e33845bc47118e220464726400f97d62e94153800e8cb7019c0b086a50db6196a72ed0031dee0382007c0670016003c8204c0f847608e46078e9717b2018402f8b3b16ca00e482492b7178a2ea483b8e5d054e231274bc1dd00aa2cec738c05d16c939766fb8243171139362d185b5047208fc1eb809c98cf104c11d823f18cd37de1c387829b17044c5e84d318a620e0c8f64d2181960f6a670c055010531b608886aa98cf04c407b434b847608fc1a54c5d8dca05b22d4cb65066633843989027095a00a41b9852d02c216a260fc039261905ce0b0802502e5306660c8c0097af0e0c8c649eb8b4616d41eb49dd93d60aec4ee4bd1881a4b725e0c37f06f63d2a3c3d00306fa1e1c82844ed86f213b2000c60b218a00047fd8784977f0dec8264bbd855a03d25cec72922e111461b884510e9647aa5cbc4a9172d2d56043831893af0a549c8473fa32e11e2100c2a7177907461be81d0822b0a340d6405593ae015460081151fda03248d682010382401439f92e6952b13c419e4115822a275e02a8c0284bf14b4253927b075d04f61ff8a6b1b160d046364115822a081402a8f5e822b015401d813d022a4c345fa411580aa00ec5e2830d072a097c83b909306b640dc0f6852f02c2275c59d871103ba1aac6028c0f022a0df49ab8ba893af07b45e280212336409c35e8239047e2a2402080f92045097e02a803b178a2e2412f8b3b20ee424c1ad8047074f088c81b425f80aa2a2412f91831811097e186823b047e015412f8ba9069704b4876835d01ed097e01290c283fb0dcc1b88f66827b04f40fe41c98202088209ec13d25d2080487f91030f7a07248ae8e96827b0e9c09e91d304be3dea110c021008107f610081fd04422f04017422184020d2c3de41fd83fa015470741fd97ae08840fe89d706ea2d524ebc22116aa460c02a89d722be014c091812d1e8a29ac73849d7973a275c326833d183d275e0f6918300aa048c0968025177e29ac73a41fd80aa07f48af8f3e83fb08040fe9005044e00ba110c22117ad13b61c0837319c908865ce831f067a2f4491d805519ce088402989d71c1d0886269831f040208140fe900509da00dc1108a9493af080409987bd006e0504950810713ad307e10090c6983b048c5354bd1973a2f425ebc0551d792f4602a8f5a979f21ec0b58890973b072c5ce802f04022f0680281fd253d0fd653b8a4502d62a8a056c0ad07e92e7602a8b9d19cd2efe73c919b01f649125cecb9d00aa234c2c180551c1e4aec7b04bbd82c247825cec0550afe3d7236fc1610a5e1b7c81e4b5580aa339a469c8b91926009465d48b98042007c6f64753820e090c45c80408e7b2d4c06ed0930f49015602a910701b9108e0b083d186ee2efa06ec05501ba43fc08c912d0442010a06ec055222a1d4c10283d116a62d5406e8d311996015460e805322ba440a1e8c7530846330202ac0551fda1cf48a287a506a205048794055840a015446983d11dc9234e198900b006649840e5841f883e3b5419a8ec4883f0ccc19c8ecc87a3) (ReplayFast.packedGroup 6 0x93c960817d011127462df85c514251f0e4e289c713861b543e185f49103053444049c9851a064c0d84881943e22024cdc28d24c9220614a899b123222048c786990c91266e1e090d705ca09c48658af90332105c748814d02a6211c14a899b13be263c4f989c913f227ec337845b0a4a3cb43e489bb04361dbc4d18485090e05fc0e78523075a27ba4cdc14d02a6266c8b6912d1426285c4e88a051a3a19cc0278fd3259a3712896d16d225a281c4e58a03009e19b46e293ab2442162a896c4271f9a445633c866f1429266e4ce899b132619bc2138fcc9d23435c1388239212939261538d529a3b28144cd845b142d0d9e4cc804f139d01c686b82e5082e01c41b38d1c80e3435c172841700e20d5468ec14d01e501c60a690d705ca09c40cc8417052a08e445992a1049e427c2ee8071200e00cc0bf8559212a163a077c5f50f86490a038d0cb082e435c17280f306ba03bc02c82951166093c2e980712542103484f920f07822be40cc83310f2e3a448c782e502a60bfc4c88d1d1c9218b450990b514093e665018a010a022692748c41721ae0b940cc82951166093c2ee802d0d56079c7cc43c182a64452044c249011208e453f8e9106c60d9495c83c093af3204682404981f2275c950920f21d2167c533804902f600741ad836308e9445686b82e52196066420b80cb01f2275c88a86ab06a20d5402c80f31d3b44b48a08e9d22ba017c712515d9d3a03f402f8e88a283380c07e8e68a25b44a474e805f021604146ee5129821604146f0511581f2275c84380f306ba45a4889810d02163262889cd112226016c0838e02a227041c6a251039c06041c66b50fb821a04146534a5f94be10b453250e986a20d5423a50d7852a035c2cd8898a19706641718147179b082c8cc820c8b3f0a54044859e8a672f3429941998196066285ac673142d29b65018a0513ff19b450347f387424de20dbcf7318de34ba0ccc1b7052a093c2d080730bba174c2cd8a6d029a427c95090b50332085c4238239005a0bf43f9900502f606444ff80d9003942fe1c287a4836f105c0db808f217d430e02a8c8518de365a0dbc295049e17742cd92a1082e08e417e8147029a06dc1178f989c9334a472492ed1edd42d620b8295047203e411790b521864a8412781470b36177417e81b71f31430e85a80f9082e42fe0a388b2a16b08bc07c804302a6032c843c0f913ae299a7ccc8b301de45ac9504e7b82c60622657c35306c611225ddc19302712ac60c98115051a16fc9384a6d852a29b411c859b05fa2ac2061c45f01852ca66648cec95631ef40194aad865a0ca41d084ce950f39ec0808cec950b0c3c29d880c93e318b43158f6693df27b44f8842713dd29b6805906e948f421c08a419989e247ec0cc8a218bba0a5444cc0cb049d225686b889887830f0431185b685bb152c2634199882e0664114822f112a2a1c5238847155a023c0c4816315f22ac40a9822f15462a1433984f10c2228844d389cd13ea0a3427d85bf0bf228243d684cf0f8a156c16e4a21845e0c140a38053116629b451080d5009e358a57cc5ed05ce035a556c295049e166c1178199104e058c17e80d683470b8c2f781a301ad225614a8199148e053457c8aad0bba093c0448895112e467a57cca47033205ec0c281f712ce282c53f8a47082e2be484f82bd16512a1e0e0819894cf299c5438c8d020a326a543c0fd195d299e0838bba8fe70a5411c824f0b361fcc8024a4783320bf424f8295045e032c5234a498cda299a523c24f0b36035c3f9c163104d167e12785a100e5066606c81988933207428087f28333105c0cc82312542023c14a906f0b3e230c8ba92c109e2291c275830f093229fa0ccd2a1011e0a549609175011208e420b88c320de166c2cf8f9903320684523c22f148e2a1c279850114912a1e55989c3057a2a1a552c5011549284650884f7135541b64f089e50ce627a2523c22f148d06860d08a7e9f3309b43de801b1f3208a40d24f9980360c3c27881a309be139a4ffc7f51022209440f85c5211127f629d8c02882f051c0a6906d05c2105c7cc9054882f0d741b18355082d0ab617082ac932326444ff89fd08be281a4ffc45b08b227fa4c8c9931322115c4ce506d852a0b84127859d0559320666b805f1901417682e8d8fa49601846c7505d999e3bec02e8d7889bf069426f84e525cd41462868588a09b18c408583c913f141061b99306a04b13245494f2186e20ff4790847d22513976334872d0e9a310262ec56b04190c5e38a91df0e2611dc394853d084e0c5a38dc17f129906660cc801c858f05841538e5d058e086c62e871a97d3008c5f4500f8336084a0bac03b075240920b7c175000a05ba77bc4ad094e3d925d6c2a71ca12c2685f8f5a95532b641598b0888cb11948d945458a5a05842a2910103ad16ae2ce8aa88937006c0b385b10b56126c5d64aa98b56133224cc1a10932059a550c5030c3f05ac7704417a0aa0ab403584170c3d25b60b886e9201d152631c85490c8225b254fc13502764ce2512c2e5060d073635f90ff039a460207dc067004e03ec82e9122943f0e14355495d8326086c0d9494d852622024a0c19b1ded2156315862d1f912106420895d1282117c42148419082253422c8854943b287454f8a1f08be2aa250ecaa1143a115c5124aa188b2)) (q (ReplayFast.packedGroup 6 0xdf43324713986a3cb45b18bdd17c20e441b990e717d618a4296830d0a861e1449d871317da0ff46338ba4870315c461a85790f861dac1c086648ed71f0c9268ce10ed51f0e926877599c22cea3b5c06117b1199661a8be117922fec04193030c6707bc5b4460d88da0bcc05986650b5a0fda2cac2db01461c32245cd1100c23e7a214c62312d1105e8aa84cc879f0a3428285fa810f009c7f283c9010d0f2e6548ce901fe324a1e0c0ff194d0dae3d785fa86cf4854245848886bf1ed43d78777214212dc2ca83ca86b33ae49998eac8347129c78141a18346068421584271345068e5308a65085226b20d0ca5f1349067e17186ee833314ec7ad412796ee33b2069c1b91cf502261ac836b0ab101fe1a983650ab101c61af90e9259e11d2024c0710092032c0dc92a08093022414a8367052a0664038826d029a054c423844b00fe0c1c3358147082e049c0d0804915ea2bec5178a510852266c06987ad0f6e418c3b78875090a1224229845b0c19012603f8295033201c413683070cd6051c0a98417085a01245798a2d0d1e067c57e404980fe10b414a819900e209b4183866b028e054c20b8049149e28640cf868f14a5067e304845b05be3162024c42d052a0664038826d060e19ac0a6814702a6064420b83cf0c6623b447580d304362a0c55e91cb0d1e068c0cf8aef15ee2bc453f85010fde0b7c12787ad0b421dec3e2804924fa1b5418f845f07ee2baa069c3c101a6032c8a04633882e066414a807104da0c1c0a98147085a0f3c335899b0f5a1edc831876f10ea1224242845308b63c8c14a819900e209b41838147082e183602f868f15da02b43268dba879f19ac515899b0f6e1dbc244848508a61a3c5188457145202b4791864d0763017c6dd41a180fe0af411b8127052a0664038826d060e19ac0a3815303220ec45918a6512b628e44ac85e30b7e0a3416b83cf03422c8427d870b0f5a1ed43bd870d0de2029c58e860d20de05a40d8460d8b4217741f98b1f063e49f21e7c28d052a4a8412781690bba2c7c28087ef0f6a1bc40d843b180fe049c2148295033201c413683070cd6051c3198a23147e286c8e585bf133628f43d7850121421834229868f1482115c51a8797076216841e78075049d18ce03f812701aa032c20b8199028e05340a98847089610a49508633210e412473b80831d3918ce21480f306ba0d5487686ab22250f0673488b301e6440c1aa86aa824f0a540cc807104da0c1c335814702a6105c423812716222c645738a3314c22a748e58b150fde1eb43e285250d1e2c6a093c153108e01fc20b8127057a2b7a093c07f082e211c09382bd15c9049e03f8295033201c41368307082e211c09383c10a0213ec15e8847052a239c4728ae115c617740d0824e878316ec33581470e161eb43e282bd144e1a3c574824188b60b7c36a4127857a293203fc295033201c413683070cd605340a38153082e211c03f83c10482049c4ef898f13e627dc4d185bb0e161eb43e285250d1e27ea093c295033201c4136814d02a609041e0807f060e051c0c88275082e1a3c093460d8bea0ef62458484824f18944e8866b024e262c4f489e113ca0b7c44041278c4a274430681271326280c50389a505ae0a3438587ad0f6a1f1437886552402156c3e1864d041e25744e54127884e049c4cc8a1508b61dac2924127884e183431289d1108e112c11c85e30bea1eb43d787b70f721dd43b78633090a122429c845313221fdc1d6828d103a267493f8797024e16842d883bd25ae3a5240ec99108a61f1430682370c4a211c14a82d908b648044c4898d0ab6472c8288797133e265c1d884950d6509061e0807f052a0664038826d029a051c0a98307082e211c34c89e713f22744347824087830a541b3c5d3113101fe27891fb144206640a6814702a6211c4d381a300a602247cc844b06ce26544d089ad130e268c213804f1b7501c603f84f123f601fc038814d0b3e0f040cc89a909e20a540e7802d030605e440589ab09fe207c40e801c935720640fb801c9017202c406801c9353022403f814d0782435c172827121960664423823902a6112c5108f9900a60d9c4ca89a1135a261c4d18679084e013c84a8dce932b140450689cd132a27d4213804f13510d9e4fb8a13139e0d9c4d584271353086c6c049a7934e284450549a7935e269c27989a8935f13ec2808a0882fb0d6c952407f80fe0226065909e80ff05341e090d705ca2be420b8847052a02248e5815302fa01fc4cf488188b622024cfc9e3132a283c4fa8a0b1402116c4e880ee80ff05f40a9814d0782435c1728af9082e211c4cf807f20da090488a89ff1405267e2de85c713ed22062fa80ef0f5a279c3e286d48fef26bc22d898680ff032c03f42418fee285a03fc07111020534423815308960f0486b80b704820bfc03f47f79a3a28140778a1280ff3a6c68d8e3b1f9a019c00f807f21c11f0e22980ad132105f614a90d704e208e42e990950c010226038814d0782066420b808902a6211c4dd844b137e271421393351cd103be33980ee8113022442383c1029a2be486589bb0b8e435c17282cb131205f44e187c302a626fa3e1c9c5138e19b422d87c282fb45d414a85d3049e1fdc3fc89b10436267c0bc8a7e811305341e089c1082e053444a90d704e22be442382950bba) (ReplayFast.packedGroup 6 0x17ea4d0c5bb0cf217e212ac0a504a9267e0c084c8933b155c878499b8cd642624ccc7251325265e1c79040932b16f42fb4993843a0b3c17d422b853208ac183425784a6095c17d90970fdd26460ca81b28efb173c3be498f832a13f40d8475b8bd2096c3ad83e6931b004404b498b9cea3a0c1998e868b2b179c2ca43bd877a17e22cac1970b2913669b984d89313028c93f40bda3ee424405e498785220c1a062c0c50091256628b833c91df0b3c0c98285232916467b38ef71d7d12e60149208896b12d42c884b891d700a40b848e58052164a459c2bb136522662ae8f3c800332a465980011969208e537821d152118ee411863a8157066c05548818f26444243cc1a90a0d14fe253853e90eb2c94593867b1615208e4118a8f0cda2a32411c6750ce22aca31dcab7152219ec55a46358c6a18ec4b4426b83be45d48cb826b12252076397902b0e6211dc0858631086a0d3429e408580ce0ff41e486690e521cbc80186cb205602123fbc989055626d22c9c4a902e111ae23585928f93065c2ae87a28f8716f4936408f811e4a823cdc339216d0c5e1858371062d1e4620980f08f1f03c4533460f8682396437144e583de4c7a22ac4e506551076269840583e2074a1dac33306de0e3c014830b03e24a9c29781d3273244f437d90270df21354257872d0ea21e4c90f83af0ac20ed420e84550c1e10123c6c52d14d11d66011810307fa488a367c0a50926106c36740c38b7e030c3ac85f88bff0a742ff461b85ce186a3c3c5bf07661e42055c2ef01551dd60c491748e8f1744867473d814a030213bc45f05be030c36a875b0f91033611c804904e609dc06692a08e27174c95f471181ca0aaa2a3c5bd0bf50f962a38048817f02941d9807b07ca41e405f47078b9205ac38381b08c6718c47fd462f806200cc0de90048c3f0e441c78c888b6b10fc1eb45b38a5e0e543a345a9866639721facb3f183e30521c0c6e302d90d2e0a590ec81df003c60a40dd81de015406e425f89ee187a06ecc2901ba03bc12f834b1675097e00780ef000e2d1206ec0ef001e097c60f80dd183230049b28bca863b00ac477425f84be30dc007853901de085c3ba831d17aa0d2c5a990e7183e317c613863118220ccc860431d86961cf2135c66d123509a62dd89c90cda047637a87b90e1503be12f85a304d2099c2da823901de047461b8be104d6084c5b4924d03ea439c616831d038e2f245fd871117160f741e4824315710c76134825d0b1241240e7426b84be2de211fc3ff273108ee2a9866d122d047612f80ef001e14e42c485230476003c08e823f249a14e438985a8847f003c29481c70a72439c18e826b047d0c765e18bd9063a2faa11fcc1f038e30643c3423b801e04741c78539047649348738711170e08fc1c0423b81061afc5c4411d98222fcc00785390c6503be12f80ef023a30a400785390f3608ec1fa800f0c5e1e1c01385b326511e1e007862f26ca017c5b0462f80be2d921fac00f0a7209ae0418c0084770cc411d9183183209ac935423b80be2daa08ec11d21fe2e2a08ec0ef04be08ec317811b023a0fd2317c25f01de08ec11e806121ce2cc211dc23b173e4b6c11f838107eb01845984381801e14a45c9853906e616bc2d1863114d2192c3c28381020a2dfc95b805f16bd0e06007882326ce47f45bf83f925b908fe0078b9306e60184598811116fe0ff4318930906162e2211ec239047e408a11dc23b0e220e0211dc23b0e2201845a5423b801e14a41b98a690f0a0184726800f0232043c599936706162cea077c0ef170e2f84007853917b2020c388924c81df097c5f0800f0a722fcc2d785a30b6a01d4077823b17d6192c5ec83dd209908ee007852921ce2f445d280fd001e14e459b801f200218940f38a7a81df01d412f8be1001e14e42c5858909e22fcc2948373047a08ec11c80f90f0e2fac2488d8b023a1f0c5d28b370f1a007c24f9001031218943178bc324be49741fa8a7110f21a3c34f922914fa03bc53c478781f2003c3188ffb0f0a1e3c81883ab21c22cdc088878717491f0e5f0800f0a7204740f3479b982218ce041805f16f516ce24f9346870301845a9425f8c66097c1c08c350e261dd492685b3167e001c5fd45b3869614b45a885b30b462cec2638339216e00a459a81c1268d1dd602a85a88e272cb43ba80610e2518ce12f85390aea003c9268b3f07522a2481b8bfb03da008c96a879a84bf0e042d985a304d2099c12e8c1f09d6097c29c81dd070e15cc824800f008e17fc18381cf17922f8461c8c310a9e0be40d48a5914aa13cc52b425f986a097c1c086328ed713e44b34633983e439c319837300be1dac67092b72306302c5fa8c0517523024296830d07160cdc1fe847d23bd1dae87380390b66168c2da8b7316de131c3888b6516be0f7425283c9126a41da319cc1f0e2618cc6188bfb16e24c7a389cce117f5097e1c087130ed6439c61a8c3f01ba1c442968c1f04be4ccc5b887c321f200a45c1425f86fa2fec5e28c0b18262fd41c583370906097a3e1d333224d1dae38983810b1d1c4e1c0857b21ce2fac5f78bf117b21c442528b870a5a449a2d4c08317b10e061c081c7268e145c80343818aee15c42bc83810b52458484992a90ccb050435545a989ba1c4c61a866516ce2d842d48b688ccb30d402f90e7185a))) (q (q (ReplayFast.packedGroup 6 0x674430426d8a9606dc189830f12c6139c275856504c209b44b783070cea243226fc30f09e20c4c52788d715121414273856709d6069c00d84de8a0b0c3c4b885010a0a258c4ac89269513235c52784f1036e2a244b88a2d12e621b4336903f12e92a26189830f1512139a546c313061e258c0ce886a95130c4c187819d0aca21bc438866d10e5235e2788313061e235c27582610c0929fe438867110e5235e52788d70aa6224a46bc4f1149e06dc4b988d712ea19c4381890e91af293c4b984f1074e235c345890e91af1e8416088d694fb118c1f74a7b8bda29e6309896894bf244c279890c949f293c278830f14be0cf43b54a7189ea0b044654a57844a40fc0be44f592d613d4495476b94ae1dac4924a5789ea295a52fc8df14bd29be48e84f5126929a602f8d3c94bf293c278830f14d213dc52f4a6989e221ac27992ad10dd293e27883a7036e0d4c1ad854f0a96293c52c804714d221c4437866d10e6163482e856b206d29a6278830f067a13ec27e8928948329044424a4f874e293c82b854b0a9e13440db836506b629a42b782250c7529a61a9835b0ad6011c81b905c94cb24a4495866d1259293e27883a70b1929364d688a6874f0d6c2bf8575074e153c5278a6520ae089c0ee9037149a28d45184a65874e153c2bf857514b22992517ca2f10e129962a7830f0626139c0ee8a3d1461293e1d3854b0a9e0c3c2bf83130aea139c1ad8a69116e29bc5329037149d29be0db9057046228b2532c30f10da29644b8850514c92966189801b14b129a60db83130036089c1148a2d14b33fbc52ac5cf09950e9e187857f062615d42738a55074e258c52c830f045a21b42818a65867a249a52cc57f061e0c4c2ba84e714aa0e9c4494a5583ba28c21d3c5750afe0d941a981dd14aa156411683a714b228d427e886a94ab07742ba855314a9297e27e833d1249296618784f509ee0cf44314a5789e624a252ac89109ea015451a4a5380361e8482b8186949f3dc40fc8d96946b0c3c51a8a4f09a63cfc528c05d1b19293e7a9805d1b3528b65168972946b0c3c6718cef146a31e2526c30f0626139c51f8a41912e13e44494a3f86a6011c18790b9024d28f644b889309f6216251acee50a5e07e4269839494633d3c676805d218528be430867b10dd28b64b8867b121d28ae48089290cf624aa514c363003205047c34a278196026a511c8d10cee2372510d19721ed28661b1835b257211e250bc1f921e928362ec818a874f0d6c1d349f9848649223a7c2bb11c11cd644182b711351b8e4418507856621ea163c36506b607462f7827104ea17b4105856e836f06dc1638f2d06a6141c67887a503a23b0a283c2c71e5a06dc02a8d9d00ba3d520e8c30f036e3d1c1638f2d00aa36740158f5507160d4c18490e70f0607746368f6b1c2e3dd40e88e7e836f0b1c7968353061e1b8c0db8047045a4b9a0dbc30f036e1b8c6978fa906de28341638f2d25ce0704666933f0e6a12e469941b78dc63ea450682c71e5a0c3c011874f25ce01540db81a7038201741b78dd91b5a141c6bb474f858e3cb41028575188d1cd61638f2d1f521b8c697830f1a021ca439a874f0aea34d23a7c31d00aa322a371c6e309e20b1c79686b90e9e077468d474f86a61d3c87387831de61d3c87382c71e5a19241a987a50d561e0c873911703960f64125802f127a23340a682c112051c2614687088e9f1b8c16389f91e591b8e16380551e590b1e7d48f6106a60b1c37187831c751b8e50c8d1a858f286468d874f06a60d6c87386ab142e3184631805f1b9e471c8768133028230920b6c2a702c20b1c10f821d02da03843714a1786a61aac08890e7141a285a50fc0b7005d285e334872d0e9a283c03a8c4100be3a9c8c18a169437114c1fb4a1980c23ea2506c30f1ec20ccc7c74a0b80b636e23a7ca1906a60d6c1878a0b1eaa3d1c7b98cf1066e017c8738c6d0d561e0c6ce8f6b1cfe03e470b90ed2306019c0918f6f233a1d3c6204a0b861e4b9c1a98a0b141a069c1ad836f0672017c50f8b5d16b2322c8768bb302664ce450d4a1f86a6439c6368783142e127450dd2eb1435282e1a9830f1f7e34bc7ce836f21ce31b4355878306663f8c75480f91416392a506cd0f1f06439c63686ab0f060cd47d98e9301f228347174a1b86a633348738c6d0d561e0c7788e5f01f2282c6fc4a19943201847aa4a1986f62864187806100b63e0c61d8c391f7e36e419a911d1dd63b6a50cc2170b19285e6a78dcf141e358a50ac2b311f528468b6809a941f03f4506c3771417009c0424a098baa131a09bc37b026d280640488e1057a245a4ffc0c7229927ee90284ed1eb927e67b08c471a35279e0bd801c93bb277415982c113cd27de4d9905f136d27d6083822093e700f42068bd693df12348304437890610da4f4c09f2256025a095c12b2609157e1c6855e8d2b041c85e8e108bff1a542ff49e59e0a278e0f78d9a93c30a1c83a82fa93bf45d404d49d18996076c26349cf8222343a39dc5530d2219221cac3950e7502ae14f80aa8d03184c2e686810c890f0608383c119ad2736222914693931a6414889b184524e1a4d7c6190c9526b645f867b1175084634182108e134d340da42459e5201546e040b9850217240b58503048a1c1c38482590d5e02e24d4c5bf0bf5268e14585bd0a02) (ReplayFast.packedGroup 6 0x20a23a4c19d10121a2c34987cf087e204400c809922da200434ac07b1c1d1a2e0db836306a60c4400c8825089e19ec40f874722da174432ec09707b5188e02c81b70c9227c441245498bae0c441ed44c38036175450643cb86a61aaa0cec19d00b20f2c14e850b098608bc345938702fa162a261c19d0796147c2f580dd09860bf486344c3833a0f2c285829d0d164e1c566887702fa27921e5c3cb036e130c56681b505c6225c44686730a9215ac44e44c3879606740db84c3046215e417e88970a922b9444645498ce619e444e82111135130e1e5933d20b90f2e02c822f0796192487381e689771aac0f343cb845e03740ce8059036e006c2c583cb03be17b4173903f130e079c87381e30316130c4b4865d0a6621544ad43cb86a605440da86ab20b90d2e2338954833b01640db8f5d069608bc0ce829d215a18ac44d419d86960d4c117804704520d6c81b80592176067444b8a3d0796227425ac313061e27221e5c059033a0d2c1178353008e21640db83630626006433686731136223440a82eb0ff22a1c2808a0911210e9e0db83530d56439c0a8864903bd0d2e02c858e833b0c4c187819d14ae08c42c3426d90e224ac4b58aa111b5098634a83ca80b30164527423b834e09aa0efc1df0476257c336895a847719cc33c898083bf25e44be866f12ad06d61ad834a80b309840ef8571036a0e9c0db805905220c1c9c382e7159a27944f14059836a098406e823b00b20d941b1831104e20b9c17086230975016611d851700b2069c1d381b5060e0a6c01a423b80b2069c11d8571074e06d45478ae704da49e4566426d841e279445a889f02d63aec02f8d6684c315c406e81b515ce01640d383a7036e0d8c1a9801506b6154c2a5826111862f3c5e38ebb1d8215245478ebf090607c4446887702960b8c5e641df8ae206d41d3829d03be154c9c38acd13ca21da0efc1b5053a01640d3801b01ba17ac13689690e92174c3be8571074e0d8c00c8307270e0b941708acd01ee279445a889f03be228a136c1b5074e0a741b283630d162e3c183426b861e4b9a130c01b21b106d61308883074e06d40f0826115ce0164135821b114d09ae3cc826104d60614486805904da05a429c84b5121e1de437a916d12260a3490b479986260c3c2b3879884d701640d3801b210206d41d381e083bf05ac5d641b584c2016413683a703be06d44644253854e39ca0efc54f121a154c48b81df06b605ac7708571156e0aec162820f11c2202438890ec836b09842a9891703be01640d381b704d62804047802e835f06d412981ae95cf0e9c77e4ae582a600ba571c1b70cf60adc2b6919711ed2a4654889810cee256a548c67d0ce2257a53fc67d0cfe25e246bca9112f219fc4ad436b86d61dce2a9889686d719d4571889c84c30e9c0db82f91df908ee00d84c10315016611d805904c240648b6825d0542217457282b310bd016611d805923fe0daa26fc8f709630acc46c436b836e14e41368a4f04c2137c11d85530626016418785710f32225c144867512de25d42de849509621d741b544df8a9608ea130c23b04c2293c13688610a42244c29c831306220c3c2a5852320b62434480890f0b7a1254258875d0f5e137c3ee9269120a16d61908f4089bf0a3c2a3427b8bae16d211dc05904c2293c1368539036e0c4c187827b00fe14842b885190a46416c5158a2d09be244c11d890d122e2b843ea85c3092a19e441d8453096224243b9846320c6241419080a707cd137e0db8a4f04f6148403f84df15c615b64be867112f1137e1d3805904f6293c2b888d684f701641308a4f04da14e40db8313061e21844388a2f14fe19f42b6886910da15c428f85151b321f54431886b1056114c23185c3092a219c2588321014e1dcc83183e680b3098452783a7036e0d6c26f886110b609ec4388a7f0cfa21a42b88d9900b109ee26f827a80b301644f24ae58bd60d941a98313002a0d6c30c8ff718a908ee489823b12352b8e33d86750aa62602570c1b7122e244c33686791236366448444df84c2293c1d381b709be15c42908a4d159a279255bc35b114e40dc4f2c9e503f207c46bc494d9dfe07bc6c944df836e0e9c527826109be2adc1a9894d15bf31b482c494d89be09844a64ab58aa6011a4a6c94d0aa62ad255cc04f1af12ade0f0852100fe220c44b894d0cea22748cb8ab58dc621fa26fc1c7149d098652783a704c2137c03f8523038e0d4c0f08ab38d5616560a6803080ff146403f44df84c20a6452783a7060e0e9c17382e305ca0d6c02c8313061e15c42a9905b1126227443b855d13c90986130827b8aa62162130ca4f04da0e9c0db8313061e21c42b884df10de19b433c887310d20b9c3318d990c3a20ac42f823721ba098413d829b052213bc3e9885d10da47dc3d68595041a216a26fca4f074e15c4285829d10da0c1c9c3868b09be216c439855d1e092a7633c8908952319ec33e8956949f09b47ad49e3917e230433688ba91af0bc436c44df90da0d6c17182e705ca216c439817d00b215744f1426d91ae137c2a9889709be154c52784f1074e0c4c187826d0a0213ac44989c98aca139a275c54b0aa606dc54486750a0a13ac43689c902fa16324e4c299003627240c68d2489d70c4c18784eb151f09848224a8986260c3c4ba819d10e51416189830f121e)) (q (ReplayFast.packedGroup 6 0x246c33989090032014407c836300b2023c07a8311061e098409c843f091a1f7448183ef051e16fc03c86cf120926b602c808f00a206740db86490472176453d801901f226b448d8673121210fc87549c98a5a46e24d6c2390bb229ec42cc675056a23fa3aac05101f206740db80190eaa02742eb8855087e21642e489318bda184c46ac0dd12d1216648486731802300c53c891a90ab014407c8019013a20562eb831107ad1d560ce80590c46232434ac2b90c9119de95c8904857306dc0ce805101ba0ae448d8673121210fc481807d1c1d0ae630985ed01f20d8c1a9801912d2175c224868501e20ae41a288e08c4706dc18886750c46175c1ed462380b2192402880f906c60d4c22482bf056a2374462848d12a90f3649f807d11b90a8615f88d883870ad447b41398bb246a2047c5d9126101460ce8059036e0d8c00d86230542014404786770d2a205409c8443088a17242f6861301ba25a483f84c3031a070c42a413989e205a400d88d71eba11043aa8a2f031614245168195079a19ec49e85bf05f204e23aac4f106260c3c28c905b145a1d543ae87af11aa19ec8fb88da8eab1d5433d893d12d612542df84b68eab259c4bc85c30ea9205634a867700a201641898815098e175442c88d591b20b044bc485980b206dc33b819d102a0c4c26385d500a216742dc808f02d219ec33a889b1302060425a8dc7145e28b44d6821f09f62eea42ad20703cd205604786950036062c0c68059045a163a3bcc31322a51a563bc81b700a219dc02c86230542191450f86948ef301640db86770c460a840288645011e05fc44d867b112d19de42a808e86bf47240d6c3131391023e0d69175035a0144150862300b206dc1af867b0c8a023c44d46458c8a06da1afc1ad00a20a843118059036e0d7c322c4430bb2422c2e4435f836e01641e68f5c835b01640db81ad0c8a3d741e681ad06be127c3228623054206dc02888d70882178418983110cf619d446d8859130119160db8051035a188c1508443088a0d7c322867f11b217241a982b311ee47941a2464581ba06dc2e485ed0c2625a42dc91ff11a2255c458864510d205ac2808219177519168ff88b101ba17b430989690b720164189830f20b6254c0cb8313061e416c4a984f304fa17ec3d6877b2416156c446822d0b1517262e4895f0cea255a2e4c67f0cee25f22dac8690cfe21ba2d5c8690cee21ca0d6c1ad0b9a188c150844300a201640db85ab0b5e19122d5c5cd0bd625a4340861914460acc47685038cee23fa0d6c35f093e01440db8a1f11b609f42e485dd1256237c438826d02d6140c2858973032a125425b87790dea0be40d6435f80a20a84311819d00b206dc1898019061e16ac1af89df102a25ac46a886b0cfa19c44a8896f20b6148422085dd13ca258c7cb8935124a25143f3809b0b69277e517877d12d619ec4b3477d8a3213222d5c313088616ac71989510cfe259a2d5c81512a219dc340896e86bf01440db835f12d619ec4b385dd0b5624922eec30f0a3e0cf22d5c1a7223d0d7e02c81b7102a3d741af83cd8c5625e21afc1b700b2014440a81a70c4619ec4ef4051833a01640db831300a20d7c26685ab099220542ea85dd09e2244c48b88c90cda146414191f7123621843da8dc70de22574453435f80a20a8420d8623033a0c4c187890d143e245c22184451212240c2e38a3d10c2416c3b3890f1226297c3be88c923ee1ebc1af90a104860f3251ec19d121a067431182a1143e245c22289030b8e110c484805108361df4464816b147a244c2808a4e947b01440ce8a1f122e188c150844312121df4464816b00b21734322861911c21b8c0f4811717591df60ce8059036e17648ba86451226184c339891a80a3067402c81b700a21df448b4755892a12da028ca3d0542106c311819d088611144848903033a24340b4801b0eaa29fc489907300a129fe2e3819d00b206dc339891b0c2612d4322890f0bb213cc4648a4f86be47da3aac19d121a171c0b48059036e13c43aa89130ce6246c1af861323ee19142ec88c88eab13c448685c702d2006c3b3850b0316243c389849500ea12dc3aa83cc947b0a84311819d00b206dc1898a3d088617543228909098e184c48d86730a2a244a51ec19d122e287e02c81b70efb18ac7ae42a1833a0164150877d0c92245a150c059036e27c415049e586220c3c53e42a180b2192415089e50c452856178856b1f35283639a88fa93cb279444d4a098bba13324f2c1b712f219d44c08a7f12b60d6c4ef822d13ca0bc42b5819b1b3243b410949e5836e277c1168a7f12b60d6c4d68145206e214c10e8ab893bf06dc34aca7f12b6287c0a787ea8a230d6c87690370ad63662047c08f005e0d4c9a2822d0f0607aa150c74910aa45d442a88db13ca0a8428886008b6b01ec1908e0a8a2300642e8893d0a221fac4ef86948a230a84188830f0c0a49a42b18511129624ac2da897293cb236c02c881512d621c40b58ebc93c717441eb48158626205242ac059062621544e4c5cf0a2a131a42cd0711429215600d916d11be062a40ac5cf09991d2602c86488c471d24311477d80b227c40db4749833a20240db836300321a2c3a4881f0cfe19d440b88290bda1a1430980dd01e225a41a285d9100a0acc4004749833a20243458059036e1d2440b86770d02) (ReplayFast.packedGroup 6 0x14449583150eda24f201ac3ef05a206dc337823512a2054c2ee87030a4200d211ac2d1214e06dc33782d1053a08d412a876d12650956168815311be00d211ac1b70cde0b4414e85e500a20c44187831512421c0c278850b0a42249c431819522da232c11a827f02d6095448f83f32572119405087df107a172c16f870484ab06dc3378051062a2484191825502a61f7a191c7810f9226c445442558dae095217bc235095212842cc85ca85a3193c02c8051036e0c8c12f890304db0fbc2ee890d04330c54480405980a206dc17b80590c9e19c4191856d0bba097c1f7892b127a0c544b5405985ee06dc02c8981043225e4136896b05a213c427984b514590b4602c8981036e086417b8979051209b44b585bd05a2151c3bd87ad0bf50b4602c8981036e086446b82f712f20a24136896b0ac628ac4f2894b0b7a178c6cc91bb10a623ec1688237014e13bc38b927489df06dc189830f03220f342778a2f145a148c0cb858d044e29322b1c979036e0c4418784ff05861eb43dc877b20c6151c6cc8853237623ec2b18a7d1295158e2f180a724fe06dc189830f032213bc5168197064229341f384530fa9151e2ad856b0aca293451681970f450b0e27f854684db06dc17b821900b2260446b8979051209b416180328a2b142425a43cd832a064c516879914990b0e0db8313061e416c51682c3032e285452642c392f206dc5158313061e416c5168519058613e41dcc30f25720f32161c979036e28ac189830f20b628b427c85190bc61fac161893d13521ee41dc83cda4b6252a1dcc30f08c618344aa8853131223ea161c51906260c442ed904b20e2153c506426d861e256210cc3ef0431097e18880190e8e17443b683cd052e197210cc059130225ac02883130622097c28f892b062a24f42e89071043223ea12fc05913020b0c4b987a104da24ac2b188db12d6006c438818b04bd09b63d0896b00a2006c1988315127a1744864818b04d90b0e28584b484c3147c4b04219856645b446d40a58ba2086202cc1b70cfa01640528a911b8e187415b88ec84330a5c04a824e814b01641618ae300a2190c1f785dd0f32127c4f282f10ad6371c6cc86670b3a181c30e8453219e432410c82b905a2098443289370fc224bc05288e684c30c5443589630fce251447880a5850a06540528321046e1d6a10cc863123a24943ef891f11c6249c14281950b8a02942f483b3046e0b34387405985862b8c028805904c2190c28a82190bba0fbc24f421980a227941a58d9900ee167430390cf0bba0fbc2ad821910c62474492891f11c615942e283b3046e0ee449342198aca19ec18a88b510d6258c3f3894511e208642f384fd0b9119ee4558865126e1f84537892f11ce08642f385c9814a19ea28ac05120ae158c24f80770b3a432224fc92d12de0c5449f4261836e19f41878a91116218344a188df036e2a44434849f050a064c10c84f10a16145428f895312a22484190906924f9016657181b70cfa098454888b1108a237c4348059093f127c4a883ef87de172202cc219036e2a44189831109e2142c28f89531242179c02c87470ba21f9483880a311da19ee11b88ee893f127c434801b0f4212d40c588d104be254a321c3110ba20f3434583d68b93415c28a8a5884c30b0c571805100360c4400c85dd04c21a2c3fc880d07de26ac18a89e310210fbe2a781ac879b0c4422089e2879722d418a88aa8573212418a883e84c32b8c2ee814f00610976189830f124e416c43141c3a1da083a0cec191036e0c4c18784ef145a065c0ca8a4d145e0bc47cd407785e6244202cc0511266145418a895080a306dc02c805101f2070c1e5826107de09742e48f5d00ee26043148e1107b20f3203bc1b704ba01dc02882610ce20ae203bc05101f2070c12e83ef0b9209840ce8059036e245c4648f5d0c52384403b807d0fba1d1c48143239522246c48b866f121109763a481c30b9a0fbc2f5805101f20d8c1a9801906461aac12e89690c3203d4311c623020e03f465446239bbe040464943ef84c2070c02880f900320fba1e5c2610386014407c801907960fbe04e8747012d0f2e0ce83ef0796245c0e1805101f201640db85c913e10fbe0e1805101f201641b183530b9a184c53d864304ba0c8a1e5c3ef079517261b183530622113c2e883da87df0b0c02843cb80a2098415cc2bf11b509868b681c380a217241e581c3079609841f782b90c4608e42ec8a7a87df0f2c0db867b079601442e48a1e8797014407c85c9033a28040ce891304c2037453d85d90ea90ae64d6875484c3006402880f906c6172407a819d036e1a54489891b0cda245c1e583ef0572215413042b9833a1a541f788c9122606dc48d866d122e0d0c02880f9003210fc04e82b887df06dc0ce86950796244c48d866d122e26b41f743cb8796014234ac1b700a2172442c80510386172602880f9033a01640db8019147a0d0c2e4856d0c32023c931809d0c460a822e4c1b7033a28f41a1805101f2016400c8913123619b448b8619011e498c464809d0d290d0e2e48342947b06740db8313062241c451e8a4f11ae244c54e8916949f014407c805906c60d4c2eb84490c9128f602880f913be0d1250fc2b511f5277e1b1801901ea0d2c078456d8ada19ec33a8980879703e41e543ef833a06dc11c85d914f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260417385ed07c621c414685e3042e0c4c00d88bf033a064c8dd866311f6167411b82d5082e08bc28a8169259606944b980d709f60284806811487c721c410b896b07c622fc0c987c287c721c41f181950f3225ca1f1c96b10e214041f1866b0fde1ed4378828d042e06ca1f1c0590452245a180c0250ea508f611e8300840b042c10243db85e231721ebc68d0a210f3e03489fe879b0ce425c43bb86fa1e321a5c30d0b650b6e1c38964848319bc12040a98152167a16bc5bf079d0b162e685fe85870eec23542a387421152140c2e7198d01de312807680df08e4037427f86ee44c2136c39926b10986294852a84bf009c5aa425b80522e1211ac3772445086600f8fe0840b0df47fc41fb86fa23f20efc37925fd06d61bc9302833b01dc02c8917046215e413540a7861e4d3a052c193032a22da03dc25f120609b4028407780b20d8c1a98077014e067448480b9014a11348b6807a814b0164053807707de243402881b50f42029428f8219120506d602c8077014e067448480b9119206d403d40b987de243402882a30e8e240c18a89010a3e181203dc8c900321f7405c89030136109c03d8e3081730fbc48683110ba209841ee90c9120201d405c8860836b016405380351236044c1a2874e833b00d402c80a7123601dc12f89e5120624142e2819d029e1f740da848d22da2324140807b0d9d06d60a7825f0032284412f8903029e1f740db916d119201ec3168e30833b029c02c807704be240c028836306a60d6c00c8809089e10b40ce916d1f2e0524464809d09e243b4355807d1a8a326c02d86b91c050676404890300321f7404c80791c61029e03b803506c60d4c053825f02a2113c0a8801902a602641a986ab06c6052c0788a670e2620a4400834505762012053c077006a029c13382e705c20b0c47f85d305762372053c0a700ee0a7418340c182c24702053c077053a00d41b18353003600641f7822f04624cf43ba80a70182050c44e919701ee1db404d8447024103060ce91971139029e11782fd028e05341b18019036901de0db827f0cf2029c03b80c105fa0d8c00c822f111a05440dac0f120aa06763fc82bd10fd03060a5822f111901de05381b704fe19e42f1803500b20c4c48d8909036a1f7414780c111c208dc0ce8ae1028a0bcc23380770ab615ac2b285790aea08144ef813f0b3a293451684c701420b540cb890d0d4e1dfc905419d80b209fc0db8679121206d43ee80c111c208dc14780351236029c10b85e31076028c16b81df033a0b5c0518237051e178c12d86af03f5077e2ad856b0aca2934516804f24b1030601a8059123606dc30e895523760d2c6e3845308c6159441d8a4d120a28b405182db032e03020dac1b704fe19e402c8909006a246c0a789df068a077a053c1b704fe19e401a8059036a246c484823505da18744aa91bb0696371c22984630aca20ec5268905145a0b6c053819701821f740a789df1c3d03062f1828f01821b3483183e30e1908d60db827f0cf201640da8909046a0514500423580b206d44708237036e09fc33c89090bc620ec16b81df029e1f7414780a305761cd446481fb0d9a1c340c883cd10c20a4c0bf90a483f70a3c06041df80b228020dac1b704fe19e41b1835b00320b1411a81b503be205c0a1884521da03dc84788ed1162013c724821b207e21a20dac5e3006a052c0a881530fe220a440287cf05ae0f5c0da8237051e028c2ad85650ffa206c0278197131207ec3c0821b24161fe43fa88190a32153c4cf4235806a0d8c00c83db02960544078823510510f6e0db919703bd0b160db827f0cf20f6c2208429058a2342214c14b085111061708986885303e400c836301e241ea1edc035057a23fc1738987058a23121ebc15311e906d617381b502a615ac10983b9833600ba06ac0d5009e303c639427f80b2244c1918059122600d44be82e7207e3e04183423585ce3fd201ac03500b206dc11a866d1226193c13f81de864708bc44b427f836e19b41b1801902960544078881f057a41ec47b4235836e00d432781df00b20d8c1a98019122e08d40a9814b02a21aac078844f104a02645334235846a095413f82d1a6da00c2161c36506c609c4170842884ff08d4954825586221e9a11ac03512f2016448b81b70c9e0c4c18788db050608d482d897304aa13c428c852312d6299416187ad0ef61f2411288be84ab06dc01a864f06260c3c11a905b12e625e49b68254846b09ac438803512f2236c2e0828300b2245c0db864f09e208d44b5816b04fe14344b98495242e1bac376877b0eba1f243d484b3117e156c29c82290b1509fe438896b09e225e41418a650a4e0b0c3cc87b5117e1bc44ae4235846a24f401a8059122e06dc32781df062200642ed83db07ae11040a98096846b00d44bc805106260c3c11a905b04fe2564019427f86260c3c82d887111b6006c4b5818b062a14040b5892b0a1a3b8211ac051061e25cc11a827f12d60c544958523067909fe01a8979036e193c18789590a32095653284f9077200c211ac97311b606dc01a864f061e21c411a895914ca00d44bc85c1079e1ed4378819509f60a0c02c8917036e193c0ef8353131e42240b482171136153c0f581510d5508d64b9887112f213ec46d85c1050625ac0b59271242d00d616890a707de00d44b582d1053a) (ReplayFast.packedGroup 6 0xc4c187905b017200c403b866b04a201fc4b8890f116e254c1448993212e268203fc07f1226242413bc4f9075a3e8a03fc30f00fe255c45d83ad043a14ec77d407f861e13e4787821d11624ae403f88ac84a301dc3358901115224a410e82cf051216ec17d87210f6217e211bc03501ba02e41ad9037033607cc1ed835b21da40dc187892d006227f405541f3806a4db203fc4f9075a0c847be403583e600d403b868f0d4215dc2be807f05c2148c28c8313061e416c05c8237201e09dc03b857d04a2401c0f5425186a62aca11bc03500ee15f405c8236806b07cc03f85190a4213c4189830f20b602e44b9897912d600d433585770d1e260490a87ad0ef61f2445f819b263901fe29181f30532146429084f106260c3c82d80dd006a19ac350868f04a201fc4b9897912d623ec4ad92150f5a1dec3e287c92486149445f845710a625044a5407f89e2148c290851903e601fc01a86a10d1e09442be866b01720af447188f111ee23b41d6921506ce1eb421587c5100a09040a18836857b0af415d859506a61aac400817f03d509464c0897d125a23fc4b7895f075a19ac1b3842b084e0aec414893f2166237201ac1f300ee00d481f898080ff07cc05c807f046e42c428c852306260c3c82d82510b161a84347827786a6011c82e8d87200e22144488893113a21dc44684ad0aba0eb476c425183e642c42918313061e416c06e80b906ca0d6c163856f05ce18ba11bc35b206e2ecc36c857701060142109c9eb041d07ce02c857701720d6c0f9903717661b620f9c41705aa07cc0e380590aee19ac29080b906220c3c10e823704fa0a2414388d912f222ec3f482510336085410982f3143224e44be826f109e0fdc13b894884b325e44ca896a846f105c16a81f3043a01642bb8521017210a420b82d503e6087402c85770cd6146427880b9046e25ac45f85bd0336085410982e905e617dc4c082cb11f6214c3d683e30c221f144a5845f0ca908de05c82d503e6105c10e845500b215dc28c85210a460c4c187905b046e0f9c17982590c9e1a8c0a492a885e7066c7a242598afa037418788b7116a2304456868d05e60c844588259075a12b47bf423789e2016433581c70a4215f411b85f70f6e1dbc3d687c501720b540f98417043a11542bb846308ce085434688b1075a121c22982b7097e228a233c20f1181118e20b82d503e6087402c857701721f34107883108be0f8c456445580b215dc291820f1151105e16a81f3038e01642bb857d0cd61464290852309e202e420b892b125208dc14485f70f721c94144846513260b2c80788a8882f02e41878f0905aa07cc0e380590aee15f4335852109e20c4c187905b0172105c4b98971046e0a242fb87b90e4a115410788b688ab25c414480590cd6264a20bc0b9082e0c8402c866b0a3214842788455059e118c02783e7109e119614482fb0e421ec42fb85bb0b7a25aa231c2cf0cd625244a585bb051210b42fb445580b215dc05c83e3129622b40cd821305d20adc474442da12e0bea0f9c0590afa14642918313061e416c05c890d121e24040f9842d06420f8c482442d861e3be42568f10882f35e41998d7c87cf0c4418786c883e7148c4808313061e416c48780590afa037405c831106b607cc04190ed1766096419086c9120909661878bf7246507ce28c890d06260c3c82d890f092a148c4808521122601642bb866b09e202e41f18905064248543d6877b20c6135c26d81f30322096445383e7042a084c177891b08be20ea1f1d2b925510b560e380590afa148c189830f20b6037405c83e305aa243c4808417255210b41908676885b35a402f8ec487c70d6c04190ed17662f1c91942d585aa071c02c85770afa19ac290852301720f8c4948417043a10a610788ba882f0c3c7588eaf06663ab21f1c521046e13c414485f70f721c943da8777058214642918313061e416c4c9820f113e22dc45a88a90526125425b831522ee22aa16ac0590aee15f433585190a4213c4189830f20b602e44b9897912d6125414485bd0bee1ed43dc87770e4a12dc0418993041e22fa06bc9eb206d02e606b823100b2160c06b81c101ae08c402c85810af60d4c1168047044e0d6c81b80b91dc21df416a83311462311c0148d2d16524ca469542d586a6011c18782d50a7628fa16ac9251462311c664405980b201dc48b411580ee00d44c040b986a6035c1168047044e0d6c81b823106260c3c82d81a726da00c4520836506a604542ac82d500b202e216ac891061e3b546b8805d05aa14ec91d8f3e85ab15ec12e8c4714690a5e7b881c1266508de18985b90b8616ec2668966845308a484480a3109d08a684486d30fd10676844897c81af09ac06b858300ed04561898a5481af0c4c1878871022a25ac114823701ae3b8427b897309ce15ec0ce40d7846e04544b580d712f221c40b591fb11b508de06b89790a3e00ca114c11501ae25e400d818b052e174c11485830c0108a606b8979003604548fd818a822b035c4bc83130b9e045411489d1098e16045294229822a035c4bc851b200d045606b89790b9e0c4c265851b0065035e43883e301ae045445f81930cd6085c189830f0af616042c18497098e13244b985b902d213ec523870a822b035c1f1801b0b02088c2c18779030e132206bc059122e08a402c8917006a)) (q (ReplayFast.packedGroup 6 0x19ac1e1801b0baa176481f80b9031a02f62a983a703cd02e600c8363046219ac14c830705ca0b8407b835b270e40dc5478051039e4aa429181530196053424f8caf0ce63a7440b40a386260c3c82d8a5680f300d4189831100f221cc2f68613050203742b280a30b6e21b43bd85d50b9a17643d6886b10de217427991f68147156c30985ed06260c4406e91ff0aca16dc42d886d0baa17340cb886b241621ba03cc30f25ce0294335803501e221a405c886f078600642788153029605443e9809910561fd414780790146427c05e885c817301441f785dd017221aa078c66b00a219cc43783ef058a21ac28f80b9862a218a052c0350d3206da02cc2cf08b620aa01ac0a5006a00cc02c8115005e02e4109851f0a2e259c078811d042a07946708ecf0347017c6b6411d9dfa3ca42568eb281e3047401a80330426147c052851712ce125407885c3005e4ae44a4886f00b213c42f381150172006c188816903161e9c0d1893917ca3ca40d783b30dd6189c35941a3806a087c0e1891283233c2479384d31e55047605280350066016408e81150172006c43689710d3e07cc28f890f12c647ec10f81a303160d6208ec30f0a1a0cf2066c28d032a13ec08e81b2814b029405c80350066016408a8f291dfa03c46708bd321ce18c479140a5814a03c42dd80350066016408a802f0cd60d8c1a9801b06220334434936d09e2143428b85f510da21ac3da84950eee085467081e50322062c3d38865088e109c6dd805f1f3d08561a9835b1e92018402f8ce71b221aac0a090ec83cb33842568dc100be3e920c8cecf096e017c6708d6c822b0c3c2be833c819b087c14680a501e216ec02c866b006a00bc0198115042613c428685170e161ed4378821b0322254c4a882c7242e05ac1718169019a23420c8c0590cd603c42dd821309e21c2c3da86f1006a00cc28b850d0afa02940178115051a02e410d8191032a06c40b4821504820794448424182d2016434785f301e219ac05c816b053e079c43d419181e2016412088b6822b0a3405285e3006a00bc078805900660c3c484821b114e26843cc87b5121e1bc40ca84fb03620cf40ca92b9120a2424198836306a60c442be8517121a05ac46487a7088e240c21383b31f923d5c61e82612695029607885bb0bc600d401792b900b219ac0198331061e11ec350868d12b20cf4278857d0aee14340528115051a1c2c3d687b50f5e1dec378821f12362414486890f0c1212543d4921702d6232412a89030f0e2ffc9b28c48822b03c42dd80590cd600d4019833101720c24436886710c221cc10e82890c120b4c42d85f70f5a1f143e68653041e11746708f5d132e0b2a052c0590cd600d4052886110e60b4c23240a581e216ec02c866b01720a3438587b50de206cc0c880a481e30164335803500660c3c43880f10d3a1a844bc8917067a2564146821f09e2143412e825881e300d401780cb10e203c448b821f016e00cc19880b906c60d4c7008efd022a111c22690e702260f0c66a80fb1ccd04561ec8eed127903c64ad80590d1e260415e8035005e0d8c1a9835b0032051c0a6847501e20854412844d1961016601a802f0172016414d8114859f114c22b80b310cd0b2e2f3830f1e7e2fe426a83e10d650b1e45886a1114d090633580b906a61e6448788930d1e1a7c4ba89710b761c2c3d687c50482212c163924311e61c4425d42c788a6115c0598946857b114c22d845710a602cc4a5429f83c6223444b889d0fde1eb43e28241053e20ba0d1c2bd03463d7215ec4a9095a3cea14fc019052241bc12581430bbe06160628098829306140a44115a1ba0452135c957177622c20e1c02f01920122052c1c3014909763da89730de22642128c02322f508de7568e4f1d6a2e546f54213806a09aa0f9c5cf006600bc28d903883870d6c109419985e240120a4c313141101de6c08a0f1a7500d60f9807712560c4c187905b12e600d40a4832112964ae4018414992560c3c7c484f509f214744bc40b386220c3c05983f680ff0d8c1ad813108e901de01a830f067a08dc03f864f00ee00d4189830f20b6069c05c836306a600640cc826504ea17ac0e786a30062070c13b8181008e052435f8491029e1e3c12841c3861e308c6198c0d0666052414f4199806a01fc11b80b903860974187819884bb0374189830f20b6069c12e8901057a00c4055829e857b193c1b2835b0ade22a410e8898853f193c188835b21da286441e8797123e117c7da8f3700be37420e1c0dd006a01fc0d380b906b60af412e829f0ab6157445480310156070a14fc03100fe08dc05c8313061e416c01a82bd1202193c1b2835306b60a7c16382cb206e15bc4548d891e3e013c02e883d0cca337a165c29f1a4a0b04465817f11090b1e0d3825d043a22144548d25030205fc53842bda4760c3c29d830f24723cfa11bc1f300620d6c11b90b1028e43b211bc0b9006a0d6c81b81f3006201dc3508215046e417213bc76b151a249c27f897084a3207c40d84f9101908de018821506c60d4c00c814d028e1afc542844d0f1d08561a9814d0d5501fe03b8035034e0c3c03f869f0d421a3c4be895f15120cf413b892c80ff08dc01a830f034e01fc544833d01720c3c4968031257214ec4a783211df2363402f8f3e80ff00d4187833d042a01dc3468689006a) (ReplayFast.packedGroup 6 0x231447f88350f5a1f1432a845308ae1e5c4744091806a0d4c03f80470d56192c4ce85cd0122236415988f702224162048c0350b72168c2cd835300fe1aac04882890bf21eb43dc87c50e4a264c05380b905f6087c0be80f111cd05f62d1859b01570acc42e88dd113e1494055883281e30d8c1ad88a310be23c447f802d0156238c41b8475075a0c5422d8f4c814f0a2401a835300fe1aac04885f90f721c944c98313061e48c48b282551062416c7f9821f10b501fe03f8035014e03c42e681af02fa06da0d7c1a700f200d4335834323fe426411940f1814e037403f803514f605f40788079036e17f41a1417d8b0608ea053c0dd00fe01e401a830f014e29ec07a88610b5606dc2c192e681eb037401a8a7b00f20c4c187822d044e1d9c82d834302fa06dc2c08583098e224444b887711262274279855d052e3faa053c07f00f2029c430822d110503c62bf8648814f00d42ec85cd0b7203c403f80a711b2217433f82890bf2089c3dc8999113d029e05380f5005e01fc01a85d90bae006404d859b01ba01e40909117037644640ad40f5814e01e40ae40a781ea06bc01a801906c600b417580a6835f0afc3fa40f584fa03c401a85cd00fe085c07a9231035e21bc2da882b106a425c7f941af806a17342eb85b900f20c4c187822d044e416c8cb834304aa225a07ac07f0566217c116887e81e301fc01a80f111a202f42dc85d50b9a25440d7886902d603d20d7c22d111903d64ab82170a0209ac111888c817b01e448480dd006a0c4c1888a7b12be0b4c05e85b70c32070a078c0dd00fe01e401a85d914f603c42c0857f036e1e841a140f1806a176403c890900fe192406e8a7b12be0b4c10b8313061e19ac2bd85830d22131c273895712a203c44a940bd9212085c18985ef0bd606444a98957036e0a242c0858305f6131c39089510f6206ba050c2a71cc901fe12081b701ea00d406e86910d060834109807f014202f208ac091106a17e42df88cc817b01e401a836306220d6c10a923102b611d40488266814301e401a85d912320a4c04a815b257a48c403a80b9017a028410e82710b4a045443b40f1851210b40d740bd8fae225c4438287085a180a05cc2d3059a23fa050c21d112e221c3eb88772292066c7bd80a104f101fe01a80f5017a03d4120820d042603c405c81b7006a1a0c348807906220484130807f0b3a09748f8815b04cf1e5c44b889d110e20bc44582890185098612080f1017206dc01a830f04ba26bc2be92e684bb03d4514802e8173006451340a38626028a04ac0950171096616987ad0f721f14392865500b30bec10f805884ab0d6c188836308ea1e5c14485f90f5a1ee43e2872504b209544c988c084ab0a24169845704aa195c49b855d115509664c988ac84ab115c061865710961574418424180f200d433581932132220c118c88d0cfe225a0c9c0350ece064a114c0791105064e01a85cd0cd6064c01742158a0e21fa109d0830069083601a80792106220a0f9c453016604720e7c8452462070e15988ec81eb01e407a815c835f16f427985f6832701e401a81b7032642a401a419392620d0a0c8c5eb0bda0d0a07ac0f5003200d41b182ea823b241422b891a80b301644394115806a191c3258573035d03d603c8035014e00b4065881514ce204440487f5043e3bb2053c03500360064065881514ce204440b880b075a02969978f4880f300d41b2836306a60c4c00d801506b6006405286ab022a0474137827104ce0b8417280f505fe014403c81e103ce155c7fb80a702ae01240c580cb005a071c5338a8480f301e4053c153014e00c203cc11d05ca029403c80350622055c44385d71a41047608a8035023a1a6c0a9909d060d047608a8079006a04744998191127e064c34c830683270c0c14e81b70ce624e20c8c0a5023a32bc03c8811022a00d434391ef060e3e448c1813103263a7208ec191023906be31a8275041906460c886be832700648774191806a029400c830f0196025c01788c3038e0cf208ec5490069045601a8699006a037408a85d714f608bc44e811d006a06dc339887d06450476117811d1119061601a814b862209ea08ec035062209ec08ac22f00f2221a078c8150069024604885d70171029601a8699036e050c0a6815100f202942dc85d70baa173449987e1126a24e4339893f23fe40fc45588650436064c2808228814b00d434c81b701ba054403c8a7b014a02e4499893f0ce621f449c40b9862211141ee40a5806a1a640a680790622006408d909926c20254443407980f2069c0528035017202f648c802e817300d4052909f078600640c240a5817a02e405288170786006404e8caf06a61aac03c81a706c600bc0a3878e817b00d434c83c3017202946578079034e0d8c188835b061e00bc0a380c907e611c429940b9829a01e40d3802e814b01e40d38ae48147152c266407980f202943358051006a08c43b380b9014602f44b383151252148c3b98586817301e4189830f20b602943358a57006a029403c80f1046219ac1e180b9017b14642a585868173037401a8a7b0ece08c414c866b06c60d4c00d835b00320c3c9c38307017240dc13782e5017a011c0c68049210a026408d81510c9211d435f852309d60644245888d0ce611fc42b88c1009e36f205ec0bd006903c601a87670462))) (q (q (ReplayFast.packedGroup 6 0xc3c19e92a9029e143429184f100f603740db80191272219449b8811051219d410f8195127e06cc34291ff07ae29ec4ef86f3107e22ac2ec86c5009e027462d8062814f037401a85d514f601641f780a6815724a418a8966814f24b401a85d5012a142428c80dd14f601ec4be887312ea16fc10f8195242101f603d8059036e00d4189807d0cea259c2a5920c80fb037401a8a7b00fa145c4b7407d81ba00d453d809512dd01ee00a8079006a02ac2eb890300b201442ea890d062a240403d89130bb2232414180a7061e0cf4291850d25522184487814f032a202403e870681570054055807900b201ec48980b90a2e24342de850d121e148c4308195051a029c02880350bf61f0c3da82290de2154c0f281b0815702e403c8059002a014401a89010156218428c80b2815701e405c89010176243c02c801500f6244c01a81a7051a149c0518169131e1bd43dc82d7015502ee03c8059002a014401a8509016702cc48640b9a6da01e404a890d00b2014400a8035120202ce18a80ab8296240a053c07900b2005403d8035062613c405385d505b9029e278891314be24342808504812b00d418982dc81234abc018407f830a005202cc0350d2e005603c8059002a06dc01a807f0c6e18f4484836306260c441ad80dd0d0616dc2f890e3023a310a00ac01500f2016401a866b00a203740c983431226184c53d91ff20fe175c2ec88a7121a240c46483151202024404a88610a0205ac558409580b201e43358051006a03740c9834314f6175c48183130c2641fc486831512021764464891323fe229c00a830f20b6148c4878a5f032e47dc3d6877b2416156c2c24091921a244c189830f042e086c430905b0a46243c2c38a5f092a065c2ad84d923ed005603f8079006a0d941a98313002a0d6c31f81b7032203747fb405980fe01e401a836506c60d4c1898311002a0d6c02c866b032203747fb80910d5611242eb8a7b0b6e0d0c30c916d14e6029c0f3409180fe439c00a831306ca01fc03c805903220d6c1a9803501ba3fdc335801b0122025405586450686184c83f86ac815700d400d8767035a062c48c92a90f410256048801506260d9403f807900b206441ad8353006a03747fb866b062207ac04a82310dc617342db861910fd024600a831306ca01fc03c805903220d6c1a9803501ba3fdc3358091012a029c1a180ab045a225c37191970cfe23b2055c03523fe01e47e840a7802a0c4c1b2807f00f201640c8835b06a600d406e8ff70622173434085b7144618641598503017902568ba864481230054189836500fe01e402c819106b60d4c01a80dd1fee19ac00d8091098629ec1af834281230054189836500fe01e402c819106b60d4c01a80dd1fee19ac00d822d0ece03d432285d50319016603f803506260c440db863d0c6e024406e8a7b0b6e0164222836306b6438c2f585f10836025405582bf014e310a055c81f100220a440982890b82115c1de40a791ba115c467409591a20afc40b405980fe32bc0db8091006a17c42f585ed00b22344499895f1286255c13e80c3039d01660db85ed0be20254048807f083600d40538289022a1edc3dc876f0e4a121424483ad0156253c48f82d3005a0162055c45708b224b442b802d246221cc05c821f05f5029e2f582710032137c918922d23ad0256053809506c60d6c87180190122026c03c807f006a18fc1a98b9118863134601815b240e47941bc8123169229ac5d840a7806a01fc31b863d11a90256048807f006a18f41888019088a1972048c03500fe18dc31e807906260c4411c85b704ca4af40488095088a057204ac11b195d02461b183531232428a03fc03506a601fc3558047012208e42ec8919012a1c6c53d8241017602ac4d780b9014e1fb449f8873050e087c17d89e10e4201d43d8871324ca25f2053c0bb012208e401a85d914f60d4c03f80470d56090405589af0172052448c871b014e1f9443488ed12a2087c07882570f85029e01a835300fe011c35580910bb2090405d80ab0c96181c11c8a7b135e02e40a489190e3602540598287014e0964473893510ca268c07840b38fb61f4c10f828505f61c7c3e2852524861f44229845701661f8a053c03506a601fc02380910bb2090405d80ab0c96181c11c8a7b135e02e438d828704b249940be821f01e2278405388f682fb00d4048835300fe011c38d873b10dd03c61438311061e087c17d89e10e421c7c03a86d10f8a4af4389873d2486098c50d89488177090401a80910472176453d835300fe1aac48c8079008e1c6c04a890901e21f74481886112362384145817d0f8e1ec436892650176244c053c0750e25024603c8091006a029c48d80ab0d061922053c35300fe011c01a855300f2024407888e11192242401a86490cd605f43e387b1035e029c01a41af906a244a0bec61105b2193c292865503e620ea078c03506a62b7c03f4091806a0d4c03f80470122234413e82410e76255c2e085f90f721c9415988ed22ca264c4584091806a0d4c03f8047133600d40db86830121029e1a9807f0e76011a048c09125520b44048c0ab014e0242055c03506a62ad403f40a7806a0d4c03f80470d561cec05384b10c3202e42d785a5051204543d687b90f8a1c944c982fb043e02aa053c03506a601fc023873b0c3202e4303831111ee) (ReplayFast.packedGroup 6 0x333c14082cb19210c4602a80b88607043406042fb96ee3392179c02317cd09961c18264814f0dbc01383c90cd21cbc8158437199a434c0538cc485a7077467342658226099205cc57501710b2e1b78b96839332ac72a8e7309520dec18140c39c5237bc7068c97066a0306254837b04a102e62b8853903920e1c76986ab0f0603e487382cb01720a74060807780ee35e2060c0c306e20b4c17982fb1aa203046aa42fb941e02f46b342f39a72030469e42d39dc2357c05e8d488187030c6c942cb861a0c7c01582cb00be0b3c1b882d3066e0bcc17d8e4f172e3982179cdfb1bba37ac1538ac90f290b4e7038f0f05f639b2167ce0305a6009c77f42cb861a0b2c16783111e3637fc732833505e50c4618682cf06ee0c3c19a8eeb1caa0bcc6f7430f9dc238a405e8e8c85973b4478b8e25017a3a22135c3710c5a4a748f441c98ab615c416581c918fe156c2b882cb0612072682e833306de01740308d851aca1e54399872d07561d34254836f039208845f48d5301f2360401e840d04d63b342af8f2c8613017c66a42cb8ae2417418f93af1a06008c1bd82cb1b6635f46b58d4103520cd425489f885970dec02d82cb1d623c6c08384a9066a094212dc1a90486096a181c16106010bee11d8255141e3ab2059c243004a02ca179ca0f04763b4205ccd6b1a8200946b58d7d1ab202e46a042ed80aa31fa16fc383081a05d216ece0319ae0f0402042d9941e350a03bc0771aa5030e6a28d6f0186357216bc06117a50b560308d7e821f38947448a6b1f55024e06587bf021e448409780928477009411d414b82961ea2169ce6904760952168c05f17a50b3e7068ebb004a3d2c75d8e0d0cb639ca166c04b00b62f4a15cc37b05710b2e64b805b1bfd0b1e8029010858b041465542bf805206a41d4903703da164c3078eea857b041c0808de085733a1c8c38e2280d701ac087917885430e1c1508174847b08f40aa42b580da01ac20c42a1875200ec90c90f30d56081c07391830266126c00e83bf00e50a7e0808d5c853b0ccc19b8f5a8533032c90e419d833a16da14bc3d3023643aa148cc83169e4472147cb4518fe2d2488e428b9672447463b428999162d7488e4281863e0a02143c0fd18e50a161b7837119d10a0619b812684fb31e48c18cea84c7044c131427ba0c203e411e42778d8e344213ac0551add09c608d823d13dd09ae6c181bb1b11059e0b3801c84cf048c8764265881a44e2131ce71091a04c490780b1232e11ca130c2151b95097e088914482d714b40b5425d8e020d2a12cc531087a05d20c2c4d30309095e269819084ab3ccc8248eb48477019c153816104761aa41a69290849712740ee8d4a848301546e4423b81fa019c0b082a70d4a1b6c81e423983ba3a8a118c0cb274643fa0cec3a5033908a69938e7c844f3da49988eee81470414051421fa32e4b5a0cec4110a6e067210ac0831ecd084e02a8d6c8423090c12f420d8522092a0f9cd5119c239420ebc1d7054e39a20f3c0271be50796809921883bf0ce48ac41918056064200ac01513cd073e00a913a838700541f2419f802a067a0bac01502e901be00a806e8377005469841b7802a1d0a0dac01525f106ce00a86148363005437741af802a47620d6c0152039069600a83de833b00541b64177802a05da00ec0150039065e296932d220205aa0cac1a725d5064e0f68be6832307e42978394830b07c4297832482db041c0b6417da5162e620b6c4a904a105ae1b98ffc815714b4055414ba0ce26420a4d339005d04760f781b4822b0f2421840ff87fa002c60d40f58c420ac2078c3fb08fa10ca06ac00b264d02f601280bc818700a405ec24302d902ee01488788173090c059c0fd02d902ae9858172814f0fec23e8234814714bc1fe82a70dc20d2a04ec63106e6150c6d28bb6812b042c1e489ec811f01546c8408581fe021203fc05f18fd01f600a82f10ddd01ee00f91c280f301746bd40599d1638da028c33319e900d61fd93988037473c82381de80330b7c22f86d4802b005400c80350bba1a4c018401980fe01ec02c8051036e01e404a8019093e19d40558938803301fc03c805906a600d400a807d08861aac06e801b00321a148ff83d714f6277c2ec8345013a023c41e88a910160354471408f802a0f5c01a91ff0d0a01fc02c8051011e025603f8079012a00d203ec07f00f20164028803500fa24e405580958baa028c803809480fb01fc03c807b00b201440db867500fa127c053893e80fb01ec144807f00f2037402c8015006a184c34291ff07ae29ec8fc90ab00fa13c42498453017201fc02c8051011f0c3c15c808f009e4aaa047c07f00b20f2c028407d811e069c03e807f00f2016401a86132156037453d801523f21a1413b849300fe01ec1448453016602e648e891f213620f2059c05900a20c3c29d408f80fe01e4019407d806a0c4c18785650d82084203cc01500b200d4187833d2552053c286852309e201ec0db80b300f202e42ec807d0b8e02ec33a881f056a23dc1b5808e817721cc4ba821f032a067205cc01500b20c3c19e92a9029e1434291895900f606dc17c80b90cea25bc4398975032a1f0a05cc2a1103d01e601a830f002a0cf429180dd14f6130c2ec850d003647fc0d285ed06a64aa40a786ab00f2401417684e914e502ce00a8059006a)) (q (ReplayFast.packedGroup 6 0x174086829e827b41745df803f04d60a3c17d8cab18fa334c09e89d685f7008c978428f977e3a4c7d987591a1d09ae17982d5190209ac1c8828e85ab017416a42f39e5a017c0308c8a854329b40a2d115216a284a034c03f01963084298857505a215cc06e806920aa43fc0e29339060e4a1c821814502b604d41504145828a0f3c24942df88224dd2035c3a10aca01aa16ec8751dea2c8c3388b0685a30e8498c81d0858b03741d0915f00ae159c94d42bf832a340a142c2851e3607bc68442a18a662734067428597a6017c0308c8484b34c3c88e40cf819e2aa457a40cf819e0b0415d8ada819f2b2c15b8ace818f2af456382bb157501a606381b9038a314403485a6818f4d1c0c5801702c6025c0679192816b27744ea89db056e274a034c06907d6031c96c80b4840f081c682810b192d081e08681071c49079662282c51a0907361ba82848393271445989b48327390c651810b1a4505d653b8aa705822a2a0b8cf2d09063c8a087c13b0cbe11ca081c10b02d903c61b880f081c3459c8c640c3854e078482a8a4280d711b4197403f817201ac06180e121ce0a842b88ecf0752471c90c820700aa0794198803f1e923e7c2118fa2807f00fc1fa80551d622f8c5d18161034e0722070c10301c205c4035410381863b3c07084dd018601ac0ba8193177e073426e83a9171a43b40918fa32306040c08782591dd5040e0d481030d7e0cc49754103895215046f0810302c2491a0e6c3a91a12341415f84a9171a43b41988cab02461afc25e8c96832701ac0618ce500420ea45c690371ce62f040c9417580aa3c52070c0c3017233cc0708571018602e4762806b02c20e0c0ba83f905be3a047be80551e0e0ea487681231e7e0dec8ee87bb06621afc70c40e1818602e4762806b19e600847bc837f07522e3481b81931d01030e03580e1018505c601d84dd07520732061c0c300d605c40308cc0839b43b4179903682e3015475940c380d6038417d806106020bec03581cd05a2137402a83a9007643b481b82f31e4e015416b802106ea12a499f80c30e621ccc37383ab02e20b72179cbd705860bca16ec05505ba23ac0d390fe82e300841ba81030081030e1ba933f0e621b9c254802100aa05c406181a721fe3772180c2fb05a201ac030802106ea01541d490370326398217dc1cd00d6339c26e82fb220a0c8468a42fb80aa3352179d22f24260cba0e6c2d10a72003c03580b905e60dbc17d8061075243b4091918300aa3c347318bdf14d607346fe42fb817201ac179836f00aa33442b88cfb16ee3baa179c05519c6018477c42d1971a01aa043c243010d0a6619c8eea834702e403c406b80d60e1c35580f90f06439c76981dd053213742b981a31d9e3c5474380bd1c45068e16881a31d650b4616882f30762017c16ccd5b1b7e0ce416c42f380520dbc7768f2d05ae0c6439786cb205610dc734903b1c050b5e19c8f2685a33bf4166c05f1b210b2602f8d92853302e47bb806b03ba02e4784805f1b41094602d8d6a80d701ac2ba92c51a0507be02d8db2832b016c6d7406b83de065403589f309ba09442ba923f20ba0ce40308d650626354a128cc7f03df15d416840a782120b5a035c0a7032a01ac02e81ef06ea13746df8299067235bc6ae84a90202094214cc10d09ba36fc19c80c11ad9096619886be80d7065405381ef00ba0b5426e8dbf1b7601ac19c92ed060634e20f7c0a700ba3642053c0a7061231fa053cce7032a137414280a7050a07bc35f90ff0662069c6328cc083df07bc7708cc3194a323c19c8a0e814f01ac0f78ee11986323c19c810b014d07be68a8c9906722e5a035c0cb222e01aa0cac0b900f202e40ca84f104b20b220cac0b903de3b146798f7d1e7e0dec25481610602386414c853b032907be05c82cd017207ba166cce319f632f41b78339095205844839021034e090c14c8c94859333cc6378f3e84b313c467a8c6f14a107be02e8da080f301e48878f0680f301e463d805f19a101e6030807883933ac478d8f1707a23bea09ec1ef027902e605c904903920b241d48b8d036a447481b8bfd175e2d040f68258859307246d782f30172412416482cc85e702e482481c91a050b5e23f83fb02d904f6153813c839302e48248539001e072402583a900aa2e3488e903703da0a3c030837517b60bcc5d342cb8fb2157a0e4c1c9059202e482482d68293046c065840d251a165c0a441c9859602e482481c8859702e48248bd3059302e42b8831f2355072602f828e82db0f240138234827b0414164915b0e31047e7398f4d027a3832061c36f1cda05b465340b98172030c070c38721ce1e0c15040c381720ea481b81ed171a0c442b8831f01c20b2c17d93af057a22e418780c3039202f408f8eba85f733946848cbf05f60afa165cefb19a6399412cc023023f0dec5f340e1862202e41d490ed024608245c690550ae20c7c9d781e1075240dc0f682cb00c20a041918325197632941b7811f004e03f41538cc3136a03841c18b9d04b10c96030828102c20c9431180fd06de4704659432580c2058405e8ca919660dbc8ee43239926327c647832186de3baa165c2cb11720dd41908107064a27d419186bd069a409c899432597ce393a191c3750f763984736833301810c866fd8deb1bba381c199831382020302165ccb919b6) (ReplayFast.packedGroup 6 0x672057ca0b1a1d027e01f83610aea21444529197024a434410e88c70576245204dc03f007a0e0c00a836900e2004c0c5802f101e025e423844e80e300542a7803f098a17f40098575007a27cc038818324ba00e401d834505620aac3fd905510a216b41378f2d05e60fc4411882d1f76117c4444071a5a643fc8b94015807a0e0c29883a1226e00fc0b28ff72236102c20492850ab215cc7dc89f304b24b4c302807102fe0054054802e80e300f44f9803f0a6203d416d857300e1023665680fd193101c62f0843b08720f5405a80cf009301c4024810101fa328a038c071057a340a045cd0f1eaa3eec15c8db88113340c7a48daf05723e82038c48112f501be51d8a390cda28da035c3a107d2103c238806b08dd01a67a5847f1e99012665b81071bd100f601f9049007e05942ba8049098a01a42b9854f0a9a152c01e812114ce4b4c127806f060e0b840e4406f807e1314969824f02ca153401e8a670242152c2a7857301ba0e8489b853100de01c401687c11742070a038c26b02aa04d4249406f807e061c009806e80d300fc024806900e203140c1802e80e301a41d09137007e0124262857502ca14c42b9854f0a96032c12c90ff25a61afc4f490b1207e0c1c0a8856f05c2144c087809e80d300fc0248069030643fa034c03f009213140b280690a9a152c01e80cb00de004404d904305624972034c18121fd00f61d09137007a4c34034406fa31a03d492e406d85c6082a034c03d01c101262ba83a1007e14c40348573226e0124090825925a600f40bd860500da4af42ac807102f2007403780e901c603b4045814d044a0544018856f21d20222045c12107420bd42b3832b066218ec06c407180d200fc02492d300da4af42b9860500e101b62b9803f00d20124969860507b215d41d0913704b204840bd803d0a62063c0c6806d0aa206948c681ad082a039c249813d0062056c112856f01130c9c50e897e80db00fc0c68017031e4b4c06e83a1226e0594298855925a217840f2806d01120c1c5cd82ac81130394044814f02ea43a4299408981ba0e8489b815b092602348a685b705524ce2036c0f7025604bc99c4049807e15d42b9806901d601b404592bd049e02242d0804902f2007404b80a900e609bc057830702a9025e0bc808b049e177c95e92d101121c4c1d09137012e01bc09780f308820554016863b0325012601f808b049e167495e92d101a600bc8b580c90ad2012453382b1036501b601f80eb01a615d42b98069074202e4298818f031a071400b80130cc205141ec816914ce070c2a89059034a29cc112856f00da07dc0168327137626cc4e18983137a0a0c05f41f794e600c40a989c7138619cc4df406d85e601b20e1c1c920aa0b841344169802e15a420a8413092609ac09ec02d0f2e2ab2075c03f0ae601a42ba817b14ce04f4389808b01d605fc0a281f709320a1209ec06902f6299c2a98555007e15cc09e8147828e1ffc4108247211a0aec4014147a31a05dc1df80f500e602d4137822a828b0e848768bb3058904f6034817b14ce154c2aa803f0aea15cc0b4802f0066062c0098f97034a463407a80b505364e1c0a38153027a051413c417b8aa6155406e83a1226e00fc2b9806902ca00f4075918d22ce05ec1ec88df0bc105ee1d09137005e0f647cb828e81b30bcc06c40ed8742159432f938880e300bc019814d0282053c1988070812f025c8cb80f281d700fc298855502fe05ec00a918d005e070c05480ed01d606b496441e581ba0e8489b8165012e087a0d2c3a10aca0694197408b838a0a54017407180d20f640908573074244dc01f828f01d64b448b580f7232e01c429982dd03ca022a075c03d0a62155400a80eb22350a3e01e80dd02ca14c40c785e10aaa459c88d4193832627044dd89c313720c5427f8f7284f30cc404589d9134e14cc193847284d3091c0bb89f6848f20843ff82c1100d06ce4e289b5056e26da06cc9cf1eaa3ecc9768e2e8117392c7b98d2f25da3f8a034c0cb0ae601a41d0808b0aa241f406c81b2811701a401f824701160926017817902fe022400e4247807e01a412382490ae615d4135809304d2124a135c157144a0572134c57301ba05941d08531226e04d41d0913701ba0554046844105be16da0f2ca45154a2a8a0a1c6f71492298a09ac2ab027604d416f82790b6e0fa43f9413d934a28145018a071f3209a44e5409787421594819832e811b0e841f4840f065e159423c406d99ee26d2034c573007e032c04b80690aa6402482189cc80d343fc2b9809700d200fc0658c2100da402482182b1011a04f481f814300e2027e2998aa714ee0aec541408d82a24972036c6bf066243fc2b98661012e03e4034803f019614c42ba82d104b203740b283a10aaa41741428bbf013e3dec09e903f02860b842b78513021e14cc063806d0786023417d81771082210c027829080db14cc04d85e100da25fc5e985b70916181c0ce862d189e2b6458f8985168e2c441e383c505ed06761798fa8827b056c388813b0a66033a04fcc2102a2124c32f809f011a410c0bb82b110a204941798cf6813f026c2f08fe90022067204bc069007e032c61085310aea0b4412c8573131a025c04f8017078606342aa911b07f21afc8218331056a04ec0ab847b027a07941358c8121f6041402f8c7284d7)))) (q (q (q (ReplayFast.packedGroup 6 0x32c954409f813e3ec476880e58ca2039a04fc47f07f6027c0728e2c815f163c008858c81133d2404480af010615f47d440af9a06022405780ed011208640868d8681130afc681819b24de0cf435f80a50111066e0b780830022066c052932b22461cc481381f1254e087c979416f810600440b7408981060044103816f0111066e04180110d7e43fc19e915f0336437a10fd2ed1bdd02be2be80ae80b7094402d8db71b3e36cc05dc335017508662bb8a0a841735746b780b31a890816199928083ef35d46a680b31ac107ae2418fc883cb0a0467a40919f2e024204ec373013a36941a6929d075d077e2408d7f23063c920e7d0cd077507361bc91f31fc90726084862921c2086435d834d16e907161b78e01141e3cac7368a171c9d06ee6ad80851a8500f60dd8f291cce3804294803c83870dbc0e18d571b46283c69f41c3838637246e680bb1add070e0e181c5017635445078d38838b35840428d4c8387357c0428d4883670a740d941bb9c12283c73741b5867236fa0d9cd8d0672369a0d6c48f21ce0444636813121d2056434381ac8317062c7a941ad87b24132077cf771b5e0e5c07741a59c3237846a083970131068e1bb8e23004e3e943188e8707fa283c033843506621d8c0188659225d00de1bb8037010a3a1a01bc33122c600dc7d28ecf251618c41218ad6831f044463684130262063c3c8419d9c460f247a44193891e04c47388113032602c40ac868708e5064e20381311ce246240c7c0b12505043608680230f963e9c35e84771d2e361a0b6c20f0c9a437c0a083b881ff3f740ce8e40814714bc0f880ff2565020677e80d9031e02047008371014639ac0b68e60831f3c147048f3902da3c4a01ace9501663b72004c37100120c34051818d031e00d475e400986e23d040c9830b001106361b8818c833b384471e8df31bc60c2c1b7823e801314bc0f89399224a3b2c729800904d9064e1fe83fb1d0900d601a8e78831f05b45dc8bb5076a396a0c6c0a316fa2e046ef83b51bb502f671c8f8d017a0ccc0b68a0f1d4902f676080bd1cf905b623e83fb066605b2072ce271c1a37bc1cc818c81433c7c78c8eb11cca37fc05080e50dbd061e7d381871f3d063618583772731062e0c18e72830f388c743818380ce4aca0c0c0511a2241ac64c417ba46a32620bac33b26324e520b2cf2500463bb40b2921f0e5a1d341ba8f231e5611f4972416f866230bc29d40819e1a37f478580811cc5000e23e83fb046a000c79041699dfa0fec1c68f27094a14b418b416585ae3bf20a9cefd024a380206cc0d91df90546787833706723be20a3c08b194d0516089840d025a4b5481a805306a245948c44021a1ce339475d802109da05140208e72828b439c67281130ee204b45a68e0d03d6041c4bb8768803714a400d414380be370209fcf431ed20974625413d8a5a04fc1868f43263604f40cb8f64827f0584892939903da48647b4413d83da457c4a640f1871a18c41dd80990f163554815809301e2042c69e413586723f1a095c3fb06160e3429691d108a212941998da6824b08143b2866882430fec1bc830b26fa3e9a08ac1a912d9043e23e8fc881ef31043b080f081df3e7c04c8e8681db016c6d840eb9e02017466c83910672129418590e71e5e0f3475b803f1c0a024c0458e6a807f0f2401f866881bf4e9c374816e808304041538be7008207b435e86b500a6409c801812301bd03a675d80e783e2031a071c3990a5e07c407140e181c23cfc29781f1177a2202070c3a30ca20382072d2df07fe3a22071d38f22210386297846081b30ccc78440d78cce1f54977409f82124384816809e81ab02cc70a40c78a5e031c95340d3848627d47ff816e818f1e742b040c586720b2c03940bf80c201fa05ccbc1177e073467240118ae2004204fc3770229026e02a80d681330df406a408b86fa4c9a042c027010902261bd82fa80e70dbc0ef4071873e0fb2037c1b5223901ae20791a0807f0df440e403d861609fa01dd333161100560e7813e8023004429c80b901de00fc8248015002202e401d803d167a2f7c0308c16809314cc16e403d867a3f1201dc0150022068a00ac03f2356004626e80dd0742005489b803d007618e4320803f02ca16dc20381bb0022468421f806a807700f401f801525a615cc3d5848d007e15d40dd803900760d84183884d0339005606e83a1226e00fc01e838302ca14c400a80490c8218e47fb85b70022004c2a58553031a4214062811b013101262b9803f074244dc12c803d21ce00542ba89f3070614c40248bd7049a42349698307270e0b9c2b7806f02a60544017889502fe26340a3808900c2017c1438f1c80df4b4c18382e505ce0e8489b825921ce11340a68031064e21044bf4049802a0e8489b803f007a0e0c0b28531081610247dc92850ab21c0c0248153087249540174049807e00f44f9801502ca0e8489b8fb90816102494287030aea4b4c183826f00e20fc419482e5270e480c30d825921ce112c0ab85df07aa00b402482f301150126150804900de050c063804f0436316c14540718812046c0a6843b00e609242f04015874244dc01e80710c8200fc0b286390b6e005400980110a96154c0c6818905260a5c95e409987a60262038c573002a00e401d8575007e00f41c1853100e2156404d817f013e) (ReplayFast.packedGroup 6 0x4adc0048e77003a37dc0598e10803b003401b9183006a00247b1838d00364adc73b83ff03fa04f410a4009806a006c01b92b70072003406e83710012412493792d31eba011402191810b12162c9549007038e3d04064929f0a2e147c1868229009200740d8819f00fa057c5d983510d56053c351862525fa3fea024c0a924cd010e04c8baa801300d400d8037256e460c006804300220e1c6fb8f6d0d5603e404f80091cfa03547604043806a006c01b92b7230600347ae80490b124c6c0738f6d06e2078c7a08043061a03e400482288093460c01c80dd04120ea402b9161243204cc2b38c031f8a388419e832f12ee03441f84035803600dc95b9183001a020c24e8011070e37dc35580f9013e012401a80fe80934adc8c18727001202f201bc01b001a01a40088ed300be00dc6c98d9b1aaa0dc41c780a2806f003400d80691da641241c3878300be082c006801b006e01a40088ed3070e1e0c355804700be154c16c833b234a4aa42be850f0a4205340a7832b065a0e7c23480491b8901a605f8d91003600dc01c80690676138c8d292a9037a143c064832b065a0e7c8ed897701a316c40b34069817e36ec03480370b120e8489b801b001a02fc0578dc1036a037c05ac03901ba032c08c90ff012600b402181af046205fc17f904302aa0abc6ad8105016901a600d800d017e06d40fe8c6901c201a406b80d081c3374c7758d7280d335c40da852d2696449c69c4037806e0b34006403780d2006c006803700220e1c76990490afa1e0c070805f0415038602f80e1066607dc0c692811aee02cc6b140e19b56355c0c18d3e806f00341d88069006e071c05f92ab21fe370406fcd43012b0254334403780d2006c00680bf01ce4aac01b8d69266236a201bc38b006e37041b786690e5a1d341d784831882037c0dd81ad1b79037e9d28d76817f017c0064069801a01a416480690036003405f80112092017c6c68d971ace366c1c5841c817f01a4057800d1eba162405f804500be03c46ca809921a6355205fc00d00d24ebc5348f5d06e2017c6cb8d711ace009408a4069803600340348f9301be00441c38ed320921e0c05f40dfa75e00340348f9301a2017c06bc02704c248246e440d180be3512034c01b001a01a400883871da641243c180bf00be06ca05fc05f038501a6057800d0b124ebc29d804501a202fc869806881a319a4398805f0d6211dc8d88dc0817f0c2c02f8d4b011634da034c05f06de351c0958d4a806f0ccc02f8d4b274a34e200dc01b006e339a00dc00d00360184688401b8036020c00891830172003406e803718d601a40ba816f24ae01b61d18bb322be1b6487f40698036460c0418011001a00dc63580b900d2039c2be806d030234a464e820519f101b667f8d270b523282034c01b2306020c008800d006e31ac05c8b77067a1afc92b403780c2003200dc0bf001b01a4006806d256e037400d92a901a2035c5fe8f4b1c1a46040c5401b80d2003403692b701ae3d2c706801b002200da00dcf4f17fa16247a8806f00363aea06bc069001a01b495b80830022061a04fc16d22bd01b66fb811901ce3384021858917fa01bc0f1400d80d2003400883871da61e0c0c340379e96062c706400d801a3d22016c6972545006e12181a9094e037a006cf9f001a006c335864905f218b401681c721fe02941ec8b0514c22a3c10d806d158900b600d862d05f219ac324800d00d2039c05283d9160a00b476b8e2b0486083456b402d9c464134088814d006d006e7d4801b005a3e7a00cc71d003100b67d2800d0aee01a42718045041e00b4247818f01dd02563988477077500b60e384e30aee00b41ec80a50c62027c06b851701c6044463680e106aa0252071cfa703f60692070c6a10d32068410d8ac4812b025434b82eb02ba04e493340d7a216038a04fc37706160e6c1fd89c8805b024c077401b803636e47e1811d1db5006e006857701ce029400d8069001a00b419d91a50a1e4d041954095958a0874582402d80d200342bb80451f4a0ddc1858631005a123c0c78e8707fa4c247d3402d805a04841cd401b9f5e3ec400d8ed0805b4e94767400d80d202bc2c4809f01c23e7c1ec80a5012a035c016800d0c623e92016d1290345003606e800d0d560d541d091370072434c94680ed005a04340db9095025e03cc0ac82e90d2e2b1410d8a60821b1fcc4bb888e81db1aac1aa928d005e06e499c9095069100361d0913705461f040188033001a401206bc0f90222068a006c0390d56010c1aa8177001a25da04ac53b067a442c0718e2b01ae044404a40e38c622c3495e869915a22bfc159821d15ba459455f40e180d2027c2c480af007203743c1811901261afc1a8835700860cc40e882312086414c87f82b1035e05fc17f80b501c204147d78db109ca3eb2070ce8f1ab2139474640d786ee2aac71580851d1d027e0348c69014a0f6426481e31f6e2a6a044cd6b1dc23b5c20f84e480d302e4044809f1e963394071918300d23d341fd80d7002203847a940d78cd602bc0738e0d01ae3d42071c09f1b1d035e0ce81c8813f022433580af01720c2c15f80832306004404f8d051a0e34341fd80e2813f039c33591830022035c06e8175092614cc1ec80a51626027c803851f161e19b454c85531621027e3a0809f1f560e6c9768e2681cf)) (q (ReplayFast.packedGroup 6 0x380201ac00919aa0054008800d000a460c004833d0d7e38040a880af02ca0e0c31f849100464b9c0dc809b06ba04da011c107230600d41b780231d6500d679b80c11d6d008e0839189018204dc736835d04ce29aa00ece071bd60c4c6ee4015800a338400a4005800a00560048efc800b0014004801521ce003400e857d070e3b4c8248f2d02e21aac3c180472132008c19d91a5255205f42878521029e053419582dd019e0e7c4aa40239dda0dbc06c802318ae08da011c38b2479007600a90e7000a002406e801d09c6137419d91a500621afc759858b02fa06f4287851901923bb41ec832d0be2476c84a85a10b5a3ca432584ad15aa2c541608b02803b0024006801521ce001427880d9003a162c33580e71dda0f640118eb3038e083c01a8d811e6a3ccc701852903f2009c55f8a4b21f2147c2558709158500d60048f29001235fc00e858b001219ac00a90e7000a00340738eed07b203640118eb3038e18c4278820f006a143428b851f00821a5c1c881531e4a063c01e404194c22c5c58a8b190956033201ac66b161a296c55f86990c2e2bfa011c0231e6a4d947994023a74a3ca200ec009001a036400a90e7000a13c42ad85771e5a192400e80231dda0f6458689590a1a147c2918b15162e2c64530828d0295008e0738004803b18ac3168f32800b002477e801d001200148738cd4800b00140088539001a0dbc1858009002a00d41c38ed320921e0c03b81c51e6a3cc412a82cf009a43d200ac00917a50016006801d015e002400290e71672336c66e8023002a324401bc027005b14b43cd401589220374065811b0292418487f802d02ae0bfc1268a9f267200540bc92d88047439c66e8cdb079a32e2002c0091e52008c00680091e4e00dc296879b205e001401387851c0640c404981d6806f0024057800d0b1200dc01a80231e4e129401f8041074205a489b8e0101ba1e0c05a90ff06aa03ac54f87b2808300249d78e00804700247948009001a00d40118041079a3ad2021c243067a05f456940418012003401a93a51d6500de004800d0616007463b8cdb19ba335c1c88339094a00fc64893a51972024c0a3403580120b5a011cee11e764e94798401d85aa003678a80098012003400e8021a1ce339a00ec0611e920036006800921ce0074011918301060044010836f006a401c2be833100d100d6004802301060e0c008800d24de037405792e7092218fc0dc833d26a21afc04d835d1d9a111c0a6814123ea413c351819900a5008e00e80090042439c03f4021808a00760308009003a020c1c1800d0042450c0e384c100460dec0208e87081a044c7f3812d169a014c9339165012d0086004800d003a020c1c1801124de02bc97384910c7e06e404d835d02de04da006c00921ce03740068021006e339465d803522be05d41d181ed19da4b545d981a9032e32a40618f5d00221b6201bc021001a002487380372306457c1d1864d03da4b5409181e100c23aec1298e73023e040408d87f6806f00dc010c00d0012439c02180210092493c87380430092015c037833b0c3e017c644852f03e246dc9538405190e1be4268857d0f260cac6459111073e320a02fc04321ce017c024406fa49e0dbc02f82991909015e00884dd249e017c64283cd190d012665f8c7d02c2047468580111a1a0e7488684050df6134437290171a120cec2be832b073e015a021c0dd2306020c8af8175074619340088383256202bc19f84910c7e0cbc1f882c3076e111a010c061001a002406e8195010605d41d1864d00220e0c057833f092218fc0b7832f058604da006c00921ce010c67380610012439c0218d8f2306003479f8f4d07260084008857d1ea63d5432880e88043003400490e70086363c0738e0d23063d344fd80210b160ea45c690ed183a39ca021c00d0012439c02180492306020c008857d0e82015c1b7805100d3346c68c852f03e2344c02dd11124ee157a02bccbf1a0e34340728d0e8093010c00490e70092015c00890e70c3e0dbc185805f18f62cac63a8b2f19120ccc01492a7080a07c41da93990df6135489e80b30e5a12bc3ab921e80af015c63d8cbd023a33f202bc33300be361c9988c748093010c022c01b0011010e006801d00c2020c008857d01ce3b3c0b091830e82011402480431f4101261bd807b1c59011635e902720363e9a021c1f1018e19447d4401d80c20652006c009015e1244873800d003a339465d8ce319da0c341c5841d1b1e017c677814504fa004465489fb1eba3b549d4401d801a00248738d8f00c2460c0578f3f1e9e008475d8f4d072610740088f52801b0024057849121ce010c5bb800d2306020c00883830c7e1d046819189008a007419180cb26a1011665e8ccb030a3b8200ec36f04b602cc659400d801a007402f8011190a321c1e68c74801b2ddc63e8cbf19e63424998800d1a16004468640438012439c0f080af0922010c04183830c7e462419e853b0d7e05f454b813714ea03d415d8a8080870184011837b00b600446da8089266604540f74021801212446708f5d230600847a64037801200d68738d8e803b0dbc02f807918ea321405d8c888037439c681400d83ea02ec01584d306820e52004c00d003600dc8c192b7006a00246038e771ec60ffc00e8ebf209249bc03781fd027d007601a801b006e) (ReplayFast.packedGroup 6 0x4a48a840319dc200c435f8331266100c67708031001a38d2018d0e7026a4cc2006c3c90216003200ec02f21ce00c48a2825f1f8203e419c838d06160dcc00e803726de378a018c039005e439c01d8339071a38c423e80311be100ee19c8125079a3b72017d0e706e600bc7ed803b04be3f048058ea11c8a0cc4042403ba1ce3f6c318837326663b8499880ab06621afc722402f805e45140ec81c11fda053429691b104661e6c3c281ed26a500be252833921ce00bc01cd0ff045a3ef2017c02f1bea4e9471e402f807e4cc477440278012345400c9105005e12940e0837321fe3264013831b26461cc2018c37326b500be0308018805b085c00440198002339c00490e70032451480580f906623d647ab801d8c6203da00ccf591eae073c3a5803b18810006004802d000200563d2835103b245140e0803904be3f047f6802f029e4392000c02d0002007400c8015085e00c49988631131615e4082806908490056217803100aa00f400a81f2807b0e4402b403182621cfc05890ae8033010c000c01d005a000400c86bf008a0cf200cd33300320cc419c80311c6a3b8405b810b010d006699993a5007e37c2000c02d003a00640008045007900be1aa9117005e03240a7814d028208cc8748471174201f2022c39f226e0374022403d826a4ccc296933103ce43e200ec02d0032007401e8f57228a03e42c1900b06620134318809c809b120c7b0403d8f4a0d440ec9145038203747e0900b067a44dc7f6814f029a0504010914f04660bc4874401d807a0134318804f202a0cc400e809d1c1e04144858e74809f120c2c18f60809b00f4021c42f0003085c000403b86621afc01d403d805a010c06e803d073e44dc022803b86e63af401d8e0f0c6202aa01ec4c900aa0cf435f817d009a00f491c8f5a807b013c1b983af0e96433400e8e13007a37b2027c38b07223632026c3ad1d7a00ec0318e0e808700b406e8019180e16447b28043008b032c08c88bd0479010e75f80451c2100b667380dd003200b41d2804309ba44dc026805f0082441c10182fd0276197c03683d90af619243188091158a2c145198b1b1632013c33a828880bf0064673802d0086137402681e90af6332426486490c622aba026cd1f0a5a0f343cd8cc3004e441c64d4043805a15e419e900b067a339c02881e919924092016cce700aa006430f802d009a23e488391050086347c01b8c9a809b34449aa8331220a435468c8cc10c62326429484ad039900b602a861f19ce01440168043808601d404c804c8087025464c402d80323442012c27300e2133c8ab81888033002400c839f226e00943d5802d008303740e081ff229d00b6012801909ba439c0308ce6804b002400c839f226e037424690e7004a0cec0e588f90656138416382fd027643dc1788fd0804b002400c839f226e09c424690e72306339c012813114420102012c025193e32846388c8d0a52431415381f90f0a40c40ea4025804e00b468a402182c6209c6eb92888033002400c8579004100660048021091a439c8c18407004a098c00c8271023616947f890e2803334646738c9900a20dcc00c874518fe32b43c281f9011a456a00cc3731a02322c5ab8b5b003232da012c5830011008600491ab0012085c20d8001801200040108edd004a15e40048f651f264304315857b1fc5009601083cd094e0dcc7a1830d071605ac0b087850f1240c48e686e524360fe40b982a5054e38446298e76804300248738021004a15e41b98b2919da049c02f402189e2132401283cd001213c48738025094e101c1d2848d21c609c46718c93066e010a000c00100423b747ab804926ca089a024c3331f0900860128021009240540044049a1ce33b409393651a59008601283310042439c9b28d18804b439c660400189e24ebc27884c9230600241b98001004a129c0248a9502fa48e4031c24315a501267088e411a8a0d1c70e40259d7e3bbc13a8ec900fe37ca000c4f10992460c004837321ce02049298a9524722a4c04189230b0a08b41178223004a19ac0c98a5d16022b0403c81ab1326000439180670d86018c015804880f3338c30580788107324c65080290c15020665d8ccb18ea32f4647807f804e49448a5831c80f74c4c37f855e80f336ac02e8cfe8033064426a81f900ce14a4186838f01fa0d3c153915b0802100c0ea87850df61bf437c901f1ff61ce436e87930b8648ac06d801921f901de8868b4302e501be0878fce80db32641e48d1080b714bc0fc805a80d314a41b7830b07fa4d9c3c2875f262a14f2030cd15079a330202fd3212051015e04c8e5680a7044486d404d9932242c6564049804a129c41c404782261234098920f11424b1c0ac404582d61ba40b940418262419201ec6310a7d00d61b892e480471e14319401d8c62042c04e40159ad20e2c04c400b87fa14bc100902700161c52006c63106ee12b48e7800d0e620d343cf400d86ee489c8e740098012001677e8015002214e400291830012003487383871da641246fb86ab01f2027c050836f26a23bb404080d9016e09541088e02801b002466a8005002a004401a80dd02ea02bc036918302de0e8c96a926f001200340b2801d070618fc2488022806b0034004803519aa002400a857d1e5a001407391831f2a0dbc02580d903be0ebc3a586b700f6))) (q (q (ReplayFast.packedGroup 5 0xe02e80030002412400c805d0012000c0078023000241242bf91050382106c2c090ff04ee05ec01a400f8012000c0009049002a008c688800f0002000c824802709c644141b78d1b00b6344a007c0030382138c000801103b60e7c89b80251fda00040ed81c10a72003c88392d322e6008400b8013200a0bf409d823300fa44d2013c5810001008e00180012092339a00ac003000200240e0913e800701740018001001215fc000800903ba004400a8cef1996349c696836f005203140138d34802b00541b78001001207741c891050046009c68d86510abe1d4429781f92531009e00085810011008e000800903ba344a001c02300060e44000800903ba009c00a910501720e7c89b8539001e00bc01880cb21fe22f41e787bd05fa056c23d83af0e961cac77340318052000400481dd01720e4403683190e5a1d341d7858104ed009e000800903ba0e7c89b801104e23464000800903ba0e0c0238027220a0dbc0178031142e327a018c0010012077468a84a900ed00be0008fd70011009e1c88001002233bc65d8ced1926234c654862303f2074c0b0824300ee456c27b83808007008c001401980320002011c0090afe000200cc0111a31005600482d30001000e000801100120774001836f198233d468a83471a31000e000800903ba07940088cef19c6095c67640018002006467081430002000c02e824480070024011802f20160cc47e0825f0f4a0e148a280f900320dbc0008059002a01bc01380310496379c0018e468063021408183fb047100be0008d168047002400c836f0002009c1228d171dc60e44014802300620ebc017874b1c6e1cac03984a31fa900c600c800106723e2c2178fd4805f0dbc884402388360064000847b00de07ac1d68fd9060a014c74c8a0f004638da013c0011a2e439c7e4402381960e2200ccf5d0003000400c801d800e002200cc019011e002200cc05d00030024013801d00461e941c2914503b2006421781cb0002160c2499143028202b40a682330af21f5450e40278002006400e80230f4a0e140ec85830a6619242498fdf154d008e000801d0032008c013842f21ce00bc7638031085e072c00690ff1c3500c62178049266100be1999331039600bc2d490ff1be100be8738edc804f008c217839b26623b7a011c0230af23d7a011cf59085e439c7a0852906e63d5c49d8022803b00240008d130032007467384e300a21cdc1b9807a803b00646738cc1003a346426e8051266100769b2842f00a100660008019004e00241b990e7005e0e3400e8031228a097c7e0900b01f20cc418580371c7e022c6f24037861604941208e9f0a5a) (ReplayFast.packedGroup 4 0x1e0c873801b06aa004c31884ad0042151401c82a518a500861538544801b00440178009001a001c01a400d8012008401580350052003400d402b808215e48d5402180520c2c02080430036003c0108117005600ea020c041005e137401a801b00523edc00483790af602ac3158024801b003400940418012010401a8007005d0106020800e808742fc0074041874244dc0ec81c11f96010201fc1db22e500f61bd89f5252e1af2001c003002500ee11d803880030004052403980023a1a01bc001185500d60008fa4806300047d0402f80023d22014c0011c45009e0008fa6804b00047d4402380023e8a010c0011eed006e0008ece802b00046d7401380023e7a007c0011a05000e00d80018032003c000800309e21ae400440018032002400a8000800700640098003000200446e1401980aa002200ac1dd0031004e0048013002a00040018055036a00840e090ff0b0236ec6a192811b89008600081dd000601540da90c306de0c2c1c78c7f042636ec99f87290e5a1d34972852f0842030200cc00318fd005602a80030002077463f8015038243fc0ed911722e6005c0af826523aa356a00ac00103ba000c02a81b521860dbc00a821316da4cfc399872d07561d34972847b13ea088413d8d42802b00040ee800305d9004e02a800f9b22)) (q (ReplayFast.packedGroup 3 0xe7404c800904be00e2000c005005e012c0048dd503f2002400080290046001c883801a800f0e748868b4306f643d447284fd03a50006000802e800b003401340018012001400081a703960704011801500350006000803d0035000601b8007006a03741bd801f00ea076c2c0802500023fb40fc8013002e058c80282fd04660bbc9168be70071004e969803e800300cc009810900ea00041ec81db0afe00dc00f8331067a029c33480310e5e3fb436580b7037e019407d84c500d600e429a854d1d5500561bd84a901a5001600280268023006400a400d805e001600280110069001600e802d001a0de400780051f82) (q (ReplayFast.packedGroup 1 0xa002c001001e00141ce8009001a00bc1bb8007231604440058038800f001c01a400d800e006c8248034800f18c40178007000a22bc00d4007800a) (ReplayFast.packedGroup 0 0x880050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28992 : (runProg 6 (evenMask 217) (s28992,get4 s28992 0) p28992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h30 h44 h66 h67 h68 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1182,Z5172,Z1182,Z1182⟩,⟨(R u37 Z2294 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3101 u108 108),(R (R Z7231 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z481,(R Z4326 u22 22),Z481,Z481⟩,⟨(R u27 Z1397 27),(R Z5444 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2443,Z6895,Z2443,Z2443⟩,⟨Z3291,(R Z7362 u104 104),Z3291,Z3291⟩⟩,⟨⟨(R u30 Z679 30),Z4516,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u80 Z1649 80),Z5711,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2662,Z7008,Z2662,Z2662⟩,⟨Z3525,(R Z7647 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨(R u37 Z1915 37),Z6171,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u120 Z2900 120),Z7112,(R u120 Z2900 120),(R u120 Z2900 120)⟩,⟨Z3792,(R Z7774 u104 104),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,(R Z5216 u22 22),Z1228,Z1228⟩,⟨Z2333,Z6586,Z2333,Z2333⟩,⟨(R u121 Z3150 121),Z7262,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨(R u91 Z1429 91),(R Z5487 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2544,Z6915,Z2544,Z2544⟩,⟨(R u120 Z3310 120),Z7388,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z722 u94 94),Z4564,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1773,Z5845,Z1773,Z1773⟩,⟨(R u120 Z2691 120),Z7025,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3616,(R Z7666 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u91 Z977 91),Z5074,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1996 101),Z6238,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2933 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3833,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4222,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,⟨Z1307,Z5312,Z1307,Z1307⟩,⟨Z2368,(R (R Z6632 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3201,Z7281,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4420,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u30 Z1513 30),Z5545,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2580,(R (R Z6952 u44 44) u108 108),Z2580,Z2580⟩,⟨Z3382,(R Z7529 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z804 80),Z4622,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u37 Z1876 37),(R Z6072 u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R (R Z2776 u22 22) u56 56),(R Z7045 u104 104),(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩,⟨Z3665,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u68 Z1027 68),(R Z5096 u22 22),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2112,Z6284,Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3875,(R Z7815 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4272,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1380 91),Z5388,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z6670,Z2406,Z2406⟩,⟨Z3258,(R Z7333 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z643 u5 5),Z4472,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1580 91),Z5674,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z6981,Z2630,Z2630⟩,⟨Z3449,(R (R Z7548 u44 44) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4674,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1897 101),Z6114,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2830 u56 56),Z7066,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3743,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3743,Z3743⟩⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z5131,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2181,(R Z6462 u104 104),Z2181,Z2181⟩,⟨Z2998,(R Z7180 u104 104),Z2998,Z2998⟩,⟨Z4088,Z7837,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4148,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1194,Z5178,Z1194,Z1194⟩,⟨(R u101 Z2307 101),(R Z6550 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3106 57),Z7236,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z488,(R Z4338 u22 22),Z488,Z488⟩,⟨(R u27 Z1401 27),(R Z5452 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6899,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨(R u120 Z3295 120),(R Z7371 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z689,Z4528,Z689,Z689⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨(R u120 Z2674 120),(R Z7012 u104 104),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3569,(R (R Z7653 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z932 u66 66),(R Z5058 u22 22),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1958,(R Z6194 u98 98),Z1958,Z1958⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7116,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,⟨Z3813,(R (R Z7778 u44 44) u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 Z1236 120),Z5250,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2342,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2342,Z2342⟩,⟨Z3172,(R Z7268 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z541 91),Z4384,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1489,(R Z5493 u22 22),Z1489,Z1489⟩,⟨Z2557,(R Z6922 u98 98),Z2557,Z2557⟩,⟨Z3325,Z7394,Z3325,Z3325⟩⟩,⟨⟨Z739,Z4580,Z739,Z739⟩,⟨(R Z1813 u67 67),Z5860,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u37 Z2703 37),Z7030,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3632,(R (R Z7670 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z1002,Z5083,Z1002,Z1002⟩,⟨(R u101 Z2000 101),(R Z6254 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2938 121),Z7142,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3841,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4232,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1353,(R Z5322 u22 22),Z1353,Z1353⟩,⟨Z2377,(R (R Z6641 u44 44) u108 108),Z2377,Z2377⟩,⟨(R Z3208 u94 94),Z7286,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u80 (R u68 Z596 68) 80),Z4428,(R u80 (R u68 Z596 68) 80),(R u80 (R u68 Z596 68) 80)⟩,⟨(R u30 (R Z1524 u22 22) 30),Z5589,(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R Z2590 u98 98),Z6956,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3415,Z7533,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z810 80),Z4640,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u37 Z1882 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2781 120),Z7049,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3689,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u68 Z1032 68),Z5106,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2135,(R Z6370 u104 104),Z2135,Z2135⟩,⟨(R u57 Z2955 57),Z7159,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z3885,(R (R Z7820 u44 44) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4288,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1384 91),Z5415,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2420,Z6680,Z2420,Z2420⟩,⟨Z3263,Z7337,Z3263,Z3263⟩⟩,⟨⟨Z650,Z4484,Z650,Z650⟩,⟨(R u91 Z1590 91),Z5679,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R Z6995 u98 98),Z2642,Z2642⟩,⟨Z3496,Z7552,Z3496,Z3496⟩⟩,⟨⟨Z883,Z4686,Z883,Z883⟩,⟨(R u101 Z1902 101),(R Z6138 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2840 120),Z7086,(R u120 Z2840 120),(R u120 Z2840 120)⟩,⟨Z3756,(R Z7757 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z5137,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2207,(R (R Z6468 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7187,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z4112,Z7846,Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1198 u85 85),Z5184,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2316 101),(R Z6562 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3118 57),(R Z7251 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z498,(R Z4348 u22 22),Z498,Z498⟩,⟨(R u91 Z1421 91),(R Z5463 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u80 Z2477 80),Z6905,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u120 Z3301 120),(R Z7375 u104 104),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u80 Z699 80),Z4542,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5800,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,(R (R Z7016 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3575,Z7657,Z3575,Z3575⟩⟩,⟨⟨Z936,Z5065,Z936,Z936⟩,⟨(R u37 Z1962 37),(R (R Z6208 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2916 57),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3818,Z7782,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4200,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u120 Z1245 120),Z5257,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2351,(R Z6614 u104 104),Z2351,Z2351⟩,⟨(R u30 Z3178 30),(R (R Z7272 u44 44) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u91 Z554 91),Z4396,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5498 u22 22),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2562,Z6927,Z2562,Z2562⟩,⟨Z3339,(R Z7504 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z754 80),Z4594,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1818,Z6034,Z1818,Z1818⟩,⟨(R u101 Z2729 101),Z7034,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3639,Z7674,Z3639,Z3639⟩⟩,⟨⟨(R Z1013 u4 4),(R Z5088 u22 22),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨Z2064,(R (R Z6268 u44 44) u108 108),Z2064,Z2064⟩,⟨(R u121 Z2942 121),(R Z7146 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3860,(R Z7806 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4246,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1357,Z5361,Z1357,Z1357⟩,⟨Z2381,(R (R Z6652 u44 44) u108 108),Z2381,Z2381⟩,⟨Z3219,(R Z7310 u98 98),Z3219,Z3219⟩⟩,⟨⟨(R u80 (R u68 Z608 68) 80),Z4444,(R u80 (R u68 Z608 68) 80),(R u80 (R u68 Z608 68) 80)⟩,⟨(R u27 Z1559 27),Z5608,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,Z6973,Z2594,Z2594⟩,⟨Z3434,(R Z7540 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z819 80),Z4652,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u101 Z1889 101),Z6086,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2793 120),Z7054,(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3694,(R (R Z7745 u98 98) u104 104),Z3694,Z3694⟩⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5113,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2143 u44 44),Z6384,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2975 121),Z7163,(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨Z4056,(R (R Z7825 u44 44) u108 108),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4308,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),(R Z5431 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2430,Z6884,Z2430,Z2430⟩,⟨Z3268,(R Z7353 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z666,Z4492,Z666,Z666⟩,⟨(R u91 Z1597 91),Z5688,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R Z7000 u98 98),Z2647,Z2647⟩,⟨Z3512,Z7556,Z3512,Z3512⟩⟩,⟨⟨(R Z906 u22 22),Z4700,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1907 37),Z6153,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u120 Z2886 120),Z7091,(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3763,(R Z7764 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R u21 Z1152 21),Z5155,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2219 u108 108),Z6482,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7208 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4168,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1206,Z5196,Z1206,Z1206⟩,⟨Z2325,(R (R Z6574 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u121 Z3138 121),(R Z7257 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4362 u22 22),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1425 91),(R Z5474 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2529 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3305 120),(R (R Z7380 u44 44) u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 Z708 80),Z4550,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1734,Z5814,Z1734,Z1734⟩,⟨(R u120 Z2686 120),(R (R Z7020 u44 44) u108 108),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3598,(R Z7662 u104 104),Z3598,Z3598⟩⟩,⟨⟨(R u91 Z964 91),Z5070,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),Z6220,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),(R Z7134 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3823,Z7789,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4210,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5296,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,(R Z6626 u104 104),Z2356,Z2356⟩,⟨Z3192,(R (R Z7276 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z4410,(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨(R u30 Z1506 30),Z5512,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2567,Z6947,Z2567,Z2567⟩,⟨Z3375,Z7509,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z759 80),Z4612,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1830,Z6056,Z1830,Z1830⟩,⟨Z2753,Z7039,Z2753,Z2753⟩,⟨Z3645,Z7680,Z3645,Z3645⟩⟩,⟨⟨(R u68 Z1018 68),(R Z5092 u22 22),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u121 Z2096 121),Z6275,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,(R Z7151 u104 104),Z2946,Z2946⟩,⟨Z3864,(R Z7810 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z4256 u22 22),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1374 27),Z5370,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2389,Z6660,Z2389,Z2389⟩,⟨Z3245,Z7314,Z3245,Z3245⟩⟩,⟨⟨Z634,Z4460,Z634,Z634⟩,⟨(R u27 Z1566 27),Z5636,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,Z6977,Z2616,Z2616⟩,⟨Z3441,(R Z7544 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4666,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u101 Z1893 101),Z6098,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2804,(R Z7060 u104 104),Z2804,Z2804⟩,⟨Z3716,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z1133,Z5120,Z1133,Z1133⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6454 u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7172,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨Z4074,(R (R Z7831 u44 44) u108 108),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z472,(R Z4319 u22 22),Z472,Z472⟩,⟨(R u91 Z1393 91),(R Z5440 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,(R Z6891 u98 98),Z2434,Z2434⟩,⟨Z3276,(R Z7357 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨(R u30 Z1621 30),Z5695,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2655,Z7004,Z2655,Z2655⟩,⟨Z3519,(R Z7643 u98 98),Z3519,Z3519⟩⟩,⟨⟨Z911,Z4724,Z911,Z911⟩,⟨(R u37 Z1911 37),Z6158,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u120 Z2892 120),(R Z7108 u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3783,(R Z7770 u104 104),Z3783,Z3783⟩⟩,⟨⟨(R u21 Z1164 21),Z5163,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2276,(R (R Z6537 u98 98) u104 104),Z2276,Z2276⟩,⟨(R Z3075 u44 44),Z7214,(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z4132 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1183,Z5175,Z1183,Z1183⟩,⟨(R u37 Z2296 37),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3102 u108 108),Z7232,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z483,(R Z4328 u22 22),Z483,Z483⟩,⟨(R u27 Z1398 27),(R Z5447 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2449,Z6896,Z2449,Z2449⟩,⟨(R u120 Z3292 120),(R (R Z7363 u44 44) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z680,Z4520,Z680,Z680⟩,⟨(R u80 Z1651 80),Z5719,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2663,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2663,Z2663⟩,⟨Z3539,(R Z7648 u98 98),Z3539,Z3539⟩⟩,⟨⟨Z924,(R Z4906 u22 22),Z924,Z924⟩,⟨(R u101 Z1939 101),Z6178,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2903 120),Z7113,(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3799,(R Z7775 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4183,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1231 120),(R Z5220 u22 22),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2336,Z6588,Z2336,Z2336⟩,⟨Z3155,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z518 27),Z4376,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),(R Z5488 u22 22),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2547,Z6916,Z2547,Z2547⟩,⟨Z3313,Z7389,Z3313,Z3313⟩⟩,⟨⟨Z724,Z4567,Z724,Z724⟩,⟨Z1787,Z5850,Z1787,Z1787⟩,⟨(R u120 Z2692 120),Z7026,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3617,(R (R Z7667 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u91 Z980 91),Z5079,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1997 101),Z6240,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2934 121),Z7139,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3835,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4226,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u30 Z1324 30),(R Z5315 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2371,(R (R Z6636 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3205,Z7282,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4422,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨(R u30 Z1516 30),Z5556,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2582,Z6953,Z2582,Z2582⟩,⟨Z3395,(R Z7530 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u80 Z806 80),Z4624,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1878 37),(R (R Z6073 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2777 u22 22) u56 56),(R (R Z7046 u44 44) u108 108),(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩,⟨Z3666,(R Z7735 u98 98),Z3666,Z3666⟩⟩,⟨⟨Z1028,(R Z5099 u22 22),Z1028,Z1028⟩,⟨Z2117,Z6354,Z2117,Z2117⟩,⟨(R u57 Z2951 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3880,(R Z7816 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4276,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨(R u91 Z1381 91),Z5400,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,Z6672,Z2414,Z2414⟩,⟨Z3259,Z7334,Z3259,Z3259⟩⟩,⟨⟨Z645,Z4476,Z645,Z645⟩,⟨(R u91 Z1584 91),Z5675,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,(R Z6992 u98 98),Z2632,Z2632⟩,⟨Z3488,(R (R Z7549 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z859 65),Z4676,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1898 101),Z6122,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2834 120),Z7067,(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3745,(R Z7754 u98 98),Z3745,Z3745⟩⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z5132,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2193 u44 44),(R Z6464 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7182,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨Z4092,Z7839,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4150,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1195 u85 85),Z5180,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2310 101),(R Z6554 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3111 57),(R Z7248 u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z491,(R Z4340 u22 22),Z491,Z491⟩,⟨(R u27 Z1402 27),(R Z5457 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2464,Z6900,Z2464,Z2464⟩,⟨Z3297,(R Z7372 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u30 Z690 30),Z4530,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5737,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2678 120),(R Z7013 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3570,Z7654,Z3570,Z3570⟩⟩,⟨⟨(R Z933 u66 66),Z5061,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1959 37),(R Z6202 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 (R Z2909 u104 104) 120),Z7117,(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,⟨Z3814,(R (R Z7779 u44 44) u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4192,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1238,Z5251,Z1238,Z1238⟩,⟨Z2345,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2345,Z2345⟩,⟨(R u30 Z3173 30),(R Z7269 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u91 Z544 91),Z4388,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5494 u22 22),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2558,(R Z6924 u104 104),Z2558,Z2558⟩,⟨Z3326,Z7395,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z751 80),Z4584,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1814 u67 67),Z6029,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u37 Z2708 37),Z7031,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3633,(R (R Z7671 u44 44) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z1004,Z5085,Z1004,Z1004⟩,⟨(R u8 Z2020 8),(R Z6256 u98 98),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u121 Z2939 121),Z7143,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3854,(R Z7803 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R Z1354 u94 94),Z5331,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2378,(R (R Z6642 u44 44) u108 108),Z2378,Z2378⟩,⟨(R Z3209 u94 94),Z7289,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u80 (R u68 Z602 68) 80),Z4432,(R u80 (R u68 Z602 68) 80),(R u80 (R u68 Z602 68) 80)⟩,⟨Z1553,Z5591,Z1553,Z1553⟩,⟨(R Z2591 u98 98),Z6957,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3417,Z7534,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z813 80),Z4644,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u37 Z1883 37),Z6078,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 Z2790 120),Z7050,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3690,(R (R Z7742 u98 98) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u68 Z1034 68),Z5108,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z2138 u44 44),(R (R Z6374 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2956 57),Z7160,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z3947,(R (R Z7821 u44 44) u108 108),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4292,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1385 91),Z5417,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2421,Z6694,Z2421,Z2421⟩,⟨Z3264,Z7338,Z3264,Z3264⟩⟩,⟨⟨Z651,Z4486,Z651,Z651⟩,⟨(R u91 Z1591 91),Z5680,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R Z6996 u98 98),Z2644,Z2644⟩,⟨Z3508,Z7553,Z3508,Z3508⟩⟩,⟨⟨Z898,Z4688,Z898,Z898⟩,⟨(R u101 Z1903 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2841 120),(R Z7087 u104 104),(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3758,(R Z7758 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R Z1147 u94 94),Z5146,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2211,Z6470,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7203,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z4116,Z7849,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1199,Z5190,Z1199,Z1199⟩,⟨(R u101 Z2317 101),(R Z6566 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),(R Z7253 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z501,(R Z4352 u22 22),Z501,Z501⟩,⟨(R u91 Z1422 91),(R Z5467 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6907 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3302,(R Z7376 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z701 80),Z4544,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5801,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,(R (R Z7017 u44 44) u108 108),Z2683,Z2683⟩,⟨Z3577,Z7658,Z3577,Z3577⟩⟩,⟨⟨(R u27 Z941 27),Z5066,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),Z6210,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2917 57),(R Z7131 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3820,Z7783,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z4204,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1248 u72 72),Z5283,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2353,(R Z6616 u104 104),Z2353,Z2353⟩,⟨Z3179,(R (R Z7273 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z557 91),Z4398,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1501 30),(R Z5506 u22 22),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2563,Z6928,Z2563,Z2563⟩,⟨Z3341,(R (R Z7505 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z755 80),Z4596,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1819,Z6038,Z1819,Z1819⟩,⟨(R u101 Z2732 101),Z7035,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3641,Z7675,Z3641,Z3641⟩⟩,⟨⟨(R Z1014 u4 4),(R Z5089 u22 22),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u57 Z2067 57),Z6270,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),(R Z7148 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3861,(R Z7807 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),Z4248,(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨(R u27 Z1364 27),Z5362,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2382,Z6654,Z2382,Z2382⟩,⟨Z3233,Z7311,Z3233,Z3233⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R u27 Z1560 27),Z5611,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,(R Z6974 u104 104),Z2600,Z2600⟩,⟨Z3436,(R Z7541 u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u80 Z822 80),Z4656,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 Z1890 101),Z6094,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2794 120),Z7056,(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3708,(R (R Z7746 u98 98) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5115,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2150,Z6390,Z2150,Z2150⟩,⟨(R u121 Z2976 121),Z7167,(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨Z4060,(R (R Z7826 u44 44) u108 108),Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z455,Z4312,Z455,Z455⟩,⟨(R u91 Z1390 91),(R Z5432 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2431,Z6885,Z2431,Z2431⟩,⟨Z3270,(R (R Z7354 u98 98) u104 104),Z3270,Z3270⟩⟩,⟨⟨Z668,Z4496,Z668,Z668⟩,⟨(R u91 Z1598 91),Z5690,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R Z7001 u104 104),Z2649,Z2649⟩,⟨Z3514,Z7557,Z3514,Z3514⟩⟩,⟨⟨(R Z908 u22 22),Z4704,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1908 37),Z6154,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u120 Z2887 120),Z7092,(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3775,(R Z7765 u98 98),Z3775,Z3775⟩⟩,⟨⟨Z1155,Z5158,Z1155,Z1155⟩,⟨(R Z2220 u108 108),Z6486,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3052,Z7209,Z3052,Z3052⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4172,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u8 Z1207 8),Z5206,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2329,(R (R Z6576 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u121 Z3143 121),(R (R Z7258 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z509 u66 66),(R Z4364 u22 22),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1426 91),(R Z5475 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2532 121),Z6911,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3306,(R (R Z7382 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u80 Z710 80),Z4552,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨Z2687,(R (R Z7021 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3601,(R Z7663 u104 104),Z3601,Z3601⟩⟩,⟨⟨(R u91 Z967 91),Z5071,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),Z6222,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2930 121),(R Z7135 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3824,Z7791,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4212,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5297,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2362,(R Z6628 u104 104),Z2362,Z2362⟩,⟨Z3195,(R (R Z7277 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4412,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u30 Z1507 30),Z5514,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2568,(R Z6949 u98 98),Z2568,Z2568⟩,⟨Z3376,(R (R Z7523 u98 98) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z760 80),Z4614,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u68 Z1854 68),(R Z6062 u98 98),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2758,Z7041,Z2758,Z2758⟩,⟨Z3649,Z7682,Z3649,Z3649⟩⟩,⟨⟨(R u68 Z1021 68),(R Z5093 u22 22),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u121 Z2102 121),Z6278,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3866,(R Z7811 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4260,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1377 27),Z5373,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z6662,Z2392,Z2392⟩,⟨Z3247,Z7315,Z3247,Z3247⟩⟩,⟨⟨(R Z639 u5 5),Z4464,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1570 27),Z5656,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2618,Z6978,Z2618,Z2618⟩,⟨Z3445,(R Z7545 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4668,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u101 Z1894 101),Z6099,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,(R (R Z7061 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3722,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z1134,Z5125,Z1134,Z1134⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6456 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7174,(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨Z4076,Z7833,Z4076,Z4076⟩⟩⟩,⟨⟨⟨Z475,(R Z4320 u22 22),Z475,Z475⟩,⟨Z1394,(R Z5441 u22 22),Z1394,Z1394⟩,⟨Z2435,Z6892,Z2435,Z2435⟩,⟨Z3277,(R Z7358 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z676,Z4508,Z676,Z676⟩,⟨(R Z1631 u16 16),Z5705,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2656,Z7005,Z2656,Z2656⟩,⟨Z3521,(R (R Z7644 u98 98) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z914,Z4726,Z914,Z914⟩,⟨(R u37 Z1912 37),Z6162,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u120 Z2894 120),Z7109,(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3784,(R Z7771 u104 104),Z3784,Z3784⟩⟩,⟨⟨Z1173,Z5164,Z1173,Z1173⟩,⟨(R u37 Z2278 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3076 u44 44),(R Z7228 u98 98),(R Z3076 u44 44),(R Z3076 u44 44)⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4144,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1184,Z5176,Z1184,Z1184⟩,⟨Z2299,(R Z6546 u98 98),Z2299,Z2299⟩,⟨(R Z3103 u108 108),Z7233,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z484,(R Z4332 u22 22),Z484,Z484⟩,⟨(R u27 Z1399 27),(R Z5448 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6897,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3293,Z7365,Z3293,Z3293⟩⟩,⟨⟨(R u30 Z681 30),Z4524,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u80 Z1652 80),Z5723,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2667,(R Z7010 u104 104),Z2667,Z2667⟩,⟨Z3563,(R Z7650 u98 98),Z3563,Z3563⟩⟩,⟨⟨Z927,Z5040,Z927,Z927⟩,⟨(R u101 Z1940 101),Z6180,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7114,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3810,(R (R Z7776 u44 44) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4184,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1232,(R Z5221 u22 22),Z1232,Z1232⟩,⟨Z2339,Z6592,Z2339,Z2339⟩,⟨Z3158,(R Z7266 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u27 Z522 27),Z4378,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,(R Z5491 u22 22),Z1447,Z1447⟩,⟨Z2553,Z6918,Z2553,Z2553⟩,⟨Z3321,Z7390,Z3321,Z3321⟩⟩,⟨⟨Z735,Z4568,Z735,Z735⟩,⟨Z1788,Z5851,Z1788,Z1788⟩,⟨Z2693,Z7027,Z2693,Z2693⟩,⟨Z3619,(R (R Z7668 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z985 u67 67),Z5081,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u101 Z1998 101),Z6246,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2935 121),Z7140,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3837,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4228,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1331,(R Z5320 u22 22),Z1331,Z1331⟩,⟨Z2374,(R (R Z6638 u44 44) u108 108),Z2374,Z2374⟩,⟨(R Z3206 u94 94),Z7283,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u80 Z592 80),Z4424,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u30 Z1519 30),Z5557,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2585,Z6954,Z2585,Z2585⟩,⟨Z3397,(R Z7531 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u80 Z807 80),Z4628,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u37 Z1879 37),(R (R Z6074 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u22 22),Z7047,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3668,(R Z7736 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R u68 Z1029 68),(R Z5100 u22 22),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2122,(R Z6362 u98 98),Z2122,Z2122⟩,⟨(R u57 Z2952 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3881,(R (R Z7818 u44 44) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z406,Z4280,Z406,Z406⟩,⟨(R u91 Z1382 91),Z5401,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2415,Z6674,Z2415,Z2415⟩,⟨Z3260,(R Z7335 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z647,Z4478,Z647,Z647⟩,⟨(R u91 Z1585 91),Z5677,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,(R (R Z6993 u98 98) u104 104),Z2639,Z2639⟩,⟨Z3491,(R (R Z7550 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z866 65),Z4682,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1899 101),(R Z6130 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2837 120),Z7083,(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3746,(R Z7755 u98 98),Z3746,Z3746⟩⟩,⟨⟨(R Z1144 u85 85),Z5135,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2194 u44 44),(R (R Z6465 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7184,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z4096,Z7840,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4152,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1196 u85 85),Z5181,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2311 101),(R Z6556 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R (R Z7249 u98 98) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z492,(R Z4344 u22 22),Z492,Z492⟩,⟨(R u27 Z1403 27),(R Z5461 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u80 Z2465 80),Z6901,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u120 Z3298 120),(R Z7373 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u30 Z691 30),Z4532,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5759,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2679 120),(R Z7014 u104 104),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3572,Z7655,Z3572,Z3572⟩⟩,⟨⟨(R Z934 u66 66),Z5063,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1960 37),(R Z6204 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7128 u98 98),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,⟨Z3816,(R (R Z7780 u44 44) u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z4194 u22 22),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u120 Z1240 120),Z5255,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2348,(R Z6606 u104 104),Z2348,Z2348⟩,⟨(R u30 Z3174 30),(R Z7270 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u91 Z548 91),Z4392,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5496 u22 22),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2560,(R (R Z6925 u44 44) u108 108),Z2560,Z2560⟩,⟨Z3327,(R Z7502 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z752 80),Z4588,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1815 u67 67),Z6030,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7032,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3635,(R (R Z7672 u44 44) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z1011,Z5086,Z1011,Z1011⟩,⟨(R u8 Z2029 8),(R Z6262 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2940 121),Z7144,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3858,(R Z7804 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z4242,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1355 u94 94),Z5354,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2379,(R (R Z6644 u44 44) u108 108),Z2379,Z2379⟩,⟨(R Z3210 u94 94),Z7290,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u80 Z603 80),Z4436,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1554 27),Z5599,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),Z6958,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3432,Z7535,Z3432,Z3432⟩⟩,⟨⟨(R u80 Z815 80),Z4646,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1885 37),Z6082,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2791 120),Z7051,(R u120 Z2791 120),(R u120 Z2791 120)⟩,⟨Z3691,(R (R Z7743 u98 98) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u68 Z1035 68),Z5109,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z2139 u44 44),Z6378,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2973 121),Z7161,(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z4050,(R (R Z7822 u44 44) u108 108),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4296,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),(R Z5425 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2427,Z6696,Z2427,Z2427⟩,⟨Z3265,Z7339,Z3265,Z3265⟩⟩,⟨⟨Z657,Z4488,Z657,Z657⟩,⟨(R u91 Z1592 91),Z5686,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,(R Z6997 u98 98),Z2645,Z2645⟩,⟨Z3509,Z7554,Z3509,Z3509⟩⟩,⟨⟨(R Z904 u22 22),Z4690,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1904 101),(R (R Z6144 u44 44) u108 108),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2850,(R (R Z7088 u44 44) u108 108),Z2850,Z2850⟩,⟨Z3760,(R Z7761 u98 98),Z3760,Z3760⟩⟩,⟨⟨Z1148,Z5148,Z1148,Z1148⟩,⟨Z2214,Z6474,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7205 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4162,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),Z5191,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2320 101),(R Z6570 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R Z7255 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z504,(R Z4358 u22 22),Z504,Z504⟩,⟨(R u91 Z1423 91),(R Z5468 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2490 57),Z6908,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R (R Z7377 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z702,Z4546,Z702,Z702⟩,⟨Z1726,Z5805,Z1726,Z1726⟩,⟨(R u120 Z2684 120),(R (R Z7018 u44 44) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3578,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u27 Z945 27),Z5067,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),Z6216,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2926 57),(R Z7132 u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3821,Z7787,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4206,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5290,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2354,(R Z6618 u104 104),Z2354,Z2354⟩,⟨Z3186,(R (R Z7274 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R Z560 u67 67),Z4400,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u30 Z1503 30),(R Z5507 u22 22),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2564,Z6930,Z2564,Z2564⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z757 80),Z4600,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1821,Z6046,Z1821,Z1821⟩,⟨(R u101 Z2734 101),Z7036,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3642,Z7676,Z3642,Z3642⟩⟩,⟨⟨(R Z1015 u4 4),(R Z5090 u22 22),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u57 Z2070 57),Z6273,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2944 121),(R Z7149 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3862,(R Z7808 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),Z4250,(R (R Z348 u67 67) u72 72),(R (R Z348 u67 67) u72 72)⟩,⟨(R u27 Z1365 27),Z5367,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2385,Z6656,Z2385,Z2385⟩,⟨Z3234,(R Z7312 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z621,Z4448,Z621,Z621⟩,⟨(R u27 Z1564 27),Z5619,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2606,(R (R Z6975 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3437,(R Z7542 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4662,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u101 Z1891 101),Z6096,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2795 120),(R Z7058 u98 98),(R u120 Z2795 120),(R u120 Z2795 120)⟩,⟨Z3712,(R (R Z7747 u98 98) u104 104),Z3712,Z3712⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5116,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2162,Z6394,Z2162,Z2162⟩,⟨(R u121 Z2977 121),Z7168,(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R Z4062 u22 22),(R (R Z7827 u44 44) u108 108),(R Z4062 u22 22),(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨Z459,(R Z4314 u22 22),Z459,Z459⟩,⟨(R u91 Z1391 91),(R Z5433 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2432,Z6887,Z2432,Z2432⟩,⟨Z3271,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z669,Z4502,Z669,Z669⟩,⟨Z1603,Z5691,Z1603,Z1603⟩,⟨Z2650,(R (R Z7002 u44 44) u108 108),Z2650,Z2650⟩,⟨Z3515,Z7558,Z3515,Z3515⟩⟩,⟨⟨(R Z909 u22 22),Z4708,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1909 37),Z6155,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u120 Z2889 120),Z7093,(R u120 Z2889 120),(R u120 Z2889 120)⟩,⟨Z3776,(R Z7767 u98 98),Z3776,Z3776⟩⟩,⟨⟨Z1158,Z5159,Z1158,Z1158⟩,⟨(R Z2221 u108 108),(R Z6534 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3073 u44 44),Z7210,(R Z3073 u44 44),(R Z3073 u44 44)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4178,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u8 Z1209 8),(R Z5214 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2330,Z6582,Z2330,Z2330⟩,⟨(R u121 Z3144 121),Z7259,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4368 u22 22),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1427 91),(R Z5479 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2537,Z6912,Z2537,Z2537⟩,⟨(R u120 Z3307 120),Z7383,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u80 Z712 80),Z4556,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1737,Z5821,Z1737,Z1737⟩,⟨Z2688,Z7022,Z2688,Z2688⟩,⟨Z3613,(R Z7664 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u91 Z971 91),Z5072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),Z6224,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),(R Z7136 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3825,Z7793,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4216,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5301,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2365,(R (R Z6629 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3196,Z7278,Z3196,Z3196⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4414,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u30 Z1510 30),Z5525,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2574,Z6950,Z2574,Z2574⟩,⟨Z3378,(R (R (R Z7524 u44 44) u98 98) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z768,Z4616,Z768,Z768⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6068,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2774 u56 56),(R Z7043 u98 98),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3661,Z7683,Z3661,Z3661⟩⟩,⟨⟨(R u68 Z1025 68),(R Z5094 u22 22),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u121 Z2106 121),Z6280,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3868,(R Z7812 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4264,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1378 91),Z5376,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2394,Z6664,Z2394,Z2394⟩,⟨Z3251,Z7317,Z3251,Z3251⟩⟩,⟨⟨(R Z640 u5 5),Z4468,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1571 27),Z5663,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,Z6979,Z2626,Z2626⟩,⟨Z3446,(R (R Z7546 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4670,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u101 Z1895 101),Z6100,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z7062,Z2824,Z2824⟩,⟨Z3739,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z1137,Z5127,Z1137,Z1137⟩,⟨(R Z2168 u98 98),Z6458,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2981 121),Z7176,(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨Z4080,Z7835,Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z478,(R Z4322 u22 22),Z478,Z478⟩,⟨(R u27 Z1395 27),(R Z5442 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,(R Z6893 u104 104),Z2437,Z2437⟩,⟨Z3280,(R Z7360 u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u30 Z677 30),Z4510,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u80 Z1640 80),Z5706,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2657,Z7006,Z2657,Z2657⟩,⟨Z3522,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z918,Z4728,Z918,Z918⟩,⟨(R u37 Z1913 37),Z6169,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2896 120),(R Z7110 u104 104),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3786,(R Z7772 u104 104),Z3786,Z3786⟩⟩,⟨⟨Z1180,Z5165,Z1180,Z1180⟩,⟨(R u37 Z2285 37),(R (R Z6540 u98 98) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3099 u108 108),Z7229,(R Z3099 u108 108),(R Z3099 u108 108)⟩,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4146,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1193,Z5177,Z1193,Z1193⟩,⟨(R u101 Z2304 101),(R Z6548 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3105,Z7234,Z3105,Z3105⟩⟩,⟨⟨Z485,(R Z4336 u22 22),Z485,Z485⟩,⟨(R u27 Z1400 27),(R Z5451 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6898,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3294,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3294,Z3294⟩⟩,⟨⟨(R u30 Z688 30),Z4526,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1654 u94 94),Z5735,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2670 u56 56),(R Z7011 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3568,(R Z7652 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z930 u66 66),Z5057,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1941 101),Z6186,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2907 120),Z7115,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3811,(R (R Z7777 u44 44) u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1234 120),Z5249,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2341,Z6594,Z2341,Z2341⟩,⟨(R u30 Z3167 30),(R Z7267 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u27 Z531 27),Z4380,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5492 u22 22),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2554,Z6920,Z2554,Z2554⟩,⟨Z3323,Z7391,Z3323,Z3323⟩⟩,⟨⟨Z737,Z4572,Z737,Z737⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨Z2697,Z7029,Z2697,Z2697⟩,⟨Z3620,(R (R Z7669 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z989,Z5082,Z989,Z989⟩,⟨(R u101 Z1999 101),Z6248,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z7141,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3840,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4230,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1347,(R Z5321 u22 22),Z1347,Z1347⟩,⟨Z2376,(R (R Z6640 u44 44) u108 108),Z2376,Z2376⟩,⟨(R Z3207 u94 94),Z7284,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u68 Z593 68),Z4426,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5570,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R Z2588 u98 98),Z6955,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3412,(R (R Z7532 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z809 80),Z4632,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1880 37),(R (R Z6075 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u22 22) u56 56),Z7048,(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩,⟨Z3670,(R Z7740 u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u68 Z1031 68),(R Z5101 u22 22),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2134,(R Z6364 u98 98),Z2134,Z2134⟩,⟨(R u57 Z2954 57),Z7158,(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z3883,(R (R Z7819 u44 44) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4284,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1383 91),Z5402,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,Z6676,Z2418,Z2418⟩,⟨Z3262,(R (R Z7336 u44 44) u108 108),Z3262,Z3262⟩⟩,⟨⟨Z648,Z4480,Z648,Z648⟩,⟨(R u91 Z1586 91),Z5678,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2641,Z2641⟩,⟨Z3495,(R (R Z7551 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z878 u85 85),Z4684,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1901 101),Z6134,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2839 120),(R Z7085 u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3754,(R Z7756 u98 98),Z3754,Z3754⟩⟩,⟨⟨(R (R Z1145 u85 85) u94 94),Z5136,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2195 u44 44),(R (R Z6466 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7185,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z4100,Z7843,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4154,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1197 u85 85),Z5182,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2313 101),(R Z6558 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3117 57),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z497,(R Z4346 u22 22),Z497,Z497⟩,⟨(R u27 Z1404 27),(R Z5462 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u80 Z2471 80),Z6903,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u120 Z3299 120),(R Z7374 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 Z698 80),Z4536,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5799,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2680 120),(R Z7015 u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3574,Z7656,Z3574,Z3574⟩⟩,⟨⟨(R Z935 u66 66),Z5064,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 Z1961 37),(R (R Z6206 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7129 u98 98) u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,⟨Z3817,(R (R Z7781 u44 44) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R Z4196 u22 22),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R u120 Z1242 120),Z5256,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2350,(R Z6608 u104 104),Z2350,Z2350⟩,⟨(R u30 Z3176 30),(R Z7271 u104 104),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R u91 Z550 91),Z4394,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1496 u94 94),(R Z5497 u22 22),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2561,Z6926,Z2561,Z2561⟩,⟨Z3337,Z7503,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z753 80),Z4592,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1817 u67 67),Z6031,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7033,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3637,Z7673,Z3637,Z3637⟩⟩,⟨⟨(R Z1012 u4 4),Z5087,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R Z2032 u56 56),(R Z6264 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u121 Z2941 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3859,(R Z7805 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4244,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1356 u94 94),Z5356,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2380,(R (R Z6648 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3211,Z7308,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z605 68),Z4440,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1558 27),Z5601,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u98 98),(R Z6972 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3433,(R (R (R Z7539 u44 44) u104 104) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z816 80),Z4648,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z6084,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u120 Z2792 120),Z7052,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3692,(R (R Z7744 u98 98) u104 104),Z3692,Z3692⟩⟩,⟨⟨Z1037,Z5112,Z1037,Z1037⟩,⟨(R Z2140 u44 44),Z6382,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),Z7162,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨Z4052,(R (R Z7824 u44 44) u108 108),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4304,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),(R Z5430 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2429,Z6706,Z2429,Z2429⟩,⟨Z3267,Z7341,Z3267,Z3267⟩⟩,⟨⟨Z665,Z4490,Z665,Z665⟩,⟨(R u91 Z1596 91),Z5687,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R Z6999 u98 98),Z2646,Z2646⟩,⟨Z3510,Z7555,Z3510,Z3510⟩⟩,⟨⟨(R Z905 u22 22),Z4692,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u37 Z1906 37),Z6146,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2858,Z7089,Z2858,Z2858⟩,⟨Z3762,(R Z7762 u98 98),Z3762,Z3762⟩⟩,⟨⟨(R u21 Z1151 21),Z5150,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2217 u108 108),Z6478,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7207 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,Z5192,Z1201,Z1201⟩,⟨(R u101 Z2322 101),(R Z6572 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R Z7256 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z506 u66 66),(R Z4360 u22 22),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1424 91),(R Z5471 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),(R Z6909 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3304 120),(R (R Z7378 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z706,Z4548,Z706,Z706⟩,⟨Z1733,Z5809,Z1733,Z1733⟩,⟨(R u120 Z2685 120),(R (R Z7019 u44 44) u108 108),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3579,(R Z7661 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u27 Z954 27),Z5068,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),Z6218,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2928 57),(R Z7133 u98 98),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3822,Z7788,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4208,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5295,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2355,(R Z6622 u104 104),Z2355,Z2355⟩,⟨Z3187,(R (R Z7275 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z565,Z4404,Z565,Z565⟩,⟨(R u30 Z1504 30),(R Z5508 u22 22),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2565,Z6931,Z2565,Z2565⟩,⟨Z3373,Z7507,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z758 80),Z4604,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1824,Z6054,Z1824,Z1824⟩,⟨(R u101 Z2740 101),Z7037,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3644,Z7678,Z3644,Z3644⟩⟩,⟨⟨Z1016,(R Z5091 u22 22),Z1016,Z1016⟩,⟨(R u121 Z2093 121),Z6274,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),(R Z7150 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3863,(R Z7809 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4252,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R u27 Z1371 27),Z5368,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2388,Z6658,Z2388,Z2388⟩,⟨Z3236,(R (R Z7313 u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨Z628,Z4452,Z628,Z628⟩,⟨(R u27 Z1565 27),Z5623,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2615,Z6976,Z2615,Z2615⟩,⟨Z3439,(R Z7543 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4664,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u101 Z1892 101),Z6097,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,Z7059,Z2797,Z2797⟩,⟨Z3713,(R (R (R Z7748 u44 44) u98 98) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5117,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6396,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7169,(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨(R Z4064 u22 22),(R (R Z7830 u44 44) u108 108),(R Z4064 u22 22),(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨Z471,(R Z4316 u22 22),Z471,Z471⟩,⟨(R u91 Z1392 91),(R Z5436 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2433,Z6889,Z2433,Z2433⟩,⟨Z3274,(R Z7356 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z670,Z4504,Z670,Z670⟩,⟨Z1606,Z5692,Z1606,Z1606⟩,⟨Z2651,Z7003,Z2651,Z2651⟩,⟨Z3517,Z7562,Z3517,Z3517⟩⟩,⟨⟨Z910,Z4722,Z910,Z910⟩,⟨(R u37 Z1910 37),Z6156,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u120 Z2890 120),Z7094,(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3780,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u21 Z1160 21),Z5162,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2222,(R Z6536 u98 98),Z2222,Z2222⟩,⟨Z3074,Z7212,Z3074,Z3074⟩,(R Z4130 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4180,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1218 8),(R Z5215 u22 22),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2332,Z6584,Z2332,Z2332⟩,⟨(R u121 Z3149 121),Z7260,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4372,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1428 91),(R Z5481 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2541,Z6913,Z2541,Z2541⟩,⟨(R u120 Z3308 120),Z7384,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z715,Z4560,Z715,Z715⟩,⟨Z1765,Z5841,Z1765,Z1765⟩,⟨(R u120 Z2690 120),Z7023,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3614,(R Z7665 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u91 Z973 91),(R Z5073 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1995 101),Z6226,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2932 121),(R Z7137 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3830,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,Z4220,Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5310,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2367,(R (R Z6630 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3198,Z7279,Z3198,Z3198⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4416,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u30 Z1512 30),Z5542,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2578,(R Z6951 u104 104),Z2578,Z2578⟩,⟨Z3380,(R Z7525 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z776,Z4620,Z776,Z776⟩,⟨(R u37 Z1873 37),(R Z6070 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2775 u22 22) u56 56),Z7044,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3663,(R (R Z7733 u98 98) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z1026,(R Z5095 u22 22),Z1026,Z1026⟩,⟨(R u121 Z2109 121),Z6282,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3874,(R Z7814 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4268,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1379 91),Z5383,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6666,Z2401,Z2401⟩,⟨Z3257,Z7319,Z3257,Z3257⟩⟩,⟨⟨(R Z642 u5 5),Z4470,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1572 27),Z5673,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,Z6980,Z2627,Z2627⟩,⟨Z3447,(R (R Z7547 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z830,Z4672,Z830,Z830⟩,⟨(R u101 Z1896 101),Z6102,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2829 u56 56),Z7064,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3742,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3742,Z3742⟩⟩,⟨⟨Z1140,Z5129,Z1140,Z1140⟩,⟨(R (R Z2169 u98 98) u108 108),Z6460,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R Z7178 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨Z4084,Z7836,Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z480,(R Z4324 u22 22),Z480,Z480⟩,⟨(R u27 Z1396 27),(R Z5443 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,(R (R Z6894 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3283,(R Z7361 u98 98),Z3283,Z3283⟩⟩,⟨⟨Z678,Z4512,Z678,Z678⟩,⟨(R u80 Z1642 80),Z5708,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2661,Z7007,Z2661,Z2661⟩,⟨Z3524,(R Z7646 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z920,Z4730,Z920,Z920⟩,⟨(R u37 Z1914 37),Z6170,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2898 120),(R (R Z7111 u44 44) u108 108),(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3789,(R Z7773 u104 104),Z3789,Z3789⟩⟩,⟨⟨Z1181,Z5171,Z1181,Z1181⟩,⟨(R u37 Z2291 37),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,(R Z7230 u104 104),Z3100,Z3100⟩,Z4138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28992 ok28992)
