import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837761898996252712) (lf 57349) (lf 57349)) (node (lf 129754989961356) (lf 9150296715071022415900) (lf 129754989961356) (lf 129754989961356)) (node (lf 14967038163) (lf 114358605185036) (lf 14967038163) (lf 14967038163)) (lf 14093889002893577273406)) (node (node (lf 1155085) (lf 1035926879670681652) (lf 1155085) (lf 1155085)) (node (lf 1548349) (lf 9150395795362336374814) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 140747421515796) (lf 140202699579599) (lf 140202699579599)) (lf 3244303)) (node (node (lf 10268893333) (lf 139651399639166) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047702584) (lf 900825490133614636) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1639378441399517284) (lf 114362363281476) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359063)) (node (node (lf 12819095707) (lf 139654084452478) (lf 12819095707) (lf 12819095707)) (node (lf 15906513101) (lf 7305541231908302716936) (lf 15906513101) (lf 15906513101)) (lf 16980582645) (lf 131951597019160))) (node (node (node (lf 1597579) (lf 1116999921246863400) (lf 1597579) (lf 1597579)) (node (lf 134702859460757) (lf 7822194192156302082076) (lf 134702859460757) (lf 134702859460757)) (node (lf 136353804878024) (lf 8117459182130410602508) (lf 136353804878024) (lf 136353804878024)) (lf 70927023841345)) (node (node (lf 1171593) (lf 102263910301754) (lf 1171593) (lf 1171593)) (node (lf 68723839311901) (lf 1116979577060327454) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772459235) (lf 8781641052375011262484) (lf 15772459235) (lf 15772459235)) (lf 3408159)) (node (node (lf 120409073901723) (lf 1144030866671910996) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459221260487139394) (lf 7822257255745224917044) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9298240007367613317292) (lf 129757271130206) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309929)) (node (node (lf 12953297049) (lf 9297861658262689251352) (lf 12953297049) (lf 12953297049)) (node (lf 6375989263) (lf 103363220307976) (lf 6375989263) (lf 6375989263)) (lf 2056315) (lf 878297595318222876))) (node (node (node (lf 10000343173) (lf 1035922481624170540) (lf 10000343173) (lf 10000343173)) (node (lf 1515577) (lf 9297969746852769595420) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 7305604285601620901902) (lf 14967070875) (lf 14967070875)) (lf 141304224686273)) (node (node (lf 29138736029701) (lf 963875882702389312) (lf 29138736029701) (lf 29138736029701)) (node (lf 139101174472877) (lf 900818892795314216) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260036) (lf 8707745992987516633114) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522871)) (node (node (lf 51131384569869) (lf 126456924258400) (lf 51131384569869) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 8412670162993851039802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9372022478413690945710) (lf 3375485)) (node (node (lf 1368103) (lf 900818891721572376) (lf 1368103) (lf 1368103)) (node (lf 184724396580942) (lf 8117459179931387346952) (lf 184724396580942) (lf 184724396580942)) (lf 70926889492541) (lf 1035913685531148316))) (node (node (node (lf 13356032135) (lf 1035923581135798318) (lf 13356032135) (lf 13356032135)) (node (lf 12953526425) (lf 6641584558137745408030) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616763703452) (lf 8781650056275731136526) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3514795)) (node (node (lf 2080579607) (lf 116561655455828) (lf 2080579607) (lf 2080579607)) (node (lf 4228341791) (lf 954855486422417448) (lf 4228341791) (lf 4228341791)) (node (lf 197920146899044) (lf 108864805060676) (lf 197920146899044) (lf 197920146899044)) (lf 3342661)) (node (node (lf 14832345237) (lf 131956697751652) (lf 14832345237) (lf 14832345237)) (node (lf 1679555) (lf 139654084493438) (lf 1679555) (lf 1679555)) (lf 2007251) (lf 774702708119928856)) (node (node (lf 2751782921) (lf 963853889584152600) (lf 2751782921) (lf 2751782921)) (node (lf 51132995510293) (lf 7674512144379207122956) (lf 51132995510293) (lf 51132995510293)) (lf 141304224653501) (lf 954870333990141982)))) (node (node (node (node (lf 286739) (lf 109964250382376) (lf 286739) (lf 286739)) (node (lf 131403384938639) (lf 900812294920142876) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 140746884644876) (lf 14430036119) (lf 14430036119)) (lf 141304358887615)) (node (node (lf 9887652997285959254020) (lf 1116999922052169780) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723839311931) (lf 837756398552432670) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915530088606) (lf 114359142055956) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277077)) (node (node (lf 10268876937) (lf 116561319559252) (lf 10268876937) (lf 10268876937)) (node (lf 17248559295) (lf 1135001672419639340) (lf 17248559295) (lf 17248559295)) (node (lf 132507057873125) (lf 130855037943876) (lf 132507057873125) (lf 132507057873125)) (lf 3195229)) (node (node (lf 12819095695) (lf 1144050657881211000) (lf 12819095695) (lf 12819095695)) (node (lf 15906611405) (lf 6936615357632695353352) (lf 15906611405) (lf 15906611405)) (lf 16980549861) (lf 1134990678310223896))) (node (node (node (lf 7158066364012550996100) (lf 810742500255236140) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134152768102548) (lf 6641611578635998052380) (lf 134152768102548) (lf 134152768102548)) (node (lf 136353804779672) (lf 8191345237617185357836) (lf 136353804779672) (lf 136353804779672)) (lf 70926889590881)) (node (node (lf 1712265) (lf 131953878720570) (lf 1712265) (lf 1712265)) (node (lf 68723570745373) (lf 9150620975343705309214) (lf 68723570745373) (lf 68723570745373)) (node (lf 8634112179769926238370) (lf 120956614574106) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309861)) (node (node (lf 8043618171440365453450) (lf 1035945571368353878) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377215173) (lf 9150422829054728552500) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503584176538449985582) (lf 8117459212916736180292) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3285391)) (node (node (lf 15235080355) (lf 6862900447727854010392) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 120955406614536) (lf 16040730831) (lf 16040730831)) (lf 8255266875) (lf 878304192388087836))) (node (node (node (lf 13221666949) (lf 1135001673426501676) (lf 13221666949) (lf 13221666949)) (node (lf 8120639541) (lf 8486340029205837201436) (lf 8120639541) (lf 8120639541)) (node (lf 1810525) (lf 114358739402766) (lf 1810525) (lf 1810525)) (lf 1157564759124410560)) (node (node (lf 83418980840616371454885892) (lf 1026926277485690944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139100905906333) (lf 900822191330246696) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208364209366475784230) (lf 1605700) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3506491)) (node (node (lf 10478164998020038557708) (lf 16107724896) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13490512069) (lf 8486529196882861523002) (lf 13490512069) (lf 13490512069)) (lf 141303419347153) (lf 3539325)) (node (node (lf 6912598055) (lf 9297969744653746339864) (lf 6912598055) (lf 6912598055)) (node (lf 16174948553) (lf 9445723832432693313544) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672658288700) (lf 1116978478823964700))) (node (node (node (lf 1188972292462395396) (lf 1135014320159031342) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16711622809) (lf 8486258965512056012830) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 6936669407425293664276) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 14429642899) (lf 13422911584) (lf 14429642899) (lf 14429642899)) (node (lf 12953575611) (lf 1144006672785342504) (lf 12953575611) (lf 12953575611)) (node (lf 1925227) (lf 120959567364166) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 103914386137229) (lf 1135032463510175844) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695939) (lf 136355548954720) (lf 1695939) (lf 1695939)) (lf 137455329886418) (lf 864774700667502616)) (node (node (lf 11342758024) (lf 1134990677303361560) (lf 11342758024) (lf 11342758024)) (node (lf 14295916693) (lf 84671790792716) (lf 14295916693) (lf 14295916693)) (lf 139104664395965) (lf 1026907585788018718)))) (node (node (node (node (lf 1204357) (lf 92368305651752) (lf 1204357) (lf 1204357)) (node (lf 130853629116558) (lf 8486258964412544385052) (lf 130853629116558) (lf 130853629116558)) (node (lf 14430150809) (lf 114358605185036) (lf 14430150809) (lf 14430150809)) (lf 1153061709118554334)) (node (node (lf 7527046286980775231620) (lf 1144021519816441908) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 33539064438813) (lf 9297996769550045495326) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 130851816718356) (lf 70925010329693) (lf 70925010329693)) (lf 3490073)) (node (node (lf 1253513) (lf 1035944475614822484) (lf 1253513) (lf 1253513)) (node (lf 1153027620231151800) (lf 8412553062806469427246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104396091565) (lf 129755660517446) (lf 139104396091565) (lf 139104396091565)) (lf 3211615)) (node (node (lf 122606218043535) (lf 6198808653873847435288) (lf 122606218043535) (lf 122606218043535)) (node (lf 5436465223) (lf 81372987424776) (lf 5436465223) (lf 5436465223)) (lf 16443547829) (lf 711654512359882780))) (node (node (node (lf 73733) (lf 864785695783780396) (lf 73733) (lf 73733)) (node (lf 1396149973103722518) (lf 8486285986010308657180) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6241869851) (lf 9445732841830971326476) (lf 6241869851) (lf 6241869851)) (lf 141304359002361)) (node (node (lf 10134659219) (lf 1135009370007896122) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 900814494748737576) (lf 139100906021045) (lf 139100906021045)) (node (lf 827461) (lf 114359544709146) (lf 827461) (lf 827461)) (lf 3375413)) (node (node (lf 33537051025429) (lf 1117010368419266646) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670170696942895236) (lf 9298122882434240004148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192058031) (lf 8707863109667572662340) (lf 132507192058031) (lf 132507192058031)) (lf 3375481)) (node (node (lf 3557138473) (lf 9150296712871999160344) (lf 3557138473) (lf 3557138473)) (node (lf 16040845519) (lf 108860778528776) (lf 16040845519) (lf 16040845519)) (lf 16980598971) (lf 109964250284060))) (node (node (node (lf 4764852231) (lf 837765197531136046) (lf 4764852231) (lf 4764852231)) (node (lf 3825541145) (lf 9298122869240100470812) (lf 3825541145) (lf 3825541145)) (node (lf 68725718556701) (lf 130851414065166) (lf 68725718556701) (lf 68725718556701)) (lf 3162371)) (node (node (lf 117110136348821) (lf 131954281373760) (lf 117110136348821) (lf 117110136348821)) (node (lf 9298023808194401632412) (lf 9150422822457658785832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130857387704486) (lf 1818718) (lf 130857387704486) (lf 130857387704486)) (lf 3440961)) (node (node (lf 14832345243) (lf 138547794247776) (lf 14832345243) (lf 14832345243)) (node (lf 14027399365) (lf 9298276008120105762874) (lf 14027399365) (lf 14027399365)) (lf 140753663541456) (lf 3441023)) (node (node (lf 15503532199) (lf 837753100017549336) (lf 15503532199) (lf 15503532199)) (node (lf 14698586323) (lf 7305550241306580729868) (lf 14698586323) (lf 14698586323)) (lf 141304224768189) (lf 1144000076588236828))) (node (node (node (lf 13490266249) (lf 109963243511860) (lf 13490266249) (lf 13490266249)) (node (lf 105016045559963) (lf 6862972508620426952734) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 8781343814799604269076) (lf 52232909938719) (lf 52232909938719)) (lf 3178765)) (node (node (lf 1253401) (lf 126457260105830) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9372080988917983051816) (lf 12819325103) (lf 12819325103)) (node (lf 16040960235) (lf 120960238452816) (lf 16040960235) (lf 16040960235)) (lf 3342667)) (node (node (lf 1302559) (lf 1117019164512288870) (lf 1302559) (lf 1302559)) (node (lf 1794243) (lf 9150621013826612281444) (lf 1794243) (lf 1794243)) (lf 8121131093) (lf 954870333587488792)) (node (node (lf 4094009357) (lf 9298275989428408090648) (lf 4094009357) (lf 4094009357)) (node (lf 16443416773) (lf 8117261023746805940236) (lf 16443416773) (lf 16443416773)) (lf 9445872513900345000124) (lf 1135014319085289502)))) (node (node (node (node (lf 1204359) (lf 1035920282600914984) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 130851279847436) (lf 16711852233) (lf 16711852233)) (lf 1148555359906676926)) (node (node (lf 9961593105863866925062) (lf 109964250529850) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738221977629) (lf 9150548917749667250206) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337444088922204) (lf 8117459186528457113620) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3375389)) (node (node (lf 32437673615379) (lf 1117009268907638868) (lf 32437673615379) (lf 32437673615379)) (node (lf 1630403) (lf 9150620984139798331438) (lf 1630403) (lf 1630403)) (node (lf 9298240007368016167084) (lf 129756331606096) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490145)) (node (node (lf 1302681) (lf 900805697581842456) (lf 1302681) (lf 1302681)) (node (lf 6375989319) (lf 84671522357256) (lf 6375989319) (lf 6375989319)) (lf 17249018101) (lf 774704907143184412))) (node (node (node (lf 4630618117) (lf 94567328907308) (lf 4630618117) (lf 4630618117)) (node (lf 1564839) (lf 900818891990007836) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 7231790287708884205582) (lf 16846135515) (lf 16846135515)) (lf 141304358969537)) (node (node (lf 1220629) (lf 109964048818240) (lf 1220629) (lf 1220629)) (node (lf 106115557138605) (lf 6641611585233067819048) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260036) (lf 130852219371546) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359031)) (node (node (lf 51131384569883) (lf 1144031966183538774) (lf 51131384569883) (lf 51131384569883)) (node (lf 98531217821735768159698950) (lf 9298276004821570879540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 8781587036667273412678) (lf 140203773452463) (lf 140203773452463)) (lf 3506553)) (node (node (lf 10773348927599370633250) (lf 6862945483724127797272) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1712209) (lf 7231970428395444469768) (lf 1712209) (lf 1712209)) (lf 16846119099) (lf 85771235885084))) (node (node (node (lf 10134610055) (lf 963865987097739310) (lf 10134610055) (lf 10134610055)) (node (lf 12416622761) (lf 8486529180390187106332) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 9445615749340171108366) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 1135012668542779456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592303) (lf 9150449844055423057960) (lf 4362592303) (lf 4362592303)) (node (lf 8121016421) (lf 114361826410556) (lf 8121016421) (lf 8121016421)) (lf 3195205)) (node (node (lf 121506572230797) (lf 139651063988320) (lf 121506572230797) (lf 121506572230797)) (node (lf 876623) (lf 16107765856) (lf 876623) (lf 876623)) (lf 1007699) (lf 711652313336627224)) (node (node (lf 15503515783) (lf 963880281621315608) (lf 15503515783) (lf 15503515783)) (node (lf 8043744303020015894674) (lf 81373255860236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224719085) (lf 810734803673841694))) (node (node (node (lf 221195) (lf 98965375418420) (lf 221195) (lf 221195)) (node (lf 137451705696443) (lf 900818892124225566) (lf 137451705696443) (lf 137451705696443)) (node (lf 105785658228184424664121374) (lf 120956211920916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293453)) (node (node (lf 1261038683667218452) (lf 136352864755832) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 17114325167) (lf 9297969755648862617644) (lf 17114325167) (lf 17114325167)) (node (lf 16846282987) (lf 107764756545596) (lf 16846282987) (lf 16846282987)) (lf 3260753)) (node (node (lf 10551816850382935736334) (lf 136355549569144) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1925259) (lf 1144052859924365436) (lf 1925259) (lf 1925259)) (lf 8389566517) (lf 107212585041944)) (node (node (lf 130304812884109) (lf 6862900449926877265948) (lf 130304812884109) (lf 130304812884109)) (node (lf 9003002017000365523092) (lf 9445426597056309575692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089087) (lf 878296496611885096))))) (node (node (node (node (node (lf 286725) (lf 864783496760524840) (lf 286725) (lf 286725)) (node (lf 129754989961356) (lf 6346436651858344083484) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134471) (lf 120955675049996) (lf 14430134471) (lf 14430134471)) (lf 141304358985967)) (node (node (lf 1206980094170578948) (lf 131953476067380) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35738222026805) (lf 9297969747952281223198) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 103364025614356) (lf 140202699579551) (lf 140202699579551)) (lf 3326223)) (node (node (lf 84122774184073) (lf 139651400097918) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705601592) (lf 9298023798844391161900) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639370194860933164) (lf 120959433146436) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408215)) (node (node (lf 14966579355) (lf 1135043454868357240) (lf 14966579355) (lf 14966579355)) (node (lf 14832738501) (lf 8117197971152999383048) (lf 14832738501) (lf 14832738501)) (lf 16712114405) (lf 131954482806808))) (node (node (node (lf 1335443) (lf 1134999474403246120) (lf 1335443) (lf 1335443)) (node (lf 103366442524820) (lf 774704904257503260) (lf 103366442524820) (lf 103366442524820)) (node (lf 117661972889752) (lf 8191246158425383026700) (lf 117661972889752) (lf 117661972889752)) (lf 70927023808609)) (node (node (lf 1712271) (lf 107214866743354) (lf 1712271) (lf 1712271)) (node (lf 33538661785629) (lf 1134993975838244894) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772475619) (lf 9445723839029763080212) (lf 15772475619) (lf 15772475619)) (lf 3440927)) (node (node (lf 6862900449933387776138) (lf 117657073090646) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459212463387459588) (lf 7896044232040197341236) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1957999) (lf 130856782774366) (lf 1957999) (lf 1957999)) (lf 3195245)) (node (node (lf 1581213) (lf 6198817661073102192664) (lf 1581213) (lf 1581213)) (node (lf 7449731087) (lf 107761266884616) (lf 7449731087) (lf 7449731087)) (lf 8523849851) (lf 810733704162213916))) (node (node (node (lf 13221568645) (lf 131952939196460) (lf 13221568645) (lf 13221568645)) (node (lf 4362543157) (lf 7084387479601361141788) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 1163278) (lf 14698569883) (lf 14698569883)) (lf 141303956250817)) (node (node (lf 46732801155093) (lf 963877535526600768) (lf 46732801155093) (lf 46732801155093)) (node (lf 139101174472861) (lf 8486313014205142695976) (lf 139101174472861) (lf 139101174472861)) (node (lf 134156258156740) (lf 9445669799132769419290) (lf 134156258156740) (lf 134156258156740)) (lf 3359035)) (node (node (lf 10478020865789331144716) (lf 16106913803) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486430125394151096454) (lf 8486457139288823463994) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303419363565) (lf 3391869)) (node (node (lf 3154452519) (lf 7896017195049270280216) (lf 3154452519) (lf 3154452519)) (node (lf 22549364817) (lf 8191246156226359771144) (lf 22549364817) (lf 22549364817)) (lf 70926889361469) (lf 1035935127148740636))) (node (node (node (lf 1122313) (lf 131953073414190) (lf 1122313) (lf 1122313)) (node (lf 16711688377) (lf 6862945487022662680606) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763637916) (lf 9445732842930482954254) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3547567)) (node (node (lf 5838675991) (lf 116561655914580) (lf 5838675991) (lf 5838675991)) (node (lf 4228243487) (lf 1080980470076440616) (lf 4228243487) (lf 4228243487)) (node (lf 197918938923048) (lf 120959433146436) (lf 197918938923048) (lf 197918938923048)) (lf 3162439)) (node (node (lf 12684861581) (lf 1117018061242564708) (lf 12684861581) (lf 12684861581)) (node (lf 1794253) (lf 1135023662652194900) (lf 1794253) (lf 1794253)) (lf 2056419) (lf 878300893584719896)) (node (node (lf 3825541129) (lf 9298122867041077215256) (lf 3825541129) (lf 3825541129)) (node (lf 12544308438262509879316) (lf 8117234002149041668108) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304224522429) (lf 963877533244899358)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954855489308098600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 7822176177757792567324) (lf 131404458745999) (lf 131404458745999)) (node (lf 999917328870719638) (lf 103363488743436) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304358756543)) (node (node (lf 11610988677) (lf 1135006071473012788) (lf 11610988677) (lf 11610988677)) (node (lf 33539064504365) (lf 8412553054010376405022) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530023070) (lf 120956211920916) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3375385)) (node (node (lf 12416393365) (lf 1026937272601968724) (lf 12416393365) (lf 12416393365)) (node (lf 12953559225) (lf 8486313017503677579310) (lf 12953559225) (lf 12953559225)) (node (lf 139104396091627) (lf 114362497499206) (lf 139104396091627) (lf 139104396091627)) (lf 3277149)) (node (node (lf 14966579343) (lf 1144052853146370172) (lf 14966579343) (lf 14966579343)) (node (lf 14832738445) (lf 8117206978352254140424) (lf 14832738445) (lf 14832738445)) (lf 16980549845) (lf 1135014318682636312))) (node (node (node (lf 1089541) (lf 878300894926897196) (lf 1089541) (lf 1089541)) (node (lf 134153036538004) (lf 6862972507520915324956) (lf 134153036538004) (lf 134153036538004)) (node (lf 136353670561944) (lf 8781641047976964751372) (lf 136353670561944) (lf 136353670561944)) (lf 70926889590849)) (node (node (lf 114358739894408) (lf 131954483085370) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115557187765) (lf 9298194927933650157598) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 103364428267546) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 8043618172539877081226) (lf 131955757768790) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172896167502018) (lf 9297996781644673400884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503584176538181550126) (lf 8191345268403510935620) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3309935)) (node (node (lf 15167963299) (lf 900806797093486616) (lf 15167963299) (lf 15167963299)) (node (lf 14966972615) (lf 129751499767816) (lf 14966972615) (lf 14966972615)) (lf 17114833147) (lf 864776894858919964))) (node (node (node (lf 1105927) (lf 1135014320024813612) (lf 1105927) (lf 1105927)) (node (lf 4362543145) (lf 9150422815860589019164) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057749) (lf 120955809267726) (lf 68725987057749) (lf 68725987057749)) (lf 1157564759124345024)) (node (node (lf 99516339658901) (lf 1026927930309902400) (lf 99516339658901) (lf 99516339658901)) (node (lf 7084401006900703232156) (lf 837761896110571560) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143526599) (lf 1622086) (lf 131407143526599) (lf 131407143526599)) (lf 3350935)) (node (node (lf 10537361557) (lf 136348770959456) (lf 10537361557) (lf 10537361557)) (node (lf 110514274869385) (lf 9150611983537613340730) (lf 110514274869385) (lf 110514274869385)) (lf 140753663541484) (lf 3359103)) (node (node (lf 6912532487) (lf 900822190256504856) (lf 6912532487) (lf 6912532487)) (node (lf 1080978823360118984) (lf 9445732839631948070920) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 114852565098911132447113276) (lf 1116999920441557020))) (node (node (node (lf 1188972293469052934) (lf 878304193998700596) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 9150449853405299277976) (lf 9150341752166807830558) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 7674539170375017906196) (lf 69825498701911) (lf 69825498701911)) (lf 3227913)) (node (node (lf 14429708439) (lf 13423370336) (lf 14429708439) (lf 14429708439)) (node (lf 12953575599) (lf 8486529186987256873000) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 122059079008326) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 121506572181645) (lf 1144039659006836836) (lf 121506572181645) (lf 121506572181645)) (node (lf 1794255) (lf 138554572243040) (lf 1794255) (lf 1794255)) (lf 2007157) (lf 878307490654584856)) (node (node (lf 101166412513416) (lf 8486529178191163850776) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832804037) (lf 6936669403027247153164) (lf 14832804037) (lf 14832804037)) (lf 139104127525053) (lf 1116979578335592478)))) (node (node (node (node (lf 1335429) (lf 107213658783784) (lf 1335429) (lf 1335429)) (node (lf 130854635823246) (lf 1080956280014962716) (lf 130854635823246) (lf 130854635823246)) (node (lf 16711868617) (lf 120955675049996) (lf 16711868617) (lf 16711868617)) (lf 1153061709118554302)) (node (node (lf 1171471) (lf 864793392365174842) (lf 1171471) (lf 1171471)) (node (lf 68723570860077) (lf 109961766764574) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329681) (lf 7305757411287486660628) (lf 70925010329681) (lf 70925010329681)) (lf 3522841)) (node (node (lf 1515673) (lf 131955623551060) (lf 1515673) (lf 1515673)) (node (lf 565315) (lf 8486340039101441851438) (lf 565315) (lf 565315)) (node (lf 132507057627309) (lf 130855172161606) (lf 132507057627309) (lf 132507057627309)) (lf 3318163)) (node (node (lf 8191210140077751713934) (lf 6420169582758764707864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (lf 16443416757) (lf 878288799225069596))) (node (node (node (lf 4630585349) (lf 878307491996762156) (lf 4630585349) (lf 4630585349)) (node (lf 1564857) (lf 9297942725255005323292) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 5682263785514463297550) (lf 6376087579) (lf 6376087579)) (lf 141304359002353)) (node (node (lf 10403094675) (lf 1135014320964337722) (lf 10403094675) (lf 10403094675)) (node (lf 103916399599773) (lf 7822194198753371848744) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693637) (lf 120956614574106) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 51129237069845) (lf 1135024763170685014) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412670172895966150788) (lf 1135006070466150452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203907735759) (lf 8781650085962545086532) (lf 140203907735759) (lf 140203907735759)) (lf 3408249)) (node (node (lf 6778363945) (lf 9297870665461944008728) (lf 6778363945) (lf 6778363945)) (node (lf 14966972559) (lf 120955406614536) (lf 14966972559) (lf 14966972559)) (lf 17114816747) (lf 954848892238331932))) (node (node (node (lf 10134560903) (lf 864786795295408174) (lf 10134560903) (lf 10134560903)) (node (lf 8120639529) (lf 1035913683048071196) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 7231970431693979353102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 131954483134528) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9298010295745849426076) (lf 9297996775047603634216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 127008761233574) (lf 1933420) (lf 127008761233574) (lf 127008761233574)) (lf 3522881)) (node (node (lf 86322065875085) (lf 138546787385411) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495625) (lf 131954281021504) (lf 13490495625) (lf 13490495625)) (lf 140753663525072) (lf 3539327)) (node (node (lf 11745419427) (lf 8486340027006813945880) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 8190993956846249820172) (lf 14698602707) (lf 14698602707)) (lf 139105067180253) (lf 1144021518205829148))) (node (node (node (lf 7379454317793297612932) (lf 109964250480692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 138001528627387) (lf 7895990176750040891422) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364418591) (lf 9445426601454356086804) (lf 69825364418591) (lf 69825364418591)) (lf 3195149)) (node (node (lf 13745439023113) (lf 126457260564582) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 6862999537914772619308) (lf 12819325087) (lf 12819325087)) (node (lf 15906726115) (lf 130855843250256) (lf 15906726115) (lf 15906726115)) (lf 3178833)) (node (node (lf 52228882915343) (lf 1135033559263707238) (lf 52228882915343) (lf 52228882915343)) (node (lf 1925315) (lf 9298276031209849946212) (lf 1925315) (lf 1925315)) (lf 8121131061) (lf 963853892469833752)) (node (node (lf 7315365933) (lf 6198817663272125448220) (lf 7315365933) (lf 7315365933)) (node (lf 14295802005) (lf 8191048000041778364428) (lf 14295802005) (lf 14295802005)) (lf 9445872513899808129212) (lf 1144001176099864606)))) (node (node (node (node (lf 1597575) (lf 131952670761000) (lf 1597575) (lf 1597575)) (node (lf 4094074901) (lf 6862963500321660567580) (lf 4094074901) (lf 4094074901)) (node (lf 14295834777) (lf 140746884644876) (lf 14295834777) (lf 14295834777)) (lf 2105473)) (node (node (lf 11745353871) (lf 954865384912748602) (lf 11745353871) (lf 11745353871)) (node (lf 68723839311925) (lf 9298122870339612098590) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088905808) (lf 8117504222524730900500) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3440925)) (node (node (lf 85232590831888008332066826) (lf 1135023663659057236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1728707) (lf 9298194936729743179822) (lf 1728707) (lf 1728707)) (node (lf 8855504637150434525356) (lf 122060555403356) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3514795)) (node (node (lf 12953313433) (lf 7895909108658213191704) (lf 12953313433) (lf 12953313433)) (node (lf 7449731143) (lf 7231817306008113594376) (lf 7449731143) (lf 7449731143)) (lf 16712114361) (lf 783712100156669963))) (node (node (node (lf 172037) (lf 107213927219244) (lf 172037) (lf 172037)) (node (lf 1564823) (lf 810733701276532764) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 7305577264003856629774) (lf 14832853147) (lf 14832853147)) (lf 141304358904001)) (node (node (lf 46730922074131) (lf 109964250579008) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115557138589) (lf 6862972514117985091624) (lf 106115557138589) (lf 106115557138589)) (node (lf 134156258156770) (lf 8117414153830718210074) (lf 134156258156770) (lf 134156258156770)) (lf 3408183)) (node (node (lf 33537050976269) (lf 125353654517856) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 9298023806540972556346) (lf 127008023060679) (lf 127008023060679)) (node (lf 9372026984762366017742) (lf 8781650087062056714310) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539321)) (node (node (lf 10773348923201055637508) (lf 8486258962213521129496) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 184724396580942) (lf 7305793433487435923464) (lf 184724396580942) (lf 184724396580942)) (lf 9372081034554964132026) (lf 107212853477404))) (node (node (node (lf 11208351879) (lf 95666840535086) (lf 11208351879) (lf 11208351879)) (node (lf 12416622745) (lf 9150611967044938924060) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 8117459183229922230286) (lf 139103053717661) (lf 139103053717661)) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 1135014321366990912) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592287) (lf 9371810772940340330536) (lf 4362592287) (lf 4362592287)) (node (lf 6913040425) (lf 122058407919676) (lf 6913040425) (lf 6913040425)) (lf 3227973)) (node (node (lf 121508719730843) (lf 1035953267949748324) (lf 121508719730843) (lf 121508719730843)) (node (lf 876635) (lf 138551887888480) (lf 876635) (lf 876635)) (lf 1666398940121808978) (lf 878288798956634136)) (node (node (lf 8486285992611741450374) (lf 109961364111384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 81373255860236) (lf 1744981) (lf 1744981)) (lf 141304224719069) (lf 837756401438113822))) (node (node (node (lf 1155211) (lf 107214464090164) (lf 1155211) (lf 1155211)) (node (lf 1126004373065261210) (lf 7822230222052832739358) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 105785658228184424395685918) (lf 122055723565076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326221)) (node (node (lf 10330428896601853558792) (lf 136352865214584) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 7084387488397454164012) (lf 17114325151) (lf 17114325151)) (node (lf 1126030764565946594) (lf 120958896275516) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293521)) (node (node (lf 10551960982613777399830) (lf 138554572365948) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8634058124478226382986) (lf 5460866824533992112136) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 7852564565) (lf 1026904287253135384)) (node (node (lf 12617883788) (lf 7895918118056491204636) (lf 12617883788) (lf 12617883788)) (node (lf 1761367) (lf 1146892) (lf 1761367) (lf 1761367)) (lf 70927023726687) (lf 783718703467708456))))) (node (node (node (node (node (lf 155655) (lf 878307491728326696) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 6641584557038233780252) (lf 1433647) (lf 1433647)) (node (lf 14967038151) (lf 122055186694156) (lf 14967038151) (lf 14967038151)) (lf 141304358985951)) (node (node (lf 1206988890263601156) (lf 131954483036212) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35738222026797) (lf 900822190659158046) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144036915530088654) (lf 107762072190996) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3391763)) (node (node (lf 10268893333) (lf 963886877818667092) (lf 10268893333) (lf 10268893333)) (node (lf 1441222253865320504) (lf 954857685445673004) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1639378441399517228) (lf 122058944790596) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3424599)) (node (node (lf 10671546511) (lf 1135043458626453624) (lf 10671546511) (lf 10671546511)) (node (lf 15906480325) (lf 5460875831733246869512) (lf 15906480325) (lf 15906480325)) (lf 16712114389) (lf 1116976279800709144))) (node (node (node (lf 1597587) (lf 1135014319756378152) (lf 1597587) (lf 1597587)) (node (lf 134153036562613) (lf 1080958479038251036) (lf 134153036562613) (lf 134153036562613)) (node (lf 136353804877976) (lf 8117504218126684389388) (lf 136353804877976) (lf 136353804877976)) (lf 70927023808577)) (node (node (lf 1155209) (lf 1026922978950807610) (lf 1155209) (lf 1155209)) (node (lf 68723570810925) (lf 8486529181489698734110) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504007331) (lf 1261594) (lf 15504007331) (lf 15504007331)) (lf 3490079)) (node (node (lf 8043492070650799079562) (lf 117660831187030) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459221259480481796) (lf 837768493180338228) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438291503) (lf 130857722298476) (lf 69826438291503) (lf 69826438291503)) (lf 3244397)) (node (node (lf 1581209) (lf 6420178589958019465240) (lf 1581209) (lf 1581209)) (node (lf 14027448519) (lf 108860778528776) (lf 14027448519) (lf 14027448519)) (lf 8389615675) (lf 878300893853155356))) (node (node (node (lf 10000375941) (lf 131954482970668) (lf 10000375941) (lf 10000375941)) (node (lf 3825639465) (lf 900822190524940316) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 107761669537806) (lf 16846119067) (lf 16846119067)) (lf 1157564759124410608)) (node (node (lf 46732801187861) (lf 105562445185088) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100905971885) (lf 1080962877890134056) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 8191345245313766752282) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 10478164998020038606868) (lf 16107266144) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8486466154191170060422) (lf 1035930175722487866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192107217) (lf 3416479)) (node (node (lf 6912548903) (lf 810731502253277208) (lf 6912548903) (lf 6912548903)) (node (lf 16174948559) (lf 9445624753240890982408) (lf 16174948559) (lf 16174948559)) (lf 68726792364093) (lf 131951865454620))) (node (node (node (lf 9740061028098481635332) (lf 1116988374428614702) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416524441) (lf 756691605259616286) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 84672327663636) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3383707)) (node (node (lf 5838725143) (lf 117661167083606) (lf 5838725143) (lf 5838725143)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 197920146898984) (lf 129755526299716) (lf 197920146898984) (lf 197920146898984)) (lf 3211591)) (node (node (lf 14832345229) (lf 1117018065000661092) (lf 14832345229) (lf 14832345229)) (node (lf 1925325) (lf 1117018059967332448) (lf 1925325) (lf 1925325)) (lf 2056403) (lf 837753102903230488)) (node (node (lf 335881) (lf 131951596666904) (lf 335881) (lf 335881)) (node (lf 14832804051) (lf 8781316788803793485836) (lf 14832804051) (lf 14832804051)) (lf 139104664527069) (lf 86870747512862)))) (node (node (node (node (lf 1106053) (lf 954870334661230632) (lf 1106053) (lf 1106053)) (node (lf 104465350049934) (lf 756690505747988508) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430150857) (lf 107761535320076) (lf 14430150857) (lf 14430150857)) (lf 140204578824415)) (node (node (lf 11611119757) (lf 1135014320561684532) (lf 11611119757) (lf 11611119757)) (node (lf 33539064504349) (lf 8486340030305348829214) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915261587614) (lf 122055723565076) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3408153)) (node (node (lf 1253525) (lf 1026937276360065108) (lf 1253525) (lf 1253525)) (node (lf 17248559293) (lf 9297969756748374245422) (lf 17248559293) (lf 17248559293)) (node (lf 139104396091621) (lf 120959567364166) (lf 139104396091621) (lf 139104396091621)) (lf 3342685)) (node (node (lf 14966841503) (lf 1144052856904466556) (lf 14966841503) (lf 14966841503)) (node (lf 15906480269) (lf 9445372551661757775880) (lf 15906480269) (lf 15906480269)) (lf 16980549813) (lf 1143997877564981272))) (node (node (node (lf 872488965) (lf 837764098019508268) (lf 872488965) (lf 872488965)) (node (lf 466967) (lf 7895990175650529263644) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 9445723834631716569100) (lf 1794139) (lf 1794139)) (lf 70926889394241)) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 106115557187757) (lf 9298275992726942973982) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693637) (lf 107762474844186) (lf 7315693637) (lf 7315693637)) (lf 3408175)) (node (node (lf 1286173) (lf 131955758227542) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 9298023803242437673012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203907735787) (lf 8707854102468317904964) (lf 140203907735787) (lf 140203907735787)) (lf 3391859)) (node (node (lf 3557105699) (lf 7822131139562495524888) (lf 3557105699) (lf 3557105699)) (node (lf 16040714439) (lf 140746616209416) (lf 16040714439) (lf 16040714439)) (lf 16980599019) (lf 878307490923020316))) (node (node (node (lf 1006706695) (lf 1144008872681259052) (lf 1006706695) (lf 1006706695)) (node (lf 4362543129) (lf 9297996768450533867548) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 122055320911886) (lf 53332555767837) (lf 53332555767837)) (lf 1157564758855909568)) (node (node (lf 117108525703317) (lf 1035933476740448320) (lf 117108525703317) (lf 117108525703317)) (node (lf 9298023808194401697964) (lf 8412553059507934543912) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 1704016) (lf 131407143297191) (lf 131407143297191)) (lf 3375425)) (node (node (lf 10537361549) (lf 136352529055840) (lf 10537361549) (lf 10537361549)) (node (lf 14027399367) (lf 9150620990736868098106) (lf 14027399367) (lf 14027399367)) (lf 132507124990160) (lf 3383707)) (node (node (lf 11342766243) (lf 7822257240352062128152) (lf 11342766243) (lf 11342766243)) (node (lf 5839167571) (lf 78074720927756) (lf 5839167571) (lf 5839167571)) (lf 141304224768237) (lf 1134992877333479452))) (node (node (node (lf 1188972293469052932) (lf 864790093830291508) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1414197357364871227) (lf 9297915704756752678942) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 53332690001951) (lf 8117261028144852451348) (lf 53332690001951) (lf 53332690001951)) (lf 3293449)) (node (node (lf 14429642887) (lf 125357748478052) (lf 14429642887) (lf 14429642887)) (node (lf 12953575583) (lf 1144046258022760488) (lf 12953575583) (lf 12953575583)) (node (lf 7449960547) (lf 129755660517446) (lf 7449960547) (lf 7449960547)) (lf 3195211)) (node (node (lf 121508719730837) (lf 131956831969382) (lf 121508719730837) (lf 121508719730837)) (node (lf 1925327) (lf 139654083887200) (lf 1925327) (lf 1925327)) (lf 8389599349) (lf 109961364463640)) (node (node (lf 12349415560) (lf 9150620972045170425880) (lf 12349415560) (lf 12349415560)) (node (lf 16443482325) (lf 7305604284502109274124) (lf 16443482325) (lf 16443482325)) (lf 9445872513900345131228) (lf 1116999920575774750)))) (node (node (node (node (lf 1597573) (lf 1026913083346157608) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 9150341751067296202780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430052505) (lf 122055186694156) (lf 14430052505) (lf 14430052505)) (lf 1153061709118423230)) (node (node (lf 25840603750407) (lf 878307492936286266) (lf 25840603750407) (lf 25840603750407)) (node (lf 68723570860061) (lf 954849988864278558) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 8117414150532183326740) (lf 70925010313297) (lf 70925010313297)) (lf 3162395)) (node (node (lf 1269787) (lf 131955624009812) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 9150422825756193669166) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 120960238452816) (lf 139104127590573) (lf 139104127590573)) (lf 3375457)) (node (node (lf 1302685) (lf 6641530511643681980440) (lf 1302685) (lf 1302685)) (node (lf 7449747535) (lf 7305577260705321746440) (lf 7449747535) (lf 7449747535)) (lf 2039929) (lf 756690508633669660))) (node (node (node (lf 1409392645) (lf 109964250415148) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 6862999529118679597084) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 81373390077966) (lf 14967087323) (lf 14967087323)) (lf 141304359002305)) (node (node (lf 14161191059) (lf 1144016569262653498) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021037) (lf 774711501327269928) (lf 139100906021037) (lf 139100906021037)) (node (lf 130307497681093) (lf 122056126218266) (lf 130307497681093) (lf 130307497681093)) (lf 3424565)) (node (node (lf 33537051025421) (lf 1135024766928781398) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027664488512300269574) (lf 9150620987438333214772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203907735727) (lf 9445732872617296904260) (lf 140203907735727) (lf 140203907735727)) (lf 3424633)) (node (node (lf 6778429481) (lf 6346436649659320827928) (lf 6778429481) (lf 6778429481)) (node (lf 16040714383) (lf 122054918258696) (lf 16040714383) (lf 16040714383)) (lf 17114816731) (lf 954870333855924252))) (node (node (node (lf 11208302727) (lf 109964250431534) (lf 11208302727) (lf 11208302727)) (node (lf 8120639513) (lf 131951865102364) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 8117450176030667472910) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3227907)) (node (node (lf 7822122132367603810436) (lf 1116998270033264704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9298023808193998979228) (lf 900825489865179176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130857387475110) (lf 1949806) (lf 130857387475110) (lf 130857387475110)) (lf 3547567)) (node (node (lf 103914386186389) (lf 138551552344160) (lf 103914386186389) (lf 103914386186389)) (node (lf 14027399305) (lf 1117024661869101120) (lf 14027399305) (lf 14027399305)) (lf 1007733) (lf 702645114081869848)) (node (node (lf 15503515811) (lf 9150422813661565763608) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 9445372553860781031436) (lf 14430134419) (lf 14430134419)) (lf 139105067180221) (lf 756691608145297438))) (node (node (node (lf 106507) (lf 954870335466537012) (lf 106507) (lf 106507)) (node (lf 138001394393243) (lf 783713203023888414) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 1212436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244301)) (node (node (lf 10330428896601853558792) (lf 16107765899) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325179) (lf 7084360466799689891884) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 129757136912476) (lf 16846266603) (lf 16846266603)) (lf 3211601)) (node (node (lf 52228882882575) (lf 1135033563021803622) (lf 52228882882575) (lf 52228882882575)) (node (lf 1925339) (lf 9298276032309361573990) (lf 1925339) (lf 1925339)) (lf 8389566565) (lf 963877532842246168)) (node (node (lf 7315234829) (lf 6420178592157042720796) (lf 7315234829) (lf 7315234829)) (node (lf 16443416725) (lf 8707556834106585333772) (lf 16443416725) (lf 16443416725)) (lf 9335178535360133824700) (lf 1144021518340046878)))) (node (node (node (node (lf 1204363) (lf 131954482937896) (lf 1204363) (lf 1204363)) (node (lf 11363716799950966136852) (lf 7084324429206577840156) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711852185) (lf 8117414146134136815628) (lf 16711852185) (lf 16711852185)) (lf 70927023841401)) (node (node (lf 7600842271574514024582) (lf 963872584167505978) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738221912093) (lf 1035914782559698974) (lf 35738221912093) (lf 35738221912093)) (node (lf 6913040483) (lf 8191345242015231868948) (lf 6913040483) (lf 6913040483)) (lf 3490077)) (node (node (lf 85232590957988797898440714) (lf 1135023667417153620) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1859779) (lf 7084387492795500675124) (lf 1859779) (lf 1859779)) (node (lf 9298240007368015970476) (lf 129757136912476) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539297)) (node (node (lf 1581215) (lf 702645111196188696) (lf 1581215) (lf 1581215)) (node (lf 5302181903) (lf 7305604282303086018568) (lf 5302181903) (lf 5302181903)) (lf 17249018041) (lf 783712106397941788))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 4630683653) (lf 4630683653)) (node (lf 1368215) (lf 8486313007608072929308) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 8191020979543525720078) (lf 14967070931) (lf 14967070931)) (lf 141304224751857)) (node (node (lf 29139004497941) (lf 954868683447631936) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472885) (lf 9150368779262130241576) (lf 139101174472885) (lf 139101174472885)) (node (lf 129757741859012) (lf 8191201130125690634266) (lf 129757741859012) (lf 129757741859012)) (lf 3424567)) (node (node (lf 51129237020685) (lf 125357412614240) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007083520135) (lf 1026930678686318650) (lf 127007083520135) (lf 127007083520135)) (node (lf 8855513644349823500462) (lf 8707863116264642429008) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3187075)) (node (node (lf 10773348927599370584068) (lf 9150341748868272947224) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 184724396580942) (lf 8117450172732132589576) (lf 184724396580942) (lf 184724396580942)) (lf 2072701) (lf 1026906486276390940))) (node (node (node (lf 13355835527) (lf 107214061436974) (lf 13355835527) (lf 13355835527)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763703500) (lf 8191246159524894654478) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3416479)) (node (node (lf 7822230220957885309060) (lf 1144019867797536832) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523358271) (lf 109962437853224) (lf 8523358271) (lf 8523358271)) (node (lf 8121016361) (lf 129754989428796) (lf 8121016361) (lf 8121016361)) (lf 3260741)) (node (node (lf 10537312397) (lf 1035953271707844708) (lf 10537312397) (lf 10537312397)) (node (lf 12175328519692063621130) (lf 131956697792612) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056437) (lf 756688309610414104)) (node (node (lf 1384489) (lf 1135017067461705752) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 6936642381429482881036) (lf 51132995625029) (lf 51132995625029)) (lf 141304224719037) (lf 109961767116830))) (node (node (node (lf 1171595) (lf 1026919680415924276) (lf 1171595) (lf 1171595)) (node (lf 137451571470490) (lf 810734800788160542) (lf 137451571470490) (lf 137451571470490)) (node (lf 140202699612375) (lf 129752305074196) (lf 140202699612375) (lf 140202699612375)) (lf 3162383)) (node (node (lf 1261038683667218440) (lf 138551888011388) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9371810785588751483038) (lf 900822191598682156) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1941613) (lf 129754989428796) (lf 1941613) (lf 1941613)) (lf 3342673)) (node (node (lf 10551960982613777367054) (lf 138554572824700) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14027432133) (lf 76974940848136) (lf 14027432133) (lf 14027432133)) (lf 7852564533) (lf 1026927927625547800)) (node (node (lf 15839109260) (lf 711654509474201628) (lf 15839109260) (lf 15839109260)) (node (lf 1540282755446358038) (lf 107761535320076) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 14093889002893577404510) (lf 810740301231980584))))) (node (node (node (node (node (lf 286727) (lf 109962438205480) (lf 286727) (lf 286727)) (node (lf 1360147564766552102) (lf 6862945485923151052828) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14967038103) (lf 129751768203276) (lf 14967038103) (lf 14967038103)) (lf 141304358887647)) (node (node (lf 1206988891270258698) (lf 1116991672963498036) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35738222026781) (lf 7822257243650597011486) (lf 35738222026781) (lf 35738222026781)) (node (lf 1004422578034032798) (lf 108861583835156) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227925)) (node (node (lf 1253527) (lf 116557561462868) (lf 1253527) (lf 1253527)) (node (lf 12953575613) (lf 9298113870836938735660) (lf 12953575613) (lf 12953575613)) (node (lf 1639378441399468076) (lf 129755526299716) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3490135)) (node (node (lf 14966579351) (lf 1144050654123114616) (lf 14966579351) (lf 14966579351)) (node (lf 13758931085) (lf 78074452492296) (lf 13758931085) (lf 13758931085)) (lf 16712114357) (lf 1116999920173121560))) (node (node (node (lf 1597603) (lf 1144006673658003496) (lf 1597603) (lf 1597603)) (node (lf 1098981675520925844) (lf 9297933718055750565916) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1117010369560772760) (lf 8191291194421656813580) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023611969)) (node (node (lf 1712269) (lf 1035930178205564986) (lf 1712269) (lf 1712269)) (node (lf 68723570810909) (lf 9150611968144450551838) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772442787) (lf 103364428267546) (lf 15772442787) (lf 15772442787)) (lf 3227941)) (node (node (lf 8043618172539944263818) (lf 1026938372113596502) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11953940565910645915652) (lf 8486340042399976734772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584176538450182222) (lf 8117450201319434911804) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3309933)) (node (node (lf 105563720745112) (lf 6641539518842936737816) (lf 105563720745112) (lf 105563720745112)) (node (lf 14966989007) (lf 114358336749576) (lf 14966989007) (lf 14966989007)) (lf 8523833403) (lf 837755301926486044))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 13221601413) (lf 13221601413)) (node (lf 3825639449) (lf 837755299040804892) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 108861181181966) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9482770506747171700928)) (node (node (lf 83418980732527781374738436) (lf 107215269396544) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139100905971869) (lf 9150395800859894513704) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449927751) (lf 1540156) (lf 7449927751) (lf 7449927751)) (lf 3440955)) (node (node (lf 10478164998020038606860) (lf 16106913859) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8486466157489704943750) (lf 131953878368314) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 141303419363537) (lf 3441021)) (node (node (lf 6912532515) (lf 8486313005409049673752) (lf 6912532515) (lf 6912532515)) (node (lf 16174948557) (lf 8191345235418162102280) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672658419804) (lf 131954482839580))) (node (node (node (lf 1188963496369373188) (lf 1135002772938129454) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16711622825) (lf 8412471989217083588638) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616360984732) (lf 84672327663636) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3178761)) (node (node (lf 14429659287) (lf 117661167542358) (lf 14429659287) (lf 14429659287)) (node (lf 8523341855) (lf 1134999473396383784) (lf 8523341855) (lf 8523341855)) (node (lf 197920146882600) (lf 114362497499206) (lf 197920146882600) (lf 197920146882600)) (lf 3227975)) (node (node (lf 14832607389) (lf 1135032459752079460) (lf 14832607389) (lf 14832607389)) (node (lf 1679499) (lf 1117019159478976608) (lf 1679499) (lf 1679499)) (lf 1859795) (lf 878304192119652376)) (node (node (lf 12349415590) (lf 1116976278525444120) (lf 12349415590) (lf 12349415590)) (node (lf 14295916741) (lf 9445399575458545303564) (lf 14295916741) (lf 14295916741)) (lf 139104664527037) (lf 107212987695134)))) (node (node (node (node (lf 1138821) (lf 963862688562855976) (lf 1138821) (lf 1138821)) (node (lf 130854635823270) (lf 8412471988117571960860) (lf 130854635823270) (lf 130854635823270)) (node (lf 16711868629) (lf 108861046964236) (lf 16711868629) (lf 16711868629)) (lf 140203773386943)) (node (node (lf 13758734477) (lf 1144013270727770164) (lf 13758734477) (lf 13758734477)) (node (lf 68723570860085) (lf 9150422816960100646942) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 129752305074196) (lf 53332690051153) (lf 53332690051153)) (lf 3424537)) (node (node (lf 10268876937) (lf 1035944471856726100) (lf 10268876937) (lf 10268876937)) (node (lf 17248559289) (lf 837765194645454894) (lf 17248559289) (lf 17248559289)) (node (lf 132507057823917) (lf 122059079008326) (lf 132507057823917) (lf 132507057823917)) (lf 3162463)) (node (node (lf 122606218076303) (lf 5829873772398985314328) (lf 122606218076303) (lf 122606218076303)) (node (lf 8707854109071898083468) (lf 5682263782215928414216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547861) (lf 1144021517937393688))) (node (node (node (lf 1409359877) (lf 878304193461829676) (lf 1409359877) (lf 1409359877)) (node (lf 516119) (lf 783712103512260636) (lf 516119) (lf 516119)) (node (lf 6376104027) (lf 8707863078881247084556) (lf 6376104027) (lf 6376104027)) (lf 70926620958785)) (node (node (lf 10109185061857406386195) (lf 1116999922454822970) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 139101174472891) (lf 6641602578033813061672) (lf 139101174472891) (lf 139101174472891)) (node (lf 893029) (lf 108861986488346) (lf 893029) (lf 893029)) (lf 3440943)) (node (node (lf 15944730714125) (lf 1117010364661170262) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 954862083492184116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735783) (lf 9445723865418042146884) (lf 140203907735783) (lf 140203907735783)) (lf 3252619)) (node (node (lf 6778331171) (lf 711652310450946072) (lf 6778331171) (lf 6778331171)) (node (lf 13893165199) (lf 107761266884616) (lf 13893165199) (lf 13893165199)) (lf 16980599003) (lf 109961632899100))) (node (node (node (lf 4764803079) (lf 1144021519279570988) (lf 4764803079) (lf 4764803079)) (node (lf 8120705081) (lf 1080969474154692636) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 129751902421006) (lf 68725987057693) (lf 68725987057693)) (lf 1157563659344281792)) (node (node (lf 117110136316053) (lf 1035935129564659776) (lf 117110136316053) (lf 117110136316053)) (node (lf 9298023808194401697948) (lf 8486340035802906968104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130857387704518) (lf 1802332) (lf 130857387704518) (lf 130857387704518)) (lf 3408193)) (node (node (lf 12684861595) (lf 138546787385355) (lf 12684861595) (lf 12684861595)) (node (lf 13490512009) (lf 9298194943326812946490) (lf 13490512009) (lf 13490512009)) (lf 1153054011731837136) (lf 3408255)) (node (node (lf 11745435815) (lf 7896044216647034552344) (lf 11745435815) (lf 11745435815)) (node (lf 14430150867) (lf 7231763265011608305676) (lf 14430150867) (lf 14430150867)) (lf 141304224768221) (lf 1135014318951071772))) (node (node (node (lf 13490135177) (lf 878307492533633076) (lf 13490135177) (lf 13490135177)) (node (lf 11585104751533025091610) (lf 6641611579735509680158) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 69825498701855) (lf 8707556838504631844884) (lf 69825498701855) (lf 69825498701855)) (lf 3326217)) (node (node (lf 7895918115861830975622) (lf 125357748936804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 9298275998224501112872) (lf 17114341567) (lf 17114341567)) (node (lf 8255299691) (lf 140750776959046) (lf 8255299691) (lf 8255299691)) (lf 3260747)) (node (node (lf 8117414155484147122316) (lf 1117019160754192486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1695883) (lf 1144050653250650208) (lf 1695883) (lf 1695883)) (lf 8121131109) (lf 109964250251288)) (node (node (lf 1417261) (lf 9298194924635115274264) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 7674539165976971395084) (lf 14832803989) (lf 14832803989)) (lf 9445872513900345131196) (lf 1134993976845107230)))) (node (node (node (node (lf 1138823) (lf 1026927928699289640) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 9297915703657241051164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868569) (lf 129751768203276) (lf 16711868569) (lf 16711868569)) (lf 1153061708313116862)) (node (node (lf 9961593097067773902854) (lf 109963646165050) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738221977645) (lf 963857188119035934) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585320401457348688) (lf 8117450179329202356244) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195163)) (node (node (lf 32437673631771) (lf 1117009265149542484) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 8486529190285791756334) (lf 1614019) (lf 1614019)) (node (lf 9298240007368016167116) (lf 122059750096976) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440993)) (node (node (lf 12953313437) (lf 6862891440528599253016) (lf 12953313437) (lf 12953313437)) (node (lf 5436465167) (lf 8191020976244990836744) (lf 5436465167) (lf 5436465167)) (lf 1693423836756607032) (lf 878294296783290396))) (node (node (node (lf 106501) (lf 954857688331354156) (lf 106501) (lf 106501)) (node (lf 1515671) (lf 7084360458003596869660) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 6936642382528994508814) (lf 14832853203) (lf 14832853203)) (lf 141304358969585)) (node (node (lf 945840594210685075) (lf 1144021520219095098) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 139100906021021) (lf 9297933724652820332584) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081079493) (lf 129752707727386) (lf 134706081079493) (lf 134706081079493)) (lf 3506485)) (node (node (lf 51129237069837) (lf 1144031962425442390) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027736546106338197510) (lf 9298194940028278063156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411994799) (lf 8191291226307494019142) (lf 131407411994799) (lf 131407411994799)) (lf 3449251)) (node (node (lf 6778429485) (lf 6641584554839210524696) (lf 6778429485) (lf 6778429485)) (node (lf 8781650092566125265038) (lf 129751499767816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114816699) (lf 963877533110681628))) (node (node (node (lf 13355786375) (lf 954858787842981934) (lf 13355786375) (lf 13355786375)) (node (lf 12953526453) (lf 1144000075715575836) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 8191237152325639897102) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3252619)) (node (node (lf 7822230220957885309074) (lf 1116999922857476160) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592315) (lf 864783493874843688) (lf 4362592315) (lf 4362592315)) (node (lf 1071983720075411622) (lf 2097280) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178821)) (node (node (lf 121506572230805) (lf 139647305891936) (lf 121506572230805) (lf 121506572230805)) (node (lf 936859236700815496) (lf 1144046259633373248) (lf 936859236700815496) (lf 936859236700815496)) (lf 958547) (lf 878287699444989976)) (node (node (lf 15503581351) (lf 9297996766251510611992) (lf 15503581351) (lf 15503581351)) (node (lf 14698569875) (lf 5682263784414951669772) (lf 14698569875) (lf 14698569875)) (lf 139105067049149) (lf 774706006654812190))) (node (node (node (lf 122891) (lf 963869285632622644) (lf 122891) (lf 122891)) (node (lf 104466222637210) (lf 6862999530218191224862) (lf 104466222637210) (lf 104466222637210)) (node (lf 105784551419033653416149022) (lf 103364025614356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260685)) (node (node (lf 1261021641035644936) (lf 16107765955) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819226783) (lf 900818893063749676) (lf 12819226783) (lf 12819226783)) (node (lf 16040943843) (lf 140752253354076) (lf 16040943843) (lf 16040943843)) (lf 3244369)) (node (node (lf 52231030431759) (lf 136355549110392) (lf 52231030431759) (lf 52231030431759)) (node (lf 1794187) (lf 1144050660901109880) (lf 1794187) (lf 1794187)) (lf 8389566549) (lf 83572212629528)) (node (node (lf 59927477723149) (lf 6641539521041959993372) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330671253) (lf 8781343810401557757964) (lf 121510330671253) (lf 121510330671253)) (lf 9445872510601273245884) (lf 774711504212951080)))) (node (node (node (node (lf 1335435) (lf 1116985075893731368) (lf 1335435) (lf 1335435)) (node (lf 103916265447573) (lf 900814493943431196) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711753881) (lf 7305793435686459179020) (lf 16711753881) (lf 16711753881)) (lf 70927023841377)) (node (node (lf 1171597) (lf 963877535123947578) (lf 1171597) (lf 1171597)) (node (lf 68723839311917) (lf 131951999320094) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504023779) (lf 8707854076080038838292) (lf 15504023779) (lf 15504023779)) (lf 3359007)) (node (node (lf 102815008792731) (lf 1144030862913814612) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 900822192135553076) (lf 1613893) (lf 1613893)) (node (lf 9298226494919463764140) (lf 130856648556636) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3359079)) (node (node (lf 1286297) (lf 8486204919017992585240) (lf 1286297) (lf 1286297)) (node (lf 7449862223) (lf 1114120) (lf 7449862223) (lf 7449862223)) (lf 140754200461496) (lf 783712101566103580))) (node (node (node (lf 565253) (lf 1026927928967725100) (lf 565253) (lf 565253)) (node (lf 104465954029718) (lf 9150395794262824747036) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846151899) (lf 6936669404126758780942) (lf 16846151899) (lf 16846151899)) (lf 141304224751809)) (node (node (lf 46731190542357) (lf 954870336271843392) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557073053) (lf 6862999535715749363752) (lf 106115557073053) (lf 106115557073053)) (node (lf 134155788370116) (lf 8117450182627737239578) (lf 134155788370116) (lf 134155788370116)) (lf 3506487)) (node (node (lf 51131384569877) (lf 126453166162016) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 1117002671233892410) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372026984762365821102) (lf 8781650092559614853200) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3219847)) (node (node (lf 10773348927599370633220) (lf 6862999526919656341528) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 22549241934) (lf 8191237149027105013768) (lf 22549241934) (lf 22549241934)) (lf 70926889492573) (lf 1026927927893983260))) (node (node (node (lf 13355901063) (lf 1026916381881040942) (lf 13355901063) (lf 13355901063)) (node (lf 12953526441) (lf 9298194926834138529820) (lf 12953526441) (lf 12953526441)) (node (lf 995415378645057692) (lf 8191345238716696985614) (lf 995415378645057692) (lf 995415378645057692)) (lf 3449251)) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 131954818482216) (lf 4228341807) (lf 4228341807)) (node (lf 8120999977) (lf 140750105870396) (lf 8120999977) (lf 8120999977)) (lf 3293509)) (node (node (lf 12684861589) (lf 131956697292900) (lf 12684861589) (lf 12684861589)) (node (lf 1695949) (lf 136355549610104) (lf 1695949) (lf 1695949)) (lf 2007267) (lf 878294296514854936)) (node (node (lf 2751782921) (lf 9298113859841822457880) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045637) (lf 7305577262904345001996) (lf 64327672045637) (lf 64327672045637)) (lf 141304224653533) (lf 109964250300446))) (node (node (node (lf 1269899) (lf 1026927929504596020) (lf 1269899) (lf 1269899)) (node (lf 137451705688218) (lf 8412526032412612132894) (lf 137451705688218) (lf 137451705688218)) (node (lf 122610245099679) (lf 130851816718356) (lf 122610245099679) (lf 122610245099679)) (lf 3211535)) (node (node (lf 1261038683667202056) (lf 138551888470140) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1581121) (lf 9297996777246626889772) (lf 1581121) (lf 1581121)) (node (lf 68726792478821) (lf 108864805060676) (lf 68726792478821) (lf 68726792478821)) (lf 3391829)) (node (node (lf 10671579279) (lf 139654083993726) (lf 10671579279) (lf 10671579279)) (node (lf 14832771277) (lf 76974940848136) (lf 14832771277) (lf 14832771277)) (lf 7852433461) (lf 1035911486507892760)) (node (node (lf 129754989961356) (lf 8486213928416270598172) (lf 129754989961356) (lf 129754989961356)) (node (lf 1540282755446259734) (lf 108861046964236) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 14093889002893577404478) (lf 878300894658461736))))))
set_option maxRecDepth 524288 in
private def p21697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ec6d387770c4e1e043c685ab0ad212a428685ed0bde1dfe0b3845e81f708cc122807f01c603ec483877f101e189c07e891f0d1616ac332827f0d72226c16b823081f7038c03f83cd0afe030c07d868b0d1a199432e87010d661bfc6a6821d07c60a04141849104ee22823b4c8bd118a1da41e6857f0186038c07d868b0d1a199432e87010dfe353424883e28cc3206420c82690b36098c11a82330d7e130c03f88570fe60d3c269856304fe198443047618ff61a32330c2450ec2038c43b881f114e189c48f857f01861982453c1b5127521de0da895e90af216424f8349097d1fce1fd8021003a0ddc1ec800f0432036411b823310c2215c3b087f310c6132c29785690b5636ec4bd4863846a08cc309856309a11fce1bb836f00fe01f424281930fe6189c48388630fc91fce48f87f310c7030c5c24857898a08d4119807f09a6158c13f88570eee189c3c0881f0f19215e12280e3036a242c49d857f0186198442b895e90c306d4464481984d2098c11984c30d7e1db4071881890b3127c2694857846a08cc122807f103e24fc31680fd12e61a2c2d5866504fe184c35c88a70a6a0b5c43081c30461207e29784d49033091403f88b911d218b431388fd11ea24042d5827f0c26225c29782d7050623c40e2823115b60c023fdc7450d651f562db86148eff07140e1890f10ae371448947738cca1ae411844c38efe167c261822f04ba09a413182410faa1064209890510ee23043b9857f01861fec141821d0d66197436783008fab1dfc2cf84c30faa23a42cf82690846098c11b82331032167c13188b90b3e08cc313881f04d21db238fc74d0e3d207e07089010b56185424187dc903301fc03e8da701c2206446c87ef0c4e064c241898a903318b445c480f923618b445e4801911618b4436477f8b0e1dfc2c186bf1002104c0da88ec9017007c00b86130c2a14d429784071b7920062c185810aba1afc4938933124618b430f88c1125624dc17784db0c2614bc49444c3898610643eac40f11c9130e3ea84c3120a104c47047d584ba1dfe43b841310e11d76359865d0d1a03e2261c263046a08cc35f807d0faa1d7446087fb0986070c42c82170a6224aa3aec263082622e420986bf0faa1d743bf80c30afe090411a88010ac61344474862d101616ac297897a901718b431386610b62262a3eac75d0fa92006119807f04fe1afc3ae877f018615fc120823500fa200433088a1098625140e1885b0a62085a330c627116a03e41418691043a198435b4801846601fc13f86bf0c2614bc29c88a910c6070c261477f84d2098c11987690efe1d863bb8da70c4e1e043c685ab0a5e184a3aec1c50eba130c3b087fb846601fc44e827f0b6e16c449b862112651f56494841311e11d86119807f082623a444b862704fe16dc480475d84c6230420988b8898715fc134859b04c609041b38021001e0b5c14182310d721994358821d018606c40da87730ec21dec209832d1b4e145426146bf80fe207c40d88111b8e200c6d486270b02209c2cf85ab04660904134825d0c2a184c13f875d0ffa11a429a852f10021fec40c82d703921afc407840f0906202c3ea80c301c2201e07c87078462355c34546bf81c608c435f86610e0e35344058419100d371e408881b00fe007c00b82630b3e15742b585830b02161440a88231016187c41382ef0c2a184c13f84690a6a14bc400881903b6169424e823f01be101c4078d65879a35946a64dc583ae14c426a4dc38b02167a6e0c07f0fa21fcc42688b5022e0a446534187803a005c203818701dd2e5e1bb836f0336121a5c7c59104512e1603f807d170a2e5c0b98b8e9b7f04440394dbd83b608fa6ddc62d128936e633086909b6f260c6c688ac9b6b120c0c94db3882a36c64a5837706de23546bf862d130616ac308861305f6121a6d7c5b70ad136b66d681b3036221f26d6c83d036a20a26d5c8c9036620c26d4c823100618b44084da78eee1e2431687689b4b043c0394da380f636866698d9f83ea2fea6cec1f7198d366e16f8d998b4a09b26a5c5b71a95365e4b1881f0366211a6cac07b03f9364e03e807b022202aa6c8c74d0e01084e2d586128423084411c82128d131ca43444d8f887604922fbc5f70aba17ca6c6c5b104f9362e2b184ba9b13162c2fa430585b20c141188adb9aae1b3225ec4bd0abe130a56ccadb15ae188c56c4d878b1e12e26c2c26503d51c86202834089c71b7c27186598cb21c8236dc72f0db5360e11c83109a8f011c6a34d818e6e1af21a1c319068535fe4c3894b0c4e23520f4c1e9046a07b26bec1d71af7127c2684841908213743fb4d79862612b401983248caf021433a86570db60c926bbc4571aeb19dc6b9c7290e1535c618984b3007e0c926b7c03103ca01a26b6c4f106f51aa638986a89ad71514278851a9ad311041bd408580ea02126b3c04f00d1026603b80989acb156c38187450e591b8e39e86e29ac708c43588d578e9a1ae2009c0270026355a6b0c0510131357e3388d5d8e7a19f26adc73d0d29356634b873f0cfd355e1be832e9aab1c9c38986788d4f19d439786a69aa708b411783029aa3112c2bb85c88e331c6c38c4d4f85ae0a141364d4d879a0ff26a5c2f504fd352617a85b704f5351e1c3832e9a8b075c26b4d4383a21342073c40b01ce10aa6a0c08d0405) (ReplayFast.packedGroup 6 0x2514314897a904f247c35f47fd81f607843bf82bd0ffa209c4548623122522a60d8888e91031ee431187d0904f0bbc2d586130362220c29784dd11011ff607d81e10efe2044311882705de16ac18588a88eff07bc3bf86290c4623144728823104e17dc2d5850d0be220542c681b70ff923960f7877f0c52188c46288e505de24141888257123f06c435949058bee16ac28686130a5e137426f895a91cb262c2fb850d036625aa462c37906ce25fc4bd85f70b56146c43ec5890be11dfe0d1880f114201fc3dc8291123e095c100c31105da1f9408b8ca683c303ec3bf836706ee117422f81e10f8a068c03d8201120a20e2100c07b0c5e071441885e504011f1616182c910f9078607d85950efe10941b3837708be07840d1892a83c301fc1b3837708ba09a46c6845f0f8a20443bb89571142094c3c687e501c20b8447288c5050a0782472c36706ee068c22f487781fa20066dc87388f8b18bc3e285ab034623723e2c8010346234428687c4900317bc2c481a30f8b07bc6d588028eff03ec1f783eb07da1f140b3877f0bae17ac47281a7125621dc317880311a2237417d86130a5e200243bc0fb125620444ab82fb128a184c29788769257188c31288c4921f0f242a948e581f60b041838da31072188c421884d0c2614bc42048d98a6a0842454c01f002e206c41386150c26061c45447c58f8a243c472891f0c52188c46c88230ffa206c41385ab0bde14340db881491b323640cb480f80fe203a46cc1ef036236b444188d9111d24a62d585ee923f2044489c1b110f1243e03f857f08b6363448786230c5e237440188d10b5617bc28684df1191243e03f807b118a1ee44508285190632ac0978c0a8f8b1f144808838920b23e44a247c586ee0d9c3148623038a23943e2812d08c623d42d585ef12021fdc421850d1b59240603d81fa91eb01ec4bf88f91099239612b8226838b23940e247c580f623d422d87c50f3223e628881fe91eb01ec478c1fb10912396311862f11ba20c446885ab0a2217ba46cc5ab118314342f748b5857a0b1443ec8310c5e20e243bc4dd127d200626e88cc8eff065c35fc8110c52208a359c8790c52222a2bfc1c512a218ac46241c58c5218bc46c419789ba137c0cb8629127622d449f419792ce22d44b940fb8d7e03ec0e2888710ee1dfc0cf894b0f0a065c061891708b615fa0cbc94b032e15fe4c1862d034623520cbc78502ce091403f807b08b6363448b8425115a15fc0cb87eb01c203e4346865d0d66087414581b5108e258c28a82008eff21dc35f80fb038a221c122837706ce1f24460845f08c61dfc3c280bd11ca21f4359865d0d1a03e4071880091cb221c05e807f1b1a22b41468c768eff21dc1b3837708be03ec3bf48c1803a003c1f780da916b127c25f487781f621dc45a841511f122f62c4850d097222e62b185ec916b21dc08880fb12960dbc0108017034a23546bf8db10c5a25dc4c1852f0b560d1c3bf8421116a17b42c48d951b2d22d61b38021001e14342a2833306ad21de07d86bf038a21dc3e4894b110e01fc03d801d001e22d40d188d50c5a260c2d588b902de17c41fa80d891730b240d88846916b068c6bf4197832e22d243bc785110e091409680bd10ee21f4359865d0d1a03e407180e1125e1fac0ce88b59afe1e3617d878c90fb0a04122807b043a06c40da8579108e258c4c1851503f921de3e4888700fe21dc153828d1b6d21de3e4888700fe01ec00e800f0f0a034c05e8bdd0d1f31a409b8c94838b03ec03f807b10fa1f2445a81c510ee05ba0e2c8b501f621f43e481c506ee0d9c0b3845d0b1a08aa0f0c3010d9a1b44332865f0d721a3c11881e101f922d607d887d0f92058407d887d0f92057c0d1894b11aa35fc31689830b1a16ac2f846638cc61b4a43ec1c5003a003c096887d1137043406a487d825a07141bb836708be03ec0e2891710fa11344a5487d81f623e40e28917003e005c43e878504b61054083889b033636cc6bf897705f622a629785351b79226e497894b06ee0dbc03f807b0fd6121c2368c9d198a04bc614487d817e31e243bc2bb058e2354430c98310af18b44a548198e6e1a3a407c2e904ed071607d81c5100324bc20688f88f1b01fc03e80eb1b69071607d897701f6252c2c986bf038a095c3c689870c3e260c15e82248f1b0bbc4a5837706ce1e3415e82bb13061f243f9c463089e333a3c6c257062107161fd88d51afe36c40e287850eff106c47c41c58a6a219416c852f12de07141fd824b01e2038c214877f0f031c1c07e477f80fa01ec03184c3879202aa07dc0fb0e02130c20c887089871c0407d84c30d7e21e43bf85830b3e098c43688010c4e220c447850d0b5617b413485ee8eff1c0443c83fb004200741bb83d906f2007c43e877f0b3e08cc131886d1002189c441888f0b5615a4309852f09511dfe2ae85811002222c30f8883111e0bbc309852f09b62202380c58704ba167a07dc6bf098603ec2cf85830b02007c45387010aba0fec00b81b512ce187c4af896b05de184c30a852f0a6a2e5c0ed8187047d1c0638088a68ed3030c07c470190c218b40da896681f71afc0f280fa8cc3353438086650b371a2c07c426986ee0d9c3bf40fb89860fec010801d06ee206420c83d904d2166c13186bf048a0de41b78367003e005c33083470ed2)) (q (ReplayFast.packedGroup 6 0xb5c16c88508cbf1974127877f00f601f46c980ab00c601c432f87350e721cdc38d86d10d2219943b2878905ae0a2418146658efe03f40718d530f8a0384144889d0f1a1f6a32fc5970ada23f232ec2ff0afd0c060e7820d0466079a162c2f704190b0e0e884d2840f0074007889a84030bac42d41ed817a065e3ae821c803f03ec00f8197107220a20cbc01f01f6097c0f3837906de08e40e781d10a7a084c4138dc312ed007e07d820104be007c2a880a903d9007e0cb820101f6097c1bc837706de008400f82070baa179c28681e70472073c0e88541095218542b48401033a121a103c19704020b0c15780fb04be081c1bc836f0aa60c1c05481eb0382073c0e885410b56185423483c9034a067444b87af0eda1f74134c2e1022e0954070881a8403081c07d8839032e0804134823905f60c04162837706de14bc40f86ff098710142434301858e069c6c282cb8222069a134c0fb107208042d58207032e0de41bb83670042007c00e86130a5e09a4162825906020f641f48822858b20e4100877f0b5601ec26182ca84d303ec41c82010b56184c2978207032e1e3426181a70822202c13488bd0589130e0b3884d05890c062d5858d060215a428684a8860316ac2c682c70ad217b4254845f07d612f2162c2c50c5e232426c88cc858b24ec26c893e84cb0f942b4420781f620e403e87850402085c43285ab032e0a0403f8265058e0b1415887c9108e212410387eb0593045c652420791aa0b64100878d05f636c449786150a4614bc234896f0392081c35586ad0d5e199432e865f0d9a1b1438283011a9e08b42ac83fc84cb03ec41c8785040216ac0cb807b110e0b2413282fb09860b2e165851103f90b2610085ab02ce0b2442381b712c621362c4850d0bd909963f588870402252c07d837706de0d9c03f87c9109a069c132811103d608e413f86151092121c208845f1062245a3c2c0fb1072065c15782c3057a1e14456485b839e08323c2c839110e1f2403f884d034a1e1405e8c65022e06743f5484d803a003c0e2421785f214d40e78216909322b4449862f1141065e0cb80fb04b2210e2c682249083058422f419781f6065c41cc2671b8520de17c853c905325144bb862f11a120462c488c08f3301ec47c419781f6065c0f4811100e210aa100c7991afd065e07d858b032e116c2f885f70b560804408879904be0c4411c81e6904f2514311897e8403200c07d41978b1601fc6c680fb032e08042d585ef1006204644389770a1a14444b181b7108d080607d82011afe200e133859e840303ec12f859f04be0ddc1b7807f129622b444387c9130e0a3418882ed0fd6122c23781171979071608680d2832f162c0cb85f10bee16ac0e2419781f6162c0cb825f00fe363440185ab0ba62204408882711420a34100482784be01ec311831103fe0bb46e048038b16065c2f78803038b0714408c8790c46223a0e2c1c50c4625fc28688f5036e25aa401c0fb0ffb097c0f0c2ef0621065e0cb88790c5e21b20cbc7990b5617bc0cb81c5928a1434288893b036e20e20cbc62f038a234428681b7119103ee0cb80fb03c21e642d588031022251426e84df127e1ff449d48238b1a08a2401c0fb0c5e07840cb879911a216ac401481b82f608c46c086a28f3324ac41341e1834a078235fc13f17e1065e0f080fb0afe1afc454891f04c20bbc40d819b0f32065a40dc2ef04c2041c4058b970c2e231411f480b86ce00840078411082a0cb23ebc7b90c521f323ccc37706de157430a880b090d1dfe17a84c28dff16ac30846b38e8a1bfa2f9c6650d8609b2261c07f067716dc13f41e181f601ec0f0833b098620443bb883904a61dfc49185f31152241442d81c303f625442b6857f05020ae415f82ad0d661ee445080bd05be358c10e45f390721dfc40885ab128a14442f985ed116a162445388788eff247c4ab892b0f322512261c33b03c203ec31486230efe1f5c2618913109a0b0447a47d790461fdc40d8799858214442fb44c38efe0bbc07d8629067601fc1298799109222a43c4890510ce070c3e284c301fa1a2c33286b904620b7c45882ad04ed130e03e807b00c6130c47e47c581c60384499878d0fdd1e663bf833b03c216ac3cc8843058217dc2f885150b1a257c0da88828f331dfc17785ab0c260cec0f080fb0b2a14bc3cc84250b1617c416088408f331dfc17785ab0c2614bc19d81e101f601f403d8017001e1e343e287990b1610342f680730a8a02aa3e2c2ef04ae202a3ccc01d001e03643cc85f70a2221023ccc07f0f8a0abc16088370f3220b43eb882910630314226811718d91dfe07d862f0c460cec0f085950afe20c446888dd0a2216ac2f985ed0592162c212878d034d0cee07d877f12560cec413c8dd0c5e255a19dc0fb0efe15fc0f08595104e20444a284df067623a449d8425065222f249bc6d111cb1cdc39a482781f615fc2d5862f11a2200e40184dd09be233446487fd8a5e127c26882390c251dfe0f080fb0efe1ff449b8629104e0aec47287cc926f03ec3fe891f11521afc2ca84df067623a449d84250b1e0ca40cb433b89ba137c474893f127614bc24f833b099d248e07180e112461e343f2491f9226255c30e8950922718a4311898a920b01f446c48e580fe01ec6678ca5026e2fea462c01f002e14bc29a81da9153) (q (ReplayFast.packedGroup 6 0xec444b418980ea0622397c0350f091c861c883be8e370c4c47e46578626195a387c3b5122d1bbe1d888808ddb01e43e246d587561c82191c31306450c9e189832686430c4c190432586260c9219cc3150671047603c811c866f0c5419b411b80f2046a04bc077012d0cd618a8334810701d4041408780ea021a044c07501111b2e0a5888e87330e641c888cc8d271b5434942318e6e08c232dc6cb0cb51a0e36586828d771cfc35d400b8e7e002a34ec71b0d39156e3a2855a815f1d1405746eb8e8a1d0a362c7450d891a7e3a6869e8cab1cbc32a46e78e5e1b9a342c73d0d09194639e86508d7b1cf4387435d8dde0d7235dc6ed06b91a16375835c84631af411846538d7608c2057c685015d002e329800a8cb7196c00546558caa002a328c65100152bbe1ce80771ac12b6e021832e90530c5c414448d80f612323fec63b0ff9049e03f8126824701fc091412980fe04a2095c07f02550d1e18c8346867f0c6419f409d80fa0272092c07f02490f6618d83d8812301ec048432d862e0cb21a2c31906890d0618c834089530c74254432b862e0caa199c31706650cc618b8330865f0c5c19748398c7a20e207dc61b01f5289618b8d4693170f6c22f478580ea04bc05687850111261e36c866892ff0eb41bd48d18872234244ec383113925ee1d584c2911f01f4447472b86be0dac22f47138e261caa4bbc31707d60cca294c5fb0a5125be0218383062e0fac1a9832c8caf00e40fa865680ab014c02a823e92af16f44a5c4ab0a0d19be365866e928b171422b493f809e220a130c25704c2034a468c4370ad10e664688399073634fa360c2310daa1b0234bc73f0d2d24ce18b837d065919ce39f8672925f0c6c1bd488b80fe222a394c8c711be188c46b470b8e161ca436e492b886a117a494c929185204e45f94929826a0504662488f82fe223a491c5b50c29247e5778ae70c462bc248bc609041614fa396c2f304f50f3e1e785688ab71cb42ad4913808a054c05980da8d4b1c6c35248fd8072195e256865691f31154391c7090de901b6391873f0de901ae036800100d523d61f5845c8d0f1cbc343471791ca1c5a34ac6950e7a1b5a382c7370e0923c621a846291c313e427b856891bb103c32448d5862e010c1a9832e91a3233469c839f1a6d23361ca83931a75225e21a88971252122a462c6070a7d1eb63c9819d0f5923060ff8a24917b16c413c48b5863a15a2454c49108ad229e12f83108cf71b2c33d489d87d6117a384c73f0e11226e21a848a912f10d444048938b1617ba447c0b31b1d222e05984410249221e016808490b70d6442d44e3806612c40f284e30649220e01680689103181c2454871808601ca2e8c5d10bba15a2436c05706960d0a432c59d085121860eb820e90b71cd40424857821a21461f980d48a0b17140fb81410a0a3554043430986120c3c11f47359aaa14120c4c0390e6906160c28189047d1c9e3898726891b0e1c0484489891a0dac244484986da0dd424348478a6614b41bd47d585ea1f52414c04306a60cc20f5c26703d5032e065880f84b6089a3edc07f04ed19f633e873d0ccd15fe3ed857f10c11f5e11b823303251f4611e823903251bc6378835c8f2b1b6437a46b980721a4604282c9877a09fe33d86cb0df909de1798276830f0ddc1b3807b0346118c0c3827f05921a4409c813718151a46609813519f50b2603f807b108d09fe0c3880f033a06940d1807d0f9a1d543c887a701c20b8413f8cd706120c3c16486390f9215b412a85970e621ce43a6871b0d721a4411880fd0382018c106879d038607ac3ca42c98f221ee41bb836f09161f442378cd084ff1f3430d88491052098c0f0418786ce0ddc0d18463034a003c00e830d0616335c0c387b90f9a1f5c3aa87c90b3e16142c380d50f661e8c22580c31915061e13f830d19ae0c1c185836706ee068c231819d034a01fc1b782c9199e1134248844f12361e243f788b1022e32d40c38487047e103c0e0826913050b2603f87e505922282155c70101a509fe1868cd7060e0c2c1b383770346118c0ce81a500fe003c1b7801d0efe09fc155848b123e1574069885110ae25443e687891116124405e8c8c90af335c414844f0b3e252a428c07f00f601f46258c131966346c6458173025e1e42100c07d040119ae397866a90931f5c3e4484799562fa40a08cb2905b08340eb853a803f186c00f48298f72187c3e848278c6e10a2411c429084618dc40fc5851005202e08b826e8e971d343a547db8afe23523e2c43302e6046a3c6c6d301091b6639f86d88f0b046c3b6cd5b0ce11cd639a80828e930fbc22f473586461b4e33d86cb0dc11b0e373872f0d01085e10b86b581f6335a357c3b901551aae36986d50e91085e10b807b00fa0f2403880aa842f1aac10b82670b3e16140078701003a1abc6c980d911c21db443880c319011abe05481e88d5b1cdc35a46ab8d560f2435788e88d57085c133859f0b0a15ac380877f00fa01ec6c980ab00c601c4355889705121ab2355c76d0d561abe31688fc8d57093449180fd0d221c6c35b890710f21996061821c842f085c4c1885719ad197e3a686c28cbb15140fe42178efe01f410b86650cba197c1e486ab11f91ab603d8281050a23c2355c24f00f615b42cb87350e6e1b44181828105120a7c0fd882c8ccb) (ReplayFast.packedGroup 6 0xcaa386c457198a1c3236ac31906921b526aac3190da9353621a83891aa931fe1ca8c7e8ed3091c3b440ff81ca353207bc0ff045a03da746c5a30bf93a2e12485969b8f017c6e342258b0e09741124e89870e0cb2743c035010609fc3904dfb82b237ea742c0050ce13a0e1d283a708153a0621a83ab090939fe09a80048667011c1994e7d821e10aa210c0e708411be637c83bc92ff0b24041467d863225fa085c04d072e042c33e8e729cf701741d783409cf30d241954e77807e32d26fcc04306652c0e1ce833495ff0e5c1de4afb82e6042a50ec13b0105286e0f880888ae30e0c19542a38ae2165a118c25501c208c2148c29d05460a4458e4a1994362bd450c828314392bd650d8287051a2bd2579c04d1bf201a250dca1b15e60a6457d4af99cee2c0c57c828315fd39de73b8afb051e2bd273bc28905362bca605c0cf181539d63ca83bc9ce700cc0334e7180720212737c397013139b60b38e6b8bc61182734c6f3077d00166ad8d5d07420012733c6730dea0efa732c4ad0649384e2a18e129cc71a5408d4e6180e207a26dbc0391b6d03a607480289cbf132c1a344e38626138a605c593045107ce0f98c0a99fb07c467e4e5d88d6353272dc74b0e290c160e183049cb3010402280aa9caf0e5c1df4e558f2a0efa729c37506c6150c28b4e5180721e341914e4f872e311a726c04d00d1392e09a80869c93013437e4b5f862604ec0c446ed9ab21bb25aecadf16ba137c5af4e478ce20212722c3a90a8e0f2a721c4eb072a1a12634c04d18d219c223dc17107f611ea720c171090d38fe09e8e311aea115235dc42f07261aea71ec40f0681119e33a86db06460f6c230433780a20cda230c46106c6119a39ac73501110cd602883349c7711040c1848698ef10c463b4e398e16116271bc3230e16115271ac6f3077938ce10f80d29c6300d409e80829c5f013c19a4e2d826e148601c808289ff0c4c01c83e1027a020c33886750cee1a1436d8d7309fe0c9a28cc51906ca1482715c1d709a11fee071824701f21a2c3468d910ff60ff42ab821c9c53110409345af81c203f22d6c5ad0b5e0dea713c4bf0976372602483491b91389617285fe9c470e2c0b2845e8a0700dc25785029c4315dc126829b0cc9387e3108e1d85ba0c0a70dc52f0c2d0b6e16d8302858f211c30940cb858e032a70cc0e10ed11cb608f872c9c2f1a7c3454e1585b624de315824f0b2e24dc18146fd872e0efc37e80989c2713c428e4e1187020f2a454c42f1151383e21a83b106f5383646885d308b9382e01b8e0983ea0212703c395077d38160278e0387361b9c390461985f61862700c2fb0c2537fe1ba851a9bfb05446fdc43b08bd22061f283ed1b4d054e0a98880820f044c083823e99030ec46404df998d2199a1aec35d1ae6114a6fbc14b030622026facc690de51bf634186fc815f19bc37e400b801602bc3294df38c0e12226aac5df08b91b9e37386f68a07140c6aa80849be300b46f7c7211bdb09fc042488b803201ca0c7c18f111506ee2c88224800f0c9436f86e10d5219bc0dd800700d109ee2d8827a9bd710fc21e8dde9bd300fc25983269bcf01441ce80969bcb10241a04ddb87e6376a6f1c05706320d3c36a4d3f807a34fa6f0c4450886377e25a84b70ad137761f58ddb86920cb26ecc1d5094a06aa6eac043062e0e1456d832d096a34dc6ea8cfa9baf162425d4da99b520222105c209041608fa6eac44506f5374e1d9837a9ba310d422e4dcf8cd219cc3e2406b83ca01aa02dc05900b608fa381c3cd07fa0f8c35987029b9b0e145c24dcb809237261c283f3065936ce18c8db29b4b01046d24dc780c208fa6e2c0b300820fbc08780d49b8310041ec4d5f812e357c0414b9789e201fc5cb48bd88ca04a417988bc9acf07946b34dbd809a019a6ddc039095a36de6d480829b6b12442294db389e225fa6d8c6d311991cbe0b9872e9b5b034c2c980d49b5712c40428da98da60c926d3c4f509e615a26cbc0d301aa36562c982249b2716441154d8f815a04bc3764d85866e0814262853c89cf19642734d6191a215a427a837a930f0c5c1c2837a90a3012442846c38742358206ec3370d862bba06bc0dd0022035a441c02d03ca32d44c388829b0305fc04e492f888615a22f2c5e50ba6234449785689aff05fc5784c29825e30a26b4c13d07c2062242bc04910ad35860b980969aaf0cbc196837b096a12dc1e8843f0ad1099e13381e69a9f17642b44d478bbe145a69fc3e1064534ee0ca809c85eb0bd42db86188ab7156c346488f8c6217c21cdc39b111d34e61af836d0a3534de27a84f319f70f9c1f88568998b19ec0414cbd8dc61b5a65ac4b1064932ae0d98324970b010c1f98b84994f1b943398082992b162c2f84c8386922892640c607090931de0568133023531a66ae8096985302b408d4977808e0e2c4bb4bf38b1e0fe227fc4ff08b12e5e1d88d68970b0d4c196433f880a0cfa578c14b1101245e18186c50d9d23f609e803501111cfe0a5873e8ddf110437748cd87c20c9a44bc583093e12ea08ec431015a0472447c4c7066d220605981248f8b00b40414785870601241fb83328217013404b41018202042c11f474d875a0d023a2c04d01311aae35585c88e870ebc02e809c8e7f02cc06a473d8b6e0bd413c400582e61bb400280968e6f)))) (q (q (ReplayFast.packedGroup 6 0x3702334c4c51d79194632886689d9710046404ec780ba3af620283468ca31b6473b40bb8176194275cc3911b093ace36f87270a0d1e561df86f50db200f473241038e4203be3ca8e768163040c05880ee85e30bc41074009801203220a9c3ef02a5368e21d812691a30e2c6d145e99d4a117c2f488d08bb73a942ed88d09d4b118c23083ed11a135d66ba80889d3b0d8c1ba851c9d270e2428c8e930a3d1a5669f869518ed2f2e247849517951b4e3698d3e9bdb00e40c8cded077d0416241842480b301640c88407016204140774d6187123582748c3890a2e0dd422e4467825a119a744c4930779056e0ad843b08c524be222892e87871e541e14e7386c60dd428f4e5f8aba158c25f4e5581d608fa725c4b112d538ce1c485eb02ce23c2294c39f0a5138663ca8ea095eb07dc74e430584960c12148c29115e91cbe219872e9c2b091c70c4dfb8ada3852281c1f50a05141603a85048f6704b43d94a1d807a28726fbc1f71c9535a61898d68919b00f4466404180823a926f4c2dd1d650cde1ce83369bbb0eb472f4dc1887a37026edc0491bb51bbe0c186ee823b04cc08e42bd857a3ae26e2c0471d110cce1c383329817096c60540cb8b1a032a6d8cd8d077d369633886d71179368e21d867c9b1b1e541924adb82ae37124e0c43b02a2118a4c5c43b131525ae19287951c0d11de2178476839b015c1a78da50632010403f80b30052073449d46558caa1a024b3c14b03020d9c17481a692c70f6c4afce550645256e37a8ea0927701040598109029601cc069825903cd249e02081090e7d20de41b853a9217127c6a14101820238ca476c34f1b49232601c8db11c6122f67208e910a4106261898188891b011c24648b586962b6a452c4391bbd22760278e7290bf060c220814f024920f62178e3e905b0e9c74a46d38da623f240ac38908bd05ae18d88b482a70e2c0b580b3087622f40a9480f818a27023f4c0990ccd1f6e02e86d48f7b11046fb47998876054444e46f988aa0e4c6b986f88eff010c1a5832c8ef70794018893e8d9b0e0c6ee45ff871637ea2fec04707d63a222bec4050845105e1d0809686f30114048436f871a02421b3c0b302450ad62be821c842f164c067880e840301fc1008967042e0a046c688a5056a20f4142836711910c3e12a82a2856b08044b3821705021e644af421786ce232415a88a505ae0c3c366865f06de0d9c46482b5114a0c3c366865f0da2239416b82170402259c30d863112c6093c75e859686df25ac2d3826c86cf085c10089670c82257a187c2d70402259c10b861b0606093c4b1863d12bd0ad61008967042e01fc15a8d8d107a17846d14201842e080418788c90c76257a187c2010efe229416b8289061e24dc4b1430f8402085c31b895e84030804464830f053e0d9c41e430f842e08042de8649127623244b585a30c360c3c116824d0ef6107420b890b124e354472e8d910e810c3e18782011192387c4b5430f842e08042de8649127625ac46482dd0d9a0c3c3a5890b1d66103c235892686cf0a04480430f92d6080446482dd0b46085c30d86cd0d9e1d2c3758eb31aa211bc14082890fd21f6c4524201842e080442f830f06cd08064b585a3042e186c03f807d04020bac40a836f0c86258c108820d0ada094c291823d0b2e1cc43a585ff0bfa0b9c2348de886df0bac1bc836f00fa20b4108436792d6257c17285a3042e186c03f807d0c8624ec4b1856d06ce205412985970e621d2c300846908de11ac3f4892705da03ac0c94367842e190c4b1893b0c360d9c712875111ca1c142cb822d04aa1dec476841b082a242c72e892686cf14944ad81d103cd085e66b801f12ce085c763896a842f335c00f877f114a085c4b3837706ce01fc0d1819d0f7a1fa449d8463022e3b262278ca8842f335c00f88c9042e257a763c61f12753b1620e80d29d87197c6cc4ec18cbe1ac275fcc67026e2f6a75ec55504d93aee2bc821c9d73095c421495182ce2542745c5731d153ade356821c9d6b01ec5be4eb38c4238262d1860098d331a43e242b580fe0ad46c64de983261fa2399c5970b921bac39946a7807238243698de8837b1a9c0de49378ada24da6e7c5d10c9125462f18462923700b40268dcf00d1241e12c8b8e90a712ac6db479d90a6068c3ce422784ba089a04cc39d01311ece3d9895108a2241a3e6c66b00c91ece3d9844d089e246a3d9c7b308961f320f0c2630c720782758c60b031a122a757c5e90ad13ab620484cd047d39a66ae8e6895f70e8457d452786e6150223cc05d0df611e4389835b0a4d0cfe1d5833e9d03101474047238e46115a755c2ef0766185a6b3c0311acd3aa602b83429d4f127c267493f872e01341df80af00d1088e39080af127d063e12c822282ab05540c74ea58162040c06c452b9aea021a164c2c91c6111e61d786fb0de61c4c35e847908ea05c41fd809d068e0814262852a9d47062c202809d068e122410284c50bf214aa750c48f07260f0274fc30d0aa134ce1ca83931a6537fe1b18dfe9d3b171427587349d370ed402e84cb06853a661ca83c0866b0e7419a4d859caa399204cc0511aba1b8c6c280989d2f00cc1914e4180720c8a19ac6e31aba014419a809707f6390274ac37f0795220e02688829d270e241ba850b08c93a46096898a9d1f358c7104cc59afa) (q (ReplayFast.packedGroup 6 0x1ec40144a279eca289c52d4f659eca283c26c8a109ecb137426f8a588a4f0da42934f63871a145a7b0ccc7028204e45f44ae195c211445734bdd852a2f72787c35f06c6122a494c92919b5370603083ad1b812f763148cde8d7f0d841b8845e8d1f1afc5ee868f027a3c3a5eec6bf17b903fe23980fe9ebf0c5c25c4bd7862e143425c4a23944625e235fcf5f0d7e2f5c09c8be28d7f04c435f4f5f82761a3a513ca5d09b62852511c4df10392886228844f121107de60a81f71a4108565118a27089628820e7c1cf013608527aec42f091e362a780c535041d1db62ef80b08dcf05cc3b6439b80a21b9c1cd4e7d873a2c0c06e83fb06ea32025e4c435179138fe14680bd056935361c484350bbe353423183db025a06226abc5491795128e1d586d50692355c03084a3067d38461f98e7c9b170f8471f4d6d892238fa1dac5451c2106fe03e83b51ad906e62ef8460800706fc00181b88acf07945d944a78aba362a1bcc5670ac6111a0d5c0270356159c2b184a71e0105a60b483789eb705cc5794f598722399a7abc3ef1081329e0f2891a866f00b465383369eab13c41d889869d330e143bf4e439c863a6272bc70108551b9e3738e569ab3363c6ac8afa830711040c14f53866a28e61ba809893330e9c1e5480f933202fc40749999332030c51c44ff80ea10bc1d084fe86f30e340fc83788ca319447264e55839e39526ccc2e11b312c7631b8cfc85270a941498b1c9ea30a1414f829716553d3e02e8eda9dcf010c1a5805700e5019e1c480669cd700d47354539875614e2771c3ef1dc5234603f88d09487098c5214c33871a30ca058c1611dcd014e02980b09d470eac7514479873e11e27a6c5b306f53d2e33885209c4710d47114f49808a1cfa6fac397009a37d41de4f4788da336a06ec0510c0e0ec429f853b040a131406e4f45807237ba7a1c39701df03bc1df481b807e12c41e140f385c609440e180f310353d061df80af1b7932ae019866b0db632ac72644bb8ace12ea79fc83704193cf62a48e10985301246144f3b8a1a375a37ec3971b0a000437e4d77827a35dc47e4f39995a34140b98c4499fb14d417c861285ef367467e421585ee085272ac2f71ca930a61a88c289e6f05cc63b8d591bcd30a61f9893282af10ec0ab845e8a6f14dc0eb84a28edb00d4614876d1cd5019e2ef8462805f00bc0334f35893e0d0a250c4a109753cce1d885410a7a181c2a94f319d7202aa6abc317001a005c6ab4dd580fe375267cc10d0af930ce0fc85e11c25129609b87c483ab075425284d2983b08740a2869d0d6d290e321859e946f07c467c4a19826a04ec619429194320a445218a35050a28da521c2970516290a5f5c1f1198d2f7660e8bdd02662faa279c4f3095138f620c8e3c9e5f04dc0414417809a105a1acc03703ea140c1ac81909e5b01741d783429e5705840868f2a8d2f1a5c08d4f2b87de035a794c5eb1dc13c9e27883891c1d1e0612387809e4b00dc779483d891e20f2233c0391b6e119c0424f2386b61162790c6f50e413c7e01681909d331bcc74c4f1d808e1b3278dc3891b653c6601a897e9e2f07e41b74f1589560f6c19844a38946134275ec3951d791aee35d895a9103177c1c48e911102145a452c437114932f6027839b197a35e2789c0850cea19ac6b34a1b806e286a27dc4a109f6157425d4f1183ea2ff241fc82b036a20fa0dec13b043606f40444e4b807e392a787c12f19751a3e3478135028231b20adc38902b53a4e01c86730db2020c1928323025a3a4a782c5df0c9504ae0958125029e09e20adc5eb02b53abe2f1815a8baf175c7574da582be17ac7734da380723bca5e4c37f17923692138c43512f506060c082711b45399e01c8e67010505b61f7816c9d2712ac1ed8e9290a7177c74845198712146474e885308c535c636c80bf06452f2e1d28f0497930e9c6b8480784a201343a280970386201a5e3cbcb178e124c5e44841886a21026bac039028235d4454c5c311513c36112842a98c30e5463044c3874a130a403c0e105c6201a429c12d10a50f0e1e183249e1717ac74948ed80ae23b2784c1711bcd3c1e1d2834d1d293c161a683ca9e071d2c3004f01888e0dea77fc34d0685060e0c1897a9dfb35cc22c4efb80ae0d1277cc5bd1def0dfc231450189d61402767c42f08a53ace086816107de3b3c7734d71886a0cd2259c4b31d6635c277ac13b01113bce1cb81908c130eb4327864b0b3a1824756cdc706823ab41a14ef19b8e3552777c039072e3612776c4190c9d2bd60a08af48c3318640d348bd8ce61b6445e426587da0992775c37f1ba139ae097808282db05b47354e658072399275cceb91999368e0a88da29dd30c340a781a69dcf0fbc2304ee582c21182771c10d02c211840d382bd01ad3b4e08683ef1da502ee09e85bf0e69019e05d80669daf16242604e5b8c02396c24c4eb99dae334c75c8ee3072a335275cc039076a3ae46658d85072614e46684ee39dae3b7c6694ee182ce118276fc0391b093ae601c8eb89dbb087c06b4edb8766062c04e4ed9891e34fc385843107c204cc22a4ed7813e2fea76ac6f71d4114e602e85389da7058406a4ed18b8a04e422b4539880a062c24483470a720272767c84301ad0fa61778616816b0fa405a4ecd973e3af60198d849b8313341a340b5816a) (ReplayFast.packedGroup 6 0x27447c189bf13520afc4cb82c113ae15e422782411395135e2c28a428483104c20c89cf139a039423680c50e05070e177863b034a06d416082bf055a3e0c120861519fa184c234852f0386274c4e58e611001070e14082550386398452284d701c22a1226bc25503da2cac592856d0c52113c38b85968387172426b8573017a087435881c3159e298c55d82e383920b8a0e1c573017a087435884dd151a2c4c0e182e2848306d415682ef0c763e0c120824904aa26fa2e4cabf09ba2c9a26bc73d149109060da8281055a0afc16085a109ae0bbc31d8f83048217245928a4715121ff44e845c98502172451a8a4d132e27e43148e8b0e7236e42d7806303d117262d08901137e275c2b98629089e17243a388e51d15135e450876511621ccc3d342418b6616d42b181b505820afc156828105de18ec7c1824109ae2d145928a47151227441468573017a07040eb821d161e1d9e17186b089af16cc2da85a10502135c48089d30ece275c2978e1b0c52113c46c854f1c6633da480c73315222cac3fec0e103db15cc0f644d78b6616d42b18a35149a265c52489f90c520a3474581c103ae284439842418b4216540da82c1057e0ab414082ef0c763e0c26b87fd0e7a0904400c4dd13710906070824116561cce314844f0e651ff60da82ad09ba2b2a39ec4dd140d135e5008a628483200431484dd15a50786070826e836b0bbc31d8f8312020c440da85b50b6616ac2ae81a3034a08dc0f084d70e7a0f1c120473d8e7a0f142a8473d86f6009400a80d30a1210ac1e4855089af16ac2d985b50aba159429989bd0c1a0dec33e8025002a102c069850908490a362978e1b09ae0c641d5837b11b20906289854e836b0bbc31d8f830ffa068c0d2819d0e7a0c4412081e10c2a33f430984691c5214bc4de89b7036a26ec255850f102223c44e389eb16ce2cd452e89ed15522dd4227828d0af2045c05e8c1c93d727ac4f78295051e28f24f7ccdf19ba16fc3148cbb153a045c52949eb94be2aac58d8b4913dd0a36146828f14bd271e4f58ac2936f18ec3fe873d03c226dc4e3850f121e2b2426e8b3e94230b8c5154a0189ba2a3a4e3c9c715a2136456649c789ba136c5a549b785de18ec7c187fd034606940ce8cfd0c2626f4297861508d20c4412081e1138e26dc50085110a1e23c45088567014a07ea508c4db144e13745b9844f16c9283e3478a26940318ec0ff89f3814e154a4dec08f0a2607fa4dbc2e1136e27ac26c8a15157a26f40e48b4e936f28144db8ac713e62ae24f5c9eb198d27ce0e4826893d70a341478a171022283a4e3c9c713e629ac5308a65051a337c31484d914da204453349c789b6271c26e8aa113622a9c50080bd0a1e20441468aad089e3aec35b869d029202040ff49c7950229f453f89f710222f7454149bb8c2614bc30a846919fa06d44dd8aa914d2137c55249bb938e284456189bb15d602f471f80e10eb9271e4e38b1916e227ac58b8b4914b12c6617084df163229744f681c3169f38fc585c0e11ac5271e5858b35147a271c5a4c1c304d106d67c28b2713a62d345248acf168a03844008629169e16ac40881b516913e1639e8a8c9f07095c15c83108a7f14ec0eb853e9f0300dc0f880849eff0e1419641d583aa134c18e80288e930dfc3a44e8388163a0c2454f7d8846207c2144f7b8316069a7bcc3970d213dde5b48b6b0c562d4a7bac3eb1dc13dce1a784cb1d51203e29786488bd302e41ed880f044e10aa2ebcea50bd20f942eb412f825e3292452c8a51ce53dc62f585e30a9532a609e812f19513dbe1668af9198d3d566f58f549edb00cc6d84f6b8b9a17640b54db58baa179c0b54893885e16fc6da40078066001a352c5ad112509be170826f02f61a943644f6985b224da789c37d065539be21a895090a7110409246f9891e10bc37c450389d6140a28cc48f0591119e2ef851903de394442984669c8f169440548d9874e0f1c1bd409b81362362655c6ed15f51a5e57d8173086602b434b867e8d03013465586811cdd35ae01c8e4692ef0e046b544cd80c213341a148f9837e10e421b8ddf12ed0eee47c83ba9c8f026472344b38b8a12ca3f4c0371e25013e02787e900d123161d88543118939d673a8d7894b7112c30f8a5a900302f407c88011d151cce12a856d0e653d9e12782da9ecb38543b086649e83098c2cf4d5385de248a355c44f0d56387a60dc43f09091b3e07180fc856f093434686cf1aa603d2113c587044d097608f827681db161c12e822881d303b4074427b856e09ea429c3db0956214a378c4eb07461bc25b7cd5d15f5226e1d9818b11352b661a48f2c923f2b6448f86210c5618b45b7448389060bec07586150aca102a171c2e301c21dca584cbb316fe04f45c8478d80721e34193450986360c5c1b0846307f1128628484a08b7716ec0b544c1862e0d8428e84c0960f0bbc30a4b05983616fc60b46a181ca11b40bd86a30d421c1436283fd0ab2202a572c13317d12b861cb8f40941b3ae46834215842a28345838b08941b11442278b0494172b84506844f0896282a570cae515ce113450b4a0d95c22832583c44d160d328e1c980ee985b07945bf4be7985a04dc0998be6985b30b40978ca29cb70d841b9851e94b7168c23782e71cb5202e170880a8f6311bc1738e088e2f1c5c24c47af8f5e))) (q (ReplayFast.packedGroup 6 0x13240f682690b42061c07080e513be103c4f142698c2a184c296853300b6121c055840f0f6623620f6c63b033a06d415f82ad024e05140bc8149022e0e3c264844f05c20bbc0d282c105023e0c0f689f11672038412380bd030e05ec2aa8eb70d4507b60a28179033a06d415f82ad024e052418582ef0c76069416082811f0607b408b838f089e11344ef82e10d42278c20689dc83db045c1c784c9089e0b8412a80e104d21a840f68b31092e2c32264c49118e604bc5fc44978382072411f8b37080e386a240c179028a0bbc31d8f83036a0a0415682bf058205240ce828d024e069405480a51d3e154c29785330a26118c423801d001e034c24084c9022e0e3c22784d712e6219c0e4849689af12442478cc289931fac3f787590b4a1cca24bc117071e113c4c182690f1112061778f410aba161430a87b3090e104c3ee8117071f31b40978bf086bb269c3998a828403269c10089c8843b169413742018b4a061e08b826e82f30bbc31d8f83036a0a0415682bf058205240ce828d0616069417f81790a5e14d429681870aba185410e835d0eaa08021aec5350a66016c047824706ba1974055435d8a5a14d4297806301523ccc28988470f3a1e443e082e381c20ad6171868b01f9016e02d809c843b14b429a852f0f46080646c88470a263cca0c3c2ef0c763e0c0da8281055a0afc1608149033a0a340bc808f030e07f2047c07b011e211a0c3c52f0c76143c28988471e8208043e084d90f9105e6177863b0c2616cc1f48f83036a0a0415682bf058205240ce828d030e23642a8414785be17ca0a2c2ef0c763e0c0da82bf033a06940a287b9133a27f451d845101c2091c517814700c602a407e868b05c6294c2978550828f06d415f81450f720b04177863b1f060a041568149033a0a340a383e90c2616cc46c854f0a2607e41bd83b30155051e3dc8847011e144c0fe4145836a0674177863b034a0b0415f82811f06051c05c80d7028a26bc53e8aa3048e125a0a2c2ef0c7606947c181b5057e051c06b83db01720524160828105c2045c10e89e91666254c4a780e1056a1a6c35186c7028a05e40bd880b074210bc2d4835c856b091c40c80f8843b052408b82ef0c7606947c181b5057e051c06b80b90502391c36386c90d5a1a740a181450102112410e89c51d76092426b89e6843b1ab40a485a505de18ec0d28f83036a0afc06b80b905020ab4160819d051a0384137846907d2070c43c8847078e144c1f9838e8387091c75d4147829206d4160828105de18ec7c182b50992051c0e18b2f16c6091c05e85791c8e3b0410e41478292132408b82ef0c763e0c0da8281055a0afc160819d051a049c0d289e90b4a391c364869d0902144c0a3812f18e605142df8c6e828f023c0a385730ac912063bb863b05de211c16383e90b6611a41bd826f090203944f04565811e144c5fa41c38292132408b81b5055a0afc0ce812718ca18ec1778f83036a0a0415f82c10292067415681270992070c0708117051a04bc05e8b3310f21694723826f0d9211a434e8b0707d2051c2b2855d0b6614cc42383f9130e023c5fa85738b7e2fe20e1cef70386118a264c2b505de18ec7c181b505020b040ce81a5135e29f45518a95048e02f424bcebb0d6e36e407c80e3152e1034549445185de18ec7c181b505020ab415f82c1029206741468450856b0bbc31d8f83036a0a0415682bf058205240ce828d024e06941ed8461056a1f944d78a7d154602fc1238ebb0d62197c6cd8a7508a333f42d98496856b045c15a89c513d203142288c6c856b02fc633428d824e0bbc31d81a505fe009400a836101a6118c14686130aba142415a87790fce1eec4aa8909017e045c5108c6c856b0ad426441e1822e078215ac36108c6005401280d3024e15cc15a87e089931d5c3d687a50f9e1ed41238e1501861d8475d428d86c2118c00a802501a6049c2978535051a13242b987c30eae1eb43d287a103920b8407082470e0e38522b9c44d18f215ae06280bf0ec513261468015004a034c26487f10f261d6c3f085a50a121ccc2c287ec8993005401280d3056a1f0c3da85090b0a163c3e584d90f7d0ad61b08463002a0094069811718ca0ad4764878a856b02f444688750b4a1424399858511110a363bc89410fce21ec3dd895510ba03840e482e1048e02f4120cd631d75070e2898552829306740da82c1057e0ab414082ef0c763e0c0e1824102922ca44578a8f14962d44456824701c202f475d86b10d6e36e407a8063056a158c2da85b3092e2c541718b4d0a5e386c14688d903b2153c76d81f90155125e31d853507d223642a785131ba6084215accfd0c262c5429782e31699052612082ef0c7606d416082bf055a0a047c181ef0ae61c5c2b5855d0b0a160c30a8cfd0c2611a4291814901c20ad451a8b2b164a2c8422780bf0e062c8c2098b1e856b03840da82ad0502125c0da82bf055a0ad224bc24716822c4433281c90ecd0ad614084db0b92398415a41498b0a160c2b58a77151227e45488a8b150e29c4123844f017a127433281c90d621adc38f8db90d3a1c6426480f7029237c424b47178c763d0215ac247148a0ad459e45c9848e281c56682b5817a1d7415a45738c760bbc7a0856b0aba1614309852f164e2a345a182471ec9090631d81b5055a0bbc0d281c313aa) (q (ReplayFast.packedGroup 6 0x21ec2c28941048624240e488eb083e1de45858e20892f0c7418c84968ad715ac43a80bd0ee1166e48a80c511090f661e383d88a9f153c46940db9d8a036a2b9c581068115562aa87288acb217c3ea426984d2335a2acc9490c5e25e22aac55512b218944a645558c5e189c4c4454f9302189c4a44533863a3d7a296c62312f1144e1b885850a11135e66b8015004a034c06d841d04b902461b080150121134e3e787cb0c521eea240c31d06321202264ca2312c10b0616084c912b218744aa44c98c4618a44c641e18fce1eec45181e10ef102460d1809083670c7418c85311a8906c641f81b1036621fa1e3c3c7131a189c4aa426984d22614317895485f70bec10942698c5609a204ec19d0139125e47982c31011120629784ce88fb0c7418c84d31b6a08d46c14251863a0c6412888ce88a30c5c66443ff8b1e12fa1ecc8db11be187c46343c78c5a18844ac438f92fa18b44a4435d89b620721a0c5ab02d50bce1e482b485c7235c26c88ca85bf137447d42c788961eea160c9851312187c4a642b5862e0c640388356856728dc606428d863a0c5c2c184be850b23bc26c88fa84f725e44b684dd103909be1b983611b86167c2c1851684d318b44a6425d929225f4314897884a30b0c4024249849220cc145886e84930a14141882a848b246c19b84db1b6d09060f28650845f04ec50d421d87060fac73c420180fe10ec78d41ed87263a220ecc4c7066d072e71c88cc838f0034008840307b20dac1a041b589262d620cbcb5516a6188c5ab41879eaa0e14197417d80ae0764269417b8b56160431885ee82f311ac3a58d911c1208bc72e414999522b9460941478186070a0a2c5b10be9050e2b689370b2e08bc43b411f8ada18a42cb4119848e02f42bc82a7032d045e31f8f4081f3164c21540f588b63622072c11f05e609ea060c2b304b9014e072846d0c5e3d9c12786d111ca1c14029405586a621c2029c3fd0aae165a00ec2ef0c763e0c0da8281057e06940ce801d1aa611f423480c10172014c02a89fb131e1fec4fb4055836a0afc31d801d1aa611f417785b50c2614bc02981a51f06030406b80b919fa11a40a482c105020b8402a89a1132a264c4cf899b05c60724072824080ab01542d280f5145203e412a8251147e281420c882281f303840a3859a81eb16940e186b1028e1fec516405594821fec528405385de18ec0d28f83036a0afc06080d7017200746a98469058211f40ce81490502014c02a82e1022e03840c3817b0ab2169435188190e0a0ff407c82471661015631d8d5308d211f41778f8300aa2a0c3fd8a9a80ab0bbc31d8d530b6a184c2978cfd08d23e0c2d28055038e0d740478a8080ab16946a9846908fa091c08c81c305be1ac402a8a9d152e0724071877280ab354c234847d0ff61ccc0478a9880a70bbc31d81a51f0606d415f80c101ae02e400e85b519fa354c234847d033a052416082810396014c4d289b305be01540be8eba80ab092412289b1103e268a029c0c1017218ec00e8d5308d211f40a481a5036a0b0414082e1022e014c04081430d32197c34f8e4702f603944f14053829218ec0d281b5003a354c23e828100a60f2408b82e113b21a844ed405385de18ec0d2819d003a354c23e85b50c2614bc06081b5061633f413482bf1f06396405580d300aa014c011823f03b6398441140c185de06d4185801d06d618ec6a9847d0b6a184c2978179033a33f423482bf05820d8c4788441029206941408f8303de05140f68063014a030407a81cb040226bc4d9844f071e2f9c31489b1043a326c64c8be31e8a26ac1a98c96843b03144d684191355080608b838f0402278422789e28403045c17080e5030e169435089e88397270c4d380e5040103d607a81c7039604bc05f821d022e0e3c5fc849517dd08765418a7b0b4a1ccc540841914f1072e0e5811714de2a0c16f80f71d861a2a0e5c38f18e6125463541c794fa2ccc08b80e1043903d605e80f502320b7c05e87fb1536070c0becec30d6104663fd8a7281eb091c05e82e1022e03840bd8e1701e90306177863b003a16d4309852f19fa354c234847d033a05240d281b505820afc1408f83051a28a44c989f514661e7c3cd8a31145a091c07082e10b4a09bc3fd85af02320304345869f1b221dcc0be83ff038e072c32a8aee851b0bbc31d801d0b6a184c297819d029206940da82c1057e0a047c1828d13fe28f452f899f048e16940a382c6851b052416f81b5057e18ec00e8d5308fa0bbc0ce81a505820a047c181c9051a0ad44d0899b01ca0b8c32986c51b310b8e177863b034a06d415f8f83132a00746a9847d048a0f1c4c842b5856a0b8c1288a05078f39847be42c78d1616ba15ac0e1048e0ad2146c9fb131e27dc071878083db051417781b50616007431d8d530b6a184c297819d19fa09a41ba80ab03f23cca0bccdc7068d051631d801d1aa611f40d283c90852108c047c5851e81007600e890508a1007631d81b505de3e0c14082ad057e0b040a4819d051a023c0bc814506160694240826901560f1c1e282c71dee00740f687d90fde1d6405e844f18f10b1e7a682c6803b007400780d284d318ec177805b0a663aaa047c1f9014e023c2a741ed82f2052408b8481028a0bbc31d8f83036a0a0415682bf058206741468127061606941c7844d089e) (ReplayFast.packedGroup 6 0x1ce438c88eb06360c6424c84690841026e21588bb11d623ec3178cd70c6623fc18e831b01360a6c14488731132164c6d7409b91d623ec45d862f19ae18cc47f8dfb1ed21f7c04d885480a722ec475831d062e240c31382dd19ae030447d8649049e032c029876f0856162c18186d111ca3dac156856f097223ba029c8eb12060334471841111ce014c0cc87de819b093c31382a30e76198c70e40cb91d6240c06088fb049e189c1b8831b06d20c6406880cd11c60a8c3988d910366032c43982831132039424587df01ce03fc47341b385020dc41b08027002a006c01287af08be0a6414e828710e620d444c858d0a220512066c281004e005400d8025019a085c3d7829910e5034618e8027002a0c6c00d80250856162c2b485b111320a0c143887306761eba060c62719ae009c00a801b004a18f447f81b305020a7c150829b051220d43d788731132089c06888e314b603043ef41b38c4e335c31e88ff03661d4c331874f0dd6168c6a888e31c3e093420e876e836737a4118846908d61f7c15d88e6819f033c0d981a50682162c2c0842a8367033c475890311ee190466b8623022e23ea067c8ff0342033c31c88fb0ada186c0d981a50ede0ab4398865f06e2009c00a801b004a06740d187df0f5e04940e18d49113106ce47f830d0341033e47f81a1019e20240d981cf11e506ce11688ff03420a1448188eb11ce11ac47f85a30342186c47d864504a606cc08f88550e620b94781422d91fe240c2d181a10c3623ac11688f3050a23ec32282530366047c42a873105ca1d2c300823108d20aec3ef42858c860b62116c8ff0342073e16f864311ed033e47f89030b46068430d88eb03ba097c47b8643092e23ec2b680cf039e1cc43a582950462215472a87de839f0ab40d2876e819f23ec2b681a10c36239c23581cf0ea22394382811f1d160ab4116828510e61dbc72e8907019e238a0e7c5a30342186c14a82e31d1a21543ef8523039d0b8e17384731c11094646b82e31196137c1284483863a2f5a22dc58d0ad1113e14b882e87fb16ac2c0888e87f3246448884d912190cee068833a87b3156446943c7918611ac46f43b5802a00943da80d50d1d098600a802504c1071618b8015063600940e283f8874b14b44a440cd819a162c19dc3170636116c1fc42d9863a0c6416c84ce85db259426e895c85d311a4237846b0fe20aec49a41bb86e60d840dd851685c300e46d442d986e60054010801b06d2009418c853f03aa14ea136c2d7122e09b2169c833053620aa160c97912da13644b042bf81c61a2c3498d910e760ff42ab82ac85770c6c18c80eb08150ab612a85968553095412688d6854f068430d88c7117e112c0bc871509310a562928e2484db169416b828904d9090e12181a111b50a4e0d082d913190a3e236893881b700ec06d426f85f23c020bcc61f02f109a61a98e1084c70e046ab425d853e0a4a12bc039064908c630f87b083c30eb47b941c9874a3bfa0e1c2951c8d06f61d483b4836f0dfc49541178b02045a0d8c3ad099906862de801c8337017475140dd873a03720a3c3630bb5036e0f881bc817700d405d40bd86a63752048c1b1102e1ffc0db87f8803b090c05e801d051a09a4465401d817a0b641b8831b06d20c6400e823b05de0bb417483c7060e256445b87f50916161c205889112720a3c7a3401d817a098c1888015004a068404882bf1f06036c15f8015003a3c5c4f9401d857e02f42898025055a066c14082d9004e005400d81fd09fa070c00e87a50f521ed42bc85a50896172c3d78747083e1ab40a38756803b113c0e4801d1205072620f856b18f1070e16c801d12b1066e1b8836102ce118a048c1a305b202f41468e5b01221c041694091812200946d0884f0aca066a0d0c1a1012221141b983610a3a36820d0c0bd04c60c441b88361057e3e0c23184d70a26098c2288f4104de160c3e3859b12c228842568c9e817b335c05e86290486231c66b80bd0c520dc40128119025a0b0412e82ef003a06740d2883b0fce04943bc82a90336228c2d282e11c8e0784363846904620fa470d85351282072442e411983461eea05ec2d90486235c4c482ef017a095c18882bb0f960dc41b087f3129902f6444824311ae02f4153833a817b090c46b8889023206843c381c3017a0cee0d187ca8343090c0d288d683370bbc19d41198486235c16c898905de0dc401286b10cbe04643c3819b03421fb409287cb1c8e0cec457411985b2262418c811901c2038c3f684831261046612188d71112068c08c87ca85b3335c2fc82d905810f1e1b9837105d216ea1c7c4df12d10b6616c838f083e10643c5841312aa1c0448e8935111a11ac07180c3048e19821c7c8ff05b30a3466b861f127a09a625884508487335c17f82430bf20f62121c269051a335c1c783c7131a12044ba8701111a090c47f8419123a16144018413083e157449a878b163a038c434876905b20724383458592d2136c41243c799ae18b41348585078e0e3c67e855d100617222c2c2690b52335c316831d06320f1c42e848305b224942f7870110060b0c43d85851282090c48481c911d6107c3bc80e31d1d17be66b838f0b920f1a2d4c26919ae18b41e3838f10ba1f9c2d485c98b920a3449e45c99026120426d89408b530b6466b862d063a0c6438088030586))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c03780e7003a006c128805307920ad400e802104861924240809b00a6006c065840d07f1032e00e82a900a60c5c18c835700c601bc067802104861924065801b01c1032e010801d0486186c06581430e720a0414482a11b721b3c2d7889f0f6e1f8c2db872c819f006c01080ce8137014c18b831906ae01bc00e8021048619241ed809b084a018c00d861b01ea0aa406f8739061e038610b882081bf1c646dc8021003a090c30d831b063203f407b80df01c20f8420587e708d2126207ac053062e0c641ab806f0036039e3c3877d09be1d7a067c825071e2612013c03315c1006e010801d04860a34327828d00a60c7418b84bf0b22163c25e84ab004200741218015004a0c641e485430a1e0d5c067806f01b2006c1cc8027059a0bd4324402799b2039c07a401b804e006c146805307920ad418c8021003a090c18b84bd0a863a9c18e84bf0b1e0d5c0378425080e164413586490c1608fc0ed80a10421039e01e8db08197008400e82430c3615b41568597049e1daa00ec1a3062e0c6408181a10196190c02983c906ae0074206841b0c7600841b8836108c60dc41b4848500c6186c012819d061a0294072812512521edc3e5875704aa0afc36740cb83460074029841b00420c7418b8015004a039c2c780cb01a6098408b81bb1b0d045e1b9831d05721302073c05301ce106400e4103803a00840818985020b106402941038042007402980ff07920ad4412838f063a0c5c1ff40ff804225f204dc425020a0aea048c091123a1f3c22689548123288416387b4803b00841b88361002a00940d281a308ba035400e830d034224743c587cf12aa02fc2268c78803b068c1b88025033a049400a81a501aa00841b0845d0122007402980ff0d1e134c66b863b0f8d00760d18371004a06740928d49002a069406a8639044e007404d40ff862e0c6405381c481370dc4012812506c2117448e87cf116625543f888311119024602983170632026c048806f06ad024604d802106e20d8422e8317002a009418c81a301aa02441ab40f5863233640818c9281230a4c17f8371004a029418681a3033a049434783b5023202443d6409b80420dc41b0845d05260dc400a8025014e069418681a3033a0354092868f076a1e4c3dd80918fa6296c3e740218136008402983c90122070c073c31d06320b0416184c88137045c2b9809b19ae153c01080d18792014a04dc1b301ea1604048802106c20da40bd809b0c7a0f2c29984190826107c4c082d9129222ac4b089150f0624b44b685a70af61274071846b1ac9026e0488cd702f600842a78839051a026c05381fe813702442fb8015004a3b4c1134091812215cc7b58cd70122008402983c907b20bbc04d8db5114e1322048cf6b0042335c0488053079203fa048ccd70042014c1e4824880430344129802119ae15542a78839051a1c040e740219ed60344129802101ce014c1188071036604a40e182251a82024207ac5b10459008618e831b0ba2014c18b831906ae04a4068837106d200840ca848a80433dac75c80d1002a0c6c010801b004a0c6407a811f081608ec11e81d50a9a0834293421785da137c26d8970823f04a4068819501c903d67b5863d19b6014c037811f04a604a400a831b0042006c012831901ea10942058237047a075475c80d106e60da410b82050a82153210bc053056a04a410b88430121085e09681ef011a085c613871b1a79085e18c821700723d647798c5c842f30bc37e8bd281eb162c19d80f50b62350410b4253834604a2124c1170a9d04a618b831900a604a40e2c0a506ad04a602981290d7e1064094805301a21afc2c5837306c20c7401083690bca05ac2e78cd7121e03fa094c0d100a6071466b8129034a107c2aa412980a60c5c18c835700a603440e282490252069c1b88025024a335c00a8071022e03fc241855308fa0af40698db5141d04a666b8371062e0da40128319033a15542cf822d08260d5c11b82330b62121405081290325092606881c519ae0dc41b485810aaa067424580d119ae160407f85550b160c6c18c8425081608dc11d83110bce154a0e2c053056a3dac0e285890b1a17740ffc1ff01210716029823100de0c7418d85d106e2009402982491ed605140948483056a18f400a81c5081a035434787cb0f2e137c3df41c5849218f4212837101a20da424282490c82069c7b58145038a0dc401281291d721f5c6ca424981a2094c7b5824884a70dc40128129024a16c40ce822d01cd09263e380531e6201c403780d105b2014c18e80150636009413d841901aa17443474231862e0c641ab422d8b0205aa10bc249112a113c43541c3863a0c5c76b40d18b56034402982b50136070c31981cf812214442a941c380a60ad42b9809b0991033e0e188db019e21ba0e1c1c3111a0a5c42541c3853e0b4a0d9c31d0636174208fc589090503fe1d2898081cf0f643268cd681cb03944ac828f0fe9039607287e708d61f8a072c46f08e62492068c31d0636116a067c219054a0b4a066c30d0c9d032e1b8858f0a11026e2c4834080a723dc06780530136030631b85730485026e06788f700a622ec47588fb0c5e093c66b863311fe026c060811f0e76198c06587df05b60a0414d821710e5032e06788f700a6066404d40c191f623fc45d824f11d618bc471844b0546) (ReplayFast.packedGroup 6 0x1471a415b8576342c0c982bb00aa01c467082bb0712097c71981670bd636940ad8463085a311c6438d0f0dce32ba12fc03917d636aa0c9c2bb1a160aec02a807119fe0aec04dc039096232d46db86db1a1a04f409b86f7190e32bc75087bd1a1d01c65e88f43183d01564b780550696015c6aa8055070a1dfc1a580570e9a22d425a84b7075a06c4436804309e21044773826703ce08dc119825f056a01c40c98e27034e05bc2ea809b0afe008466b409b875a13c405b867c80ab0aec67382bb19d2010c27882e7076204441a982231efe12d404d8cfb030e183400b854106020152173c2bb00860e141718353170a3dfc1ed82e59a1e20f464342e385762ffa092c13702490b861c9839718b90b7e021835307ce3dfa00fc389003d0b76217813f07750b6e2198e6285b30504169422f828204dc61f421b807604f400440db870a08ac2c984b71bf1002610d822f01b6002433a42d7825e286461b42d389620b82163c1f10e5d0b0e04980aa858300d477a40b181623cac08683ef0bbe395a15fc17f019d0af605f8e40857705e466640c3818626d215cca1f03462c020d5ce5f057100a622381ab07ae00a215cc379088e158425f4231813208c215bcf3f0a79039e0dd80e70be10ad603f8de102f502de0d5802907ae02da156c1e5174d0aa61f08e391a7d0a9e7888886854b0f5420542a38282331a144c13b051204ba087c3f3021e035a150c12f1e310a7e2e7845c853b33ec3068c1a85371b0c5f441eb8712150c0f5417d891e3b3a04dc09b02fa0152149c4311da109d60a78275024d08b66ef832a803f070c00f8dd084470e1446a417982f208b45fd42178956095a0bcc17903ca088a0bcc17905362e7c01b829306a6010c14e829f070a372c7bf83db199e0a8439086f50ce63cbc10b42a1907a31d214fc35919a50a761a983591a3e34946e58c91027a3a1a14dc391006e332414cc4b11b6105e61ac8037072205e44b7838307d61c840c886f503de07c43398bb7198e020c2f5812d114a11920bcc299045a3c940f88cc7199205e46d0429986b20ee414c81f10492331c0bc8cc8853300dc6f74295995a32145d78adb1a050a4e7038e0300021bd433980831c0a0e6c1168e4b06b23e04149808319920a541c2829901422c245d9810d07e60124797873f17310a665c38c4b170a38c461a4295989e02845db4293998e0a4c4b783eb1e522eda149cd071b4a056c0978c8481f7077407d428f87623d4a028c0ad00a10a260ad8cc684db0a24136428d95b60e246d280a104790a1e2e28f230a090a163388e3084f713c44624265892a3de2130c30d03f5096e2498d0484b310bc24787231d410956333889c84a713dc1324251814a2e7a127c4f70bad092e7258c5084932834627414782c63c5a092c1251d4101460288146848739a457d423d9eae08ee77187d71d6508c636b8d3e845b029411641db83b632da116c391077e1bdc3358d67173d085e65281c519a107fe1d881fe842300cc49f41ff887e13e40bd41eb89e2351a0edc0b310a634820eac011111507467a4891304b6210a00ac0150d49073e00a88d881d3005407441bf802a06fa0e2c015172d070e00a8f26838300546b041bb802a16b20d9c0151c1d068600a884682f700541bd4029802a00a20bcc5eb02f207bc7a241799d263c820b5ce390641051e37686c28007077400141439d4a051c2e7826508bd04a61f08454824b0014379411f8b8612543918afe823300541c388f8822f04fc37c4105885e123c22b402f80621bd437986f70db219ac192832300d206bc017410382621a5a07fc031048103f60f28006815f02bc75040f582822512073c561088d03962e68d4e81c710ac038842881c319cc06fc6f51c0d034600a80b3009200a2067c14b06cd032e140827d052103062c982590451026e0e8885880131a1c004409182e60e8409b8d5e80e3163c1e7406f9a0a3ae4626405388762052027c01512463d3430a402586fa0d447224021901e193a00ec0a11889006e016804e802b114400d801500e2014a00ac05300360054010801d0486193c1188419082602442cc83b9083e186c04d891508961e0c037824d03d6126c0e0892d004a1c7407186c08137005407f4091802a2522037c015003a234a012c31d06360b7416b89811b5e22aa00dc021003a090c00a801b063a0c64327864b0b320094267860302d500964b0835d12d9005603781050196007403780c100360084121861b0b3205ac2d080cf01be0054490890d101a247445f87b50aea092c0724015803a026c06780df004a03c400a80d50042090c037809100a616640b585a106e203041b48413090a0d8422e861b01c215dc06888c312721edc12680e585421aaa070c98d0f9e0ba405f8c9c81a3037c067806f0042007412180d100a60c5c18c859902d616841ab80630826026c060861b01c2237c1e382a681c30934367868b0d1a05e437587d30542354206fc021003a090c03780cf01220c5c18c80d100a60d5c03184130136186c463890912aa24943dd8577079a0a8405f83e30d660ada067c05300de104c00e837101820da4242819501ca3342065c2f300a5026e010801d048601bc060801b0c36014c20f841308321e2c3bc878f0efa1dd43b88577089605e42d18741095a171a037c01b062e0c6402983c9056a)) (q (ReplayFast.packedGroup 6 0x18d4148408b97123d0c5dc4045875a053402280b3021a36b46cb892f046a132c15b404b8ace00a65d7803f1769001e0148187010601ec1c680070a8600a40ff84051b82012c0ae85f08097020c082802901ce01ec1c68db303ca06fc2028dc109e210f4018851f09562fcc0ad8107084a16542c184bf1bba012c03484e70cd9001e2788083071a01ec6d98105005207fc04580fd075a10f420281e51b82001c15b84ab09963d8c2b4815d992a1604212810702b70634307848881cf00a40c38105010601140ae81bf06dd022e1d684f100f60e346d9843d03fe09ec303853b0a7e132c106856905d6176432385831ec5001e0f780070189013e13d82c51be500a602a8083011600a42a1838d009e01ec1d68db301ce0de40f483491b8a289467d850f0b6a12340d181e519ae056c24984951a35056e0d78ad6816f0eb40ad402980aa020c1c6804f020a022c0238dc909e201ec6d983ad03d200a4030816b056d00a61d680290b6a0d2429d853f0e9a376407480b681170414027808300f60e346d983ad0116150c07381ab1ce606fe0f781bf0189022e1d684f1020a013c041807b071a36cc02a81e903563d8c6ff81bb088e0f4c6e082b7011600a40b5c33d03ca2b7a014c3ad005103f628d887d1d39013e027808301fa0486090814d091904862878c8281fb013c2a1808300f60e346d9844100aa04140628031011a159c49f8c4a818b1dec622408d806212c41e18db1091e12541cb8c62809f020c06984f1071a015404680c5095607a402785890b1e14740f780fd03ca338c0968a0a809f0414041807b071a36cc1d684f1018a12ac069808d025a110402a892f093e20dc29d804f02d6145431a836f001a01146ee8343045610540d381210522331a0b5c38d075a13c40f4851d03de03f415b81e51b8206c42068a0b19c5031604180d3011a13c403d838d1b6601547b18dff03de04140d4892f0b1616340e881e9037e07945718ac5018a3212082c09f010502361d684f1010601ec1c68db3088a11042168055011a146c74e84ab0b1216f443e81e9125e127c41b853d0a7608141fe863503c605ac08280fd0d02312a0f1c05d1d3608246ee840d082a10240e8823f045609aa046c08300aa07a404681e5142506fe25880fc83530eb426584a903520ada0b5c4f1056a24bc24f853d040a392462a825918ad041601883250dba35cc2de816b020a0f6c1f081d1048230f20d7cae70c422ba2080c15f0201034e1a48385075a13c403f82b5130e145c197832b001a162c1a184cb125d020e666805503c60aec5d281e3035e015405580830402078c1c4805500fa06fc0e18439086e2ed40698393175e377c0f5878519ae2e4424982a081a7020c02a81e300fa070c0698bb483c7099c17180550156020c1c481bf087210dc13f8267181a328c0f18267010601f40e18c0484cf0154055808304ce0e4c1c481bf01a63c7c0f78beb0bd62294664426784ce020a13fcddf0439099e03e81c319a1025e026809702e209c2117c27f0949034e1c982ec8107333c02a80ab00aa2e7c133848f072605dc1178037075a13c404485190d220ef40f78beb0dea1bdc339866b1e5e020c035812d01e231d46648ca5009235fc15f80b3070a0ad406982b11ce5099e0bb853919a108be60181af02ee01540f281e9045e123c133828c85670fec23a428d835e08bc0188089181908be02a817703c606bc0f481e500ba08bc5fe828d092a1b5461883490a862b7a146c1e302ee01540d781e9045e2ff40f2826786922b72117c539045d08f60af8edc83c7015405541df827e22a20c3c6d50692003400b8186835f01545be41778576332a057c04d015d00be0b9848f1be9002e1898031009a01dc2478ea11bea1bd437b802f02ea05dc36c866b1d2e0c9472683dd03c6077c0d7800a815f02bc6b7422f9cee1b6c76a8c0480ab028402a415b8e9a06c420480b6825304d47428520807f00fc044ce19196901560528054805300a422383d31b8101560ad80891bc601541c48201051a099c66c8c491822345c64482c7196101560ad8057069e1d342018409036207846f1808900aa0b2c07282b31822335c68a8d1719121244258842f027a2334385812880ab056c02b834f0e9a100c20481e10112015466c8d0101ca30446f181f119ae34546ba8d1683970f840e5408982b608bc1c4826705b2056c11782010712015c02a8de3069e078411e874d0812100c07282e905ae00dc5f580890cea1b6c65a8c4485d32f3c5e98bd505cf00fc2588d8d03d9099e0b381e10bad08be0ad805504ce08bc16c834f036233241598c4b1ad230d2159cde305650b6613382ef05950b4e09b8e851c590a661cb82988597015466442b391da057c0e681e706161f5c165422f84ce056c02a82d905660b9c6258beb045e0b4a173c05502b6099c16c8c4505670bcc02b82b31bc60d3c0f0874d0812100c07282e71a4e32fc6958d2f026a064a173c03705cd0b66133815b05d20bcc0e68c4b17d61b4c16c8c3685e72fac6d142ef872e0bb601c829885d3099c0ad805700aa378c1a781e1039a1d34204840301ca0ba462a8c5318ae30e462c81f1091e10bc2e18d7685d300dc1598d0305cf021433986f51ef23a8424a8d3484cf01545fe8f43179903960d8854306120394304425f898a13920c9c3970926) (q (ReplayFast.packedGroup 6 0x3c7a084ccd1199a01ac66b8109027e050c4b780a10696304c5e6842f091e01dc18681af040b251c7218c18828704246068eb9179a01dc02b830d069e06bc60c84eb028604e673681390199050e60683130d76304a09fccd119ae01ac66681d1021304244b78121019a39b409f80571c7904260a1810903da0d2c18681af199e07e603a8393085e123c16481f9192107b60bc83931a1a146464341098182008e0af810906a60fcc42882070046108a0a1c13f00ea0c341c9834f035e3b7c6848d03085e123c0fc413f82f20e4c76f8cfe827338f4090c35f06d62542035ccd719a2081409c806b199a04fc5fd81ed02330e0c1f58349043a04840558f2d093e225c08c814283db36740bc83931e3e2ec209fc393181a2ebc6ce8f1e827301ac4b780a1181a01ac6638c4503da32b40a88c0d1b3a018c2248cc7052a04ec460406b999a0e4c66381391826303421785c5091e0f0412c86f50dee3d8409f87090cd62f6c229804907b6249c39f8b7f01e201aa09cc393198e367409c8f1f176602846258cc7027207b46598d9d02f234341c981cd191600d40c8420599a2081466641399b3a10bc2478138840b2fec1c98ede840305e46638d0d01de171412c41f9928e390a0f6ce7f0ce237da0dfc0cd0bc63bb41f786090c9603b40df41eb83fa352c168400987b600220f1c17919d906be02b874d03c2100c0d7406d82ca12340f78329077e01b4199895708c107460bc8bfe81830fcc06041c38b8a04fc12c4083875a0d246ed83f3021a06c41b2842b0e1e167404141bf85ea0b3a0d7c5d10c1105763048e7b1d36100c2e84139828214ac07a40cd8bc60332072c561097503061a980c104d1038e060842a81a70ebc02e8e7b1e5a38f4208849f01a6038a004c13b00110306021877f06620d7c44b886c80e7302c06080728047008c07240e7843a35f479640d3837619142d980e702f5023e0d481690c36001c069815d0bf6023c37f896f03d20ab4576408f800e186c09c8169070a023c30885b511e9023e30d8b790c5a18a45ab808f16ed034e0ae85fb0352001c069813882bb05740d4c00702d2124c0bc81390bf606a20d5c2df1bbe088a0d4cd13032f0d245ac408f811e3d0425b8e908273186c09c4147832e051c5f24197825e30ac0998bf681c303842904193875e01742fd839309261bcc0c984790d7a0814262874308f60d1a09ccb6d07d21bfc09c8f7683270ebc02e8493073e17ec37d86f308f21c4c35e84c50a520d1c1ad82b2830f05e467f416b859232120b4c159199905760038cf282b333441738cc8829b05e468f8d13039a0b4c65c41058b86041201fc03f032e18bc3138b76828f328409b8c708273185c30882330aba167a072c01101c9048621c829e81a301fc068411f830e128a06cc0770de101062118041054a036208cc19f01c504160a0870c81fb342c2498d0e81df303c1518d0c81d3342c60782e51a19039e2da856907a60f4421340e587aa03a420540d3892233c205bc057069e36fa059c34f010502361d68eac8117022c24884951a2d022e68d84931a29020e6e38de5047d019e1c9824280bf2c0457b828315f9015668181411819013e1fa80d68097096c66b4045808a309409f8be0808b050409d8c9a807f2db45b4862516a500c60188af904ba2cb41458b3a80630bfc7a88af8800f001c666402f95622b5414b8ac0800f00bc02a82bb174a0aec0418007005e01ec0e18031007e01140f282e11a1e32bc7ad8c46808b0aec017808300f6001c0e1803f006210ec0ac81e51a1e311c726866b00ce1bdc0f68cd6807f0aec0418007005e00fc1c980ef0232338201fc083000e00bc03d81c3057633aa017c055173e0414041807b09e2001c46881c3008a0794018802f007d01160418f1d000d00fe6228f39072e2bca017c0310482310a014c5b904f1001e02a82bb007e2e9401f8083000e00a41c681c500aa0aec0f4802f06ae00c40258d2904820112025c169013e058c0f2877b141230ec0998c40807f00fc0038029009601540278bbd01de0e5c29c8b8a809f01540418007009600fc6198105028e00ac5d784b11b620f0c1cb8495171900fe003803f009700bc041403f8062020c01483b1000e00fc0a3800d03ca24fc622866909c500fe02a8083000e00a40f4838d09e201ec1d8817b087a07fc61981f902d23b1c26585690bce147473985310a5e2fcc2c1874308fe079421281a5123e335a014c0550106001c6198029178e00fc40d802f177900fe02a8083000e00a40178c33178e012c01f8ba28097206c5df4045813e316a014c083000e00a4017c047028d00a604180550052159c04f8d03006224fc6518c5e8053020c0038c33013e023468280af1889001e15d80071995002e017800a800f00a40c38029080a370402a8007020a020c1c681c5011601ec6d9842d1752013c5cc8b8719ae04e408f4029820a001c0418055008a00a403d838d1b660de41a48dc507a2372402380b700be03945d98cc717222e6466b8b87176a04fc0c9402980aa001c0148ba8808b020c022812101a5011602a80070096015400381050116020c0228bc70052206c5de404589e2150c0a681e900f60e346d98443008a02cc5d480e70a2a17640d4892e81cf394c5f98a0a81670eb42788543088a384c2ec892f0456132c41b853b04f2) (ReplayFast.packedGroup 6 0x9a431b822507e62e141a981110086043c02081951e1d01e604386771ae619e43938287016203d2000c0a1000100e61c88e4e800333240528001199a00e40038e4b183100066668039014a2f340008c16807300e4664404b872a314201cc01d007a33340258079198e39b41ed8039010239444af8da1072e001c125407983e200e4779871b0496001c627404b999a012c01c80790532092a025c08b000e012a03ccccd00f20074010803c811700e41258beb1de501e60bc809a8097331c01c82f71de609242598c4a808f02b403c80c9023606b404a865a80430eb41a78ea90a5e14c4010403d8aa6001c2a8402180ae0d3c3a6840903620c2420183ad068607842e880210b3216742b480b303ce09cc47682fd01da0654167401d811e25bc047801d02ee0e1445a84b5096e0284052803d0096001c6f18e270352011c0458c151a360b24646404b803a00f40478177070a047c025408f82ee00f46f181688097023c68b401d803a25bc025801d01c200f468c8d1d092a02846278397014a305c06082c9191d0386025812081ab17dc5b5404b814a00744b7801d01aa0d2c050803d199a04446f1808b01c2304c0258c150b7e0f0437a870902fa0f6c07140e183ea00dc7058f790ce6312c4ad8c4c81ab33340e880a1007a33340fa803702f2311c1328d0c80970e5c1c98bd280070d4c088804307e6057c087882901aa0864255800303a900760528ccd007a00740bc8d111bc60d3c0da8d2080030e5c0bc8d850f2a0efc607800117b61bcc6f181cd1aba0a6c60a401d81c2303401b81f5199a00f430d801d1ef205e40258de319fd038632b8bfa81a712545ac40bb827a16fc47e80bb0cee0d6c77e40cd885e35b2063ce311a0500f6666803d02f2378c66540bd886202b463b811d08b2031c0648d99048e1b1c40c85ae81630f6c225894b105101d61858307047d01c625681ca80d700d457a40679d962382027c221009d00f6052803c80ab27040974047872e318201ec00b007a335c050800700aa010c1a98f7f07b60e145c2896f008e05e4074405586a604440218f7f044612dc25a82df070a3b9c02b890b068a3aa4207836d0ad2173428e82610c9d011e1c28b8512de001c1db8d0b1a2a31246448d17017a3cdc658403d99ae01ac1a781110016001c6668047181a30545ac848f18260e242ef8067016222044e080a1198e2f6c255807517d22f3401e83db02e602b409882db064d011e005806b069e044402383890bbe02c444089c1014212ac03a83db07ca0fb46d3851d03de1e346828c85188a1cbc6564047999a001c02a830d0bc2193c32585990b3a0bd40388047025a033469981af1a09033607080d280ab33340038cc7019a34cc02a8d051a06123c52a816b014207340ca8f39153d03366638ccd000e033406980ef1a3632340a083e1031103be1a78e0716b21bd42478673143a322a069cc911a463d7468f40cd80720d3c08888ed0142077406683951c0e25ac0c8895f0df612ac0f783db0cb234e42158ea90b2a097a066cc51029a348a03ac5df07120d3c22e842b06d60ddc21b85991d52127c0e04071861a0444476815f014207340f387d1034d01ae0358ccd02f233ba035cccd0016001c088806b061a1784033864b05ea01c46828d03091e27945b58b53168e093413640718016333403585e1061a193c2ce8599000e192c17a811100ce0e640388047025a053c733817917be30846118ed917d901c62f0830d02be0284168817903de37b4038406b830e01ac23381d080d707446638007073201ac0bc8d0f190e343424783e105b901ae01c8075062604440038063017205e46878d0d1a2603bc247842f0d76279471b80f709da13bc1ef83dd0ab5019e1c48951061a059c21c86191e09011e11482ce8017334466b806b018a34640058067008e05e43668d1080cf002c68c82491a0e05e468880a5176e03346638067191e034c0818cb681a700cc1c989630bfd019e0528bb702a6019c65b400b9a3234740528bb7001605e4688838700f60d245128dc50b1e034c0578c4e80172edc68c82490016341a062c06b19ae33440628d1902f23444092896f0231049668c8c170492341c7988d0702f2344402b8139198e04940948cb6824b0d3c08881cd02a2323c66385e916bd04860f18d18818b334403580c51a3234742478179032e3442062cd190492341c7988d1d1a0e305c217848f1b16323c0bc8d11039a049465b406d82f2011c3668cca80d701ac66b8cd1018a011c1c38ccd00f60294090806d0d9a0d245d98a251b8a0fc4069877b189501b61c981791a1a0fac2fe806d066504866668177091e065a084c179199503160848cd100d63334090809f018a2eba090c121199903361868163019904861c98ecc8213029403540cd837e39b2035c13f02123344666839300d6335c06681431826123c0908c0d06920334609848f085e0c34055815d12860812090ce7516fd033673680cd024238f402e80aa828704fc0848cd1199a01ac0a180490692333c66b830d015605740fc40498692057c6ed8049021a0fcc42b835f066210ac00c88970685050e66b810900d60c346688ccd0726050c0558eb9035f340c28c8c8482870e4c0af810d034e3cc4055817f175e340c656802d091e04dc4bf413f999a07440848cd1199a0e4c0bc8bb103ea)))) (q (q (ReplayFast.packedGroup 6 0x24019818b0082331c1d981790f7a043402c815f1ef601d4183830b00b6075c0248ec71a25012624a8179072a381c01c86fb026e1c4c0cd8cae808312540bc8105028210b401c897b1a25008e00480410772001c0118e4b1a3d008e0048041004600cc02483b9000e022469140499c960022022c3950726348a011c6af02f20ee402080070012062c02285e10046392c68940238766001c2028f4f12f63b1c244836303ae09bc01140458d5e062c1d9817907720104003804b008a0124686404b83160ecc0bc83b9000e303c024c05d080a3d3c24483470c162182022ccc70d5e062c0bc83b90082001c0048d69028206246db83db095601241ca8c7f1a2604342028f4f12f621242448425087e2c7402240498012331c0a08e66808b062c1d9805d080a3d3c4bd8489068e0d8c30581d70a2e041c1fe8424808300241dc8f30804735ec29b8516802b0e2c0b288f11c46162c21a807b076206cc0338014801739a404b4009973e3324020800902120ee400381e91b4207f40f2834915610026004804502120e0c10e802306921d0c7968195093e002c6eb8ea4808b1abc020c06d001100f60b3892a801300246674039872a25fa011c34901cd00760b385d70e563cd2005c3eb0d9a0d2410e81c7096a12dc1f583851c1a377a004cb9f0212332401c801d00820d240d88e9b1cf63cb43ed8045013e0ee40c2817f02e2100c20483fb000e00bc0048075032a008c005849514a9008e01e852f0b3a373a004ccc700461bd43888009182a34840fb802d077e171442d4045803a0d2479687db0772001c3a1853101a6002a020c3f306920ee400383af00ba04340208d3b01ae01247864041821a0fcc1a48e7b08123cb43ed83b9000e082c298800b0106125411e8cc70b860102021cc1903263052017c44902923afa011cf61198e19cc38487c5182a2fa460b848f0525007604f801d005e1f6c1dc84fd0a9a1124062861b092a16fc020804900460ebc02e8d3b14aa05240a38c8d0326381a020c44901a900be00e87db075e01746c083b909fa153422480c50c3612542df802396d62b64715855f117100760178023182e349400e8cb680471f6c1d7805d00fa112401183491b923cb473d84030062261c1bc844709a215742ea85b9046a38ac1148d3b013a0b3a018c38509ea34dc1164023875e01f42248cc706923724796816f03f6008c1d7805d0e8602740cc82770522089c07c822a805f0ee408a817f005e305c2a68d251c0e1bd433987c51c6204b40a08c8f03b6331c0aa8193018900be0178385075e01746c0817f029e2b646be81d705e2048c0088349065d00be1d7805d1b020ee4663804106923cb473d8e2b1afa00c40eb8409081e07a42af8b5d0456154418481fb03ca00ba020c2bf01a2074c1784039988602bc0018cd0806f0e5c02540218ef6310a001c0030041008e7158537004500c61c28cc480470de44c3402186920eac36a8405067e00340308d7b09a20cbc2b1836312f612140c686131de2041c432401d845e381a004c393091e11da001c34903620eb4202833f02b6132c083829d0af90006018800300020d2c02b80230012007401e830d008602dc01080070bc23a6411180730a1e242c02082cc8043007401e800900421532011c0230063378c001c003014a0b8a011c00900020d4c0118dcb0091000e000896f003a000c2a6803d0012000401b8039006e007401e8009000615342f08001070a0c34021803100ae0d2c74c88b500e6143c25a805e806300dc01840398bc20c340218353044606ac7bf850f0c0a192420780ed0912065416a4037800200740018044806333340bc81ed1a1d000e050800300020024052801d007a001c0188021199a0a040318039057634446868c87006e07d4705813d059219e433886750cee123c3938d5b0d0e35cc68780b10dde02f465740038002002400e803d000e008466681791a2207d470586790d52000a018c30d0061017e05b82cd1a86010617a88dd1df500c61c181670bc6270473683f703d607f432480ed05a90026000896f000201041a580a5198e010c00e803d00be15341c28e99116a0f6c28784b50a1a00246e480db016e378c6a18efb081e00c417f807918262f6c08b8c1480f307c466781410571002600080a50012304202fc01d007a0004020800700f203040528cc71bc6017c6098c1717b6070c60a405f869606c402b83ad0e9a10241848043016e0444436852f014a331c10181e7031e0bdc2ce842b0c920fc40a2805e80f3001c00080410696029466380431a2a346460885c51b3a050403c8c89006a0b0439a86790cee0d6c3938d730a0e3c5422c4079998e000402080a5182205040038d191b3a0d2c0d88057127601e46584041800225bc0528041199a000400e854d01160e14663804306a6088c19684ab07b605e46868c0f0436321a045c04100020074022cdcd0a9900261c2804306a6088c5c2832d006e12ac0048c88808300044b7801d007a001c000804101161bbc02280a5198e1a3c0bc8d111a1a303c6578d9d00f310c403c40458082331c68a8d19008a32c421880a5198e00046088d9d00f1022e00e803d008202940458cc70002304468a8d191a2e01146ce842f00f1010600080410039022e0bc8d110402343a022c0a50089021e3418f088063192417a80308083) (q (ReplayFast.packedGroup 6 0x14843388d5b00e5010600280330012001c1c08059014e2f2c0204043981e001c1d4805909e2026436b8d3f1825010660780070752016427880990cce39340318c2c806f001c1d4805909e20272002c005001200dc00383810752016427880a917962e5401dcd6b013207bc36b821700b900de00480070152029c5bd402186aa3a52002c009000e0e041d4805909e200140228999015200840978d690a4219c404c8037069a2f0201bc00700b20ea427885210ce202640c483db01523534003838100b22f2c00f8bc48043001c05484f100423ad403a40058012009c0028007015235a45d44005800e0e041d4805909e23a5403780a9025e14843388099069a2f0c0028b9c804f002404380068043001c1c083a900b213c405480a717962e0c1188b80802f001c1c083a900b213c4037812f01323d2a00ac3b1147201ea004ccc9002a31f40108009002a009c6b48d1d004e005c5e48d10804f029c60b4021802a31f400480150116029c6038d211ab235a467a808f196d002600480158042005404f40218086005601c8015095a36ec464812f011e333a00ac0210106022c00a8027069a101419f81b102b613146bc84ad0dbe041c32c84290b2a1382013c0a71af21b5c37183b1181e2c0c1fd8e3b17d200bc2188695055205c46f98b04802b2fec00a8cce8043020c0108027080a060c020843102661a5403881710b7e37cc66b40278116020c0108027076200ea010c037002a008201dcd3f0dae1b8433786dd0d1200cc1898d5b1aba0f84234833515de3934050842d026600ea050cde715de36f40798e4c8107020c01c809f8116220c04b40838106334204ec09904a9020e041809509fe333a04ac039014e2fea041c08b013a0254646808f0105025604e8095011e04bc6dd409d812a026e045808100c63cc204ac08b012a00e204bc0a717b5025604a80a71af2023c36b8b6f17d1020e6bc808318cd02560538c14811f0dfc1d4807f138237f403781bb04a5022e0008b9e811309440008b7c80f70ea419a40158716059400a824f00f500060548000802f0d346aa801706fe3c1c74084350341021e05480a716f9020e5b786d680f701ec1c581b280fb003400c81011b8d01e61ce831500ee1a14274809880eb0dfc0d94073995e321c6c78d0e80c3151c1d4860700c101b612b81ef00d901be03f843b02f501b6255805c80cf0dfc757406181ba39f41ba86e9010e122a02fc4fb065d011e0fa888680170e9c005403b8076011a02ec977000d016e0de8006808b01140e240598a8a001a011c02319a5015e6ce888680ab06ec2f64053888a09d2025c37d079623a45ad81bb109a17b42c58f128093140c68e40458702001a004c0091a31010e0048c888083002465840398012333201bc00919e1009e0048d0a804712b418984eb1af21b7c36b87270d0a14042168ef880433004004c00907720002005c44102f500265cf8009063e002c0118041004e335c0108033008636140b2838b00660c7c1dc82491a42124c57f8df50dea05cc36c8cb713160c8a011c021086a008c1d8804300f60e2c71181ff04a605ea011c021086a009c1dc800900163ae401980370072257c1df83db0dea388c33980230a4204b4230897b05f63a02013c0090016008418f8043004e01042588f6c804f0e2c1dc8eb90066388c73783db002a009a021c3b90012002c798403982f2344475e8d128047306475e8c1680170ee4004800b0072008c1dc80070016011401080090bbe00cc0b2804880730c7c025402380160084004803907720c7c02580430772001c02283890bbe27040298c1517b62f340118be880a701640968e6680870ee418f876d009500e60058179004200240218c0f0772001c0bc8d13008a00cc02b8c8700aa335c07e803912be04b409783db00a5015e1dc800702f2344c022803302c21b2c657805919ae03f401c80570d71016601985df0093258c23040438772001c00580450042002418f804318320124648804b00ab0e242ef80551ccd012600583b9000e010c6918c19008a0084004803302c21b2c0248cb919ae124c35c897f00af257c7b681ef026a0f6c255805a80870ee4003800b008a0084004803300ae016466b8e0712be3db40c986f500860f6c2558c8d0ce639c42908a1d03de04b402dcf0b198d01661dc8007008a00cc4b183b9000e01140dc812d1cce2fea02bc3b9000e002c0228021001200cc18f8049009705a466b40498bbe258c772400b8042002400583b9000e00cc711809f07b6009e01b895e8017008421a83890772001c0bc80091c66331c013800b183232446898d4d027606241ed845d0ba63a0470082708017008421a838902f20024024800b181e22f406f400b872a002c6214049804205e41dc889b19960ecc0038f4f05f2083c0eb8ec6804f38cc66383890772001c42087bd07b63a5c36d86f71c0e306465c81350311008e0198afb015a05cc33f8cab1ae2042a010c023013e0082011c023004e335c004831f02b101061dc8397072601ba013c0230012009c6098cd7092a206a013c009077205e40208d0d004e347c00385391a3a3bbc625402782f234340c18cb3072a381c37a86fb0de619cc3898d5d1cd6066c6258027100e0842020c02319ae00241dc8f310772001c05580091ad205e40198041190e32440c180488083) (ReplayFast.packedGroup 6 0x1fc71d800b080200c4024400f99920034007401d801a333a007cd69199d0036002800d001e0074664400f905a10d41bf83eb0ae224cc6e8800f0b1212840e7401d800a001c00f837f17960074006c00d19a10076138833f1d0200740c688631de1007e0068ccb1792334200ec2711d0210140cc8826801b00740068799199100761bf800d1bfa0f6c00e806716be331a00ec01706fe00344e08469000e001437f8cd70bf62d842a5850b078a01ba00bc00719a900360458d5919490016002808b002e001c1a8834d001a342200bc017025a04bc09d837f1bfa270421d8cc7000e06040338f710426335c20c803f033a0abc0934017800a005c00383511a11005e1a88005011607641a68ce0800b005c0458077063e001400e8cd50746007c6dd8245069a344200fc12d004500766b4831f000a347c6b48d1d197a0d346864017802e35a4667808b002e0d3414482451995005e1a88cc8801b33fc68184c7027a0cda003c00500720ea41be8351004a0f2c02d8007002e003200cc02f194d005e05380a91b42301c5d5801700061fa468840179852029c6038da103fa00841ed8d2119ae0334647400d800e00e40028351014e016c0fe8cf506fa0d4402d802518521e641f58571003224cc01384a701ca003408981a5033e2e3c065846119ba370c00e8420800f001401c80a7004a367c00380171c1619e439384af0a0e16fc66b40178072001400b8ccf00330d4402d837d07d63bac495803d0ae216240ca8736800f00e400283a9014e0d4402d81fd1b3e02a40f4837d0796005c0128c2d0fee2ad400f8c0300320fc402a8007156d007e1a8807507d63bac2b884f71e75005e00b8039000a0df41d483510796029c02d80251852367c0fe801f00420f6c70586771ae6335c05d889318f5008622483511e26009c253819f109a085200fc039000a029c1a8805b1b3e005c0128c29003e0084667402786a224cc789842b0846003407285830b3e225c11b81c9081500866cf88870cf21c9c0fe879907d615c425584a70a0e16f477084611b2609f40d18f6e803f02a41a88ba907d615c449984ab0056021433c8727175a141c2e085bd1dc22e8200ccf131566129c225884d156d005e0028039004a0d441d480a7002e016c6018c05181216fc248804a802f00e4002837d07520d441e580a70152009461483eb126607a4616802b011201345ec805b07d615c4253801703e620441018d9308c22acc557819f0185005e1f585710956016c7ba81670b7a367c0fe85071566280c39280bf0f99005633f84170dca0e74717846d16b100260b88c68800f16fc6044005800a005400380b5003200e2003c007002a0eb404a8005012600e41a6805b0012007c026802d004e005c6988d2d07960e84048836319822bc4010817119ba05046344027800e34140138095003e00b40268093000a00e400480071a0602446564027803e001401c8015012a001c086802112ce015c3388d5d1a0a105c0b880cf00522bc200fc03901522e8c003c005002a007c05a800700330d3400c8cf9067e10fc1fa84cb0ad1007e07f8005012a0054003801f0152024c0048bb517320b4c5d9401f869a016c054801f176d00860868967075a0d340a5808d036202a403e830b043e035c0f48e3d04d5007e086896702960d3404686a707b6035c215821f0449001e003809b0129005e02c8ce4802b332404a8015007202a40104015802a00e4002809500b202a42a38027021a399438d8dbb0dae36740968d5d0dc6013c6f38b0302e20fec0d383c91e8210a200accc9002a007c0108094802b005400b8094803f00540548006802f13c400383a9007500560498005012a020400b8001015600241d48d071a0633fc5d7801f1a0a005433882a6803f025421780790ce2011a00bc095000200e400f802680130fbc00b837f02ae002411d402791062eda00fc01f0043220c5d8401f8752399436b8d5d0dc6005403c8de7160611c4668401b81020b0a00cc34d1aaa003400c810d080a10a42618c81032a0aaa00bc16107de06da004c15f021a3cac1f787491dc605b43808437084a10ac075834d081500160028c850012001c00f838100b22f2c0028033003e0024003838100b200845e58017000a13c467080750752018400d81dd0d69007e0048007014e007a010c0050012001c1c08059014e2f2c00f8027190a005c0028009000e0e041d484f11ab20084037803399fe001400480070752016427880990ce2031a013c0051a0900860028cac803f001460640178012005c0028007070201644cc8355175d005e0028009000e005c0548b92802f0014004800707020ea402c84f1004e02a45e58bbb002e02641428bbc802f01bc7838021173604bc5dd8051177d00160048005002e001c1c083a900b213c45e58037003e0264643401f8ce21b5c0368886802f002400b8033008a04bc29084f1000e0ea402c867101320e045e58d6903120f6c6868007070201645e58d4d003e33ba019c009002e0014003838100b22f2c0538043000e029c2788075000e0e0402c8bcb00660134607828f00c2199c66b80fb00d1005e00b88830009005e00b8009006f025c0034017800a010400480070702016400b8bcb1ad233a400383a900b213c404c80370dae0af41224017800e0e041d4805909e201bc7838017025e))) (q (ReplayFast.packedGroup 3 0x10bc0ba8ca50012002c663806b19a6152413180151995002e30d8d5d07461d146348171009a3ba40a7830d01e2019418287ab01b2334c2a48a4e8013335c0ef84910bf6331c0a780530c22295a001c08b002e0e8c00f8009002e003c002800307460e9c0068007011601340058f3d002210fc6f58f13002633ec27984c509aa08e4309848907f6332c19c86e50ce638c4667401180c607a4243840100621ad44c3400b801e001c002800b002e003404580b901020064024400b86fa266400183a700fe38ec220800b0802101c74185b30a963ac40108011025500861be805e803f003c002837d002e0e9c006813d025e) (q (ReplayFast.packedGroup 1 0x166648883173d000e045800300c6006a001c00719aa007404583a31c6219c433b8d730cea19ac09e8c6902e219ec3398003000e001401a8cd11ab2) (ReplayFast.packedGroup 0 0x1014600e2000cc430072029c5fd80010036000c0028c2918e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21697 : (runProg 6 (evenMask 217) (s21697,get4 s21697 0) p21697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h52 h56 h72 h80 h82 h85 h88 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6401 u21 21) u24 24) u85 85) u88 88)
  have u89 := (R (R (R (R Z6402 u21 21) u24 24) u85 85) u88 88)
  have u59 := (R (R (R (R Z6403 u21 21) u24 24) u85 85) u88 88)
  have u123 := (R (R (R (R Z6404 u21 21) u24 24) u85 85) u88 88)
  have u18 := (R (R (R (R (R Z7489 u21 21) u24 24) u82 82) u85 85) u88 88)
  have good : Claims4 f s21697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4266,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5070,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u108 Z2197 108),(R (R Z6963 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3234 u59 59)⟩,⟨⟨Z247,Z4450,Z247,Z247⟩,⟨Z1500,Z5244,Z1500,Z1500⟩,⟨Z2425,(R (R Z7226 u21 21) u85 85),Z2425,Z2425⟩,Z3385⟩,⟨⟨(R u80 Z592 80),(R Z4586 u36 36),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5454 u36 36),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7644 u24 24) u88 88),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3716⟩,⟨⟨(R u80 Z753 80),(R Z4720 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u101 Z1934 101),Z6722,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2973 121),(R Z4106 u56 56)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4304,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1352,Z5093,Z1352,Z1352⟩,⟨(R (R u108 Z2270 108) u112 112),Z7003,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3268⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4486 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1516,(R Z5295 u112 112),Z1516,Z1516⟩,⟨(R u121 Z2519 121),Z7281,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3462⟩,⟨⟨Z660,Z4620,Z660,Z660⟩,⟨(R (R Z1733 u36 36) u38 38),Z5589,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2805,(R (R Z7679 u24 24) u88 88),Z2805,Z2805⟩,Z3799⟩,⟨⟨(R u80 Z815 80),Z4919,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u37 Z1973 37),(R (R Z6807 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3105,Z4136⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4350,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1394,Z5125,Z1394,Z1394⟩,⟨(R u101 Z2317 101),Z7059,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3305⟩,⟨⟨Z473,Z4522,Z473,Z473⟩,⟨Z1541,(R Z5342 u36 36),Z1541,Z1541⟩,⟨(R Z2592 u82 82),Z7359,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3579⟩,⟨⟨Z691,(R Z4656 u112 112),Z691,Z691⟩,⟨Z1813,Z5674,Z1813,Z1813⟩,Z2858,Z3873⟩,⟨⟨Z936,(R Z4981 u36 36),Z936,Z936⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6850,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3173,Z4170⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4402,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1426 91),Z5195,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2378 u112 112),Z7165,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3337⟩,⟨⟨(R u27 Z518 27),(R Z4554 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1565 27),(R Z5383 u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R Z7588 u21 21) u85 85),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3641⟩,⟨⟨(R u80 Z710 80),(R Z4680 u56 56),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u101 Z1890 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2933 121),Z4062⟩,⟨⟨(R u52 Z999 52),(R Z5029 u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2135,Z6909,Z2135,Z2135⟩,Z3199,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4276 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,(R Z5078 u36 36),Z1193,Z1193⟩,⟨(R u108 Z2205 108),(R (R Z6970 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3246⟩,⟨⟨(R Z272 u38 38),Z4460,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1504,(R Z5251 u112 112),Z1504,Z1504⟩,⟨(R Z2431 u112 112),(R (R Z7230 u24 24) u88 88),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3417⟩,⟨⟨(R u80 Z602 80),(R Z4596 u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u80 Z1642 80),(R Z5492 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2780,(R (R Z7650 u24 24) u88 88),Z2780,Z2780⟩,Z3743⟩,⟨⟨(R u80 Z758 80),Z4728,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u101 Z1939 101),Z6737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2977 121),Z4114⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5102,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R u108 Z2274 108) u112 112),Z7022,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3276⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4498 u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1520,Z5304,Z1520,Z1520⟩,⟨Z2537,(R (R Z7326 u21 21) u85 85),Z2537,Z2537⟩,Z3495⟩,⟨⟨Z669,Z4630,Z669,Z669⟩,⟨Z1752,Z5595,Z1752,Z1752⟩,⟨(R Z2830 u56 56),Z7735,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3823⟩,⟨⟨(R u65 Z872 65),Z4925,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1987 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3123 57),Z4144⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1398 27),Z5133,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2329,(R (R Z7110 u24 24) u88 88),Z2329,Z2329⟩,(R Z3313 u112 112)⟩,⟨⟨Z484,Z4530,Z484,Z484⟩,⟨Z1546,(R Z5353 u36 36),Z1546,Z1546⟩,⟨(R Z2620 u59 59),(R (R (R (R Z7568 u21 21) u24 24) u85 85) u88 88),(R Z2620 u59 59),(R Z2620 u59 59)⟩,Z3595⟩,⟨⟨(R Z697 u16 16),(R (R Z4660 u56 56) u112 112),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u108 Z1846 108),Z5693,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2899,Z3879⟩,⟨⟨(R u27 Z954 27),Z4989,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u72 Z2056 72),Z6873,(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z3181,Z4178⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4416,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1430 91),Z5203,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,Z7177,Z2382,Z2382⟩,Z3352⟩,⟨⟨(R u91 Z554 91),(R (R Z4562 u36 36) u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1580 91),(R Z5402 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2700,(R (R Z7599 u21 21) u85 85),Z2700,Z2700⟩,Z3651⟩,⟨⟨Z714,Z4688,Z714,Z714⟩,⟨(R u101 Z1894 101),(R (R Z5847 u56 56) u112 112),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4078⟩,⟨⟨(R (R (R Z1038 u82 82) u88 88) u116 116),(R Z5040 u112 112),(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2147 108),(R (R Z6920 u24 24) u88 88),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3203,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4286 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5083,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2253 108),(R (R Z6974 u24 24) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3258 u123 123)⟩,⟨⟨Z298,Z4468,Z298,Z298⟩,⟨Z1508,Z5256,Z1508,Z1508⟩,⟨Z2438,(R (R Z7236 u24 24) u88 88),Z2438,Z2438⟩,Z3437⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4604,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1654 u88 88),Z5526,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2794,(R (R Z7657 u24 24) u88 88),Z2794,Z2794⟩,Z3752⟩,⟨⟨Z768,Z4905,Z768,Z768⟩,⟨(R u37 Z1959 37),(R (R Z6752 u24 24) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2981 121),Z4122⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4326,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5110,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 Z2285 37),Z7030,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3291⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1533,(R Z5317 u36 36),Z1533,Z1533⟩,⟨(R u52 (R u18 Z2557 18) 52),(R (R Z7335 u24 24) u88 88),(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,Z3563⟩,⟨⟨Z677,Z4640,Z677,Z677⟩,⟨Z1762,Z5630,Z1762,Z1762⟩,⟨Z2839,Z7760,Z2839,Z2839⟩,Z3858⟩,⟨⟨(R u18 Z894 18),Z4934,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 Z1998 101),(R (R Z6820 u24 24) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z3138 121),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4374,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1402 27),Z5170,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2348,(R (R Z7116 u24 24) u88 88),Z2348,Z2348⟩,Z3317⟩,⟨⟨Z504,(R Z4538 u56 56),Z504,Z504⟩,⟨Z1550,Z5360,Z1550,Z1550⟩,⟨(R (R Z2642 u116 116) u123 123),(R (R (R (R Z7573 u21 21) u24 24) u85 85) u88 88),(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩,Z3616⟩,⟨⟨(R u80 Z701 80),(R Z4666 u112 112),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u108 Z1855 108),Z5705,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2910 u88 88) u116 116),Z3883⟩,⟨⟨(R u91 Z971 91),(R Z4995 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2096 121),Z6892,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3188,Z4186⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4430 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1476,Z5223,Z1476,Z1476⟩,⟨Z2395,Z7186,Z2395,Z2395⟩,Z3372⟩,⟨⟨Z565,(R Z4570 u36 36),Z565,Z565⟩,⟨(R u91 Z1590 91),Z5417,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2729 101),(R (R Z7606 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3670⟩,⟨⟨Z724,Z4700,Z724,Z724⟩,⟨(R u101 Z1898 101),Z5854,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2949 57),Z4088⟩,⟨⟨(R u18 Z1112 18),Z5054,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u108 Z2157 108),Z6926,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3207,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨(R u108 Z2263 108),(R (R Z6980 u24 24) u88 88),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z323 u8 8),(R Z4476 u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1512,Z5289,Z1512,Z1512⟩,⟨(R (R Z2458 u16 16) u44 44),Z7259,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3451⟩,⟨⟨Z630,Z4612,Z630,Z630⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5578,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2801,(R (R Z7664 u24 24) u88 88),Z2801,Z2801⟩,Z3762⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4911 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1969 37),(R (R Z6767 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u108 Z3090 108),Z4130⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4342 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1387 91),(R Z5117 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z7043,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3297⟩,⟨⟨Z459,(R Z4514 u36 36),Z459,Z459⟩,⟨Z1537,Z5327,Z1537,Z1537⟩,⟨(R Z2588 u116 116),(R (R Z7341 u24 24) u88 88),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3572⟩,⟨⟨Z681,Z4648,Z681,Z681⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨Z2850,Z7774,Z2850,Z2850⟩,Z3863⟩,⟨⟨(R u18 Z905 18),Z4940,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z2011,Z6829,Z2011,Z2011⟩,(R u121 Z3150 121),(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4390,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1422 91),Z5178,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),Z7136,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3326⟩,⟨⟨Z509,Z4546,Z509,Z509⟩,⟨(R u27 Z1558 27),Z5370,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2649 52),(R (R Z7580 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3633⟩,⟨⟨Z706,(R Z4672 u112 112),Z706,Z706⟩,⟨(R u37 Z1880 37),(R (R (R Z5770 u36 36) u56 56) u112 112),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2924 57),Z4054⟩,⟨⟨(R u91 Z982 91),(R Z5013 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2112,(R (R Z6904 u21 21) u85 85),Z2112,Z2112⟩,Z3195,Z4202⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4442 u112 112),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5237 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2406,(R (R Z7221 u21 21) u85 85),Z2406,Z2406⟩,Z3378⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4578 u36 36),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1597 91),Z5441,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2740 101),(R (R Z7633 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3692⟩,⟨⟨(R Z745 u16 16),(R Z4712 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u101 Z1903 101),(R Z5871 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2953 57),(R Z4096 u112 112)⟩,⟨⟨Z1141,Z5061,Z1141,Z1141⟩,⟨Z2168,Z6931,Z2168,Z2168⟩,Z3211,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4270,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1147 u82 82) u88 88),Z5073,(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u108 Z2198 108),(R (R Z6965 u21 21) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3239⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4454 u56 56),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1501,Z5245,Z1501,Z1501⟩,⟨Z2427,(R (R Z7227 u24 24) u88 88),Z2427,Z2427⟩,Z3390⟩,⟨⟨Z593,(R Z4588 u36 36),Z593,Z593⟩,⟨(R Z1629 u16 16),Z5462,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7646 u24 24) u88 88),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3718⟩,⟨⟨(R u80 Z754 80),Z4722,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 Z1936 101),Z6725,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2974 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z5095 u112 112),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7004,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3270⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4488 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1517,(R Z5296 u112 112),Z1517,Z1517⟩,⟨(R u121 Z2525 121),Z7282,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3463⟩,⟨⟨Z665,(R Z4622 u112 112),Z665,Z665⟩,⟨(R (R Z1734 u36 36) u38 38),Z5590,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2806,(R (R Z7680 u24 24) u88 88),Z2806,Z2806⟩,Z3811⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4921,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u37 Z1974 37),(R (R Z6808 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3106 57),Z4138⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4354 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z1395 27),Z5127,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7095 u21 21) u24 24) u85 85) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3308⟩,⟨⟨Z475,Z4524,Z475,Z475⟩,⟨Z1542,Z5347,Z1542,Z1542⟩,⟨(R (R Z2593 u82 82) u116 116),Z7376,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3589⟩,⟨⟨(R Z692 u16 16),(R (R Z4657 u56 56) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1814,Z5675,Z1814,Z1814⟩,Z2887,Z3874⟩,⟨⟨(R u27 Z941 27),Z4983,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6851,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z3174,Z4172⟩⟩,⟨⟨⟨Z141,(R Z4406 u56 56),Z141,Z141⟩,⟨(R u91 Z1427 91),Z5196,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2379 u112 112),Z7166,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3339⟩,⟨⟨(R u27 Z522 27),(R Z4556 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1570 27),(R Z5386 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z7591 u21 21) u85 85),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3642⟩,⟨⟨(R u80 Z711 80),Z4682,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u101 Z1891 101),(R Z5800 u112 112),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121),Z4072⟩,⟨⟨(R u18 Z1003 18),Z5034,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z2140 u44 44),Z6911,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3200,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4278,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1194,Z5079,Z1194,Z1194⟩,⟨(R Z2222 u123 123),(R (R Z6971 u24 24) u88 88),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3247⟩,⟨⟨(R u72 Z285 72),Z4462,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1505,Z5252,Z1505,Z1505⟩,⟨(R Z2432 u112 112),(R (R Z7232 u24 24) u88 88),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3432⟩,⟨⟨(R u80 Z603 80),Z4598,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1644 80),Z5516,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2781,(R (R Z7652 u24 24) u88 88),Z2781,Z2781⟩,Z3746⟩,⟨⟨(R u80 Z759 80),Z4730,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u101 Z1940 101),Z6742,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2978 121),Z4116⟩⟩,⟨⟨⟨Z35,Z4320,Z35,Z35⟩,⟨(R (R Z1358 u82 82) u89 89),Z5103,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R u108 Z2275 108) u112 112),Z7025,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3277⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4500 u56 56),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1527,Z5305,Z1527,Z1527⟩,⟨Z2541,(R (R Z7332 u24 24) u88 88),Z2541,Z2541⟩,Z3536⟩,⟨⟨Z670,(R Z4634 u56 56),Z670,Z670⟩,⟨Z1759,Z5596,Z1759,Z1759⟩,⟨(R Z2831 u56 56),Z7754,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3824⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R Z4927 u36 36),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨(R u101 Z1995 101),(R (R Z6815 u21 21) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z3132 121),Z4147⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨(R u27 Z1399 27),Z5135,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2341,(R (R Z7112 u24 24) u88 88),Z2341,Z2341⟩,(R Z3314 u112 112)⟩,⟨⟨Z497,Z4532,Z497,Z497⟩,⟨Z1547,(R Z5356 u112 112),Z1547,Z1547⟩,⟨Z2632,(R (R (R (R Z7569 u21 21) u24 24) u85 85) u88 88),Z2632,Z2632⟩,Z3613⟩,⟨⟨(R u80 Z698 80),(R Z4662 u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1848,Z5695,Z1848,Z1848⟩,(R (R Z2907 u88 88) u116 116),Z3880⟩,⟨⟨(R u27 Z956 27),(R Z4992 u36 36),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z2058 u112 112),Z6877,(R Z2058 u112 112),(R Z2058 u112 112)⟩,Z3183,Z4180⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4424,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1446,Z5205,Z1446,Z1446⟩,⟨Z2388,Z7180,Z2388,Z2388⟩,Z3353⟩,⟨⟨(R u91 Z557 91),(R (R Z4564 u36 36) u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1584 91),Z5403,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2703 37),(R (R Z7600 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3661⟩,⟨⟨Z715,Z4690,Z715,Z715⟩,⟨(R u101 Z1895 101),(R (R Z5848 u56 56) u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2946,Z4080⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5042,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z2154 108),Z6921,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3204,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4288 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5084 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2257 108),(R (R Z6976 u24 24) u88 88),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3259 u123 123)⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1509,(R (R Z5270 u36 36) u112 112),Z1509,Z1509⟩,⟨Z2443,Z7239,Z2443,Z2443⟩,Z3439⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R Z4606 u56 56),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5527,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2795,(R (R Z7658 u24 24) u88 88),Z2795,Z2795⟩,Z3756⟩,⟨⟨Z776,Z4907,Z776,Z776⟩,⟨(R u37 Z1960 37),Z6754,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2982 121),Z4124⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1379 91),Z5113,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z7037,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3292⟩,⟨⟨(R u65 Z437 65),Z4508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1534,Z5318,Z1534,Z1534⟩,⟨(R u18 Z2560 18),(R (R Z7337 u24 24) u88 88),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3564⟩,⟨⟨Z678,Z4642,Z678,Z678⟩,⟨Z1763,(R Z5636 u112 112),Z1763,Z1763⟩,⟨Z2840,Z7761,Z2840,Z2840⟩,Z3859⟩,⟨⟨(R u18 Z896 18),Z4935,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u101 Z1999 101),(R (R Z6823 u24 24) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z3142 121),Z4154⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4378,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1403 27),(R Z5173 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),Z7118,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3319⟩,⟨⟨Z506,(R Z4540 u56 56),Z506,Z506⟩,⟨Z1551,Z5361,Z1551,Z1551⟩,⟨(R (R Z2644 u116 116) u123 123),(R (R (R (R Z7575 u21 21) u24 24) u85 85) u88 88),(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,Z3619⟩,⟨⟨Z702,(R Z4667 u112 112),Z702,Z702⟩,⟨(R u108 Z1859 108),(R (R Z5734 u56 56) u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2911 u88 88) u116 116),Z3886⟩,⟨⟨(R u91 Z973 91),Z4997,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2102 121),Z6896,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3192,Z4188⟩⟩,⟨⟨⟨Z191,(R Z4432 u36 36),Z191,Z191⟩,⟨Z1477,Z5227,Z1477,Z1477⟩,⟨Z2401,Z7187,Z2401,Z2401⟩,Z3373⟩,⟨⟨Z567,(R Z4572 u36 36),Z567,Z567⟩,⟨(R u91 Z1591 91),Z5431,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2732 101),(R (R Z7610 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3689⟩,⟨⟨Z739,Z4702,Z739,Z739⟩,⟨(R u101 Z1899 101),Z5860,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2950 57),Z4090⟩,⟨⟨(R u18 Z1113 18),Z5057,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u108 Z2158 108),Z6927,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3208,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4298 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z1324 18),Z5090,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2264 108),(R (R Z6981 u24 24) u88 88),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3264⟩,⟨⟨(R u72 Z334 72),Z4478,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1513,Z5290,Z1513,Z1513⟩,⟨(R (R Z2461 u16 16) u44 44),Z7266,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3454⟩,⟨⟨Z640,Z4614,Z640,Z640⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5579,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2802,(R (R Z7673 u24 24) u88 88),Z2802,Z2802⟩,Z3763⟩,⟨⟨(R u80 Z809 80),Z4913,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u37 Z1970 37),Z6769,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u108 Z3094 108),Z4133⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4344 u112 112),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u91 Z1388 91),(R Z5120 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z7044,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3299⟩,⟨⟨Z463,(R Z4516 u36 36),Z463,Z463⟩,⟨Z1538,Z5328,Z1538,Z1538⟩,⟨(R (R Z2589 u82 82) u116 116),Z7347,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3574⟩,⟨⟨Z688,(R Z4650 u112 112),Z688,Z688⟩,⟨Z1799,Z5661,Z1799,Z1799⟩,⟨Z2853,Z7789,Z2853,Z2853⟩,Z3864⟩,⟨⟨(R u18 Z906 18),Z4947,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6839,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z3155,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4394 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1423 91),Z5180,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z7139,Z2374,Z2374⟩,Z3327⟩,⟨⟨Z510,Z4548,Z510,Z510⟩,⟨(R u27 Z1559 27),Z5372,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2651 52),(R (R Z7583 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3635⟩,⟨⟨Z707,Z4674,Z707,Z707⟩,⟨(R u37 Z1885 37),(R (R Z5772 u36 36) u112 112),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4056⟩,⟨⟨Z985,(R (R Z5014 u36 36) u112 112),Z985,Z985⟩,⟨Z2117,(R (R Z6905 u24 24) u88 88),Z2117,Z2117⟩,Z3196,Z4206⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4444 u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1496 u89 89),Z5238,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2407,(R (R Z7222 u21 21) u85 85),Z2407,Z2407⟩,Z3380⟩,⟨⟨(R Z589 u44 44),(R Z4580 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1598 91),Z5443,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2748 u85 85),(R (R Z7637 u24 24) u88 88),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3694⟩,⟨⟨(R Z747 u16 16),(R Z4714 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1904 101),Z6714,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2954 57),Z4098⟩,⟨⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z5065,(R (R (R Z1142 u82 82) u85 85) u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨Z2170,(R (R (R (R Z6959 u21 21) u24 24) u85 85) u88 88),Z2170,Z2170⟩,Z3219,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4272,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z5075,Z1148,Z1148⟩,⟨(R u108 Z2201 108),(R (R Z6966 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3240⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4456 u56 56),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1502,(R Z5248 u36 36),Z1502,Z1502⟩,⟨(R Z2429 u112 112),(R (R Z7228 u24 24) u88 88),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3403⟩,⟨⟨(R u108 Z595 108),Z4590,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5474 u112 112),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7647 u24 24) u88 88),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3719⟩,⟨⟨(R u80 Z755 80),Z4724,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 Z1937 101),Z6731,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2975 121),Z4110⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5098 u56 56),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7010,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3271⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4490,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1518,Z5298,Z1518,Z1518⟩,⟨(R u121 Z2529 121),(R (R (R (R Z7320 u21 21) u24 24) u85 85) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3465⟩,⟨⟨Z666,(R Z4624 u112 112),Z666,Z666⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5591 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2824,(R (R Z7685 u24 24) u88 88),Z2824,Z2824⟩,Z3813⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4923,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1985 101),(R (R Z6809 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z3112 57),Z4140⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1396 27),(R Z5128 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),(R (R Z7108 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3311 u112 112)⟩,⟨⟨Z478,(R Z4526 u112 112),Z478,Z478⟩,⟨Z1544,(R Z5348 u56 56),Z1544,Z1544⟩,⟨Z2594,Z7383,Z2594,Z2594⟩,Z3591⟩,⟨⟨(R Z694 u16 16),(R (R Z4658 u56 56) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1815,(R Z5688 u112 112),Z1815,Z1815⟩,Z2888,Z3875⟩,⟨⟨(R u27 Z945 27),(R Z4984 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u72 Z2047 72),Z6855,(R u72 Z2047 72),(R u72 Z2047 72)⟩,Z3178,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4410,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1428 91),(R Z5201 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,(R (R Z7175 u21 21) u85 85),Z2380,Z2380⟩,Z3341⟩,⟨⟨(R u27 Z531 27),(R Z4558 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1571 27),Z5388,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R Z7594 u21 21) u85 85),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,Z3644⟩,⟨⟨(R u80 Z712 80),Z4684,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u101 Z1892 101),(R Z5840 u112 112),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121),Z4074⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),(R (R Z5038 u56 56) u112 112),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u108 Z2144 108),Z6915,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3201,(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4280,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5081 u112 112),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2251 108),(R (R Z6972 u24 24) u88 88),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3251⟩,⟨⟨(R u72 Z287 72),Z4464,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1506,Z5253,Z1506,Z1506⟩,⟨(R Z2433 u112 112),(R (R Z7233 u24 24) u88 88),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3433⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4600,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u80 Z1648 80),Z5519,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2790,(R (R Z7654 u24 24) u88 88),Z2790,Z2790⟩,Z3749⟩,⟨⟨(R u80 Z760 80),Z4732,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1941 101),Z6747,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2979 121),Z4118⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1365 27),Z5107,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,Z7026,Z2276,Z2276⟩,Z3280⟩,⟨⟨(R u1 Z411 1),Z4502,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1528,Z5310,Z1528,Z1528⟩,⟨(R u52 Z2553 52),(R (R Z7333 u24 24) u88 88),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3538⟩,⟨⟨Z671,(R Z4636 u56 56),Z671,Z671⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨Z2834,Z7756,Z2834,Z2834⟩,Z3835⟩,⟨⟨(R u18 Z885 18),Z4928,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u101 Z1996 101),(R (R Z6817 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3136 121),Z4148⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4366,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1400 27),Z5136,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2342,(R (R Z7113 u24 24) u88 88),Z2342,Z2342⟩,(R Z3315 u112 112)⟩,⟨⟨Z498,Z4534,Z498,Z498⟩,⟨Z1548,Z5357,Z1548,Z1548⟩,⟨Z2639,(R (R (R (R Z7570 u21 21) u24 24) u85 85) u88 88),Z2639,Z2639⟩,Z3614⟩,⟨⟨(R u80 Z699 80),(R Z4664 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u108 Z1849 108),Z5699,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R Z2908 u88 88) u116 116),Z3881⟩,⟨⟨(R u91 Z964 91),Z4993,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u57 Z2067 57),(R (R Z6889 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3186,Z4182⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4426,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5206,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2389,Z7182,Z2389,Z2389⟩,Z3357⟩,⟨⟨(R u91 Z558 91),(R Z4566 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1585 91),(R Z5414 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2712 37),(R (R Z7602 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3663⟩,⟨⟨Z716,(R Z4696 u56 56),Z716,Z716⟩,⟨(R u101 Z1896 101),(R (R Z5849 u56 56) u112 112),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2947 57),(R Z4082 u36 36)⟩,⟨⟨(R (R (R Z1041 u82 82) u88 88) u116 116),Z5048,(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2155 108),Z6923,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3205,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z5085,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2258 108),(R (R Z6977 u24 24) u88 88),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3260 u123 123)⟩,⟨⟨Z317,Z4472,Z317,Z317⟩,⟨Z1510,(R Z5278 u112 112),Z1510,Z1510⟩,⟨Z2449,Z7242,Z2449,Z2449⟩,Z3441⟩,⟨⟨Z618,(R Z4608 u56 56),Z618,Z618⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5529,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,(R (R Z7661 u24 24) u88 88),Z2797,Z2797⟩,Z3758⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4908,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1961 37),Z6755,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3052,Z4126⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1380 91),Z5115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),(R (R Z7041 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3294⟩,⟨⟨(R u65 Z441 65),Z4510,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1535,(R Z5320 u112 112),Z1535,Z1535⟩,⟨Z2573,(R (R Z7338 u24 24) u88 88),Z2573,Z2573⟩,Z3566⟩,⟨⟨Z679,Z4644,Z679,Z679⟩,⟨(R Z1787 u36 36),Z5644,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2841,Z7762,Z2841,Z2841⟩,Z3860⟩,⟨⟨(R u18 Z898 18),Z4937,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z2000 101),(R (R Z6824 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3143 121),Z4156⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4384 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1404 27),(R (R Z5174 u56 56) u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),Z7131,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3321⟩,⟨⟨Z507,Z4542,Z507,Z507⟩,⟨Z1552,(R Z5363 u36 36),Z1552,Z1552⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R (R (R Z7576 u21 21) u24 24) u85 85) u88 88),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩,Z3620⟩,⟨⟨Z703,(R Z4668 u112 112),Z703,Z703⟩,⟨(R u108 Z1862 108),(R Z5747 u56 56),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2915 57),Z4050⟩,⟨⟨(R u91 Z977 91),Z4999,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2106 121),Z6900,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3193,Z4190⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4436,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1483,(R Z5228 u112 112),Z1483,Z1483⟩,⟨Z2403,(R (R (R (R Z7215 u21 21) u24 24) u85 85) u88 88),Z2403,Z2403⟩,Z3375⟩,⟨⟨(R Z586 u16 16),(R (R Z4574 u36 36) u56 56),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1592 91),Z5432,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2734 101),(R (R Z7620 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3690⟩,⟨⟨Z742,Z4704,Z742,Z742⟩,⟨(R u101 Z1901 101),Z5866,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2951 57),Z4092⟩,⟨⟨(R u18 Z1114 18),Z5059,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u108 Z2159 108),Z6929,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3209,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4300 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1330 u25 25),Z5091,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2265 108),Z6986,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3265⟩,⟨⟨Z352,Z4482,Z352,Z352⟩,⟨Z1514,(R Z5293 u112 112),Z1514,Z1514⟩,⟨(R u57 Z2490 57),Z7278,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3456⟩,⟨⟨Z643,Z4616,Z643,Z643⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5587,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2803,(R (R Z7675 u24 24) u88 88),Z2803,Z2803⟩,Z3764⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4914 u112 112),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1971 37),Z6770,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u108 Z3097 108),Z4134⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1390 91),Z5122,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z7048,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3301⟩,⟨⟨Z471,Z4518,Z471,Z471⟩,⟨Z1539,Z5337,Z1539,Z1539⟩,⟨(R (R Z2590 u82 82) u116 116),Z7348,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3575⟩,⟨⟨Z689,(R Z4652 u112 112),Z689,Z689⟩,⟨Z1801,(R Z5666 u36 36),Z1801,Z1801⟩,⟨Z2855,Z7809,Z2855,Z2855⟩,Z3866⟩,⟨⟨(R u18 Z908 18),Z4949,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6842,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3158,Z4166⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4396 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2376 u112 112),Z7140,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3331⟩,⟨⟨Z511,Z4550,Z511,Z511⟩,⟨(R u27 Z1560 27),(R (R Z5375 u36 36) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2656 52),(R (R Z7585 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3637⟩,⟨⟨(R u80 Z708 80),Z4676,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z5775 u36 36) u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2931 121),Z4058⟩,⟨⟨Z989,(R Z5019 u36 36),Z989,Z989⟩,⟨Z2122,Z6906,Z2122,Z2122⟩,Z3197,(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4446,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5240 u112 112),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2420,(R (R Z7224 u21 21) u85 85),Z2420,Z2420⟩,Z3382⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4582 u36 36),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1603,(R Z5444 u36 36),Z1603,Z1603⟩,⟨Z2753,(R (R Z7640 u24 24) u88 88),Z2753,Z2753⟩,Z3696⟩,⟨⟨(R Z749 u16 16),(R Z4716 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 Z1932 101),(R (R Z6718 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2955 57),Z4100⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u88 88),(R Z5066 u112 112),(R (R (R Z1144 u82 82) u85 85) u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z6961 u21 21) u85 85),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z3232 u59 59),Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4274 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1170 u21 21) u24 24),Z5076,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u108 Z2203 108),(R (R Z6968 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3245⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4458,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1503,Z5249,Z1503,Z1503⟩,⟨(R Z2430 u112 112),(R (R Z7229 u24 24) u88 88),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3415⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4594 u112 112),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u80 Z1635 80),Z5479,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7649 u24 24) u88 88),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3722⟩,⟨⟨(R u80 Z757 80),Z4726,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 Z1938 101),(R (R Z6736 u24 24) u88 88),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2976 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4310,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1356 u89 89),Z5100,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2273 108),Z7011,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3274⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4494,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1519,Z5300,Z1519,Z1519⟩,⟨(R u121 Z2532 121),(R (R Z7321 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3491⟩,⟨⟨Z668,Z4626,Z668,Z668⟩,⟨(R Z1737 u38 38),Z5593,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2827 u56 56),Z7691,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3816⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4924,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u101 Z1986 101),(R (R Z6810 u21 21) u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 Z3118 57),Z4142⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4358,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z1397 27),(R Z5131 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2325,(R (R Z7109 u24 24) u88 88),Z2325,Z2325⟩,Z3312⟩,⟨⟨Z481,(R Z4528 u112 112),Z481,Z481⟩,⟨Z1545,Z5349,Z1545,Z1545⟩,⟨(R u52 Z2600 52),(R (R (R (R Z7567 u21 21) u24 24) u85 85) u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3593⟩,⟨⟨(R Z695 u16 16),(R (R Z4659 u56 56) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1817,(R (R Z5689 u56 56) u112 112),Z1817,Z1817⟩,Z2893,Z3876⟩,⟨⟨(R u27 Z951 27),Z4986,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u72 Z2053 72),Z6869,(R u72 Z2053 72),(R u72 Z2053 72)⟩,Z3179,(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4414,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1429 91),Z5202,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2381 u112 112),(R (R Z7176 u24 24) u88 88),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3351⟩,⟨⟨(R u91 Z548 91),(R Z4560 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1572 27),(R Z5401 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R Z7597 u21 21) u85 85),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3645⟩,⟨⟨(R u80 Z713 80),Z4686,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u101 Z1893 101),(R Z5844 u112 112),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2942 121),Z4076⟩,⟨⟨(R (R (R Z1037 u82 82) u88 88) u116 116),(R Z5039 u112 112),(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2145 108),Z6916,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3202,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4282,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5082,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2252 108),(R (R Z6973 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3257⟩,⟨⟨(R u72 Z289 72),Z4466,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1507,Z5255,Z1507,Z1507⟩,⟨Z2437,(R (R Z7235 u24 24) u88 88),Z2437,Z2437⟩,Z3434⟩,⟨⟨(R u108 Z606 108),Z4602,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u80 Z1651 80),(R Z5525 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2792,(R (R Z7655 u24 24) u88 88),Z2792,Z2792⟩,Z3750⟩,⟨⟨Z765,Z4904,Z765,Z765⟩,⟨Z1957,Z6748,Z1957,Z1957⟩,(R u121 Z2980 121),Z4120⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4324,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z1372 27),(R Z5108 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2278 37),Z7028,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3283⟩,⟨⟨(R Z429 u25 25),Z4504,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1530,Z5314,Z1530,Z1530⟩,⟨(R u52 (R u18 Z2554 18) 52),(R (R Z7334 u24 24) u88 88),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3539⟩,⟨⟨Z676,Z4638,Z676,Z676⟩,⟨Z1761,(R Z5618 u112 112),Z1761,Z1761⟩,⟨Z2837,Z7758,Z2837,Z2837⟩,Z3854⟩,⟨⟨(R u18 Z887 18),(R Z4930 u112 112),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u101 Z1997 101),(R (R Z6819 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3137 121),(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4368,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1401 27),(R Z5144 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2345,(R (R Z7115 u24 24) u88 88),Z2345,Z2345⟩,(R Z3316 u112 112)⟩,⟨⟨Z501,Z4536,Z501,Z501⟩,⟨Z1549,Z5358,Z1549,Z1549⟩,⟨(R (R Z2641 u116 116) u123 123),(R (R (R (R Z7572 u21 21) u24 24) u85 85) u88 88),(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩,Z3615⟩,⟨⟨(R u80 Z700 80),(R Z4665 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u108 Z1853 108),Z5700,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2909 u88 88),Z3882⟩,⟨⟨(R u91 Z967 91),Z4994,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2093 121),Z6891,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3187,Z4184⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4428,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1470 u25 25),Z5222,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2392,Z7185,Z2392,Z2392⟩,Z3359⟩,⟨⟨Z560,(R Z4568 u36 36),Z560,Z560⟩,⟨(R u91 Z1586 91),Z5415,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2714 37),(R (R Z7604 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3666⟩,⟨⟨Z722,Z4698,Z722,Z722⟩,⟨(R u101 Z1897 101),(R Z5851 u112 112),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2948 57),(R Z4084 u36 36)⟩,⟨⟨Z1095,Z5049,Z1095,Z1095⟩,⟨(R u108 Z2156 108),Z6924,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3206,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1200 u85 85),Z5086,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2259 108),(R (R Z6979 u24 24) u88 88),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3262 u123 123)⟩,⟨⟨(R Z322 u8 8),(R Z4474 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1511,(R Z5285 u112 112),Z1511,Z1511⟩,⟨(R (R Z2457 u16 16) u44 44),Z7251,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3443⟩,⟨⟨Z621,Z4610,Z621,Z621⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5572,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2800,(R (R Z7662 u24 24) u88 88),Z2800,Z2800⟩,Z3760⟩,⟨⟨(R u80 Z806 80),Z4909,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1962 37),Z6759,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3075 u44 44) u59 59),Z4128⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4334,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u91 Z1381 91),Z5116,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),Z7042,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3295⟩,⟨⟨(R Z455 u89 89),Z4512,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1536,Z5325,Z1536,Z1536⟩,⟨Z2584,(R (R Z7340 u24 24) u88 88),Z2584,Z2584⟩,Z3569⟩,⟨⟨Z680,Z4646,Z680,Z680⟩,⟨(R Z1788 u36 36),Z5645,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2845,Z7771,Z2845,Z2845⟩,Z3861⟩,⟨⟨(R u18 Z901 18),Z4939,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z2009,(R (R Z6826 u24 24) u88 88),Z2009,Z2009⟩,(R u121 Z3144 121),Z4160⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4386,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1421 91),(R Z5177 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),Z7132,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3322⟩,⟨⟨Z508,Z4544,Z508,Z508⟩,⟨(R u27 Z1554 27),(R Z5366 u112 112),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2646 u123 123),(R (R (R (R Z7577 u21 21) u24 24) u85 85) u88 88),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3632⟩,⟨⟨Z704,(R Z4670 u112 112),Z704,Z704⟩,⟨(R Z1867 u116 116),(R Z5749 u56 56),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z2917 57),Z4052⟩,⟨⟨(R u91 Z980 91),Z5000,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2109 121),Z6901,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3194,Z4194⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4438,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5235,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2404,(R (R Z7216 u21 21) u85 85),Z2404,Z2404⟩,Z3376⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4576 u36 36) u56 56),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1596 91),(R Z5433 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2738 101),(R (R Z7622 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3691⟩,⟨⟨Z744,(R Z4710 u56 56),Z744,Z744⟩,⟨(R u101 Z1902 101),(R Z5870 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2952 57),(R Z4094 u112 112)⟩,⟨⟨Z1115,Z5060,Z1115,Z1115⟩,⟨Z2161,Z6930,Z2161,Z2161⟩,Z3210,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4302,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1345,(R Z5092 u36 36),Z1345,Z1345⟩,⟨(R u108 Z2269 108),Z6992,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3267⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4484,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1515,(R (R Z5294 u56 56) u112 112),Z1515,Z1515⟩,⟨(R u121 Z2516 121),Z7280,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3460⟩,⟨⟨Z647,Z4618,Z647,Z647⟩,⟨Z1712,(R Z5588 u36 36),Z1712,Z1712⟩,⟨Z2804,(R (R Z7676 u24 24) u88 88),Z2804,Z2804⟩,Z3784⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4916,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1972 37),(R (R (R (R Z6806 u21 21) u24 24) u85 85) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3100 u116 116) u123 123),Z4135⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4348,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5124,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2316 101),Z7057,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3303⟩,⟨⟨Z472,Z4520,Z472,Z472⟩,⟨Z1540,Z5340,Z1540,Z1540⟩,⟨(R (R Z2591 u82 82) u116 116),Z7356,(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3578⟩,⟨⟨Z690,(R Z4654 u112 112),Z690,Z690⟩,⟨Z1812,(R Z5669 u36 36),Z1812,Z1812⟩,⟨Z2856,Z7810,Z2856,Z2856⟩,Z3868⟩,⟨⟨(R u18 Z909 18),Z4979,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6843,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z3172,Z4168⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4398,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1425 91),Z5185,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2377 u112 112),Z7158,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3333⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u27 Z1564 27),(R (R Z5378 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2662 52),(R (R Z7587 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3639⟩,⟨⟨(R u80 Z709 80),(R Z4678 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u101 Z1889 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2932 121),Z4060⟩,⟨⟨(R u18 Z992 18),Z5027,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z2134,Z6908,Z2134,Z2134⟩,Z3198,(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4448,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5241,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2421,(R (R Z7225 u21 21) u85 85),Z2421,Z2421⟩,Z3384⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4584 u36 36),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨Z2758,(R (R Z7643 u24 24) u88 88),Z2758,Z2758⟩,Z3708⟩,⟨⟨(R u80 Z752 80),(R Z4718 u56 56),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u101 Z1933 101),(R (R Z6719 u24 24) u88 88),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2956 57),Z4102⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5068,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6962 u21 21) u85 85),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R Z3233 u59 59),Z4264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21697 ok21697)
