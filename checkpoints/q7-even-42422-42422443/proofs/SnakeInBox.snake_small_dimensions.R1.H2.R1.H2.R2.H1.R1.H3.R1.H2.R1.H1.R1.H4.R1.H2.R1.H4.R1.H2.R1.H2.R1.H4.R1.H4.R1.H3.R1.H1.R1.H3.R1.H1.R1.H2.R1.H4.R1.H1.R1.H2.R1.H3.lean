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
private def s14438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15570698344) (lf 155653) (lf 155653)) (lf 8523358271) (lf 7852564533) (lf 1116999922857476160)) (node (lf 12416458905) (lf 1925259) (lf 70927023841377) (lf 9297915703657241051164)) (node (lf 106113677893785) (lf 9298167940976811344076) (lf 3277149) (lf 9150593983432754987092)) (node (lf 105564995961000) (lf 57731139051561) (lf 900827138461597726) (lf 140746884644944))) (node (node (node (lf 1269899) (lf 15839494236) (lf 1269899) (lf 1269899)) (lf 17114325151) (lf 2089207) (lf 1117009268907638868)) (node (lf 2214830107) (lf 14966972559) (lf 17249050873) (lf 9371783744745506291740)) (node (lf 125356406513826) (lf 8265145767599913156766) (lf 3424633) (lf 96766553849870)) (node (lf 1515687) (lf 909419) (lf 1035935127954047016) (lf 1044931880103510030))) (node (node (lf 46731190542357) (lf 565315) (lf 8523833403) (lf 1035953271707844708)) (node (lf 990879889489084556) (lf 134155184283796) (lf 3408153) (lf 9150620974244193681436)) (node (lf 1333122668064743462) (lf 123709958095008) (lf 878307490654584856) (lf 999883789067599898)) (node (lf 12416622761) (lf 9372022478413690945710) (lf 1144021519413788718) (lf 87971265249306))) (node (node (lf 5838675991) (lf 57729796874309) (lf 9445872513900345131228) (lf 6198817663272125448220)) (node (lf 8191210140627843104918) (lf 14832853147) (lf 3506487) (lf 9371972905825460846638)) (node (lf 11142328850567594819598) (lf 108203214782563847118798886) (lf 900827138327379996) (lf 11812307024)) (node (lf 483381) (lf 2023669) (lf 1008913531397734458) (lf 1071965573972082758)))) (node (node (node (node (lf 1597587) (lf 1044957171152650334) (lf 1597587) (lf 1597587)) (lf 4228243487) (lf 16712114357) (lf 963880284506996808)) (node (lf 50031738740763) (lf 6241755205) (lf 70927023611969) (lf 8412499009715336232988)) (node (lf 1008894837821505688) (lf 9298154428528259072156) (lf 3391845) (lf 2023564)) (node (lf 1532083) (lf 15638257865) (lf 1026907585788018718) (lf 1933452))) (node (node (node (lf 3154370575) (lf 17181802624) (lf 3154370575) (lf 3154370575)) (lf 106115691323553) (lf 13872528070710259515496) (lf 1026938375871692886)) (node (lf 51129505521685) (lf 5839167571) (lf 17249050817) (lf 9150539909450900865052)) (node (lf 6912548903) (lf 9371950412022486253726) (lf 3539321) (lf 129751902683150)) (node (lf 1564823) (lf 15906726117) (lf 878300895061114926) (lf 120955809267726))) (node (node (lf 83418980840616371454885892) (lf 1859779) (lf 16846250171) (lf 1135032463510175844)) (node (lf 52229017165851) (lf 122609976533143) (lf 3375401) (lf 9372080982320913285148)) (node (lf 11879653543) (lf 15504023779) (lf 1135014318682636312) (lf 96767761809440)) (node (lf 12953526425) (lf 17248936113) (lf 954870335466537012) (lf 122056126218266))) (node (node (lf 14429659287) (lf 1695949) (lf 1139548161054703836) (lf 8264852999531353325596)) (node (lf 4362346527) (lf 1810525) (lf 3547567) (lf 8486457139288823463994)) (node (lf 131403519221903) (lf 9076870068535266394278) (lf 1008913529384468508) (lf 130853696012398)) (node (lf 8389091357) (lf 2056439) (lf 1116994971498381370) (lf 1933476)))) (node (node (node (node (lf 4764852231) (lf 655428) (lf 4764852231) (lf 4764852231)) (lf 12953575599) (lf 16443547861) (lf 1117002671837872200)) (node (lf 102815008792731) (lf 129757137707148) (lf 70926620958785) (lf 7084360458003596869660)) (node (lf 11208532131) (lf 53332690001951) (lf 3539303) (lf 16577822884)) (node (lf 11363716797751741530132) (lf 15638241449) (lf 1144021518340046878) (lf 129757271392350))) (node (node (lf 927837191354310794) (lf 141300197695649) (lf 1153058410315284712) (lf 1035951072684589152)) (node (lf 121506840682651) (lf 8043744303020015894674) (lf 17248821441) (lf 9371909845535072895004)) (node (lf 15503532199) (lf 70925010329681) (lf 3416479) (lf 9933258772)) (node (lf 3825639465) (lf 1135037413930598604) (lf 954870335063883822) (lf 792718206744870932))) (node (node (lf 117110136316053) (lf 56630687899719) (lf 14020102025499227619420) (lf 1135033563021803622)) (node (lf 122606352326811) (lf 1108007568553853078) (lf 3522857) (lf 8412553059507934543912)) (node (lf 12416524453) (lf 130307766132901) (lf 878294296783290396) (lf 129753110642720)) (node (lf 16711622809) (lf 17248886961) (lf 1116999922052169780) (lf 1044931881311469600))) (node (node (lf 1253401) (lf 1679499) (lf 115457138711704186634747966) (lf 9371657643955939688476)) (node (lf 6509830169) (lf 68725718556701) (lf 3293511) (lf 8412724206189379584058)) (node (lf 1071953480082833550) (lf 66527500755045) (lf 1134992877333479452) (lf 1146948)) (node (lf 1024065) (lf 9224480056518695862450) (lf 1144021520219095098) (lf 108863462883396)))) (node (node (node (node (lf 1638568) (lf 130855172161606) (lf 1638568) (lf 1638568)) (lf 12819325087) (lf 1040503) (lf 1008922874092453972)) (node (lf 8043618172539944263818) (lf 7449731143) (lf 141304359002305) (lf 8264979100320919928860)) (node (lf 125906229469349) (lf 140202833862815) (lf 3482023) (lf 1933491)) (node (lf 1098979476296319124) (lf 16712016041) (lf 900827139132686376) (lf 84671925010446))) (node (node (lf 10403094675) (lf 1153027620231119008) (lf 1153058410315186360) (lf 1135030264486920288)) (node (lf 121506840682637) (lf 134155184283858) (lf 3490065) (lf 9371954881531346681884)) (node (lf 1035923583082487970) (lf 70925010313249) (lf 123154631229507) (lf 96767359156250)) (node (lf 3825541145) (lf 13503584176538449985582) (lf 1026927929101942830) (lf 990888684977618964))) (node (node (lf 954862087250813074) (lf 1646665) (lf 141304224719085) (lf 1144050654123114616)) (node (lf 122608365609119) (lf 6376087579) (lf 3506485) (lf 9298275998224501112872)) (node (lf 15637881001) (lf 1099005867797004452) (lf 837755301926486044) (lf 11007000656)) (node (lf 1126004372998078618) (lf 140753462198448) (lf 900827140340645946) (lf 1062971568588308512))) (node (node (lf 10268893333) (lf 1794243) (lf 9445881521099733975230) (lf 8264898035527627112476)) (node (lf 123705863954589) (lf 123709890928797) (lf 3391829) (lf 9298185936127558189114)) (node (lf 106114751783081) (lf 66527500754985) (lf 783713205909569566) (lf 1044943974597197894)) (node (lf 1024029) (lf 8121131093) (lf 1008913531800387648) (lf 13288996934))))) (node (node (node (node (node (lf 1335435) (lf 1933488) (lf 1335435) (lf 1335435)) (lf 4228341807) (lf 16980582645) (lf 1135014321366990912)) (node (lf 828750302635278484) (lf 8634058124478226382986) (lf 70927023841345) (lf 6862972507520915324956)) (node (lf 123705863938201) (lf 8265136760400524181660) (lf 3318163) (lf 135800424595488)) (node (lf 434227) (lf 66527500509225) (lf 954870333990141982) (lf 14765097052))) (node (node (node (lf 10470137994) (lf 140752253354076) (lf 10470137994) (lf 10470137994)) (lf 1581121) (lf 2023655) (lf 1135023663659057236)) (node (lf 1946378261) (lf 16040714383) (lf 141304224751841) (lf 9298059818845317169180)) (node (lf 125356406538405) (lf 9371954918371161194654) (lf 3449251) (lf 78074721370126)) (node (lf 1515671) (lf 16846266603) (lf 1116999921246863400) (lf 1071953477867782158))) (node (node (lf 46732801155093) (lf 581699) (lf 17114833147) (lf 1117018061242564708)) (node (lf 990878240020267148) (lf 12618104422856248672278) (lf 3473689) (lf 9298194926834138529820)) (node (lf 162734700691497) (lf 140752589668512) (lf 954870333587488792) (lf 1044919785341386778)) (node (lf 12416622745) (lf 17248936173) (lf 878304193998700596) (lf 8191075029336124031002))) (node (node (lf 5838725143) (lf 15638012103) (lf 1153060609606975724) (lf 6862900449926877265948)) (node (lf 8191210140627843072142) (lf 14967070931) (lf 3522871) (lf 7084387492795500675124)) (node (lf 97318524477583) (lf 131407277777063) (lf 954848892238331932) (lf 1441932)) (node (lf 8389091381) (lf 2056437) (lf 1026922978950807610) (lf 1343568)))) (node (node (node (node (lf 1597603) (lf 1071984266475061352) (lf 1597603) (lf 1597603)) (lf 8523341871) (lf 16980549861) (lf 1008916280780783688)) (node (lf 10404368998033204142098) (lf 15906611405) (lf 70926889590881) (lf 9150368772665060474908)) (node (lf 1008911880453079196) (lf 9298167940976408625308) (lf 3359079) (lf 135804451127388)) (node (lf 1466531) (lf 15638257833) (lf 1026927928028200990) (lf 15973056622))) (node (node (node (lf 95668115988618) (lf 1062977070173061212) (lf 95668115988618) (lf 95668115988618)) (lf 141300197744817) (lf 113643749955258445950943288) (lf 1135024766928781398)) (node (lf 6241394717) (lf 14430150867) (lf 141304224555201) (lf 9298113862040845713436)) (node (lf 6912598055) (lf 1843297) (lf 3187075) (lf 1152999579328708622)) (node (lf 2023615) (lf 16980484331) (lf 837765197531136046) (lf 122055320911886))) (node (node (lf 99516071190675) (lf 55531042054213) (lf 9372081034554964132026) (lf 1144039659006836836)) (node (lf 52229017165839) (lf 1108007568553951430) (lf 3408169) (lf 7822257243650597011486)) (node (lf 15637749927) (lf 15504007331) (lf 1144021517937393688) (lf 10738565152)) (node (lf 16711688377) (lf 17248919785) (lf 963877534721294388) (lf 1062971568185655322))) (node (node (lf 10671546515) (lf 1679555) (lf 1153060609204256988) (lf 8412426952121298173980)) (node (lf 6509830175) (lf 68725987057749) (lf 3178821) (lf 9150539925943575281722)) (node (lf 131403384938639) (lf 9076843046387410583718) (lf 1035935127148740636) (lf 140749300662400)) (node (lf 532533) (lf 2056419) (lf 1116999922454822970) (lf 15973253230)))) (node (node (node (node (lf 13490266265) (lf 1933380) (lf 13490266265) (lf 13490266265)) (lf 12953575583) (lf 16443547829) (lf 1135017070347386952)) (node (lf 102815008776339) (lf 6376005711) (lf 141304359002361) (lf 7084387479601361141788)) (node (lf 15235063971) (lf 69825498701855) (lf 3162479) (lf 1466436)) (node (lf 134702322458773) (lf 136904835899593) (lf 878297596123529256) (lf 1153043559793819742))) (node (node (lf 5436088335) (lf 141300197630113) (lf 9445854497302812360888) (lf 1117015862219309152)) (node (lf 121506572230805) (lf 1744981) (lf 3514795) (lf 8412724189696705167388)) (node (lf 11745419427) (lf 53332689952801) (lf 3359103) (lf 990873291277959188)) (node (lf 3825639449) (lf 1957999) (lf 1008901983371526190) (lf 1062934184387100692))) (node (node (lf 117110136348821) (lf 98531217785703672605851654) (lf 141304224768237) (lf 1144040762276560998)) (node (lf 88521357582479) (lf 9076798001593970114710) (lf 3440943) (lf 9297996775047603634216)) (node (lf 15637749925) (lf 134706081079461) (lf 783712106397941788) (lf 1153009474933358624)) (node (lf 483355) (lf 140753462198504) (lf 1135014320561684532) (lf 122056528871456))) (node (node (lf 10330428900450345598996) (lf 1695939) (lf 115457138711704186634616894) (lf 6420223628153316507676)) (node (lf 6510092321) (lf 105180088500219139439820828) (lf 3162443) (lf 9298167921729048674362)) (node (lf 1071961176731410574) (lf 57731273498697) (lf 1135014318951071772) (lf 127552744915012)) (node (lf 434205) (lf 2007157) (lf 900827140743299136) (lf 11811815492)))) (node (node (node (node (lf 13423149208) (lf 15570108496) (lf 13423149208) (lf 13423149208)) (lf 17114325179) (lf 974951) (lf 1008922877850550356)) (node (lf 8043618171440365453450) (lf 7449862223) (lf 17249067257) (lf 8412553052910864777244)) (node (lf 98967322140834) (lf 122610245099679) (lf 3391859) (lf 2023660)) (node (lf 319511) (lf 15638012073) (lf 954870334661230632) (lf 87970459942926))) (node (node (lf 14161191059) (lf 1153027620231053472) (lf 2056315) (lf 1144037459983581280)) (node (lf 121506572181645) (lf 120960574963860) (lf 3178773) (lf 8486529180390187106332)) (node (lf 1384489) (lf 12987084341976450695200) (lf 878287699444989976) (lf 84671791235098)) (node (lf 8120639529) (lf 17114718439) (lf 1035935128356700206) (lf 120956211920916))) (node (node (lf 954862087519248530) (lf 44535120453701) (lf 141304224719069) (lf 1144050657881211000)) (node (lf 122606218076303) (lf 14967087323) (lf 3359031) (lf 9372080988917983051816)) (node (lf 8560118009301034123428) (lf 1099008066820260004) (lf 878304192388087836) (lf 1343628)) (node (lf 137451504287898) (lf 140753462165680) (lf 954865384912748602) (lf 15839133860))) (node (node (lf 10805780631) (lf 1925315) (lf 9445881518900173848766) (lf 8412471988117571960860)) (node (lf 106113677910169) (lf 139103322218701) (lf 3359063) (lf 9371972912422530613306)) (node (lf 11879702697) (lf 57731273269289) (lf 878300893987373086) (lf 1146960)) (node (lf 4362592315) (lf 8121131061) (lf 1026926277485690944) (lf 1044943977013116998))))) (node (node (node (node (node (lf 1597579) (lf 15973351534) (lf 1597579) (lf 1597579)) (lf 4228341791) (lf 16712114405) (lf 1144021520621748288)) (node (lf 1269787) (lf 5436448837) (lf 70927023808609) (lf 7822203199355556839452)) (node (lf 123708011454621) (lf 9298167940976811344028) (lf 3375457) (lf 16577331340)) (node (lf 483379) (lf 15638257893) (lf 1008893187278503966) (lf 14899314782))) (node (node (node (lf 112160656171146) (lf 15839510622) (lf 112160656171146) (lf 112160656171146)) (lf 8657575969) (lf 2023639) (lf 1135023667417153620)) (node (lf 51129237069845) (lf 6510223433) (lf 141304224751809) (lf 8265096193911231774748)) (node (lf 1368103) (lf 9371954918371161129118) (lf 3473785) (lf 9530605582)) (node (lf 1564851) (lf 16040943843) (lf 1135014319756378152) (lf 108861181181966))) (node (node (lf 46732801187861) (lf 1630403) (lf 16980598971) (lf 1117018065000661092)) (node (lf 990879889489035404) (lf 12618104422856248573974) (lf 3490073) (lf 9298275991627431346204)) (node (lf 97318121824421) (lf 140752589652128) (lf 1008913529116033048) (lf 129752707989530)) (node (lf 16711622837) (lf 16040960177) (lf 878307492533633076) (lf 129753379192858))) (node (node (lf 10268893331) (lf 15570903238) (lf 1153060609606975708) (lf 7822131141761518780444)) (node (lf 8191210140077751713934) (lf 14967070875) (lf 3440961) (lf 8265096210403906191418)) (node (lf 131403519221927) (lf 131407143297191) (lf 954870333855924252) (lf 120958091362396)) (node (lf 483357) (lf 2007267) (lf 1026927929907249210) (lf 15839035472)))) (node (node (node (node (lf 106663500726410) (lf 108857020432452) (lf 106663500726410) (lf 106663500726410)) (lf 8523341855) (lf 16980549845) (lf 1026930679290298440)) (node (lf 10404369013426366930962) (lf 14832738445) (lf 70926889590849) (lf 9297942725255005323292)) (node (lf 1008911880453079192) (lf 1826911) (lf 3424615) (lf 135804585345118)) (node (lf 1466515) (lf 16712016101) (lf 1116999920575774750) (lf 17181016192))) (node (node (node (lf 113260302033034) (lf 1062977070307278942) (lf 113260302033034) (lf 113260302033034)) (lf 141300197744801) (lf 13872528070710259515448) (lf 1144031966183538774)) (node (lf 6241361941) (lf 14698602707) (lf 17249018081) (lf 9371900838335818137628)) (node (lf 11342766243) (lf 53332690051153) (lf 3219847) (lf 693635715870965780)) (node (lf 1368215) (lf 16980484325) (lf 878307492130979886) (lf 15838855182))) (node (node (lf 99516339658901) (lf 97926090784102505085681668) (lf 2072701) (lf 1144039662764933220)) (node (lf 52228882915343) (lf 1108007568553951382) (lf 3457321) (lf 8412499016312405999656)) (node (lf 101716705222821) (lf 1876069) (lf 711654512359882780) (lf 990879888347725856)) (node (lf 12416524441) (lf 15906709681) (lf 1008913530995081268) (lf 129753379242016))) (node (node (lf 14429642899) (lf 1794253) (lf 2089087) (lf 9150296715071022415900)) (node (lf 4362346525) (lf 53332555767837) (lf 3195205) (lf 9298113878533520130106)) (node (lf 855780697969049742) (lf 9076870067985174806694) (lf 1116978478823964700) (lf 108861046964292)) (node (lf 4362510365) (lf 2056403) (lf 1135009370007896122) (lf 129757137371228)))) (node (node (node (node (lf 1376408) (lf 13288210502) (lf 1376408) (lf 1376408)) (lf 17114341567) (lf 16443416757) (lf 1144024269602144328)) (node (lf 6862900449933387776138) (lf 7449747535) (lf 17249067261) (lf 7379535384781250838556)) (node (lf 1017911383462019235) (lf 69825364418591) (lf 3285391) (lf 2023492)) (node (lf 828761849185206420) (lf 136904835899561) (lf 878300894658461736) (lf 1062930885449515022))) (node (node (lf 18253873166) (lf 869299194036617376) (lf 1153058410315284664) (lf 1117015865977405536)) (node (lf 88521223348365) (lf 51132995510293) (lf 3547567) (lf 9150593952646429409308)) (node (lf 15503515811) (lf 70925010313297) (lf 3383707) (lf 1044916486806503444)) (node (lf 8120639541) (lf 69826438291503) (lf 1008913530592428078) (lf 129753379143700))) (node (node (lf 810733705035423890) (lf 127008023060679) (lf 141304224768221) (lf 1135043454868357240)) (node (lf 105014166282383) (lf 6376104027) (lf 3391797) (lf 8265096200508301541416)) (node (lf 12416589993) (lf 1099008067021611234) (lf 878297595318222876) (lf 11812503692)) (node (lf 104466155454618) (lf 1153052362330144944) (lf 1144021519816441908) (lf 15839002656))) (node (node (lf 10330428900450345598996) (lf 1794255) (lf 9445881521099734106334) (lf 6862945485923151052828)) (node (lf 88521357631641) (lf 105181121517887267174711324) (lf 3178833) (lf 8486529196882861523002)) (node (lf 8781505959783715618958) (lf 57731273498665) (lf 1144021518205829148) (lf 130851279847492)) (node (lf 1024053) (lf 8389599349) (lf 954870336271843392) (lf 1441860)))) (node (node (node (node (lf 1155211) (lf 1933392) (lf 1155211) (lf 1155211)) (lf 12819226783) (lf 974935) (lf 1026937276360065108)) (node (lf 8043618172539877081226) (lf 14966972615) (lf 17249067233) (lf 9150422815860589019164)) (node (lf 125355601207458) (lf 140202699579551) (lf 3375481) (lf 693632417336082446)) (node (lf 93696104730989123072213014) (lf 136904835670185) (lf 1008913530189774888) (lf 990888684574965774))) (node (node (lf 7748434236364146507923) (lf 9445602264933327044768) (lf 8523849851) (lf 1144037463741677664)) (node (lf 720662262378037388) (lf 134154714497172) (lf 3277077) (lf 9150611967044938924060)) (node (lf 1333122668064743462) (lf 123710025212065) (lf 878294296514854936) (lf 10335911962)) (node (lf 8120639513) (lf 16040911023) (lf 1116999921649516590) (lf 15838904340))) (node (node (lf 1237015) (lf 57729259987013) (lf 141304224653533) (lf 1144052853146370172)) (node (lf 122606218043535) (lf 14832853203) (lf 3424567) (lf 8412724199592309817390)) (node (lf 483375) (lf 1099008067021611172) (lf 878307490923020316) (lf 15839035532)) (node (lf 4362559541) (lf 679987) (lf 954870335869190202) (lf 108862657577028))) (node (node (lf 10805780629) (lf 1925339) (lf 2105473) (lf 8486258964412544385052)) (node (lf 123705863954585) (lf 139103322218653) (lf 3490135) (lf 9298194943326812946490)) (node (lf 12953460911) (lf 66527500738633) (lf 837756401438113822) (lf 127552744915024)) (node (lf 4362592303) (lf 8389566549) (lf 1026927930309902400) (lf 127555160834128))))) (node (node (node (node (node (lf 1335443) (lf 17181311104) (lf 1335443) (lf 1335443)) (lf 8523341883) (lf 16712114389) (lf 954873085252239432)) (node (lf 32437673631771) (lf 6241787981) (lf 70927023808577) (lf 8264925057125391384604)) (node (lf 123708011454617) (lf 9298167940976811278492) (lf 3514795) (lf 1466508)) (node (lf 1482931) (lf 16712016103) (lf 1008913529518686238) (lf 15570403432))) (node (node (node (lf 13691363466) (lf 140752387571806) (lf 13691363466) (lf 13691363466)) (lf 11806492703664705568800) (lf 2039929) (lf 1144030866671910996)) (node (lf 6241361947) (lf 12396644407632502292552) (lf 17249050849) (lf 8412670146501176623132)) (node (lf 3154452519) (lf 9371954918370892693662) (lf 3506553) (lf 1044913188271620110)) (node (lf 1564839) (lf 16846282987) (lf 1144021519011135528) (lf 9530114062))) (node (node (lf 83417800140907063963435012) (lf 1728707) (lf 17114816699) (lf 1135032459752079460)) (node (lf 18144022454287) (lf 122609976631495) (lf 3162395) (lf 9372062967922403770396)) (node (lf 11342766245) (lf 6913040483) (lf 1116999920173121560) (lf 90170692042784)) (node (lf 12953526441) (lf 16040927409) (lf 900827139937992756) (lf 990888685380272154))) (node (node (lf 10671562903) (lf 12175328519692063703106) (lf 1153060609606910172) (lf 7895918118056491204636)) (node (lf 1318945) (lf 16846119067) (lf 3522881) (lf 8412670162993851039802)) (node (lf 105015240155279) (lf 9076870068535266394310) (lf 1008892087766876188) (lf 15839133836)) (node (lf 1024059) (lf 2007251) (lf 1035935129162006586) (lf 15570600040)))) (node (node (node (node (lf 4630683653) (lf 13288128580) (lf 4630683653) (lf 4630683653)) (lf 12953575611) (lf 16980549813) (lf 1035937878545055816)) (node (lf 87421711769747) (lf 15906480269) (lf 70926889394241) (lf 6862999529118679597084)) (node (lf 1008911880453062808) (lf 69825498701911) (lf 3457383) (lf 15839158436)) (node (lf 1482805) (lf 15638241481) (lf 1135014319085289502) (lf 1044956069225103452))) (node (node (node (lf 113261375774858) (lf 1071986469256413288) (lf 113261375774858) (lf 113261375774858)) (lf 141300197695665) (lf 13872496543863466164280) (lf 1026943873429831776)) (node (lf 88521223397517) (lf 14430134419) (lf 17249018049) (lf 8265105201110486532124)) (node (lf 11745435815) (lf 53332690051105) (lf 3391869) (lf 96766956503060)) (node (lf 9076653869361316282518) (lf 15906676941) (lf 900827139535339566) (lf 140747018862606))) (node (node (lf 117108525703317) (lf 1630279) (lf 8658067549) (lf 1117019164512288870)) (node (lf 88521357615247) (lf 1108003719927611542) (lf 3506473) (lf 7822257249148155150376)) (node (lf 11879653541) (lf 1603345245998456930) (lf 878288799225069596) (lf 1044923083876270112)) (node (lf 16711622825) (lf 17248919729) (lf 1026919680415924276) (lf 11812470816))) (node (node (lf 14429708439) (lf 1925325) (lf 70927023726687) (lf 9297870667660967264284)) (node (lf 4362346521) (lf 68725987057693) (lf 3260741) (lf 9371900854828492554298)) (node (lf 1071961176731410598) (lf 1908841) (lf 1116999920441557020) (lf 9395896388)) (node (lf 532509) (lf 2056371) (lf 1135014320964337722) (lf 129757271588958)))) (node (node (node (node (lf 1638552) (lf 127556637229126) (lf 1638552) (lf 1638552)) (lf 12819325103) (lf 991351) (lf 963886881576763476)) (node (lf 8043492070650799079562) (lf 5436465167) (lf 141304359002337) (lf 7822257242551085383708)) (node (lf 125906229436579) (lf 140202833862871) (lf 3309935) (lf 16577708126)) (node (lf 1098979476296319140) (lf 16712016073) (lf 878307491728326696) (lf 792718206342217742))) (node (node (lf 1812111379) (lf 1153027620231119024) (lf 1121531563521933496) (lf 1135030260728823904)) (node (lf 121506840682645) (lf 12544308438262509879316) (lf 3383707) (lf 9298167905236374257692)) (node (lf 15503581351) (lf 53332555735073) (lf 3441023) (lf 720660612170121242)) (node (lf 8120705081) (lf 13503516619794991923246) (lf 1026916381881040942) (lf 11812372500))) (node (node (lf 954848893111279762) (lf 1035945575865442498) (lf 139105067180253) (lf 1135043458626453624)) (node (lf 122606352326799) (lf 6241869851) (lf 3473717) (lf 9298167911833444024360)) (node (lf 15637815465) (lf 1062977070778040484) (lf 878300893853155356) (lf 11007000644)) (node (lf 137451705688242) (lf 130857723297968) (lf 878307492936286266) (lf 1062970469076664352))) (node (node (lf 1261038684137005078) (lf 1695883) (lf 9445881521099734106302) (lf 7822176177757792567324)) (node (lf 106113677910173) (lf 139103322218709) (lf 3211601) (lf 9150611983537613340730)) (node (lf 1071961176664227982) (lf 66527500755017) (lf 878294296917508126) (lf 108861047046214)) (node (lf 8389042205) (lf 8121131109) (lf 963877535526600768) (lf 127555160834116)))) (node (node (node (node (lf 1171595) (lf 122060555403356) (lf 1171595) (lf 1171595)) (lf 17114325167) (lf 2040055) (lf 1035944475614822484)) (node (lf 1286173) (lf 13893165199) (lf 17249067201) (lf 9297996768450533867548)) (node (lf 1026919682362613922) (lf 9371954918371161194702) (lf 3408249) (lf 90169484083214)) (node (lf 1564857) (lf 9150634525732254580904) (lf 1026927928699289640) (lf 999895883829723150))) (node (node (lf 1220629) (lf 1153027619828400288) (lf 8389615675) (lf 1035953267949748324)) (node (lf 990879889489084564) (lf 1098999269653364884) (lf 3375385) (lf 9298185919634883772444)) (node (lf 1333122668064743462) (lf 140752589668572) (lf 837753102903230488) (lf 990876589812842522)) (node (lf 12953526453) (lf 17114718383) (lf 1135014320159031342) (lf 1062971567783002132))) (node (node (lf 2080579607) (lf 57729796874311) (lf 139104664527069) (lf 1144052856904466556)) (node (lf 7010483411371519295630) (lf 16846135515) (lf 3473719) (lf 9150611976940543574062)) (node (lf 7449468943) (lf 61029942616135) (lf 900805696709787676) (lf 11812307012)) (node (lf 532539) (lf 111830139851395718072385586) (lf 1008908580441292858) (lf 11006509124))) (node (node (lf 12416393365) (lf 1794187) (lf 70927023841401) (lf 9150341751067296202780)) (node (lf 123708011454623) (lf 139103053717661) (lf 3178845) (lf 8486511196778003169364)) (node (lf 12953460905) (lf 66527500738601) (lf 878307491057238046) (lf 15838838864)) (node (lf 4362592287) (lf 7852564565) (lf 1035935129564659776) (lf 14765391964))))))
set_option maxRecDepth 524288 in
private def p14438 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5260a48155035d107614f80b88837105442a436188360d82126c24104990b0e20e82c288e3107441d442d882e10b2215c417085510be20b842e883310642394253883211c2121c24304a506460c18190831306243fd44d189d2134227ec50709f912e628384b887bf14c41ef45098a6214ba279c5310a11099e295826689c314ac289426789e6099a0cec4e10339137e26f819c90af107c443457d895e15f2098c42302610e2e211838a8af30abc2bc4173884205ca0e7c1cf1101213e24f887c89a7107c269447b8846213a04cc0210131025601080948137008404d409d80420272015c01f0055095e122825688eb108423a41db8312076a23bc42108ed025e01080968563091c1584023803a008a21bc41f086d10ce20f84328863107c218418d884211ea01ec18d007906660c3819886d7108c1b54833884620ca1b6c42306d90d9e211836686d3108c1b4411583160452013c01d004d20c621288308597109416542d3884a0b4a166c42505990b4621282d0805f0a8c0174853894221fa1cac39510ad0b7616f82dc907302040aa80148e9b09a413a83028a2f058c430450382c606ba237c5030a2d0ee623783b882d701f400a4025803a0a34012402f803e05ac01744e3837e072402a42dd85ba0fc20acc159035d036e0ce84e909c500b600f80db00591b6e12382828db3062441c45158bf2181424286008a03140428a84ee8daf1b6436b84850db507660c4821903b11cfe3a680a101561cfa3a6c74d014e1cda40fc41f10a5148e0c481d883af06240eb42cf884a0b3a286c5230a19146e0858109039208da27cc07f00290f7e28d83de8177007405d43a7825e05ba155c42505550e961d383a507e100c600f80308983130427c47fb888a075a3b0c24907e11cbe0e482348e4301f400b465585b60c9231bc01d005902e600f802c804b02e4012463384da09a418fc42508420c7a116c22d046206ba30cc26b04e216ae0c6818b00190c9e40f83370fa5034e06980d5035d0c8e1938275064515e603682cc898b108410d84c488f3108423c4553830e01340e1819883ab00840c4821903a910d620f84348a7f223429f8107002a154c00e801f0e41154e30c80ff020a008400e88710e72154c2bc8029010e16aa2bcc86d0af1186600f88828583107c160453f911614fc3b5888d04fe09c4319841f0caa0c1c31b807d0e5e10d420386188c6f107c31b4619803a1d843b2875f066a0ad430c4659856a158a32ac633083e14fc44681010c6f005c16080148c67222c29f876b0c6617b431b4633911614fc3b586550c66120432c85ed842a08da2b6c8790ad915f620f839709a510e620f84388a7f21c429f85ed0ab3008400e81d30e7114fe44688710a7e03dc3fd453f8962223429f887104fe09c400e83070afa156405387648ab3074c2ac47fb83f2079c2ac45538a9a00a42a9457d8042007439c453f80420074080873910e2074c29f84af0bd114fe438857d07ea14fa2bec1d30af914fe20b887108fa1fec0e9853f00be06f443a842c911b1fec00e874891170724444c1c7002921b60ae857c8a6721b42994849883e2122443c1d110910b661cc82d8910b085424f823c80cb0014001827700d2019229ac5350a651fee00e801f0e4200cc3b042d9883e073c219408b85b20334045452d835208f2276c52d09d91dae00e876a85830e7416042ab85560b3a397c01d0e5d0e2e1c581308fef1ff43fd825b0fed04c6098836a91070844097817902d9220620f83950865118620583ad08c105de10f83bf025e05da43fc41f039e100c1cc84328f87102c3e1487d838e08540bf82369087105c1fc883b085e13ee43684fa8993067442184c890f702b439f48798ace122c2b84837843620da43bc187037e103c0cc486d8a6a147228cc1bb082e21b2266c519099920de010865d831220da31dc4e50a43148c29046378cba18ec23f86368cbb122c242865c90eb01dc293c4b30a4d21ce1df817090e30084287c1890a1d21be221846290db0504217886b899a14642924869830e06fc0cc47c3875a118a26ac4d50a3d139e0e987c288cb103c23244b5896a139a433c34906a9143e10781d48a17146428744db883e10240e28432898314c426044d58a621352262c44708f112de25b84db0339130e29a850a87df0fbc0d741b98372050403b84cd0a32130a259c4b3098921960c48421088e0fc20cbc187032d218e29a84fa82e7110c23b417182e2069c0b94861822204e225ec515097911ae0c481d707d206ba0cac1870329119e23583e308cd217e0c4844503b5215e20f840510ad0d760c481d486af108c09a834b06d108fe1ab83e506b908ee11f819f0475217600e8024845f08bc11581ae90b70074147802689bb069c11b42c5883a0b1205dc28d01760092269c1cb087105860b0819d09a6148c26e4859883e0b060e7843885770aec1f382c090af073c21b406580ce0194190827f0019215602882bc90a7074421c4851803e00ba427c13706920da2426c1bf0471212e28a85009093100c21a4847839a056a422c1c90479210e29a84da9083053c00c483f82a6006224bc2210886125a41ec07b035d131e29584c690770aa4161449788420c6424b84789073086c41bc44703b120d60e48101010520ce09b836c906301a41664361868e0d82214c4170851) (q (ReplayFast.packedGroup 6 0x91414f863f028e16ac41e4081810205423bfc12f02b51df610882368eef12c411d476b848a09923b0c2b900b113c600b84f104c91d6645b82648e8f13e4410473d84d6009a1d2c067035d0cce1d283c0864f0ccc193471f85260ccc153463f853e17ea170c77d04ba1dda059c2e1016516ae00f85aa8637007c122841d0a620a0c23d831b04ad0306062863f018117ee211842504ad0eae14583ab076113860b380d500550566035853102ce058c20e829f048a007c2fd80150b5601fc0ac84e10846095a035c15502ae14c40b38163083a0a7c1228169003e16ac270825708460d5c035465984ca00621d1c28b07450a5614a82a68c97048c0bd885084cf0b541d082668c8f0a84440402d854200b20a8c1510029035e15080d70061190e005811a859f0b3c194463f807202720c4c20f0311188e209819689c3109403781ae8773138427a429b85360ee2035c01f00d605222fdc0790029178e033808286d306fc448420784260da20b2c20702c916de0da88928947128c42b42ab80d20aaa2bcc4250af1073e20281ce8b13104c1aa42c781520b1a2acc07d09d114fe0e884348a73012c0064437848e1d821e1c40708610ede18c847886d303ec408427f807202520edc245076d014620a80510a0d07561fb837f033f06ec21540fd840e03f20c7c021031e09fc0ea864306d215642f1835d03b6067c1f183cb086d0da60ea85390c8507560c7862304fe191c010801f0a7e17ec246876b07960f0c2ac81710bc616dc41b81d506ba076c3258589034e0fac01483690f460ed431f462384fe008442f85590bc5177e45b83da8a7314e42e7c39910b114e600a8539003109fe0c7828104e209fc1d88003023a008442f85e30bbe17ec2d981e10b9d177e010885f03be178a2d9c1bf0b0b103c0cb4571894a072c424427f831e0a0413883b102f616dc010885f04fd0cd617e8344831f007419a818f029e1d6a0c7c18f1119159e394875100661dfa2b1c04d0105153602680bc866b063c19a4539872e207a19ac003023a007400f87470e3e00cc19a418f831e17ec02381eb0b9d12ee1fd88a6866b00743ac42ef829e04720c7c01d031e1d9a14bc2fd08cd063610f818c84ff05742f14277887a10620c7c17f003a000c00f811d002a1f6c07d817d0b1216dc0148728808f0074023876309d21d6a0b2c4410831032e06587c881fb110418984188193102406440cd838a0662064c1c5086d02260e28409032d011e02382ef00fa15c2038c0710f3603243d54071819a031c3e94065866a1e32023c01d003e1c9407e801d00421cf439882ef0ae201943b8804701ea028c2b34047803a1dec142800f0a721d8c14b80210e7a00dc38482ef0ae201c40c7818704fe09dc2c280cd00521e142d98325106e087c2ef84ff010e02240b280470f161fec25d40fd803a008439e873105de15c408180fd067a158c05287710576196207ec2ef0ae2040c07e801d00421cf43988785019a028c2a642ef803a0bbc019877a85df007400f872480cb070c00e832b05de020c03287850ae20ccc3bd4571803a1d2a177c2ef0042007402680c3009a09fc13881c30332076420a830085df09fc13881c300fa0bbc181841503310bbe2b181c305760bbc20781988ac700743c142ef8ac60bb417786228ac7158c1758570901f0914123880e819f033c057885d117309a405c48b7802e0e6c00a48b584f60f020cac1c3032922ce08a800c91630d241b348af84d2009a456c1470222046a455c185040a036a1d5c28b04fa0eac18448a980c611c2453c1b508592296294842e914721ac21742b785520ada450c21510210f761ee8190913f0dfc28c4811839208e2407c069059d135626a81908dc70c64110818c83e707bc0f981e50dc51416031884289ef094440b416182560582276c5350a090c2e12f825d10210c16130825f101d0bd627b84ed09f10866182826d061502462228090811b026c10c80968093023402481e305e90936126850105e522760948375027d226e08d811d071a136a44cc3830a3104ce00685ab026606ba44bc3af04a70e3c1aa420b8416094a44ac37106c1224e1fd842e9123041411c488f887a094a445c495043e0efc0b9488787c60f9c18b82cd035211e20ecc40f0aa5024604881d889af110c23c43dd899a135a10cc21903110b0e1ee82c285cb09f418140e385ca038a440c44901bb037405c487f8c6e087442842c785120ad427c8501058d14be223821b08ed13e6007852e82b311240a484f88297052c0ac446f898e11ba133c29b04cd140e28184e8889302e4224885090fb0994420450783860662281c0b910a201fc03c8449843a140a197c2af059d0b1e1978506816702cc01c809a85630a0c04d844903ad00ee01d82c7056121e608b800c90eb0a8c05c486d8436111c0eb428f851e217236dc4090db5215606b82a1017120f606980b882d30a8c0b4483b823604741a9819887470b741f883a305051b6e0e2843488bf001c08e445788be115c16e86db07e1085e10b81888ff70e84133452f851214ba298c29f10a114be15a824c8a570d241b44513879a0d62283c2d505e513fe040883c89e3054c00a406b80d60032237c4ff05e50ede088800c811b0b5c01b808c8487090c1db846f09e113a60a7801488e700e404b416982d221421b1c3630271) (ReplayFast.packedGroup 6 0xd3408e811105a20a8408a8021049e081c40881ab042a084406582e1809a20d2065c34d0056117c260811d00a2061c011809505ca0b8427880ca85cb002c1b7835702260f1417280a18e8a02843a842e586460ab43c840cb86de0b843a680cb05ba0c0c14582e387820f4a170c73f05c61e04170873a85c70b8c019873705c21d4a171c72b0e3a0b860e98266849f00840c3822f08460f842a984a9049d0b46420809285630ac439680a70e650ac6051887a83b7070c0c3819907c2076c27f42a1812608a41a681c300fa06641f0850103b70444177403d83320f9c01e4115869a024c001811c8127011c0e1819707ca0f840ca804d0b660224311836f0042024c280821102fe045412781db0dea079435d41db825a0de4368815d0d9904b637b815d0dbd04561b58245022a14e2049c195009a070c31180890096061c01085b3032e0f841f28093025a04d412781da84df1b041ba867e84cf1a6434e84850d41093e12781e703f219d41bf869c849f093c0f2868106fe1b12127c6fd06ea1b4a0edc1d703f2079437c40e381c602520ebc6bf03ce1a6a09ac1350a71024e0d381490016024c0be81388127002c122836f026e099c1b340218386083c010826f032d008616888710386083c0eb83ef054208d4158802106ba024c0ed818707d20514408824f02720f441e488b102390b460e1820f054205f411a42c78aa215942b9856f07fa146215dc25d0e290ac61378552855f0ab438640ab8e0602ac38542a181f60404010c2a1041e0084239835c804309d413c826d00410ab615682af0d5e0c5435c42af86260c4435842ad8cd2199c18786708543070c107819904df0f8c0eb426782720d8c1b2865884af070c0cc841305dd093e088846a848321e4311408b850e0b5c045832d08dd07ce1df816e825b04b400640cb84de0b92038c0710f82032c3cc4115826a0d2c08a403987021f9a010c35d03ae00e4173802083c30a3442e41c1824e05020d7c1c10b09062e227882080770b8c01d402180420ac20b3c15304c5033e42d80ce81a7061c0e080d282c70efc10f847682b305ec1d341558422087408641518fea1ffc15a87b6829705e40e3877c80231db40088722824705ec3bf411380d20954197836b026a0032070c1f301c21a3c0ef869081c307ac0f0869281531d3c3c780a90e6901b6157806d00790376203843480d701ac38340d580fa0af2067c01f1005023e0e18578805b06ec09e401f819e00b400f8713058e13a403d80d509c2053c27f808f0cb100b600f82c7029e062c06e802d02b2140c457876c805b0b1c0a7818b09d221040b481670046009c1508269051a214405c887f02c6019c0d782650386046c09180bf02260d5c44b802d04ae0f9c41840dd858e03742818269004e059a06ec0dd058e007c150877081bb093c43e82c6819f007c38a407f80d20b42035c619004d007e00f806b10820564132801f00d613a40a7884102ce008c02687a280d7007c3ad80b500d601fc0b487ea816b02d4011407f8eb6007c05d8151048201fc3d281550e221c3c3f687cd0fca191c1438337055a1fba03fc151103a1d6c0a887190e36007c0ab801500fe191c00f80bb02a2209414282410faa1c7c27a82671041007e035801f01ba033c011802709d203d445c40cf803e0374067802510aa05443f287b50fde1f1417987ec81bb007c3ad84e900f603540a784e10cb2023c38387090295023e0a788410712145a00fc16701ba1f8c1508023004e0a34170802704d213a431b806710fe09ac0118169003e0384047800d09820d5c274884102a209942f18257038620c432583e706a903760a887bd02ce03740a88169003e0b1c011802709d2053c134826b051a18dc43f82bb05c300b405f42bb80ce027c007828505c20384047800d06ae0a1412082bb0e8e05342f18341064e13ac0e886ff0e021b541bc87c8858f05443f440dd8542054406e87b48543055c00c8015004e09a431b85e303861e8a06ec157003200540a882c70542037404181c30f461fa2163c151104a1f541638027051a2082179c28505e501ae12c801902ae01ac12e42e18fb21f5c19682b505aa09320b3c78902a30f340b3885b02a21d6a166c3cd0cb1059e42d81670eb50986130878684b70b8412d82610ef1097612e82610ca90ab613384f50529059e1e6884104ca059c298429f90b61d6a141c0a10e9d059e0a787db079a062c274816702c605a400f82650c7e0a7c20e8067035e070c091847b075e0ea412b828306360ab4166428384ca020c12281c305060ea409147db879a1e921f7c3e907dd1f4e04e80c28f9320bc41682671055038e071809a829b0ad44104145829a05140d747a78db610d4202811e8f4b056432c418b830e062c08d4501830e14020a8c84102a2099403d80d48663069c1b642a786620a9a283c4130a0d0b2616482568cab097412d881684bb206c12e88148b571e9c12d87a484c7098c00c40d581022154122863f0b560352276c33d0ca91306124811300190cee276833a856f01d426082b68a0306fc0d742f3865a13e428082d7056a0294179414b89fe052c00a42a3884a1084191402f805e0a8c0c381bf10791eae24c81728f470e3c091457980a20664278c40f0431035600f8245053e14c420e80d501a604cc09b857904ad054604084f1002a))) (q (ReplayFast.packedGroup 6 0x1a3435b80b3090a00a441380d70f5d00be36d80bf0d721a1c35a802908fe1ebc017828f07b102fe17588230916120436340bd8ce219bc334848105d6208a05dc1d30f2d02ce35b866f06261b22055c66d00521a2a026c187008e06ac11680a70046013405f40a7808e084c01081c3014e09f405540a7808e084c01081c3014e09b4055c2a10131029e0e182a1014d02a63e887a100661ff2053c047042600ec01081c304fe066443b841310ba0ec43b340a3885214cc0b240a18d6a1acc1bf8678810700ec041808f820e1dda041c09f008e084c01d802100a2020c11d808f04fe075c39f84a90431023e0898083808e084c01d802100fa027c047808310ba09b404c8093812602563dc80a30f8d024e05680a70f61020e04f808f0f0602b4398404b84d209b41924047838600ec11a850107c2095201ec1c30076084411a80fb02da21d40b7403b8156032c04a803d0106011c136826b04e209a405480a10076008402881c3030e14e4059819700460444179817d0afa2144049804b064a086414584a908c60fb441882ad01c502ce0548023015600840548095007a070c0238269030e0f842248093010601442078219014200ec025c07d017a0f34148403d8386012c01e409381f6024a041c4b1008e070c083808300960084054801f01260254050834501760a2c17d801f0e8a02cc0f386630ea2031c39440b383a61a7a023c0470156012c054885d012a028401d8021016608cc00f8093017902ce02380ab0152217404a80a100760084103807d0179011e05480b300760284055817d02fe0f4402341178d32079c35b40478386065c1f280510b660224025807d1022069c02388b3058e15540938550817b007c05e40e38e821c340e9822f04ce1e4a05ec0e30e9d02ce05980ab009602a4050803b00a2011c05e8117023200342a88565028a0fe409b8519025215aa05ec0b30152217405080cb007600840288013017a08440ab86850ce60fe40dd88a30285055e0ab814903160fdc353415782ba19d20a2c5550aa205242b240b38156064c06581c3030e02cc20f80c907260e7421a8263045d02ce01080a1015202ca05ec2630e121402059c69d02ba05f434540ab838606642098195010608a40ed40a9812a040402680bf017a0a34013409580420254025804d04fe03ec00f8092812b070c04181c30332104c1f081950042061c11480fb02020252050c03b0042070c0c3809f0142055c0eb80ab032a066412b827501520f842098229012b051404a40ab82ae027c010804b04fe02cc04d80fb04da02aa0ebc09f0045055e04f802300760284127810702ae01f41274157813e023c15840a1813e032c0108157071e0f441038023012a075c13a807d07a2027c011802102ae032c1c78207012a0f340504275838609d204ac27f012a117c0ca42638222047206fc26b04f20c0a055c1c30106027c01081c3030e012c42e80ab01bd075e39f807d0561062e09385188293049c01681bb07f2228a065c1c30196062a071c72701c61d0a065c03b004201440c383e1081e104c13182a3009a008c0a482e50195037e13f809b01f6037c04940cb8196075c40983cd0ee5098e13182a390820652131c41300a2102420783e502fe00ec010804d016602ec1d58219020e12c440881a70546093c1e3839f04c60db2151c0cb1026075e0eb824b05071a5c0f386aa85030c5445441498292006213ac08f020e020a12ac07d0331093e14187428483091412e8560831721040cb412d90d600b2071c1d3018e198a01dc36f019200ea06fc2750891032e35181e70d29024e10982e680770dbc0108051038600ec20981990aa6008c06582d101be081c13f825501260eb403e873f0f1a15b40e184130332012c13282450481024e028803b0826154c06582d101be095409680e3012600840be824f10c20bcc0c5425584321f0c1f582df112e0c0a0c5c4671052062c36b83790d86079437e40e38826070c0cc836f00fa0d2440881a705c5037e01d841306de0f3c433803b0826154c06580510952086424f82330456024c01181c30332012c0be824f0042007c07188610e7e037c280842505460aba065c0cb0075063e1848344822b0eb41aa40cb8962041c4088215040e070c20981990096154c049836f00a221041a2834305b60994122829d04820ca4138828104aa0c241d6811480770084049817d025a093c065836f00a2061c0c7845f05ba01340c9811d0982008c005811105e60c4418d81070962081c01d884086370c6c24283270d360c8c3c64327890a0dbc22081e50cf61a2435381bb06f20fe421686bb0a3a0d5c29a83b304150c8e119822f09520864055431b8de2057436e43118dc2057437d42f3884208542804257838606641f08187040e08bc088825685bb070c0cc83e101260bbc08885010452020a096c17d025904de1088423026e1402096c0cb012600840e1812d0826066402582dd0bd217ac43c42e781c6037a172c213045209fc39f42e38a560f141aa42dd85c205740f2868a854304042b1424f829e024a065c093029e032a08ac17d042a08ac17141138386020a065c34d0126117c16882a1022a0dbc02881c3030e0474260800b0196020c0c984b110220854103803b82fa12c44088345068609940d582dd00760a741d1832907a6044c19940cb8126) (q (ReplayFast.packedGroup 6 0xb8620382b885bf10141c6835485bb03a4014879a85b7015415e42d7881a091c15e42d384660d0a168c3190989004600888128523092412282908073169430980390c910b2e09d82b6858f0b1c165863d08fe18e2165c4850916197a163c6570cb6120431a409984e6026215bc2450cb10abe1248245077a20ca156c38f071a095a154c86d0bd50a9e153865f091218e2153c48f090618f2149c2930cae124431c40a1881a0282151c65b0906195a150c21d0c06180423f848b0c0a1b8c2fc4299872200ba149c48d091e18d2148c3bb06cd0a3e1d6821d0262121c145828f0b42048c04183da8247071c00581d30242048a147c249048a0dac0d0c1a109b904c612482450ca604c42d3428b849209142ff81310b2d0a0e12482450c8204c42cf4281862e0b2a13fc421088610da13ac60106e217f2138c14b109e020a0f2c64906e6184a042c1e5010a18320f2c37304e10046008826b004e1d7a0e6c6110c2611fc30a419b833616b2008c273079a0f140f2817b029e216c42881cd00221dca0f2c275075a0f341e2821d04fa0794116827f0492091c14185ef0c0607ac24385d30502197a141c249048e07d40f8847f0b8a175c302828188262192133c2670b4909fe32b81f10c010796139817d10b621443b9875703ca004213ec2490016226c13bc40506b109d642d875700160bba138c3710c2109be00584db039e046a131c15d0b79097e1318650802309143b6877500221c8a0e6c1cd007709ac01382450075073612287df04be1f72008c0110742057c1af81cc83cb091442d876d0ede097c0f242678b2e12342d142638c9e12342ff42578be61844246861284ab09e400480f50fa5093e03e80588487173424485d4846709e4139880f065108be0f185d6845b077c0f38602843b1cf43c642198db60162106c55d0bae07a430141a3834614b20f2c3510f0d078614982a68197129406541cd8532090a05fc1cd017d076e22184030926118a0ebc1c702fe22120e9c4a9037e070e0be877c833f1114234419b8b7e12342de4173892a05ca0c8c803003e1eb2034c06900ce0ca2039c1b308020e040c880a309b2066c2598072832f0fe4217419587ea122c2164179842205e411e4193896a062e0fe822682e30404397416f82520dec09f416580be22aa03ac5b70a4e01d20abc1bf046d051e1c78264828b0ed440540bf825e02fa0a1c103066904de11a872f111104d620682b8822f114c22c84368093083c4264037806e0b5c15a84f909d613bc26384bd10960122089c12b076a0d8207ec3f7113d038e04b82b080c301841a1833f01ce0ba415b40d7841e12ac11c40cd87f20a0427d842c8197072c21940c787f20aa41ef40bf843a0e9205ec11d011102ce203853e8157102406640a787ee10ba051c40107ba04fa050c2f70571026607f80b8812b0dd43f3408586ee1912037c31d044201bc23c83ed05a500ae00f802b047901fe225843680a3144c1ad404d842205f411e404783760e0c217402b84260844015403d8a3e10ba01dc25b0ee500be135827b076100860e1803b005e069c11a802100fa051c0ca4021838600ec01781a7046a029c0e1803b005e069c11a80a3038600ec01781a7046a04040838051043200f407d8021008e01fc04286f305da0132042c09900790136026808500fa025204cc03b05e21ffa03fc1e5007901363e380990eca09b442e4047807a0084028804703ca1bb2023c1c3007600bc0d38235020e014401e8021008e07a43724047807a0084028804703d21baa023c03d038600ec01781a7046e08d40108051008e01341bf837903d201440e185dd0bb61b9c3748413026a0662026c3f508fa03ec0cf851d0a6a07a4365849f0dde0c4c1068276808f07a4367403d838600ec01781a7046e11f411a810101f6041c0108051014202ac023803d0d2e199435286a90cee0fd40cf851d0a6a03f424f86ac807b070c01d802f034e08d40808107008e02ac050823701f6008424f844d009a11f401e86630d421a6434e820d00fd00f6226804d01ce10fc05986690d6a1ae433c82050376067c28e85250a6a133420c888f076600f420e817103821a1a059c2eb016619b43638313067603f2059c2eb087e113402684290a3e14242284047815602840e1803b005e069c11a810101f6041c11b802100a212a434f86ab009a127c02340ab838600ec01781a7046a028e204825481430dbc06480b3038600ec01781a7046a040407d810700a2028c09b802b0142029e03e88768143028410c80a7015619cc34086610cee0bac01487a88167070c01d802f034e08d42098254801b157c2b0800c81570dfc35f86890cd61a9c17580290f39029e35486c501560bac3ce40a3814609bc35e40a3814619ec1b8867c81470de41bf86ba810709cc45a402f805e12a401d802f010621da047c107095608ea041c07d047501fe18984290146147434f853504ed011e36480b30d6e028c362403d861a01fc156402f814e00bc0238083007a00ec010808f00a20a0c05e8219022e02fc1758764817f057434f40a3890a028a05ec68303ce1a32026c3f907fa1b12023c1010a9900be17081e1005e076414784a908cd00be0418047042606ac01e82f30076013411d8101020e014401786a50d561ab42408806805f08ec0808107017a1b6c01786c50d92) (ReplayFast.packedGroup 6 0x122c01c85f900361814081833b0db2020a024c21d009a122c073801b0072012430285f90176086c22384c50a5e0b440b1830d062e0eec2bf819b0bee097c1048063025601dc2a081030676148a03bc417037a01dc25f8863058612da05dc039009208b42eb4099837a01da041c0390419012610e804d091609e413980090226012404182c70ad203dc2c380b9013a21cc2f085b5005202ea041c417003603fc08281070a9e15d42ad853b040a02640418185037a017c1d983bb0aaa15ac092c02902c1012600d82790012049407f8105012e01242ba4125843a21b41634113843a01342458113027a04940fb85cc824b03fc092413d841e055a092c09f001209e404b850e8227006c0f485f1042a055c0fb85c28133041c2ef4083842a026408383bf02ea04bc00a4069810e00a438e404d803600e4300865b042a01340df82370072180400d865b02fa0aa42de4049842a197200dc01b00d2012410e847f009b07d42e84049803600e410e806908fe180423682c7037e020c0268049043a11fc053c2630bd5020e10e847f04f2002407f8105012e15bc0f4850f0bd501a610e801b08da0b1c01c827904d600243018083014e01a408980ff020a217404b83090ae6015c1584113843a006c23682c70072180c04181bf009a16fc0898369041e05742f74113843a006c23682c7014e09e4135818e80d309e41398107004201a41a140a78106029c089876b002d01fe13d82790356083c03f4113810622dc053c2470835020e00d86570072180c10e846d049209142e981b501060e2c328812506de0e441cd8649039a029c28e84c30226052c2df4125843a006c2368249048a020c1c586510cae1dac0924083856e169400d86570ba60fec0da821d08da0dbc0418649027a0e243288347113a132c279834e827b1694324836f0cae06d40e6839f014e0abc29285bf099a0702041c0830c4a006c01c8603043a11b4163827b048e09cc0048245070a0e3c2088651039a0af415c82f900aa072408382ab009a18ac2df83c10279020e00d8657002209241228083071605940a3801882cb0924122838b0b4a002c324811f04960dfc30983890fcd020e00882450ca2020c0b286490496184c1cd826482cb006c32b821d08da09140a38391024b07341bb8165002d020e32885d3043a006c23682450b4a020c0a381cd0036195c1fd80470a4a13340da816e810719442d2865706f2174c1fd81b50c92228c44e401b824a15f40e7801b0c9204940e580110c26092c06e86248037073c09281cb08da087413d8273048a1204041862f05ee183400d8107103e013440783870b720f043148641027b0ed4128881880370bdc26983990035020e092857d043a120409281cb027a063404180dd0c35020e09281cb08da002c12280950362041c40f804d0b9e203c3d38387010616c430b861f076a09443f041b18b9e006a0c6c60b012a181a09ec1250396004412584d306de0e1c1cc860f0b321b6c2e381b102520044125813d0a22044c0e185ae824b11b401c8011043a0a9c04a85f501b7073c17b85fd00df092c2f9403980220874111803908da120c15382a305ee02540e786130c4a092c3244039844608740f8865f0072195c037864901b60dbc1b8829104bd036e0f8865f043a00e41118657036e01bc32483f701b60b04261851d085d036e0f8865f043a00e414982230cae06dc0378649031a095c179862b07ee105c371852f0b1e17bc0ff818500c6049406d88a4824b08741248245024a065c1b6826704be0e6c09583db02f6066a0c6c657043a091c122837d014e147429484c310c60b04371858f0a5e17bc0c682810c55063620b8063115608741248245024a0db412f812b04a2066c162830d03190b061d983bf0776066c12f812b06c1029e1be80a680df0874111803903e2197c1498657036e0b04037801885b70e1414841978252049c12f82af033501be10e8249048a0e2c12f806f02560bb40cd406f8cae087412b8249048a0e2c12f839100de0ddc0b2c245101e0592037c657043a095c12482450716097c1bb8391082e152416d8625032e14a4037816589ee18aa037c245062e01bc262858f02ca17ba16dc249048e104443282e4858309140a34039839e00e204ac247001202cc20380dd05c2071416d403983e2197c32480110492091c01c83970c26092c312840710ca0d442f7403983e2197c1b2865109b600e430982c10c92002c2d2811f012900e626d86490022002c12c824b0c4a101c16c811f00710d961c3829086c70e5c1e1435183ba1b6c2e94199880e0714029819884fb1854326824b0c4d073e0e7838d04f90b8612382f905c10d362dc824b0b610d2e2c5824b0b050d2612482450c1e0e2c2cc4159824a0874124824506da097c09581290336099c10f8158868b08841db4341882a0afa153c2a70c0a180c24085f886370c6c28a433b84f2002404d82d1012d0a8e151848d090e197a19bc42108860cd603584368667103412382b8865f07b42e8432988861f0c09042a982ba0aa2193c2490b110b7e12482de8647087417e840f10de0c6a18ec1eb0b990c6e18d863d090e18d218dc4910912196a188c59d0912169a09ec4d102790bee1c8823e85ef09141cb826485e7091c122828085db087c1df815885cb08b42f742e384e602e442883bf0dc5)))) (q (q (ReplayFast.packedGroup 6 0xc1c071409584d605c442e4073876a082a009c02b00ee04ec1228013095e12c424f865b0c7a04c413280ab0c29004e039802b00ee0924122838b027600b404a80e70132126c24e807f0026025c14586010be60ddc054409781e618c431a80970c150266073813b0c0a04c407980ef015218f42a584ad0cb60ddc0098614812b01cc03b8245027602540988265005a091430a8017101e097431682510fe1025603b824504ca05dc015849d093601dc1248245071600b4015847d012a026432785ff0b7618c40db818b0c760652055c377054a206a04cc245012e18d4152825d0fe5025e12283770fed0256015847d0be616bc30881fd036e0fd411384e50a4210b2039c07700d600b41398851025e020c0398273017221441228615002e0aec05f408380ee1daa03fc07f01de03c42fc407f8a8203cc2a24077805a0a6413580270ecd00c631d8226805b00b40bf803907a200b40a78030807300e40158602803700ac00d865e806309ac016802702fe09143b5803100ee0bec1e7821d0022096c12b407784f609ac03b403184f609ac018807787621d7202ec05d0a32017c2c6405d8a3218d42a3858d01d606e2028c5190cb500b615b802d07a200aa018c24904ed00b612482450b4a0144324805d005a1f9c1ba865106ce0f24018402d805a195c1cb801880bb014401686570016047c0e2840900ba0f4421a405d805a195c00580510192047a028c02d0cae0924202805100ba0d541e7826e80bb01440168657072620fa028c02d0cae1014124835907260062016c02d00ee002c1e783d1064e046c11f402d8072180c0be80390c06006c32f8215084201dc2d281bb082e092400585bf0062049c29784770bde0f8c0c2820300a20b6c32181390ca214041bc805d099200b203bc5a50c9201dc2df812701f901de2d2807702520abc32840778c9216941bf807708fa04b40ea4077807205f43014073843e07ca038c21500fd01be24e82e2808f0fe4023406389560a5a024c4030195010e10a87aa80571134015403d85120932018c02b0072180c0bf83c7056d00be02185e0805700f40248063039200c4122873d0056051c017856680c700c4030c2450eb100c601e8049003609e412382730012091400c81c702fe075c0bc81a3047a084c1078591006202741678070809b05f411d404382ba16d201ec01b0072004412482470c0a00f42e2804d039e17f4021824b0bea101c432822e808700e402680610bf201cc2a0803d04f209ac2f98363060203c40214061809a00e402dc0950bea036c008404d843a00e40248601091617e41a18039043a180424585f9007a17140da8183003618141868317063217dc2bf822f00c600e43008417043a006c3028249048e111c432852f02c60ecc1dd819b04be082409584df033a142c27e889508e217f420885f4807b006c01c8605043a092412386db0c020fd424585f9007a0134432820c809b00e402486db0c020fd410e848b0bf200f413c826b082a063a01ec039043a006c302824500b617d4026825705e617dc01e83e308260d142fe857f00c6099401c8601043a006c302836f0736099c0dd842f1086147418684c3058211d201ec60104ae0bcc2fb8417030e10841248247086e219421d85d7030a1dac1b782ad07360e242fe826704be0d1c0dd80c70079013601c805b0bea00441248259049601342fe841306b2046400c405b848e014c17c8340809b00e4300821d0022092c2fe839104ce011c29284cd043a0e441338197007218040dd836f027d012601c827904d6039c024804d00b617e40398061060e1b6c02140618072013402481cf0bfa004403084db03320e5c03785f480c300e4024804d00b617e403980e70b8a01840214073839e17f400881d1016617d412585f3072e10e2021c5c50012150403985f500b20bac02187ba80e7073c2fe8247080e0d8c15f82d90be600fc039859680c300e4026801b0c0a02c436c822e80b7006c01c804d0c0a012404a82f30bea17dc1fe805b0206150403b833d0db617140d9804300c101de08180950012086404a85f50206150410e86db0b8a010c22787ba80b7013401c8049012a17d413c826b0012157418482f10db6171402d885d008a1cca026c049003609e4135804d012a041418481050012041c02b826b10ba09e407f8097056202ac2ba85570db2078c2ad404d8092006c02681a5042a083c03f85f10812078c2ea404d809a01240e58236809b01240e5801b04f209ac0058009039e05fc39e80bd009a01dc07b808310da027406e80590602030a041c1f50ba901de05d886d03f215d2026c22901f6040413c800901c9012610e804d0916012403b8083045209e40048099020a039604b835d017707e40f3855a81330b1c43681e70bc1020e07f80f703f215a203bc049043a01342458417003600e412486050bf2020c2a081bd00ee175c0c28099054203e41108319068a0ecc1df83bb078e0f140b4833b01ca0f8c0cd825f06aa0174101812b0bfa137c2858894813300e4026821d091617e4041854100ee175c0c281bd0036181420b80e70afe017c10280bb02b2081402f8185037a105c0ce84b3013102ee1d983bf0776066c092825e80ef006c01c8605043a039c22384c50a5e0b440b1830d062e0eec2bf819b0bee097c02f8209025601da041c21d009a) (q (ReplayFast.packedGroup 6 0x11a42eb83e90eba0474090815d03b216b40868155025e034c0b6405d8026002c205840f08b204843ae40558036004c005847d005a0c6c221846508c204843aa404f863a124401fc1eb0ba100b600988530026100c23e804f002900ae00d8013005a00ac23e806b04fe0c6c3e7885700fd00ae10e802b0026128402f8748805700b401f821d00561d2201fc42700a900ae0098021003601fc01c81d908fa017407985f50b8a0fe4062803f00550176009801b00fe07642fc85cd01d2161c04881dd0bc100b6010801b00260fcc2058403081e1f3c02f805d08fa031401f806101e600b2030c02b0b89017e00d860101e618d202ec21d0f9e017419c87fe80bb006c11285f88043006c010807f021e1d2202cc3f706e210aa027c01b0026087402788570025015600d8013009f0cdc18d4049883e108418d4021804200240098279011900be2fb830f0c090086009802100fa0ccc15881510ac9008600d873f0aba15a407987ce803700bc009801b011e018400b401b809201541078213005e09ac010885d0036004c1238109009e103406a4055804201240d281ab005e09ac42e80130476045c3b3404f801209e404d85650b0617740438738809300bc0098049095601c44448236809300bc09b802f0036004c024861b009e189c02a84a9046d015611881cb043a1214310404f8042012406f801b0aca00bc009849909ae08dc28d80d100aa024a024c049009e1c8202ac00909c5013e00980210012091403e8055002a16cc0a9826480930b5c009402f802612a4009806b0092103413f817d031200bc2e0815d0be100be0178013043a12142b8801302fa0624053402f802605f40c4804f005d015e0098053848e0282027c013048e0284024c01302fa062400d85dd02ba16c2020c33300250086009824700120084027806b00920bf4031804110b601741b48811026a0162024c04f00d6012401080130036186c17f803908ce216c02e805e809f0124009801b048e12ac029861a809300840098049095208ea024c0570026008439e806b00920174027805f911208e202ec27b04f209ac124800504e606ac107821308ae0302024c0490026006c02f805d0456085423382ff0c4d017e027888880bb012401080130036091c11c849900a6189a024c013048e014c009801b00ae012410e40578952004a027c0210026006c01c804f0952189c195827904e600241038811064a160c10780eb0626027427385dc809f12644504039809e103401c4053881a0bfc15c4021802612a410e80f70202041400d802107e6103420584030c36150c30e8621090a189c445884f0b62166c093837f00b9008600984a9043a01ac082801b04fe008401c861b0c4e012624285710c4100e612382ff057d0086035801304fe12a413980f701720404082801b048e002405b8467075a1d8413c8273064a002c02985b303a6186c2c18627023a16c4189817f0071006e00d813b0092004c010804d83b20052010c013009221dc159800900ae01e401040498e7a006c09d800b02361d6a021c3ad06b50106009810505fa018c42d80c48037010403b847d0022004c1358249048a0e2c0bf88530036193c0248043009a196c322824b0c220e6c01381230b7a0ed43b4401b80820924122838b00ee11f4138801300ee010402f817f08fa0acc00d804d87220eb41ea401b80d6004c13f817f038e11f40058009048a08dc11d804d03520484010886900ae02dc23387210736006c147405f80260acc005840b081e213c090804d801209e40bf847d038e08dc109820f013a068411d801102b622dc1cd810700fa040413e80df090a024c2b44049849209141c582708083004c12482470082169c2108443008601ac1dd804907e21684261840b0806103c28e859f0b4616541b885b680930ecc22184210492091c035888b07760fc42c985a10816100c095859f112a168a020c2450cb201dc23e80130092167404185a308da0acc004836f009a039c08380ff020a14f402b85770aa206f4020805f10ee01d42ca404d8026002402680150392050c06b82d30426019c173404d84e6013442840838022073c17b80830b3d012623e8011090a168c0e780490b3e0e5c041c24b0b3101de00984a9043900b631786350b9a0fdc015401b8ff220041af8804802700b400980190036200c12283cb04c900e6014879e8037004c00a802d0072072400d40738bea03b42b2401b8bda006a038c1071089004e04180130c260924122838b0ca201dc03882510c56203c00b40718c26091440b81e506ee0e5432b403b8bf216d416e8586805706d426a84ba802701dc1228265005a09ac00980270e09004e03b8013005a00ac01d806b049209141c5813b069201cc00b80bf00e101ce236827b04e60f040a285ae80e311b412382330b0220c43048315101100ae015807700e207c42f940718616091412e8245060a2032015c083005a005c03582730056084404a888301721c1405f402b810600b403b801308da071c00b8249048a0e2c09d827b04e60f041eb8099108e216c3af825d005612c4257843d08fa01ac1a486110b5e04ac1da80730a6e143444a860d012e0d4c0384099805a01dc04181c7002e00ac25881a7012a025c3af4085810a0a0c307837d0c9d025e0168017012a09e41358009046a05c407d87210482) (ReplayFast.packedGroup 6 0x3c005402b853a0b22014c0ad056a003c01e402190b61dc200dc3c50033216c3b1401780ca1e0a009c0af00450046067885b0f29003642d87ca8017029401b4005800a087c0994009829a1ef2002c0050012004c17b84a3002d0026015802f0042004410e801b005a002413e8487007e1882004c02b003600841358013000a006417e885d0016002424b888b00de0cec36c80290b0216bc00680690bb100a6002806f0026222c24b802b00420044014802d8056006c0168012803300ac00d80210022004c00c8621007e00b62058043107e00b200cc02b003600bc0108011043a121c00c827d0076189a00cc02f036e00ac00d806b004200140098443092e222c037827f110e118400c836f067e0c3401c802b00420044014c245069600c401485aa806300ac010834d0021006600c813b006200ac00d80210026110c230806b04fe00144438497010a0cfc015802f036e0c3401a80398c0e18242828580806b0084008824504b90066015801b003100c60098249048a0eec1988172803700140108013048a099445b814307120e6c1b7802f043a00d400d8039081e00c41ff8041090e07bc2b740418b4e194c0948050807300140108013048a099445b814307120e6c0a3802f043a011c243864d0b4e00e4329401b8082006c0224047865e15ba022c01300d609fc2078005092e00841228265116e050c017854f03da15ea020c01300d609fc207888b000a00841228265116e050c01785a903da155200dc02f002609140028265073601ac13f840f0712002c445813900de108401088b70286006c16e84ff0436038201ac0050042004c1228265116e050c1c4839b06de00bc10e801b0c42166c30f8073036e121c09486270282125c44584cf0b0616c425c8029006900ee0358013081609fc01081cf007500fe308824b0c8900ee30a8013081600b41c2839100d609fc32d85a70ca60fe40948898806300bc010821d0026092401884870c8a0eb4129403180d6004c13f8031071e1932018c06b002609fc016864c805f001400d8013006210342fa80210022102c2fe824b0be6016c300840f0b8a06d4017824504ca0e6c1c488b70b2e17fc0a181290aba01140514031800a00c400d802100b6180401d838f0bfa0e242ff839b0b2e00e609480fc806300ec00d8021000a004400985f30062165c1c880388063006c01d85f3007e17fc010800500b6180400981bb02de13442948047006100fe00d8021000a00440098385007300e42fe403b8ed6006c01685fd0042004400280130be600e6125803180a617d2017c01b0042001402d801304920dbc017840b022900be1b7860104ea17f41bf828a805b004c12481148057015c00240218026129c002c01b0056001410e80130042115422d85f904f20924123827300d612541f88425063e00bc38b4005803600ac009847d00d600b418d8601088609fc44587c3081a16b42fe85f5000a165c1bf8148800b00ac00d847d0022004c035802d063609fc20685f50492110c3e185fd049617cc20785c50c02222c2d68005048a0e2c1cd85ff04ea04ac2db851d098622541d983d2800b008400d801304f609ac124800504e6117410e804900d6115a015c0210036004c13c826b0492091c015847d009201ac0188303081a09fc1f8831b088a1b6c0704031800a092413d8021003600ac024827304d6004c035845708fa002c018803906460ca418d40398026002c42982df023e076445b84da80630014124827b0042006c015804904e609ac009806b08ae11f4018804f03b607ac121403181120c8a015c21d00560084009845d0e3500ae009802108aa116c19a402184d6009c0108013005600c4201803b0072087201dc13b0036004c18d888b030100c6015806b0042004c13f80390062006c10e8431063500e61e882ca805701ac010801b00260914015827f0072165c188821d07a2196201cc06b002609fc00d8853063608741e7814f0eb900ae010801b0026092400582450816100c207802b0b2e0e2c09085ff04ea1f9c1e88031879a119a015c013081e100c1f9802b004203cc0f585d10b2a12440db842d02f614a40c985a88057006c00985f9005600c403f80ed0ad202440ec85e10b9a006c0ee85f88063006c2fc831d00d6008400d8013081e09fc01883cf079a087426d831a8063004c207801b0bf20084233806b04fe18f41008249048a11f41e483d109420d541b386350c5e00c4318402b8036004c13980b9005600e410b803a8073004c00d85f9021604340ec831c8057002413c809d00561cfc06085688057178400d85f90026042c08681d903ba1732010c055043a00ac010801304920914250849500ba01041c580590072013401f80e7036e089c2728521066612ec21683f90b9100e600d801304f2091c1398091021a0c9401c883103d617442ea85c90af6017c2e5405981ce006c00981d9035e043408c8091009a077c2f585e50bce00c60db803100b1013610081fb0be101060098021009a0154005811b043a004c02084590eb9017e0db80cc80830154020805f043a004c1228061033e0f2c32c4061804200ac12a801480bf00ac004824e80870924021405d80aa0874009824900ba017c1d6835507220e3c00c405f80d6015410e801300be1c1408b405f80aa087402e801b00560084009800b033e))) (q (ReplayFast.packedGroup 3 0x13fc11480d9030200142764011879e0002007c009000200640a782cc801b000400d878a801700840004009853e000600080330321000600c87e90f121f544208259016a004c013828d0046027c409828500120054007801d001600443d980010f7d002e005802905aa003200ec7d50f1200944104015804e09a4011814f003a004c05a84e9002a040c319401584da20e400a807b0206040407a818100960c840368004805706b401583570a56047201ac11105de141c456400f801e2092017c3a102be00ba018c2870529006600c8802805f0a6c1dc81e0805b0bd43984001865a0b5401e80010115003e19688208017) (q (ReplayFast.packedGroup 2 0x216c39240038002216c006803300320024000885b0006002c3a5800110b60f34130814f05d20f3c0b58017005a00c2001c0190002216c007800b0f06000c000800910b600440b38261050a1e340178784800700240a781670002006c14e85fb0056216c3a584e90002053c0358559010220ec01a80070006) (ReplayFast.packedGroup 0 0x1885b00022072001c77b0003006400f80030002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14438 : (runProg 6 (evenMask 217) (s14438,get4 s14438 0) p14438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h30 h44 h66 h67 h68 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u30 (R u22 (R u21 Z1097 21) 22) 30)
  have u18 := (R u30 (R u22 (R u21 Z1100 21) 22) 30)
  have u6 := (R u30 (R u22 (R u21 Z1103 21) 22) 30)
  have u54 := (R u30 (R u22 (R u21 Z1104 21) 22) 30)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s14438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7669 u24 24) u44 44) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z1560 27),(R u57 Z2955 57),Z4544⟩,⟨(R u68 Z608 68),(R u101 Z1903 101),Z3267,Z5086⟩,⟨Z815,Z2376,Z3746,Z5799⟩,⟨(R (R Z1248 u72 72) u86 86),Z2663,Z4216,(R (R Z7015 u6 6) u104 104)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z7820 u44 44) u54 54) u108 108),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u91 Z1598 91),(R u121 (R u91 Z3038 91) 121),Z4612⟩,⟨(R u30 Z674 30),(R u101 Z1999 101),(R u120 Z3301 120),Z5137⟩,⟨(R (R Z934 u66 66) u86 86),Z2430,Z3860,(R (R Z6889 u6 6) u24 24)⟩,⟨(R u91 Z1380 91),(R u37 (R u21 Z2716 21) 37),Z4296,(R Z7114 u24 24)⟩⟩,⟨⟨Z472,(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z4676⟩,⟨(R Z721 u94 94),(R (R Z2169 u98 98) u108 108),Z3433,Z5184⟩,⟨(R (R Z1014 u4 4) u24 24),(R (R Z2483 u104 104) u108 108),Z4080,(R Z6927 u6 6)⟩,⟨(R u91 Z1422 91),Z2858,Z4420,(R (R Z7300 u44 44) u108 108)⟩⟩,⟨⟨(R u27 Z522 27),Z1830,Z3205,Z5057⟩,⟨Z773,(R u101 Z2311 101),Z3578,Z5576⟩,⟨(R Z1173 u24 24),Z2616,Z4152,(R (R (R Z6974 u6 6) u24 24) u104 104)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R u121 Z2930 121),Z4488,(R Z7537 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7678 u24 24),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1570 27),(R u121 Z2976 121),Z4560⟩,⟨Z634,(R u37 Z1910 37),Z3274,Z5109⟩,⟨(R Z825 u72 72),Z2380,Z3776,(R (R (R Z6076 u6 6) u44 44) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u120 Z2679 120),Z4230,(R (R (R (R Z7019 u6 6) u44 44) u54 54) u108 108)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R (R Z7831 u44 44) u54 54) u108 108),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1640,(R Z3073 u44 44),Z4628⟩,⟨Z684,(R u57 Z2067 57),(R u120 Z3305 120),Z5162⟩,⟨(R u27 Z945 27),Z2434,Z3864,(R (R Z6898 u6 6) u54 54)⟩,⟨(R u91 Z1388 91),(R u120 Z2780 120),Z4372,(R (R Z7152 u44 44) u108 108)⟩⟩,⟨⟨Z484,(R u101 (R u65 Z1704 65) 101),(R u121 Z3149 121),Z4688⟩,⟨Z728,Z2214,Z3508,Z5192⟩,⟨(R u68 Z1021 68),(R u121 Z2516 121),Z4116,(R (R Z6934 u6 6) u24 24)⟩,⟨(R u91 Z1426 91),(R u120 Z2894 120),Z4436,(R (R Z7378 u44 44) u108 108)⟩⟩,⟨⟨(R u91 Z548 91),(R u101 Z1889 101),(R Z3209 u94 94),Z5066⟩,⟨(R u8 Z785 8),Z2329,Z3620,Z5675⟩,⟨Z1184,Z2642,Z4164,(R (R Z6980 u6 6) u24 24)⟩,⟨(R u30 Z1510 30),(R u121 Z2935 121),Z4502,(R (R (R (R Z7549 u18 18) u44 44) u54 54) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1584 91),(R u121 Z2980 121),Z4580⟩,⟨Z647,(R (R Z1957 u98 98) u104 104),Z3283,Z5116⟩,⟨(R u65 Z859 65),Z2389,Z3792,(R (R Z6392 u18 18) u54 54)⟩,⟨(R Z1331 u18 18),(R u120 Z2686 120),Z4252,(R (R Z7028 u6 6) u54 54)⟩⟩,⟨⟨(R Z350 u72 72),Z1651,(R Z3099 u108 108),Z4656⟩,⟨Z701,Z2112,(R u120 Z3310 120),Z5171⟩,⟨(R u91 Z971 91),Z2443,Z3875,(R (R (R Z6910 u6 6) u44 44) u108 108)⟩,⟨(R u27 Z1396 27),(R Z2804 u86 86),Z4388,(R Z7176 u24 24)⟩⟩,⟨⟨Z501,Z1773,(R Z3179 u54 54),Z4704⟩,⟨Z754,(R Z2221 u108 108),Z3515,Z5357⟩,⟨(R u68 Z1029 68),Z2580,Z4128,(R (R Z6943 u6 6) u54 54)⟩,⟨(R u91 Z1430 91),(R u120 Z2903 120),Z4460,(R Z7430 u24 24)⟩⟩,⟨⟨Z565,(R u101 Z1893 101),Z3233,Z5072⟩,⟨(R u8 Z795 8),Z2348,Z3649,Z5687⟩,⟨(R Z1197 u85 85),Z2649,Z4182,(R (R (R (R Z6994 u6 6) u44 44) u98 98) u108 108)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R u121 Z2945 121),Z4512,(R (R Z7643 u24 24) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R Z7780 u44 44) u108 108),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,(R u91 Z1591 91),(R u57 (R u27 Z3012 27) 57),Z4594⟩,⟨Z668,(R u37 Z1970 37),Z3294,Z5131⟩,⟨Z924,Z2418,Z3830,(R (R (R Z6642 u44 44) u54 54) u108 108)⟩,⟨(R Z1356 u94 94),(R u120 Z2691 120),Z4276,(R (R Z7061 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1655 u94 94),(R Z3103 u108 108),Z4668⟩,⟨Z712,(R (R Z2164 u98 98) u108 108),Z3397,Z5177⟩,⟨(R Z985 u67 67),Z2451,Z3947,(R (R Z6920 u6 6) u24 24)⟩,⟨(R u27 Z1402 27),(R Z2830 u56 56),Z4400,(R Z7232 u24 24)⟩⟩,⟨⟨(R Z509 u66 66),Z1818,Z3195,Z4726⟩,⟨Z760,(R u37 Z2291 37),Z3569,Z5415⟩,⟨(R u68 Z1035 68),(R Z2591 u98 98),Z4142,(R (R (R Z6951 u6 6) u18 18) u104 104)⟩,⟨(R Z1496 u94 94),(R u120 (R Z2909 u104 104) 120),Z4476,(R Z7480 u54 54)⟩⟩,⟨⟨(R u68 Z593 68),(R u101 Z1898 101),Z3260,Z5081⟩,⟨Z807,Z2368,Z3708,Z5696⟩,⟨Z1232,Z2656,Z4198,(R Z7005 u6 6)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R u57 Z2949 57),Z4528,(R (R (R Z7653 u24 24) u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z7670 u24 24) u44 44) u54 54) u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u27 Z1564 27),(R u121 Z2973 121),Z4548⟩,⟨(R Z614 u108 108),(R u101 Z1904 101),Z3268,Z5103⟩,⟨Z816,Z2377,Z3756,(R Z6044 u6 6)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2667,Z4220,(R (R (R Z7016 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),(R (R Z7822 u44 44) u108 108),(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,Z1606,(R u121 (R u91 Z3040 91) 121),Z4614⟩,⟨(R u30 Z677 30),(R u101 Z2000 101),Z3302,Z5155⟩,⟨(R (R Z935 u66 66) u86 86),Z2431,Z3861,(R (R Z6891 u6 6) u98 98)⟩,⟨(R u91 Z1381 91),(R u101 Z2734 101),Z4304,(R Z7116 u24 24)⟩⟩,⟨⟨Z475,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),Z4682⟩,⟨(R Z722 u94 94),(R Z2193 u44 44),Z3436,Z5185⟩,⟨(R (R (R Z1015 u4 4) u18 18) u24 24),(R (R Z2486 u104 104) u108 108),Z4088,(R Z6928 u6 6)⟩,⟨(R u91 Z1423 91),(R u120 Z2887 120),Z4424,Z7302⟩⟩,⟨⟨(R u27 Z531 27),(R u68 Z1854 68),(R Z3206 u94 94),Z5061⟩,⟨Z775,(R u101 Z2313 101),Z3579,Z5587⟩,⟨Z1180,Z2627,Z4154,(R (R (R (R Z6975 u6 6) u24 24) u44 44) u108 108)⟩,⟨(R u30 Z1507 30),(R u121 Z2931 121),Z4490,(R (R (R (R Z7539 u18 18) u44 44) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7683 u24 24),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1571 27),(R u121 Z2977 121),Z4564⟩,⟨(R Z640 u5 5),(R u101 Z1939 101),Z3276,Z5112⟩,⟨(R Z827 u72 72),Z2381,Z3784,(R Z6080 u6 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u120 Z2680 120),Z4232,(R (R (R Z7020 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),(R Z7837 u54 54),(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,Z1641,Z3074,Z4644⟩,⟨(R u30 Z687 30),(R u121 Z2093 121),Z3306,Z5163⟩,⟨(R u27 Z954 27),Z2435,Z3866,(R Z6900 u6 6)⟩,⟨(R u91 Z1389 91),(R u120 Z2781 120),Z4374,(R (R Z7153 u44 44) u108 108)⟩⟩,⟨⟨Z488,Z1726,Z3155,Z4690⟩,⟨Z733,(R Z2217 u108 108),Z3509,Z5249⟩,⟨(R u68 Z1025 68),(R u121 Z2529 121),Z4120,(R (R (R Z6939 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z1427 91),(R u120 Z2896 120),Z4440,(R Z7389 u54 54)⟩⟩,⟨⟨(R u91 Z550 91),(R u101 Z1890 101),(R Z3210 u94 94),Z5067⟩,⟨(R u8 Z786 8),Z2341,Z3632,Z5677⟩,⟨Z1193,Z2644,Z4172,(R (R Z6981 u6 6) u24 24)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R u121 Z2939 121),Z4504,(R (R (R Z7550 u18 18) u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R (R (R (R Z7751 u44 44) u54 54) u98 98) u108 108),(R u68 Z187 68),(R u68 Z187 68)⟩,(R u91 Z1585 91),(R u121 Z2981 121),Z4584⟩,⟨Z656,(R u37 Z1960 37),Z3291,Z5127⟩,⟨(R u65 Z866 65),Z2392,Z3818,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩,⟨Z1353,Z2687,Z4260,(R Z7030 u6 6)⟩⟩,⟨⟨(R u8 Z362 8),Z1652,Z3100,Z4662⟩,⟨Z704,Z2117,Z3337,Z5172⟩,⟨(R u91 Z973 91),Z2444,Z3880,(R Z6911 u6 6)⟩,⟨(R u27 Z1397 27),Z2806,Z4394,(R Z7185 u54 54)⟩⟩,⟨⟨Z504,Z1788,Z3186,Z4708⟩,⟨Z755,Z2222,Z3539,Z5361⟩,⟨(R u68 Z1031 68),Z2585,Z4134,(R Z6945 u6 6)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R u120 (R Z2906 u104 104) 120),Z4464,(R (R Z7469 u44 44) u108 108)⟩⟩,⟨⟨(R Z586 u4 4),(R u101 Z1894 101),Z3234,Z5074⟩,⟨(R u8 Z797 8),Z2351,Z3661,Z5691⟩,⟨(R Z1198 u85 85),Z2650,Z4184,(R (R Z6997 u6 6) u98 98)⟩,⟨(R u30 (R u22 Z1517 22) 30),Z2946,Z4516,(R (R (R Z7644 u24 24) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,(R u91 Z1592 91),(R u57 (R u27 Z3014 27) 57),Z4596⟩,⟨Z669,(R u37 Z1972 37),(R u120 Z3295 120),Z5132⟩,⟨(R (R Z930 u66 66) u86 86),Z2421,Z3835,(R (R (R Z6644 u44 44) u54 54) u108 108)⟩,⟨(R u27 Z1374 27),(R u120 Z2692 120),Z4280,(R (R Z7075 u44 44) u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1656 u94 94),Z3105,Z4670⟩,⟨Z715,(R (R Z2165 u98 98) u108 108),Z3412,Z5178⟩,⟨Z989,(R Z2458 u44 44),Z4052,(R (R Z6924 u6 6) u104 104)⟩,⟨(R u27 Z1403 27),(R u120 Z2837 120),Z4404,(R (R Z7272 u44 44) u108 108)⟩⟩,⟨⟨(R Z510 u66 66),Z1819,Z3196,Z4728⟩,⟨Z765,(R u101 Z2304 101),Z3572,Z5417⟩,⟨Z1037,(R Z2592 u98 98),Z4144,(R (R (R (R Z6952 u6 6) u18 18) u44 44) u108 108)⟩,⟨(R (R Z1498 u85 85) u94 94),(R u120 (R Z2910 u104 104) 120),Z4478,(R (R (R Z7509 u18 18) u24 24) u54 54)⟩⟩,⟨⟨(R u68 Z596 68),(R u101 Z1899 101),Z3262,Z5082⟩,⟨Z809,Z2369,Z3716,Z5697⟩,⟨(R u120 Z1234 120),Z2657,Z4204,(R (R (R (R Z7009 u6 6) u44 44) u104 104) u108 108)⟩,⟨(R u27 Z1554 27),(R u57 Z2950 57),Z4530,(R Z7656 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z7671 u24 24) u44 44) u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u27 Z1565 27),(R u121 Z2974 121),Z4552⟩,⟨Z618,(R u37 Z1906 37),Z3270,Z5106⟩,⟨Z819,Z2378,Z3758,(R (R Z6056 u6 6) u24 24)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u120 Z2674 120),Z4226,(R (R (R Z7017 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R (R Z7824 u44 44) u54 54) u108 108),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,(R u30 Z1622 30),(R u121 (R u91 Z3041 91) 121),Z4616⟩,⟨Z678,(R u8 Z2029 8),Z3303,Z5158⟩,⟨Z936,Z2432,Z3862,(R (R (R Z6894 u6 6) u44 44) u108 108)⟩,⟨(R u91 Z1383 91),(R u101 Z2738 101),Z4308,(R (R Z7138 u44 44) u108 108)⟩⟩,⟨⟨Z478,(R u101 (R u65 Z1698 65) 101),(R u121 Z3138 121),Z4684⟩,⟨(R Z723 u94 94),(R Z2195 u44 44),Z3437,Z5190⟩,⟨Z1016,(R (R Z2487 u104 104) u108 108),Z4096,(R (R Z6929 u6 6) u54 54)⟩,⟨(R u91 Z1424 91),(R u120 Z2889 120),Z4428,(R (R Z7317 u18 18) u54 54)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z3207 u94 94),Z5064⟩,⟨Z776,(R u101 Z2317 101),Z3616,Z5673⟩,⟨Z1181,Z2639,Z4156,(R (R Z6976 u6 6) u24 24)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R u121 Z2932 121),Z4492,(R (R (R Z7543 u18 18) u54 54) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z7733 u98 98) u104 104),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u27 Z1572 27),(R u121 Z2978 121),Z4568⟩,⟨(R Z643 u5 5),(R u101 Z1940 101),Z3277,Z5113⟩,⟨(R Z828 u72 72),Z2382,Z3787,(R Z6084 u6 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u120 Z2684 120),Z4244,(R (R (R Z7021 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),(R Z7843 u54 54),(R (R Z348 u67 67) u72 72),(R (R Z348 u67 67) u72 72)⟩,Z1642,(R Z3075 u44 44),Z4648⟩,⟨(R u30 Z690 30),(R u121 Z2102 121),(R u120 Z3307 120),Z5164⟩,⟨(R u91 Z964 91),Z2437,Z3868,(R Z6901 u6 6)⟩,⟨(R u91 Z1390 91),(R u120 Z2790 120),Z4380,(R (R (R Z7155 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z497,Z1734,Z3158,Z4692⟩,⟨Z739,(R Z2219 u108 108),Z3512,Z5334⟩,⟨Z1026,Z2541,Z4122,(R Z6940 u6 6)⟩,⟨(R u91 Z1428 91),(R u120 Z2898 120),Z4444,(R (R Z7408 u18 18) u54 54)⟩⟩,⟨⟨(R u91 Z554 91),(R u101 Z1891 101),Z3211,Z5070⟩,⟨(R u8 Z791 8),Z2342,Z3633,Z5678⟩,⟨(R Z1195 u85 85),Z2646,Z4178,(R (R Z6992 u6 6) u98 98)⟩,⟨(R u30 Z1512 30),(R u121 Z2940 121),Z4506,(R (R Z7554 u18 18) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,(R u91 Z1586 91),(R u121 Z2982 121),Z4588⟩,⟨Z665,(R u37 Z1961 37),(R u120 Z3292 120),Z5128⟩,⟨(R Z878 u85 85),Z2401,Z3823,(R (R (R Z6544 u44 44) u98 98) u108 108)⟩,⟨(R Z1354 u94 94),Z2688,Z4264,(R Z7050 u54 54)⟩⟩,⟨⟨(R (R u8 (R (R Z374 u4 4) u6 6) 8) u24 24),(R Z1653 u94 94),(R Z3101 u108 108),Z4664⟩,⟨Z708,Z2135,Z3339,Z5175⟩,⟨(R u91 Z977 91),Z2449,Z3881,(R Z6913 u6 6)⟩,⟨(R u27 Z1398 27),Z2824,Z4396,(R (R Z7212 u18 18) u54 54)⟩⟩,⟨⟨(R Z506 u66 66),Z1799,Z3187,Z4722⟩,⟨Z758,(R u37 Z2278 37),Z3564,Z5383⟩,⟨(R u68 Z1032 68),(R Z2588 u98 98),Z4136,(R (R (R Z6947 u6 6) u18 18) u24 24)⟩,⟨(R (R Z1494 u85 85) u94 94),(R u120 Z2907 120),Z4468,(R (R (R Z7471 u44 44) u54 54) u108 108)⟩⟩,⟨⟨(R Z588 u44 44),(R u101 Z1895 101),Z3258,Z5076⟩,⟨Z804,Z2354,Z3689,Z5693⟩,⟨Z1199,Z2651,Z4188,(R (R Z6999 u6 6) u98 98)⟩,⟨(R u30 (R u22 Z1518 22) 30),(R u57 Z2947 57),Z4520,(R (R (R (R Z7645 u24 24) u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u91 Z1596 91),(R u57 (R u27 Z3015 27) 57),Z4600⟩,⟨Z670,(R u101 Z1995 101),(R u120 Z3298 120),Z5135⟩,⟨(R (R Z932 u66 66) u86 86),Z2427,Z3858,(R Z6885 u6 6)⟩,⟨(R u27 Z1377 27),Z2693,Z4288,(R Z7112 u24 24)⟩⟩,⟨⟨Z455,Z1657,(R u57 Z3106 57),Z4672⟩,⟨(R Z718 u94 94),(R (R Z2167 u98 98) u108 108),Z3417,Z5180⟩,⟨(R (R Z1011 u18 18) u24 24),Z2465,Z4060,(R (R (R Z6925 u6 6) u44 44) u108 108)⟩,⟨(R u27 Z1404 27),(R u120 Z2839 120),Z4412,(R (R (R Z7275 u44 44) u54 54) u108 108)⟩⟩,⟨⟨Z512,Z1821,Z3198,Z4730⟩,⟨Z768,(R u101 Z2307 101),Z3575,Z5566⟩,⟨(R u22 (R u21 Z1044 21) 22),(R Z2593 u98 98),Z4148,(R (R (R Z6956 u6 6) u18 18) u54 54)⟩,⟨(R u30 Z1501 30),(R u57 Z2928 57),Z4480,(R (R Z7522 u18 18) u98 98)⟩⟩,⟨⟨(R u68 Z602 68),(R u101 Z1901 101),Z3264,Z5083⟩,⟨Z810,Z2371,Z3722,Z5700⟩,⟨(R u120 Z1236 120),Z2661,Z4206,(R (R Z7012 u6 6) u104 104)⟩,⟨(R u27 Z1558 27),(R u57 Z2952 57),Z4532,(R (R Z7663 u24 24) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7672 u24 24) u44 44) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z1566 27),(R u121 Z2975 121),Z4556⟩,⟨Z621,(R u37 Z1907 37),Z3271,Z5108⟩,⟨Z822,Z2379,Z3763,(R (R (R Z6074 u6 6) u44 44) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u120 Z2678 120),Z4228,(R (R (R Z7018 u6 6) u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),(R (R Z7826 u44 44) u108 108),(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,(R Z1631 u24 24),Z3052,Z4620⟩,⟨(R u30 Z681 30),(R Z2032 u56 56),(R u120 Z3304 120),Z5159⟩,⟨(R u27 Z941 27),Z2433,Z3863,(R Z6897 u6 6)⟩,⟨(R u91 Z1387 91),(R u101 Z2740 101),Z4312,(R (R (R Z7145 u44 44) u104 104) u108 108)⟩⟩,⟨⟨Z480,(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),Z4686⟩,⟨Z726,Z2207,Z3441,Z5191⟩,⟨(R u68 Z1018 68),(R u57 Z2490 57),Z4112,(R (R Z6932 u6 6) u18 18)⟩,⟨(R u91 Z1425 91),(R u120 Z2892 120),Z4432,(R Z7337 u24 24)⟩⟩,⟨⟨(R u91 Z544 91),(R u37 (R Z1888 u5 5) 37),(R Z3208 u94 94),Z5065⟩,⟨Z777,(R u101 Z2322 101),Z3619,Z5674⟩,⟨Z1182,Z2641,Z4162,(R (R (R Z6979 u6 6) u24 24) u54 54)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R u121 Z2933 121),Z4496,(R (R (R Z7548 u18 18) u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1580 91),(R u121 Z2979 121),Z4572⟩,⟨Z645,(R u101 Z1941 101),Z3280,Z5115⟩,⟨(R Z829 u72 72),Z2388,Z3789,(R (R Z6390 u18 18) u54 54)⟩,⟨Z1307,(R u120 Z2685 120),Z4248,(R Z7023 u6 6)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R Z7849 u54 54),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,Z1650,(R Z3076 u44 44),Z4652⟩,⟨Z699,(R u121 Z2106 121),(R u120 Z3308 120),Z5165⟩,⟨(R u91 Z967 91),Z2439,Z3874,(R (R Z6905 u6 6) u24 24)⟩,⟨(R u91 Z1393 91),(R u120 Z2791 120),Z4384,(R (R Z7157 u44 44) u108 108)⟩⟩,⟨⟨Z498,Z1765,(R u30 Z3174 30),Z4700⟩,⟨Z752,(R Z2220 u108 108),Z3514,Z5354⟩,⟨(R u68 Z1027 68),(R (R Z2563 u18 18) u54 54),Z4124,(R Z6942 u6 6)⟩,⟨(R u91 Z1429 91),(R u120 Z2900 120),Z4446,(R (R (R Z7427 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R u101 Z1892 101),Z3219,Z5071⟩,⟨(R u8 Z794 8),Z2345,Z3637,Z5679⟩,⟨(R Z1196 u85 85),Z2647,Z4180,(R (R (R Z6993 u6 6) u98 98) u104 104)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R u121 Z2941 121),Z4508,(R (R Z7558 u18 18) u54 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R Z7778 u44 44) u108 108),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,(R u91 Z1590 91),(R u57 (R u27 Z3003 27) 57),Z4592⟩,⟨Z666,(R u37 Z1962 37),Z3293,Z5129⟩,⟨Z918,Z2414,Z3824,(R (R Z6636 u44 44) u108 108)⟩,⟨(R Z1355 u94 94),(R u120 Z2690 120),Z4272,(R Z7056 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1654 u94 94),(R Z3102 u108 108),Z4666⟩,⟨Z710,(R Z2140 u44 44),Z3341,Z5176⟩,⟨(R u91 Z980 91),Z2450,Z3883,(R Z6917 u6 6)⟩,⟨(R u27 Z1401 27),(R Z2829 u56 56),Z4398,(R (R (R Z7231 u24 24) u44 44) u108 108)⟩⟩,⟨⟨(R Z507 u66 66),(R Z1817 u67 67),Z3192,Z4724⟩,⟨Z759,(R u37 Z2285 37),Z3568,Z5401⟩,⟨(R u68 Z1034 68),(R Z2590 u98 98),Z4140,(R (R (R Z6949 u6 6) u18 18) u98 98)⟩,⟨(R (R Z1495 u85 85) u94 94),(R u120 (R Z2908 u104 104) 120),Z4472,(R Z7476 u54 54)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R u101 Z1897 101),Z3259,Z5079⟩,⟨Z806,Z2367,Z3690,Z5695⟩,⟨(R Z1200 u85 85),Z2655,Z4192,(R (R Z7001 u6 6) u104 104)⟩,⟨(R u30 Z1519 30),(R u57 Z2948 57),Z4524,(R (R Z7648 u24 24) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z7818 u44 44) u108 108),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u91 Z1597 91),(R u121 (R u91 Z3029 91) 121),Z4604⟩,⟨Z671,(R u101 Z1997 101),(R u120 Z3299 120),Z5136⟩,⟨(R Z933 u66 66),Z2429,Z3859,(R (R Z6887 u6 6) u18 18)⟩,⟨(R u91 Z1379 91),Z2697,Z4292,(R Z7113 u24 24)⟩⟩,⟨⟨Z459,(R Z1658 u94 94),(R u57 Z3112 57),Z4674⟩,⟨(R Z720 u94 94),(R Z2168 u98 98),Z3432,Z5181⟩,⟨(R (R Z1013 u4 4) u18 18),(R (R Z2482 u104 104) u108 108),Z4074,(R Z6926 u6 6)⟩,⟨(R u91 Z1421 91),(R u120 Z2841 120),Z4416,(R Z7284 u54 54)⟩⟩,⟨⟨(R u27 Z518 27),Z1824,Z3201,Z4732⟩,⟨Z771,(R u101 Z2310 101),Z3577,Z5574⟩,⟨(R u21 Z1164 21),Z2600,Z4150,(R (R (R Z6972 u6 6) u24 24) u98 98)⟩,⟨(R u30 (R u22 Z1502 22) 30),(R u57 Z2929 57),Z4486,(R (R (R Z7523 u18 18) u98 98) u104 104)⟩⟩,⟨⟨(R u68 Z605 68),(R u101 Z1902 101),Z3265,Z5085⟩,⟨Z813,Z2374,Z3742,Z5797⟩,⟨(R u120 Z1245 120),Z2662,Z4212,(R (R (R Z7013 u6 6) u54 54) u104 104)⟩,⟨(R u27 Z1559 27),(R u57 Z2954 57),Z4536,(R (R (R Z7667 u24 24) u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14438 ok14438)
