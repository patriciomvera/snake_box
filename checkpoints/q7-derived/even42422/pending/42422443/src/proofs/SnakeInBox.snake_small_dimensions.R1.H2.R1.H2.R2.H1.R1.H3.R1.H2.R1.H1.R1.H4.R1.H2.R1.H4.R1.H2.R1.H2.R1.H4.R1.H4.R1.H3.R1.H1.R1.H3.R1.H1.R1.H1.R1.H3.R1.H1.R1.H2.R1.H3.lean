import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 8707655917696434176020) (lf 57349)) (node (lf 89464347826477860678582308) (lf 954870335869190202) (lf 129749620490308) (lf 89464347826477860678582308)) (node (lf 127008023060679) (lf 8486457131592242069548) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 7305550241306580729868) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214715405) (lf 3473729) (lf 1153006175592677402) (lf 2214715405)) (node (lf 401449) (lf 1117018061242564708) (lf 401449) (lf 401449)) (node (lf 7449862223) (lf 9298122900026426048596) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413527748780) (lf 127552744914956) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 828750302635278484) (lf 3473789) (lf 96768029491236) (lf 828750302635278484)) (node (lf 12416622745) (lf 1008901980485435420) (lf 12416622745) (lf 12416622745)) (node (lf 12691792315561036808216) (lf 1112516660839645198) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 8389566549) (lf 8559955861018387841038) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 94567328481320) (lf 130855172161606) (lf 1318945)) (node (lf 4362592287) (lf 9150539910550412492830) (lf 4362592287) (lf 4362592287)) (node (lf 53332690051153) (lf 16577708126) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 990869989521653774) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 873787397950750854) (lf 3260685) (lf 1062930883168305172) (lf 873787397950750854)) (node (lf 103915728511141) (lf 1026926277485690944) (lf 1071965570347958342) (lf 103915728511141)) (node (lf 7047028805) (lf 9298276001523035996206) (lf 7047028805) (lf 7047028805)) (node (lf 7047258185) (lf 666609716033650700) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403094675) (lf 3260747) (lf 6936714450018637217824) (lf 10403094675)) (node (lf 33538930286629) (lf 1008889885857382424) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 9372063005305799114848) (lf 14698602707) (lf 14698602707)) (node (lf 8657952877) (lf 8560136003903971360780) (lf 8657952877) (lf 8657952877))) (node (node (lf 51129505521691) (lf 963877532842246168) (lf 846766894463025188) (lf 51129505521691)) (node (lf 138001528610971) (lf 954865381221548060) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 1044933529773604884) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 7305631307199385174030) (lf 991351) (lf 991351))) (node (node (lf 123705863954585) (lf 125353654517800) (lf 130857453863016) (lf 123705863954585)) (node (lf 17114325151) (lf 1008901980485435432) (lf 17114325151) (lf 17114325151)) (node (lf 6510223393) (lf 1112518862144634928) (lf 6510223393) (lf 6510223393)) (node (lf 9335178535360133824700) (lf 1071934784022380558) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3326235) (lf 8560009910810986151962) (lf 13355835527)) (node (lf 1433647) (lf 1144024269602144328) (lf 1153049056546455632) (lf 1433647)) (node (lf 1794255) (lf 8265096210403906191418) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 8707556834106585333772) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371656237060) (lf 3342687) (lf 140748226822176) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 1026907583170199580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134155184283796) (lf 1112485874379390988) (lf 134155184283796) (lf 134155184283796)) (node (lf 7047094321) (lf 8781541968785162420236) (lf 7047094321) (lf 7047094321))) (node (node (lf 51131384569869) (lf 102263909990428) (lf 9445795905419894161444) (lf 51131384569869)) (node (lf 68723570860061) (lf 1008922871206674460) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 16577200160) (lf 139103322218709) (lf 139103322218709)) (node (lf 1121531563521933496) (lf 8560027918612425900046) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351717) (lf 963877534184423468) (lf 8707755012281399296048) (lf 1351717)) (node (lf 141300197744801) (lf 1117002666804314152) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 129754385449028) (lf 15504007331) (lf 15504007331)) (node (lf 140204578693311) (lf 8117261028144852451348) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 3020136461) (lf 3424565) (lf 7305703371390492999706) (lf 3020136461)) (node (lf 1071961176664227982) (lf 1026938375871692886) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5167947789) (lf 8265096218100487585864) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 6936714439023520940044) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429659287) (lf 3359091) (lf 891800692518862880) (lf 14429659287)) (node (lf 1564823) (lf 810742494416699420) (lf 1564823) (lf 1564823)) (node (lf 6510272585) (lf 1153019920293822476) (lf 6510272585) (lf 6510272585)) (node (lf 2023651) (lf 9445732841830971326476) (lf 2023651) (lf 2023651))) (node (node (lf 88521357582479) (lf 138551552344092) (lf 127555966140476) (lf 88521357582479)) (node (lf 103916399665325) (lf 1117019159478976540) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 1112485875990003748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9372081034554964132026) (lf 792711605111881742) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125355869642914) (lf 1026916381881040942) (lf 8781713125362212110384) (lf 125355869642914)) (node (lf 565315) (lf 7084333445201925619756) (lf 565315) (lf 565315)) (node (lf 9003074085041039229092) (lf 135805658841168) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 8658083905) (lf 8191093040436098662420) (lf 8658083905) (lf 8658083905))))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 8117414150532183326740) (lf 286739)) (node (lf 10920940896786848227364) (lf 1026927929907249210) (lf 1062970465587003460) (lf 10920940896786848227364)) (node (lf 8486430125394151096454) (lf 8265105209906579554348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 8559928838321111941132) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5436088335) (lf 3195205) (lf 1044919782925271066) (lf 5436088335)) (node (lf 105564995961004) (lf 1144039659006836836) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 9298185950421209350228) (lf 16040714439) (lf 16040714439)) (node (lf 8523735143) (lf 792710504794947596) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590831888008332066826) (lf 3408255) (lf 120957285662756) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 1135002771930857500) (lf 16711622809) (lf 16711622809)) (node (lf 6376104027) (lf 1153057303823384590) (lf 6376104027) (lf 6376104027)) (node (lf 7852433461) (lf 6493947546356924235790) (lf 7852433461) (lf 7852433461))) (node (node (lf 4362346527) (lf 107214463729704) (lf 15838576720) (lf 4362346527)) (node (lf 8523341883) (lf 9298167906335885885470) (lf 8523341883) (lf 8523341883)) (node (lf 8657838175) (lf 15972810803) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719037) (lf 1071934784022282254) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3211535) (lf 8707854076080038838292) (lf 2483200005)) (node (lf 130304812916909) (lf 1116999922857476160) (lf 8781713137456840015942) (lf 130304812916909)) (node (lf 745549) (lf 8264979113515059462196) (lf 745549) (lf 745549)) (node (lf 8121032777) (lf 8781316788803793485836) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161240211) (lf 3227993) (lf 8560027928508030550048) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 7896161310237346398232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 9372081023002843512934) (lf 1744981) (lf 1744981)) (node (lf 7449944145) (lf 891789696731480076) (lf 7449944145) (lf 7449944145))) (node (node (lf 33537051025421) (lf 1026927927625547800) (lf 1153011673150816292) (lf 33537051025421)) (node (lf 1126003273486450842) (lf 1135009369000722460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555767837) (lf 16577151002) (lf 53332555767837) (lf 53332555767837)) (node (lf 2040055) (lf 8560009904213916385294) (lf 2040055) (lf 2040055))) (node (node (lf 123156108132504) (lf 136348770959400) (lf 846773491532791856) (lf 123156108132504)) (node (lf 70922862567457) (lf 1144009971319816232) (lf 70922862567457) (lf 70922862567457)) (node (lf 123710025212065) (lf 891816092325429308) (lf 123710025212065) (lf 123710025212065)) (node (lf 115457138711704186634747998) (lf 8707854072781503954958) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1245318) (lf 3277089) (lf 6493992588950267789338) (lf 1245318)) (node (lf 97318524477583) (lf 1008922877850550356) (lf 8707908158857985982556) (lf 97318524477583)) (node (lf 1925315) (lf 9298167921729048674362) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 87970325725196) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3408231) (lf 8191147090228696973344) (lf 117110136316053)) (node (lf 516135) (lf 95660598951964) (lf 516135) (lf 516135)) (node (lf 122609976631495) (lf 1112497969007476748) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380159482652917808) (lf 1044912086343876620) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 18144022454287) (lf 116557561364508) (lf 11811815472) (lf 18144022454287)) (node (lf 35738221912093) (lf 1144030862041055260) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232520916) (lf 891811143248035872) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389615707) (lf 103363622961166) (lf 8389615707) (lf 8389615707))) (node (node (lf 55528357437477) (lf 1026927928967725100) (lf 1044931877553176624) (lf 55528357437477)) (node (lf 141300197728433) (lf 1117009263874179112) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930430971941) (lf 108863664291910) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099733975230) (lf 6051252713483388846100) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112161729912970) (lf 3424567) (lf 8560081968405024210970) (lf 112161729912970)) (node (lf 3288719405) (lf 1144031966183538774) (lf 3288719405) (lf 3288719405)) (node (lf 15906611405) (lf 9298113886230101524552) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639781) (lf 8191093036038052151308) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429708439) (lf 3375481) (lf 1044923081460154400) (lf 14429708439)) (node (lf 2023575) (lf 954857684640038940) (lf 2023575) (lf 2023575)) (node (lf 5839069209) (lf 806234502782550030) (lf 5839069209) (lf 5839069209)) (node (lf 2056403) (lf 8781713105571002810380) (lf 2056403) (lf 2056403))) (node (node (lf 122608365609119) (lf 878297595452440606) (lf 13288128580) (lf 122608365609119)) (node (lf 139101174472885) (lf 1144052852273938460) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025097375) (lf 135800692539428) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889492541) (lf 8707655914397899292686) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1368103) (lf 1144021519413788718) (lf 1044938474622844988) (lf 1368103)) (node (lf 1859779) (lf 6862999537914772619308) (lf 1859779) (lf 1859779)) (node (lf 1099008067021611172) (lf 1112516666208354398) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926889590849) (lf 9932668948) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1335431) (lf 1157564758855778496) (lf 1044916484390289428) (lf 1335431)) (node (lf 59926672416805) (lf 1135014320964337722) (lf 1071984262045827140) (lf 59926672416805)) (node (lf 44535120453701) (lf 9371954890327439704108) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274597) (lf 5682263784414951669772) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219405) (lf 3342661) (lf 8560280126788628873242) (lf 5436219405)) (node (lf 12886352044) (lf 1135033563021803622) (lf 12886352044) (lf 12886352044)) (node (lf 16040714383) (lf 9372062998708729348180) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 8191147079233580695564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 837756402512576650) (lf 83572212072472) (lf 140748495257636) (lf 837756402512576650)) (node (lf 67624059232283) (lf 900818886352863260) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967087323) (lf 16577101844) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 8117261024846317568014) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362346525) (lf 109964249595944) (lf 127558113624156) (lf 4362346525)) (node (lf 12953575599) (lf 954857684640038952) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329633) (lf 17181892736) (lf 70925010329633) (lf 70925010329633)) (node (lf 139104664527069) (lf 8191246159524894654478) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3227925) (lf 8781713109969049321492) (lf 2617368583)) (node (lf 130303739076749) (lf 1144021520621748288) (lf 1071977664975962192) (lf 130303739076749)) (node (lf 876555) (lf 7896161325630509187124) (lf 876555) (lf 876555)) (node (lf 136904835916005) (lf 84671790792716) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 3244381) (lf 10737975328) (lf 46731190542357)) (node (lf 101716973625493) (lf 9150548914451132366872) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 1112470481216372748) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657936489) (lf 1044912086343778316) (lf 8657936489) (lf 8657936489))) (node (node (lf 33537319477269) (lf 86870746972188) (lf 999889283538616356) (lf 33537319477269)) (node (lf 35738222026797) (lf 1116998268757737500) (lf 35738222026797) (lf 35738222026797)) (node (lf 105180088500219139439820828) (lf 1112492472388780058) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929))) (node (node (lf 123158188531864) (lf 783720902490964012) (lf 999895880608284720) (lf 123158188531864)) (node (lf 96718788228421268288176160) (lf 1035930175722176552) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 123709958095008) (lf 1112519962461585468) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358985967) (lf 8707908115977032499214) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1638552) (lf 3408169) (lf 8707601877799440515098) (lf 1638552)) (node (lf 131403519221903) (lf 1117009265149542484) (lf 9445795937305731367006) (lf 131403519221903)) (node (lf 8634058124478226382986) (lf 9372080998813587701818) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16846282987) (lf 720652911562194956) (lf 16846282987) (lf 16846282987))) (node (node (lf 116560313360530) (lf 3244397) (lf 8117414157129253093408) (lf 116560313360530)) (node (lf 1564857) (lf 116553870016540) (lf 1564857) (lf 1564857)) (node (lf 1108007568553951382) (lf 990890333708189708) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007715) (lf 8191345237617185357836) (lf 1007715) (lf 1007715))) (node (node (lf 52228882915351) (lf 123154631229468) (lf 129754184122416) (lf 52228882915351)) (node (lf 68723570810909) (lf 1026943867054456860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 87968916832288) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 120955809267726) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414891845003001860) (lf 1135001673426501676) (lf 8560280138883256778800) (lf 88255274414891845003001860)) (node (lf 141300197695649) (lf 1117010363385823272) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132963) (lf 1071965574978715718) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 8117288049742616723476) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 81605370723245044522893318) (lf 3391803) (lf 846761396904886298) (lf 81605370723245044522893318)) (node (lf 4362477615) (lf 1117015862219309152) (lf 4362477615) (lf 4362477615)) (node (lf 1695823) (lf 9150593976835685220424) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 9445471633052583362572) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2214797333) (lf 3473785) (lf 8191345248612301635616) (lf 2214797333)) (node (lf 3825639465) (lf 1116987273641295900) (lf 3825639465) (lf 3825639465)) (node (lf 6510256153) (lf 806241099852414990) (lf 6510256153) (lf 6510256153)) (node (lf 1728691) (lf 5903624714399380570126) (lf 1728691) (lf 1728691))) (node (node (lf 122606218043535) (lf 963877533244899358) (lf 15570108484) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 1116979577059868702) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371954918371161194702) (lf 12013928496) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419804) (lf 8117414147233648443406) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745419427) (lf 1008913530995081268) (lf 8707854098070271393852) (lf 11745419427)) (node (lf 97926681079912863791333380) (lf 9297996777246626889772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 5460875833932270125068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 8658034753) (lf 129752305074196) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 8560181044298291658772) (lf 1597579)) (node (lf 33538124849165) (lf 954870336271843392) (lf 990900775847329862) (lf 33538124849165)) (node (lf 57729796874311) (lf 9297996778346138517550) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274569) (lf 6493920523659648335884) (lf 7047274569) (lf 7047274569))) (node (node (lf 1225023082331373580) (lf 3260743) (lf 8781713113267584204826) (lf 1225023082331373580)) (node (lf 1532083) (lf 1144050654123114616) (lf 1532083) (lf 1532083)) (node (lf 794705) (lf 9372081014206750490710) (lf 794705) (lf 794705)) (node (lf 1144045712696787118) (lf 9445525676248111906828) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 8043618172539877081226) (lf 878300893584719896) (lf 8117360116132747804708) (lf 8043618172539877081226)) (node (lf 11585104751532957909018) (lf 1135006070465789980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070931) (lf 98416223453204) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 87970459942926) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 116561319460904) (lf 127558247841886) (lf 53330676293657)) (node (lf 12819325087) (lf 1135001672419213352) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 135801497845808) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131228) (lf 990869989521752078) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1368199) (lf 3162395) (lf 6936696432321592819738) (lf 1368199)) (node (lf 1062946280693858444) (lf 1008916280780783688) (lf 1071978764487606352) (lf 1062946280693858444)) (node (lf 1794253) (lf 9298167918430513791028) (lf 1794253) (lf 1794253)) (node (lf 136355080093924) (lf 693631313797922828) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83418980732527781374738436) (lf 3211615) (lf 122056528871456) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 900806791724777500) (lf 134702322458773) (lf 134702322458773)) (node (lf 120960574963860) (lf 1112479277309526028) (lf 120960574963860) (lf 120960574963860)) (node (lf 8657936433) (lf 891789697402585100) (lf 8657936433) (lf 8657936433))) (node (node (lf 51131384602653) (lf 94567328481308) (lf 1153011673150914596) (lf 51131384602653)) (node (lf 33539064504349) (lf 1026930672914726940) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890978005) (lf 1112510064575086618) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956185273) (lf 7305649321597894688782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11208532131) (lf 878304193461829676) (lf 891809488611885104) (lf 11208532131)) (node (lf 106115691421857) (lf 1008911876090232872) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 135804450734148) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 6493947549655459119124) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1155211) (lf 3359023) (lf 10335420442) (lf 1155211)) (node (lf 1071961176731410598) (lf 1144030866671910996) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7315529805) (lf 9371954901322555981888) (lf 7315529805) (lf 7315529805)) (node (lf 68726792478821) (lf 8781370831999322030092) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838725143) (lf 3441009) (lf 87966299488288) (lf 5838725143)) (node (lf 1564851) (lf 136347495235612) (lf 1564851) (lf 1564851)) (node (lf 6510272597) (lf 1062947927746248716) (lf 6510272597) (lf 6510272597)) (node (lf 2007267) (lf 9445723834631716569100) (lf 2007267) (lf 2007267))) (node (node (lf 88521357615255) (lf 126456924258332) (lf 108864268189756) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 1035953265466703900) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 52232909938719) (lf 1112516662047604768) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816731) (lf 130851414065166) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905692565667) (lf 878307492130979886) (lf 8560289146082511536176) (lf 125905692565667)) (node (lf 9445602264933595545760) (lf 1117018059967332392) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 130307766132901) (lf 127555362160720) (lf 130307766132901) (lf 130307766132901)) (node (lf 8658083961) (lf 90169885884436) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 927828394254614662) (lf 3350935) (lf 84667764604954) (lf 927828394254614662)) (node (lf 3288703017) (lf 1144037459983581280) (lf 3288703017) (lf 3288703017)) (node (lf 5436465167) (lf 9150620998433449492552) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930598572) (lf 108861046964236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10805780629) (lf 3375485) (lf 9445732852826087604256) (lf 10805780629)) (node (lf 8120705081) (lf 837765192095219740) (lf 8120705081) (lf 8120705081)) (node (lf 6510157849) (lf 98415820701710) (lf 6510157849) (lf 6510157849)) (node (lf 8121131109) (lf 6936642382528994508814) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140627843104918) (lf 1116999920575774750) (lf 13288210502) (lf 8191210140627843104918)) (node (lf 1135012671898681516) (lf 9297942726354516951070) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9371954918370892693662) (lf 2023492) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 8781496933888400261134) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15503515783) (lf 1116999922052169780) (lf 1153030364848504900) (lf 15503515783)) (node (lf 98531217821735768226848834) (lf 8412616112101741101100) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407277777095) (lf 78074720927756) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 792714903646765076) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 155653) (lf 141304224751841) (lf 8781442893991406600212) (lf 155653)) (node (lf 10920940892388331929636) (lf 963877535123947578) (lf 130849266335812) (lf 10920940892388331929636)) (node (lf 127007083520135) (lf 9150539918246993887276) (lf 127007083520135) (lf 127007083520135)) (node (lf 131407143297191) (lf 639588118269378572) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288457229) (lf 3522881) (lf 891797393983979546) (lf 3288457229)) (node (lf 532529) (lf 1117018065000661092) (lf 532529) (lf 532529)) (node (lf 6375989263) (lf 8412724220483030745172) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3539325) (lf 103365099356196) (lf 1269787)) (node (lf 16711622837) (lf 1026916379263352860) (lf 16711622837) (lf 16711622837)) (node (lf 12691900401952093700120) (lf 1062947927880466446) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 8389566517) (lf 8707529813608332689422) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214846493) (lf 107213926793256) (lf 14764703824) (lf 2214846493)) (node (lf 8523358271) (lf 9298113863140357341214) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329693) (lf 15570722920) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067049149) (lf 999877188910612494) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1071938082557263892) (lf 1409392645)) (node (lf 97318390243469) (lf 1026927930309902400) (lf 1153030364848586822) (lf 97318390243469)) (node (lf 7047094345) (lf 9372080992216517935150) (lf 7047094345) (lf 7047094345)) (node (lf 7047258153) (lf 8117234002149041668108) (lf 7047258153) (lf 7047258153))) (node (node (lf 14161191059) (lf 3342667) (lf 738678304382681120) (lf 14161191059)) (node (lf 33538930286613) (lf 7896107267041817853976) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 9150621013826612281444) (lf 14430134419) (lf 14430134419)) (node (lf 7449976913) (lf 8707709956493916209164) (lf 7449976913) (lf 7449976913))) (node (node (lf 15944730714125) (lf 1008889888743620632) (lf 90165322743844) (lf 15944730714125)) (node (lf 855787295844221082) (lf 1008908577555300380) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 1071955127537877012) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 720654011073822734) (lf 1040503) (lf 1040503))) (node (node (lf 123708011454623) (lf 125357412614184) (lf 140753058660456) (lf 123708011454623)) (node (lf 1581121) (lf 1026916379263352872) (lf 1581121) (lf 1581121)) (node (lf 8657838113) (lf 1112519961656279088) (lf 8657838113) (lf 8657838113)) (node (lf 9445872510601273245884) (lf 1152999578523009038) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 8707583863400931000346) (lf 13355901063)) (node (lf 61026184060943) (lf 963886881576763476) (lf 1071986461069115472) (lf 61026184060943)) (node (lf 1925327) (lf 8412670162993851039802) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 8781343810401557757964) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 3391845) (lf 792721499911225376) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 1116979577059786780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1112492471449255948) (lf 1761367) (lf 1761367)) (node (lf 8657707057) (lf 9445624755439914237964) (lf 8657707057) (lf 8657707057))) (node (node (lf 85835946946058649289785356) (lf 107214866432028) (lf 103365904662576) (lf 85835946946058649289785356)) (node (lf 35738221977645) (lf 1026937269984591900) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218701) (lf 1112485875721568288) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315186360) (lf 8707601871202370748430) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29140078338083) (lf 1008900883859898412) (lf 8781541988576371720240) (lf 29140078338083)) (node (lf 106115557171377) (lf 963886874261880872) (lf 106115557171377) (lf 106115557171377)) (node (lf 8634112179769926238370) (lf 135805524607044) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 8707556838504631844884) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 81000834017453136196747268) (lf 3473717) (lf 792718202181648410) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 1117010364661170262) (lf 1450033) (lf 1450033)) (node (lf 7315628109) (lf 8412670170690432434248) (lf 7315628109) (lf 7315628109)) (node (lf 8389500973) (lf 738667309266403340) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671546515) (lf 3391859) (lf 9445624766435030515744) (lf 10671546515)) (node (lf 2023615) (lf 837764092583575580) (lf 2023615) (lf 2023615)) (node (lf 8120967255) (lf 1153057303689166860) (lf 8120967255) (lf 8120967255)) (node (lf 2023635) (lf 8707908114877520871436) (lf 2023635) (lf 2023635))) (node (node (lf 122606352326807) (lf 139651063988252) (lf 129754989428796) (lf 122606352326807)) (node (lf 139100906021045) (lf 1135033558256893980) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025195735) (lf 846775147242684452) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 8117360104038119899150) (lf 2072701) (lf 2072701))) (node (node (lf 125356406513826) (lf 1035935128356700206) (lf 891816085010546748) (lf 125356406513826)) (node (lf 581699) (lf 8264925065921484406828) (lf 581699) (lf 581699)) (node (lf 1062977070778040484) (lf 999920075568562268) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70927023611969) (lf 8707601874500905631764) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124410592) (lf 8560136008302017871892) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 1035935129162006586) (lf 1153042459476590660) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 8707502790911056789516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436219407) (lf 3227973) (lf 1062934181703188506) (lf 5436219407)) (node (lf 11879694508) (lf 1144039662764933220) (lf 11879694508) (lf 11879694508)) (node (lf 13893165199) (lf 9150621005030519259220) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 7305703363693911605260) (lf 7449927727) (lf 7449927727))) (node (node (lf 85232590957988797898440714) (lf 3441023) (lf 127554355527716) (lf 85232590957988797898440714)) (node (lf 1116998273120764056) (lf 1144009971319816220) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6241869851) (lf 1112477078823108628) (lf 6241869851) (lf 6241869851)) (node (lf 16980582645) (lf 6936669404126758780942) (lf 16980582645) (lf 16980582645))) (node (node (lf 6509830175) (lf 107214866432040) (lf 15972810832) (lf 6509830175)) (node (lf 8523341871) (lf 9298194927933650157598) (lf 8523341871) (lf 8523341871)) (node (lf 6510338081) (lf 15973376110) (lf 6510338081) (lf 6510338081)) (node (lf 141304224653533) (lf 1152999578522910734) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 8781641052375011262484) (lf 4630683653)) (node (lf 130304007577741) (lf 1135012668542779456) (lf 999920069864292432) (lf 130304007577741)) (node (lf 876621) (lf 8265006135112823734324) (lf 876621) (lf 876621)) (node (lf 8121032745) (lf 9445399575458545303564) (lf 8121032745) (lf 8121032745))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 8707601881097975398432) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 8265096191712208519192) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241820741) (lf 9372081032898448162936) (lf 6241820741) (lf 6241820741)) (node (lf 8657952849) (lf 76971183210508) (lf 8657952849) (lf 8657952849))) (node (node (lf 51129237069837) (lf 1116999920173121560) (lf 891802891542118436) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 1144016568389681180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057693) (lf 806241100657721370) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 8707583856803861233678) (lf 2089207) (lf 2089207))) (node (node (lf 1008911880453079192) (lf 136352529055784) (lf 891809487940780080) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 1135006070465789992) (lf 70922862469153) (lf 70922862469153)) (node (lf 141302345490593) (lf 990895284127760444) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 9445723835731228196878) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13423018118) (lf 3227941) (lf 738675005847797786) (lf 13423018118)) (node (lf 131403519221927) (lf 1026937272601968724) (lf 9445777921807710224476) (lf 131403519221927)) (node (lf 1925339) (lf 9150611983537613340730) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 6493974566855176880140) (lf 15906726115) (lf 15906726115))) (node (node (lf 98966248267922) (lf 3424615) (lf 8560081971703559094304) (lf 98966248267922)) (node (lf 319511) (lf 102258474024988) (lf 319511) (lf 319511)) (node (lf 118211661586583) (lf 98415686582284) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577380158383141290032) (lf 1062926485121794060) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 52229017165851) (lf 116561319460892) (lf 120958090969136) (lf 52229017165851)) (node (lf 68723839311901) (lf 1008923970718318620) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520908) (lf 1112497970349654048) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389615675) (lf 9530015758) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528894308389) (lf 1035935128222482476) (lf 1062946276331094064) (lf 55528894308389)) (node (lf 141300197728417) (lf 1135023662652096552) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731139018789) (lf 135802974240838) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881518900173848766) (lf 87970862596116) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1171471) (lf 3473719) (lf 8707655920994969059354) (lf 1171471)) (node (lf 3288719405) (lf 1026943869671735392) (lf 3288719405) (lf 3288719405)) (node (lf 14832738445) (lf 8265105225299742343240) (lf 14832738445) (lf 14832738445)) (node (lf 130307900350637) (lf 8560027917512914272268) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429642887) (lf 3408249) (lf 1062937480238071840) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 1008900880973791260) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120885273) (lf 1112479277443743758) (lf 8120885273) (lf 8120885273)) (node (lf 2056371) (lf 9445795892225754628108) (lf 2056371) (lf 2056371))) (node (node (lf 87421577519247) (lf 837756401438113822) (lf 655428) (lf 87421577519247)) (node (lf 139101174472877) (lf 783713199668396062) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202833862815) (lf 990890335318802468) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889361469) (lf 8781442890692871716878) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 3154452519) (lf 878307492533633076) (lf 1153024867290349628) (lf 3154452519)) (node (lf 55531042054213) (lf 7084360466799689891884) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1071978769118249054) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 9932767252) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597575) (lf 1157563659344150720) (lf 1071938082557165588) (lf 1597575)) (node (lf 33538393350157) (lf 1144021520219095098) (lf 1153049056546455620) (lf 33538393350157)) (node (lf 4899528773) (lf 9150611975841031946284) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 5903624713299868942348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219425) (lf 3162439) (lf 8707854079378573721626) (lf 5436219425)) (node (lf 434227) (lf 1144040762276560998) (lf 434227) (lf 434227)) (node (lf 1071978770998018190) (lf 9372081013107238862932) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144045712696983758) (lf 8560081960708442816524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 981871590588432522) (lf 107212584484888) (lf 792723698934480932) (lf 981871590588432522)) (node (lf 11584834534455804051482) (lf 954862082686615580) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832853203) (lf 806241100255068180) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 8559982882616152113166) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830173) (lf 116553870016523) (lf 129757136912476) (lf 6509830173)) (node (lf 12953575583) (lf 1008900880973791272) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 98418102403120) (lf 6510321745) (lf 6510321745)) (node (lf 139104664527037) (lf 8560181040999756775438) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 9445795896623801139220) (lf 4764852231)) (node (lf 130304812884109) (lf 954873077803057219) (lf 1153042459476590672) (lf 130304812884109)) (node (lf 99740291233317385855844362) (lf 8265096207105371308084) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 128108608659657) (lf 6493947545257412608012) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801155093) (lf 3277149) (lf 108862389141536) (lf 46732801155093)) (node (lf 103915996881045) (lf 9150593950447406153752) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 806229005090111500) (lf 121510330785941) (lf 121510330785941)) (node (lf 7315726417) (lf 1062926485121695756) (lf 7315726417) (lf 7315726417))) (node (node (lf 51129505521685) (lf 107212987154460) (lf 1044925280483409956) (lf 51129505521685)) (node (lf 35738222026781) (lf 1135012667535654940) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726917660) (lf 135800021352474) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658034793) (lf 6493992582353198022670) (lf 8658034793) (lf 8658034793))) (node (node (lf 1335331) (lf 810742500255236140) (lf 1044931877553078320) (lf 1335331)) (node (lf 96718788228421268019740704) (lf 1116994970222805032) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1153045214564941984) (lf 108863664209988) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985951) (lf 9445777878926756741134) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 106507) (lf 3424553) (lf 96767358402586) (lf 106507)) (node (lf 131403384938639) (lf 1117009268907638868) (lf 8781713156148537688168) (lf 131403384938639)) (node (lf 1679437) (lf 9298113881832055013440) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8117288045344570212364) (lf 1941613) (lf 1941613))) (node (node (lf 116560313385109) (lf 3309933) (lf 8560136014899087638560) (lf 116560313385109)) (node (lf 1515687) (lf 123151745089564) (lf 1515687) (lf 1515687)) (node (lf 1108003719927611542) (lf 1112510063635562508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 111830139851395718072385586) (lf 8560280119092047478796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915343) (lf 123158389325852) (lf 130853695766576) (lf 52228882915343)) (node (lf 68723570745373) (lf 1117015860944044060) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701911) (lf 135800424103968) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599003) (lf 122055320911886) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 8707854091473201627184) (lf 88255274414894044026257412)) (node (lf 141300197630113) (lf 1117015860944044072) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474425509) (lf 120958292295760) (lf 128108474425509) (lf 128108474425509)) (node (lf 8658083965) (lf 8560009907512451268628) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 113811198697607) (lf 3440955) (lf 8117414153830718210074) (lf 113811198697607)) (node (lf 401455) (lf 1117015865977405536) (lf 401455) (lf 401455)) (node (lf 5436465223) (lf 9298167929425630068808) (lf 5436465223) (lf 5436465223)) (node (lf 130307497500845) (lf 96766418878476) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428900450345598996) (lf 3539321) (lf 8560280130087163756576) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 1135001672419213340) (lf 3825639449) (lf 3825639449)) (node (lf 8120868937) (lf 1112485874513608718) (lf 8120868937) (lf 8120868937)) (node (lf 9224480056518695862450) (lf 6051198666989325418510) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365592719) (lf 1008893187278503966) (lf 15838576708) (lf 122608365592719)) (node (lf 1135012671898730676) (lf 7895981169550786134046) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8265145767599913156766) (lf 16577331248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 8191201123528620867598) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503515811) (lf 1026919680415924276) (lf 8781641074365243818044) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 8265006130714777223212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214755541699262988326) (lf 5682236762817187397644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 70926620958785) (lf 130851816718356) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 990873288056635412) (lf 1335443)) (node (lf 59927477723173) (lf 963877535526600768) (lf 999907975236288582) (lf 59927477723173)) (node (lf 7047028807) (lf 8265006131814288850990) (lf 7047028807) (lf 7047028807)) (node (lf 7047274537) (lf 6936642381429482881036) (lf 7047274537) (lf 7047274537))) (node (node (lf 1204243) (lf 3162443) (lf 9445795899922336022554) (lf 1204243)) (node (lf 1466531) (lf 1144050657881211000) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 9298185957018279116896) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712428351662) (lf 846753700323491852) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 18143888236565) (lf 864774700667502616) (lf 8191147092427720228900) (lf 18143888236565)) (node (lf 105016045559963) (lf 1144013269854748700) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846151899) (lf 135799618797588) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 6493974567954688507918) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092321) (lf 117660831105064) (lf 129757271130206) (lf 6510092321)) (node (lf 17114325179) (lf 837765192095219752) (lf 17114325179) (lf 17114325179)) (node (lf 53332555735073) (lf 990890336124108848) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513900345131196) (lf 999877188910710798) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1630343) (lf 3195163) (lf 720660607338283034) (lf 1630343)) (node (lf 1062952877965025420) (lf 1117002668079775816) (lf 1153043558988234832) (lf 1062952877965025420)) (node (lf 1925325) (lf 9298185932829023305780) (lf 1925325) (lf 1925325)) (node (lf 128108541542600) (lf 8117261023746805940236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371656237074) (lf 3244383) (lf 127554087092256) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 954849988058529820) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 12013633548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7315529777) (lf 8117459182130410602508) (lf 7315529777) (lf 7315529777))) (node (node (lf 33537050976269) (lf 107213926793244) (lf 8707854084876131860516) (lf 33537050976269)) (node (lf 68723570860085) (lf 1117002666804314140) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 1071955127940530202) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284712) (lf 738668409583337486) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15235063971) (lf 900814492802809900) (lf 8117459201921619902512) (lf 15235063971)) (node (lf 141300197744829) (lf 954873077803057192) (lf 141300197744829) (lf 141300197744829)) (node (lf 15504023779) (lf 135804584968260) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 6936669407425293664276) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1171595) (lf 3440943) (lf 129752707727386) (lf 1171595)) (node (lf 1071953480082833550) (lf 1008923970718318603) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448781) (lf 9298276011418640646208) (lf 5436448781) (lf 5436448781)) (node (lf 59930565189677) (lf 9445453618654073847820) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10268893331) (lf 3457393) (lf 990879885126303776) (lf 10268893331)) (node (lf 1466535) (lf 138546786926620) (lf 1466535) (lf 1466535)) (node (lf 5839167561) (lf 1112518859728715788) (lf 5839167561) (lf 5839167561)) (node (lf 2007251) (lf 8560289126291302236172) (lf 2007251) (lf 2007251))) (node (node (lf 88521357615247) (lf 136348770959388) (lf 12617121852) (lf 88521357615247)) (node (lf 106115557187765) (lf 1117018059967332380) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364418591) (lf 1112519960582537248) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816699) (lf 140747018862606) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229436579) (lf 954870335063883822) (lf 8781650074967428808752) (lf 125906229436579)) (node (lf 9445602264933595480224) (lf 1117019159478976552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134705812644005) (lf 129754385449040) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023808609) (lf 6493992585651732906004) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 927837190347636870) (lf 3375425) (lf 990876586591420442) (lf 927837190347636870)) (node (lf 401453) (lf 1144037463741677664) (lf 401453) (lf 401453)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 1067481769849749676) (lf 9395896332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715631349909) (lf 3391869) (lf 8707908125872637149216) (lf 101715631349909)) (node (lf 3825541145) (lf 900815587817930780) (lf 3825541145) (lf 3825541145)) (node (lf 8120967193) (lf 1112497969141694478) (lf 8120967193) (lf 8120967193)) (node (lf 8121131093) (lf 666610814739972110) (lf 8121131093) (lf 8121131093))) (node (node (lf 8191210140627843104910) (lf 1135014319085289502) (lf 120959567364166) (lf 8191210140627843104910)) (node (lf 1564735) (lf 8264979101420431556638) (lf 1564735) (lf 1564735)) (node (lf 9371950412022486253726) (lf 1466448) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768221) (lf 9445579720543152078862) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1035923583015338118) (lf 1135014320561684532) (lf 120952453726276) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 9150485875051465343020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 6493893502061884063756) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 8117360107336654782484) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155655) (lf 141304224751809) (lf 9445525680646158417940) (lf 155655)) (node (lf 10920940896786378440740) (lf 1008913531397734458) (lf 140746078945348) (lf 10920940896786378440740)) (node (lf 127008023044231) (lf 9298113870836938735660) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266394310) (lf 8117206980551277395980) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435940877) (lf 3547567) (lf 990876586591518746) (lf 5435940877)) (node (lf 106114751783085) (lf 1135032459752079460) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731087) (lf 9150593983432754987092) (lf 7449731087) (lf 7449731087)) (node (lf 7449960551) (lf 130851279847436) (lf 7449960551) (lf 7449960551))) (node (node (lf 32437673631771) (lf 3359103) (lf 11006410788) (lf 32437673631771)) (node (lf 12953526425) (lf 1035923578652311580) (lf 12953526425) (lf 12953526425)) (node (lf 12691900407449651839000) (lf 1112518859862933518) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 7852564565) (lf 5903651735997144842254) (lf 7852564565) (lf 7852564565))) (node (node (lf 35736342749209) (lf 95666840125480) (lf 14898937936) (lf 35736342749209)) (node (lf 4228341807) (lf 8412679154799943008286) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 15839158380) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224719085) (lf 1044913185855406094) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 1153002877057892372) (lf 2483134469)) (node (lf 130304007577765) (lf 1035935129564659776) (lf 8781650087062056714310) (lf 130304007577765)) (node (lf 15638012103) (lf 7084387492795500675124) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 8559955859918876213260) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3178841) (lf 738678305187987488) (lf 10403111059)) (node (lf 33538661720085) (lf 8265042148516679974936) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 9298276031209849946212) (lf 14698569875) (lf 14698569875)) (node (lf 7449976881) (lf 8781496932788888633356) (lf 7449976881) (lf 7449976881))) (node (node (lf 33537051025429) (lf 1008913529116033048) (lf 990882084149559332) (lf 33537051025429)) (node (lf 1126004373065261234) (lf 1026922976333217820) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718605853) (lf 806232304564568090) (lf 68725718605853) (lf 68725718605853)) (node (lf 974951) (lf 8117288046444081840142) (lf 974951) (lf 974951))) (node (node (lf 123708011454617) (lf 126453166161960) (lf 130857722298476) (lf 123708011454617)) (node (lf 35738221944865) (lf 1116988373152940072) (lf 35738221944865) (lf 35738221944865)) (node (lf 70925010214945) (lf 1153019922709741616) (lf 70925010214945) (lf 70925010214945)) (node (lf 2089087) (lf 8191345238716696985614) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 9445453626350655242266) (lf 13356032135)) (node (lf 11142328850567662002214) (lf 1008922871206674443) (lf 1153052355081388112) (lf 11142328850567662002214)) (node (lf 1695883) (lf 9150539925943575281722) (lf 1695883) (lf 1695883)) (node (lf 8255283307) (lf 9445426597056309575692) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108257235091) (lf 3457381) (lf 792721500716531744) (lf 117108257235091)) (node (lf 516153) (lf 1144001175226662940) (lf 516153) (lf 516153)) (node (lf 5839151175) (lf 98415686483980) (lf 5839151175) (lf 5839151175)) (node (lf 13577380159482921549872) (lf 990868890010124300) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 85837127663781805736280076) (lf 105562444922908) (lf 11811717168) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 1117009263874179100) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 846775146974248992) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 9445471634152094990350) (lf 2056315) (lf 2056315))) (node (node (lf 55528894275619) (lf 1008913530458210348) (lf 990888681219424304) (lf 55528894275619)) (node (lf 106115557171361) (lf 1008922871206674472) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 130853897093188) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 8781343814799604269076) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11543879818) (lf 3522869) (lf 8117360110635189665818) (lf 11543879818)) (node (lf 26941189365801) (lf 1117010368419266646) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241755149) (lf 8486457146985404858440) (lf 6241755149) (lf 6241755149)) (node (lf 68726792429613) (lf 738667310071709708) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14429642899) (lf 3424627) (lf 990879885126402080) (lf 14429642899)) (node (lf 1368215) (lf 864785690750451740) (lf 1368215) (lf 1368215)) (node (lf 6510272537) (lf 806232303759261710) (lf 6510272537) (lf 6510272537)) (node (lf 2023603) (lf 8781695091172493295628) (lf 2023603) (lf 2023603))) (node (node (lf 105014166282383) (lf 107212987236382) (lf 130854501072956) (lf 105014166282383)) (node (lf 139100906021037) (lf 1135043453861691420) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862871) (lf 98417297096740) (lf 140202833862871) (lf 140202833862871)) (node (lf 68727732019261) (lf 8191147080333092323342) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1026919682631049378) (lf 1116999921649516590) (lf 990895278289092668) (lf 1026919682631049378)) (node (lf 1630403) (lf 9150368781461153497132) (lf 1630403) (lf 1630403)) (node (lf 1099005867797004452) (lf 1071977669606621276) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 8658067577) (lf 96766955749396) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 1157564759124410560) (lf 81369229721620) (lf 1138823)) (node (lf 33538393350181) (lf 1116999922454822970) (lf 1062971565098647620) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 8486511174787770613804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 8781289767206029213708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604685) (lf 3260741) (lf 1071941381092147226) (lf 3288604685)) (node (lf 105564995961004) (lf 1117019160754192486) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845519) (lf 9298194957620464107604) (lf 16040845519) (lf 16040845519)) (node (lf 8523735087) (lf 792710505600253964) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008776339) (lf 3473791) (lf 129753378816036) (lf 102815008776339)) (node (lf 1531963) (lf 837768490630152220) (lf 1531963) (lf 1531963)) (node (lf 6376087635) (lf 806234503185203220) (lf 6376087635) (lf 6376087635)) (node (lf 16712114405) (lf 693632412504244238) (lf 16712114405) (lf 16712114405))) (node (node (lf 53330676293663) (lf 107215269134376) (lf 17180917840) (lf 53330676293663)) (node (lf 8523341855) (lf 9298275992726942973982) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329681) (lf 16577839214) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653501) (lf 891790796914212878) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 9445723839029763080212) (lf 4630814725)) (node (lf 103915460010125) (lf 1135014321366990912) (lf 1044956066809086032) (lf 103915460010125)) (node (lf 876623) (lf 9298059832039456702516) (lf 876623) (lf 876623)) (node (lf 7047028777) (lf 5903651734897633214476) (lf 7047028777) (lf 7047028777))) (node (node (lf 1220629) (lf 3178845) (lf 96767761055776) (lf 1220629)) (node (lf 103916265447589) (lf 9150539907251877609496) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241820693) (lf 806222408020246540) (lf 6241820693) (lf 6241820693)) (node (lf 8657952817) (lf 990868890010025996) (lf 8657952817) (lf 8657952817))) (node (node (lf 51131384569883) (lf 1135014318682636312) (lf 8117459195324550135844) (lf 51131384569883)) (node (lf 1548349) (lf 954868679756480540) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1112485875318915098) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 8781370833098833657870) (lf 2023655) (lf 2023655))) (node (node (lf 123158188531870) (lf 138551552344104) (lf 96762392510512) (lf 123158188531870)) (node (lf 96716463925156082222497824) (lf 954865381221548072) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 141302345474209) (lf 1112510066856788028) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634616894) (lf 8707863079980758712334) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1638534) (lf 3309861) (lf 738675006653104154) (lf 1638534)) (node (lf 105015240155279) (lf 1026937276360065108) (lf 8781713149551467921500) (lf 105015240155279)) (node (lf 1794187) (lf 9298194943326812946490) (lf 1794187) (lf 1794187)) (node (lf 16846266603) (lf 6936696424625011425292) (lf 16846266603) (lf 16846266603))) (node (node (lf 116558434312338) (lf 3539303) (lf 8707655924293503942688) (lf 116558434312338)) (node (lf 93696104730989123072213014) (lf 105557411561500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122609976533143) (lf 76973800554508) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007733) (lf 1071933684510752780) (lf 1007733) (lf 1007733))) (node (node (lf 52229017165839) (lf 117657073008668) (lf 122057602613296) (lf 52229017165839)) (node (lf 33538661785629) (lf 1117010363385823260) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135028616763703500) (lf 87966299349024) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 8523833403) (lf 108861181181966) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894341157) (lf 1116987274916986924) (lf 1071953475720052784) (lf 55528894341157)) (node (lf 106115288670369) (lf 1144030862041055272) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162274341) (lf 990900781685899334) (lf 59930162274341) (lf 59930162274341)) (node (lf 9408965512754617893054) (lf 6936696429023057936404) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2080497671) (lf 3522871) (lf 8781442897289941483546) (lf 2080497671)) (node (lf 3288719401) (lf 1026943873429831776) (lf 3288719401) (lf 3288719401)) (node (lf 15906480269) (lf 9150548940839411433544) (lf 15906480269) (lf 15906480269)) (node (lf 139104127639725) (lf 8707601870102859120652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 1071944679627030560) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1026915279751708700) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 12013649934) (lf 6510256201) (lf 6510256201)) (node (lf 1859795) (lf 9445804899425009385484) (lf 1859795) (lf 1859795))) (node (node (lf 105014032031887) (lf 864777999202385950) (lf 14764703812) (lf 105014032031887)) (node (lf 139100905971885) (lf 954849988058611742) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610245099679) (lf 999897534573559844) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727329366077) (lf 846754799835119630) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6912548903) (lf 954870335466537012) (lf 8560181066288524214332) (lf 6912548903)) (node (lf 97926681115943860034904130) (lf 7084387488397454164012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 61029942616135) (lf 1112519965414375528) (lf 61029942616135) (lf 61029942616135)) (node (lf 8658067521) (lf 120956211920916) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 1153002877057794068) (lf 1204363)) (node (lf 59927477755949) (lf 900825487919087680) (lf 1153051255569743940) (lf 59927477755949)) (node (lf 57729259987013) (lf 9372062976718496792620) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498665) (lf 6051198665889813790732) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1225005489071439884) (lf 3211591) (lf 8707863086577828479002) (lf 1225005489071439884)) (node (lf 483379) (lf 1135043454868357240) (lf 483379) (lf 483379)) (node (lf 663629) (lf 9150593984532266614870) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 8707655913298387664908) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981886983952621706) (lf 711652313336627224) (lf 7305703376888051138596) (lf 981886983952621706)) (node (lf 11585104751533025091634) (lf 1008905279020367900) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16846135515) (lf 1112485874916261908) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 8707556835206096961550) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362346521) (lf 116557561364520) (lf 130856648556636) (lf 4362346521)) (node (lf 17114341567) (lf 1035922479140667432) (lf 17114341567) (lf 17114341567)) (node (lf 8657838173) (lf 135801497747504) (lf 8657838173) (lf 8657838173)) (node (lf 139104664395965) (lf 8707754993589701623822) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1171591) (lf 3326229) (lf 87971265249306) (lf 1171591)) (node (lf 846773498580074636) (lf 954873085252239432) (lf 1044957166320730192) (lf 846773498580074636)) (node (lf 1695949) (lf 8412670159695316156468) (lf 1695949) (lf 1695949)) (node (lf 136904835915977) (lf 6936669403027247153164) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 3342685) (lf 10738073632) (lf 46732801187861)) (node (lf 134702859460773) (lf 86864103194652) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 1112473779751305228) (lf 134705007206549) (lf 134705007206549)) (node (lf 7315726385) (lf 1071933684510654476) (lf 7315726385) (lf 7315726385))) (node (node (lf 33537319477261) (lf 9328459804) (lf 1062939679261327396) (lf 33537319477261)) (node (lf 68723839311931) (lf 954873077803057180) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121517887267174711324) (lf 98416626106394) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 113643749955258445950943288) (lf 6936714440123032567822) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2617548835) (lf 878300894926897196) (lf 1062946276330995760) (lf 2617548835)) (node (lf 96718788228420168508112928) (lf 1135009369000722472) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 140752589668512) (lf 12013142084) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985919) (lf 5903651739295679725588) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 122891) (lf 3457321) (lf 103364428267546) (lf 122891)) (node (lf 131404458745999) (lf 1135023663659057236) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448837) (lf 9150593972437638709312) (lf 5436448837) (lf 5436448837)) (node (lf 7315742821) (lf 8560009903114404757516) (lf 7315742821) (lf 7315742821))) (node (node (lf 1237015) (lf 3285391) (lf 8707709967489032486944) (lf 1237015)) (node (lf 1515671) (lf 125351036780572) (lf 1515671) (lf 1515671)) (node (lf 1108007568553853078) (lf 1112511163147206668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023669) (lf 8707854071681992327180) (lf 2023669) (lf 2023669))) (node (node (lf 86440483642843358226989070) (lf 125353654517788) (lf 140749300564016) (lf 86440483642843358226989070)) (node (lf 95507501207548606221221916) (lf 1135030259721961500) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690001951) (lf 990890335050367008) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 127552879132686) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044227608580) (lf 1144021519279570988) (lf 8781641067768174051376) (lf 88255274414894044227608580)) (node (lf 7121298999747529801888) (lf 1135030259721961512) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307497681061) (lf 135804450734160) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841377) (lf 8707583860102396117012) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 113811198828687) (lf 3522875) (lf 8560136011600552755226) (lf 113811198828687)) (node (lf 35737416605737) (lf 1135030260728823904) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 8486529204579442917448) (lf 6376005711) (lf 6376005711)) (node (lf 139104127393965) (lf 103363488743436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893333) (lf 3187075) (lf 8707854082677108604960) (lf 10268893333)) (node (lf 8120639541) (lf 1144008871808172060) (lf 8120639541) (lf 8120639541)) (node (lf 8120868889) (lf 846775145766289422) (lf 8120868889) (lf 8120868889)) (node (lf 2007157) (lf 81373390077966) (lf 2007157) (lf 2007157))) (node (node (lf 7010483411371519295630) (lf 1008913529518686238) (lf 15972810820) (lf 7010483411371519295630)) (node (lf 1135012671898730668) (lf 8264916051025648255006) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9371954918371161194654) (lf 12617932860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658288700) (lf 8560136005003482988558) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745419399) (lf 1026927929504596020) (lf 108857020432452) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 7822320301741961707564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777123) (lf 5903597691702104670220) (lf 131407277777123) (lf 131407277777123)) (node (lf 8657838145) (lf 792714902841458708) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 999880487445594132) (lf 1597587)) (node (lf 59926403915789) (lf 1008911878976176192) (lf 1044943972181082182) (lf 59926403915789)) (node (lf 5436416069) (lf 9150539919346505515054) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 666609715228344332) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3195211) (lf 90170691190816) (lf 1812111379)) (node (lf 1466515) (lf 1144052853146370172) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 9298194964217533874272) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 7305757406889440149516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236557) (lf 878307490654584856) (lf 8707655926492527198244) (lf 18143888236557)) (node (lf 138001528627387) (lf 864793387331960860) (lf 138001528627387) (lf 138001528627387)) (node (lf 14967070875) (lf 990890334245060628) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 6936696425724523053070) (lf 16443416757) (lf 16443416757))) (node (node (lf 87046201075363972919820312) (lf 123154631229480) (lf 130856782774366) (lf 87046201075363972919820312)) (node (lf 12819226783) (lf 864786790262095912) (lf 12819226783) (lf 12819226783)) (node (lf 70925010313249) (lf 999897535378866224) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445872513900345000124) (lf 1044913185855504398) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134610055) (lf 3244315) (lf 720660608143589402) (lf 10134610055)) (node (lf 1062952877763625100) (lf 1117002671837872200) (lf 1062977062656868432) (lf 1062952877763625100)) (node (lf 1679499) (lf 8265006138411358617658) (lf 1679499) (lf 1679499)) (node (lf 136355080093896) (lf 8191048000041778364428) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 83418980840614172431630340) (lf 3277151) (lf 129753110380576) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 963857187447488540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134154714497172) (lf 16577036300) (lf 134154714497172) (lf 134154714497172)) (node (lf 8657903697) (lf 8560181039900245147660) (lf 8657903697) (lf 8657903697))) (node (node (lf 51129237020685) (lf 107214061027356) (lf 8707863092075386617892) (lf 51129237020685)) (node (lf 33539064438813) (lf 1135017065582231580) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766869) (lf 1112479278651703328) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445854497302812360888) (lf 8117306060842591354894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235080355) (lf 954857688331354156) (lf 8191246178216592326704) (lf 15235080355)) (node (lf 106115691323553) (lf 1026930672914726952) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 127555362160708) (lf 15369789603) (lf 15369789603)) (node (lf 140204578824415) (lf 693635711039127572) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1269899) (lf 3522863) (lf 130852219371546) (lf 1269899)) (node (lf 1071961176731410574) (lf 1008923977362178134) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241755205) (lf 9372062987713613070400) (lf 6241755205) (lf 6241755205)) (node (lf 68726792478765) (lf 90169349013516) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671562903) (lf 3482023) (lf 1044923081460056096) (lf 10671562903)) (node (lf 1466519) (lf 139646432772124) (lf 1466519) (lf 1466519)) (node (lf 8120885333) (lf 1071955127001006092) (lf 8120885333) (lf 8120885333)) (node (lf 2007219) (lf 8707863078881247084556) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282395) (lf 136352529055772) (lf 120958896275516) (lf 105014166282395)) (node (lf 106115557187757) (lf 1135032458745249820) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186958) (lf 12013830180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846250171) (lf 792711604306575374) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229502117) (lf 963877534318641198) (lf 8707908134668730171440) (lf 125906229502117)) (node (lf 9445602264933327044768) (lf 1135033558256893992) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134706081079461) (lf 135805524607056) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808577) (lf 738671707312914452) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 927837191354310794) (lf 3408193) (lf 1044919782925172762) (lf 927837191354310794)) (node (lf 4362477609) (lf 1035953267949748324) (lf 4362477609) (lf 4362477609)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413930401964) (lf 120955675049996) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12416393365) (lf 3416479) (lf 8781713116566119088160) (lf 12416393365)) (node (lf 8120639529) (lf 954858784151683100) (lf 8120639529) (lf 8120639529)) (node (lf 8120770585) (lf 98415820800014) (lf 8120770585) (lf 8120770585)) (node (lf 8121131061) (lf 666610815545278478) (lf 8121131061) (lf 8121131061))) (node (node (lf 8191210140627843072142) (lf 1144001176099864606) (lf 122059079008326) (lf 8191210140627843072142)) (node (lf 4362592315) (lf 8265096195010743402526) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 2023504) (lf 1843297) (lf 1843297)) (node (lf 141304224768189) (lf 891790796243107854) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 57727649128485) (lf 1144021519816441908) (lf 122052099571780) (lf 57727649128485)) (node (lf 98531217785703672605851654) (lf 8265096202707324796972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 6936615359831718608908) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969569) (lf 8191147083631627206676) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 286727) (lf 141304224555201) (lf 846758098370002964) (lf 286727)) (node (lf 10920940896786848227366) (lf 1026922978950807610) (lf 1044956066809086020) (lf 10920940896786848227366)) (node (lf 7896134315035445444742) (lf 9371900847131911159852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 8190993956846249820172) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604687) (lf 3178821) (lf 999883785980477466) (lf 3288604687)) (node (lf 105564995961004) (lf 1135032463510175844) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972615) (lf 9298167936022699835476) (lf 14966972615) (lf 14966972615)) (node (lf 8523735147) (lf 140746884644876) (lf 8523735147) (lf 8523735147))) (node (node (lf 50031738740763) (lf 3383707) (lf 11006509092) (lf 50031738740763)) (node (lf 16711688377) (lf 1116988373152940060) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1071955127135223822) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 6051225688587089690638) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528793625) (lf 107214061027368) (lf 15570108496) (lf 53328528793625)) (node (lf 4228341791) (lf 8412724190796216795166) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 16577822828) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719069) (lf 1062927584633323534) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630618117) (lf 3162383) (lf 8560280123490093989908) (lf 4630618117)) (node (lf 103915728511117) (lf 1116998270033264704) (lf 9445777909713082318918) (lf 103915728511117)) (node (lf 15570903238) (lf 7379535397975390371892) (lf 15570903238) (lf 15570903238)) (node (lf 57731139051561) (lf 8707529812508821061644) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161207443) (lf 3211609) (lf 8117306070738196004896) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 9150485864056349065240) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8043744303020015894674) (lf 9298276032309361573990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657952873) (lf 9445579719443640451084) (lf 8657952873) (lf 8657952873))) (node (node (lf 51129237069845) (lf 1026904287253135384) (lf 1062939679261229092) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 1116994970222805020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 1112477079225761818) (lf 68725987057749) (lf 68725987057749)) (node (lf 974935) (lf 8191075022739054264334) (lf 974935) (lf 974935))) (node (node (lf 105563922088088) (lf 126456924258344) (lf 140753461313646) (lf 105563922088088)) (node (lf 70922862567473) (lf 1135002771930857512) (lf 70922862567473) (lf 70922862567473)) (node (lf 141302345490653) (lf 135802303053884) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 8560280120191559106574) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 13490135175) (lf 3440927) (lf 90170288537626) (lf 13490135175)) (node (lf 91277957943850287122137102) (lf 1008922874092453972) (lf 9445732885811436437596) (lf 91277957943850287122137102)) (node (lf 1794243) (lf 9298113878533520130106) (lf 1794243) (lf 1794243)) (node (lf 13355992209000642732130) (lf 6051252709085342334988) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 117110136283283) (lf 3359079) (lf 8117360113933724549152) (lf 117110136283283)) (node (lf 466983) (lf 94560953106460) (lf 466983) (lf 466983)) (node (lf 6376054855) (lf 135799081828364) (lf 6376054855) (lf 6376054855)) (node (lf 13577299093589848621104) (lf 999876089399083020) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1302559) (lf 107215269134364) (lf 108863462883376) (lf 1302559)) (node (lf 68723839311925) (lf 1135023662652096540) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008927827197329612) (lf 1112492472791433248) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8523849851) (lf 96766553096206) (lf 8523849851) (lf 8523849851))) (node (node (lf 29140078370853) (lf 1026915282369413164) (lf 999895880608383024) (lf 29140078370853)) (node (lf 106115557105825) (lf 1035944469373550632) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930430971973) (lf 135805658841156) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099734106302) (lf 9445426601454356086804) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13691363466) (lf 3359031) (lf 8191147086930162090010) (lf 13691363466)) (node (lf 35737416622125) (lf 1135024766928781398) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315496973) (lf 9150539933640156676168) (lf 7315496973) (lf 7315496973)) (node (lf 110016824868412175078228012) (lf 8117306059743079727116) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671546503) (lf 3252619) (lf 999887084515360800) (lf 10671546503)) (node (lf 2023591) (lf 900814488306286620) (lf 2023591) (lf 2023591)) (node (lf 8120885321) (lf 1112477078420455438) (lf 8120885321) (lf 8120885321)) (node (lf 2056419) (lf 9445777877827245113356) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326799) (lf 878296495940796446) (lf 140750105870396) (lf 122606352326799)) (node (lf 106115557138605) (lf 1144050653250650140) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025162911) (lf 98417297195044) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492573) (lf 8560081961807954444302) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125356406571173) (lf 1135014320159031342) (lf 999902477678051388) (lf 125356406571173)) (node (lf 1728707) (lf 9297942734051098345516) (lf 1728707) (lf 1728707)) (node (lf 1099008066820260004) (lf 1112519964609069148) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889590881) (lf 103364025614356) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1204359) (lf 1157564759124213952) (lf 990873288056537108) (lf 1204359)) (node (lf 26941055082509) (lf 1135009370007896122) (lf 1153043558988234820) (lf 26941055082509)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9445372553860781031436) (lf 1908841) (lf 1908841))) (node (node (lf 5436088333) (lf 3293509) (lf 1153006175592775706) (lf 5436088333)) (node (lf 12886352046) (lf 1117019164512288870) (lf 12886352046) (lf 12886352046)) (node (lf 14966972559) (lf 9298276022413756923988) (lf 14966972559) (lf 14966972559)) (node (lf 131407411994799) (lf 8117360102938608271372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120409073901723) (lf 3539327) (lf 130852890460196) (lf 120409073901723)) (node (lf 34638710399003) (lf 864790088797028380) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087579) (lf 12013699092) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 693632413309550606) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214830105) (lf 109960491499560) (lf 122060555403356) (lf 2214830105)) (node (lf 12953575611) (lf 9372080983420424912926) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 17181335680) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224522429) (lf 8117459183229922230286) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1105927) (lf 3178773) (lf 9445732846229017837588) (lf 1105927)) (node (lf 130304812884133) (lf 1144019867797536832) (lf 1062970465587003472) (lf 130304812884133)) (node (lf 876635) (lf 9371846808334429126708) (lf 876635) (lf 876635)) (node (lf 66527500509225) (lf 6051225687487578062860) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 3195229) (lf 103364830920736) (lf 29139004497941)) (node (lf 103916265447573) (lf 8265105198911463276568) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 1112467182681440268) (lf 5704818709) (lf 5704818709)) (node (lf 7449747505) (lf 999876089398984716) (lf 7449747505) (lf 7449747505))) (node (node (lf 18143888187405) (lf 1144021517937393688) (lf 990882084149657636) (lf 18143888187405)) (node (lf 35738222026805) (lf 1008911876090232860) (lf 35738222026805) (lf 35738222026805)) (node (lf 105181121531399715726983244) (lf 846775146571595802) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023639) (lf 9445453619753585475598) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079192) (lf 139651063988264) (lf 990888681219326000) (lf 1008911880453079192)) (node (lf 96718788228421268288241712) (lf 1008908577555300392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668572) (lf 1071960077420576828) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711701987074490430) (lf 8781650056275731136526) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13423018118) (lf 3375401) (lf 8191093043734633545754) (lf 13423018118)) (node (lf 131404458762415) (lf 1035944475614822484) (lf 8781713150650979549278) (lf 131404458762415)) (node (lf 1925259) (lf 9298276008120105762874) (lf 1925259) (lf 1925259)) (node (lf 16040943843) (lf 720652910756888588) (lf 16040943843) (lf 16040943843))) (node (node (lf 954862087250813074) (lf 3539307) (lf 8781442900588476366880) (lf 954862087250813074)) (node (lf 1515699) (lf 109955994943516) (lf 1515699) (lf 1515699)) (node (lf 1108007568553951430) (lf 135799081926668) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 958563) (lf 1152998479011381260) (lf 958563) (lf 958563))) (node (node (lf 17044242358287) (lf 117660831105052) (lf 127555160834096) (lf 17044242358287)) (node (lf 68723570810925) (lf 1144031961552699420) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232471756) (lf 98417028759584) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114833147) (lf 9530114062) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 1116999921515298860) (lf 8191345257408394657840) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 1008923970718318632) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280612) (lf 1044943977214443590) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2105473) (lf 720657309608706068) (lf 2105473) (lf 2105473)))) (node (node (node (lf 3154370575) (lf 3359035) (lf 9445525683944693301274) (lf 3154370575)) (node (lf 3288719401) (lf 1035951072684589152) (lf 3288719401) (lf 3288719401)) (node (lf 129757137707148) (lf 8412724213885960978504) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590605) (lf 8781388846397831544844) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 3449251) (lf 1153009474127659040) (lf 1253401)) (node (lf 4362543157) (lf 1035922479140667420) (lf 4362543157) (lf 4362543157)) (node (lf 8120967253) (lf 16577052686) (lf 8120967253) (lf 8120967253)) (node (lf 1859763) (lf 5682263785514463297550) (lf 1859763) (lf 1859763))) (node (node (lf 122606218076303) (lf 954870333990141982) (lf 14898937924) (lf 122606218076303)) (node (lf 864795044787683500) (lf 1008893184392364062) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 140202699579551) (lf 1071955128611618852) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 7305757407988951777294) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6912598055) (lf 963877534721294388) (lf 8560280145480326545468) (lf 6912598055)) (node (lf 97926090784102505085681668) (lf 7822257251347178405932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808365639) (lf 1153057310131617900) (lf 61029808365639) (lf 61029808365639)) (node (lf 8658034785) (lf 127553281785876) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335435) (lf 3326211) (lf 891794095449096212) (lf 1335435)) (node (lf 59926672416781) (lf 900827140743299136) (lf 1153052355081388100) (lf 59926672416781)) (node (lf 5436416071) (lf 9372080991117006307372) (lf 5436416071) (lf 5436416071)) (node (lf 8121032807) (lf 81373255860236) (lf 8121032807) (lf 8121032807))) (node (node (lf 1225023082331373582) (lf 3227975) (lf 8707908122574102265882) (lf 1225023082331373582)) (node (lf 1482931) (lf 1135043458626453624) (lf 1482931) (lf 1482931)) (node (lf 663625) (lf 9298167937122211463254) (lf 663625) (lf 663625)) (node (lf 1076488969238724782) (lf 8781442889593360089100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 981886983751221386) (lf 107212584583192) (lf 792723699739787300) (lf 981886983751221386)) (node (lf 94905178124558541550665754) (lf 1116991671687872540) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853147) (lf 891811142442729492) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 6051252710184853962766) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830169) (lf 116553870237736) (lf 140752253354076) (lf 6509830169)) (node (lf 12819325103) (lf 1116987273641295912) (lf 12819325103) (lf 12819325103)) (node (lf 6510321697) (lf 98418102501424) (lf 6510321697) (lf 6510321697)) (node (lf 139104127525053) (lf 9445624756539425865742) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1237127) (lf 3375385) (lf 6493974574551758274586) (lf 1237127)) (node (lf 1062952877965025444) (lf 1008916277022687304) (lf 1062971565098647632) (lf 1062952877965025444)) (node (lf 1679555) (lf 8412724202890844700724) (lf 1679555) (lf 1679555)) (node (lf 136904835899593) (lf 693631312992616460) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 120957017227296) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 783713199668314140) (lf 134702859460757) (lf 134702859460757)) (node (lf 134155184283858) (lf 1112477078286237708) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657936465) (lf 1152998479011282956) (lf 8657936465) (lf 8657936465))) (node (node (lf 51129505521677) (lf 13086556188) (lf 1071946878650286116) (lf 51129505521677)) (node (lf 33539064504365) (lf 1008916274136809500) (lf 33539064504365) (lf 33539064504365)) (node (lf 105181121531399715324264476) (lf 135800021450778) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141303956283625) (lf 738668408778031118) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6644080675) (lf 837764098019508268) (lf 1071953475719954480) (lf 6644080675)) (node (lf 106115691421873) (lf 954868679756480552) (lf 106115691421873) (lf 106115691421873)) (node (lf 140752589652128) (lf 16576544836) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358887647) (lf 84672327663636) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 221195) (lf 3522857) (lf 10335322138) (lf 221195)) (node (lf 855780697969049742) (lf 1135023667417153620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241787981) (lf 9298167925027583557696) (lf 6241787981) (lf 6241787981)) (node (lf 8389501035) (lf 8707583855704349605900) (lf 8389501035) (lf 8389501035))) (node (node (lf 5838675991) (lf 3375473) (lf 8781496943784004911136) (lf 5838675991)) (node (lf 2023609) (lf 126450682626076) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 1112516660705427468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 8781641047976964751372) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550765582) (lf 125357412614172) (lf 12617023548) (lf 86441664369572614550765582)) (node (lf 95509714830349899919622172) (lf 1144037459110920220) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701855) (lf 1112510064977739808) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 129751902421006) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517413499043) (lf 878300895061114926) (lf 9445723854422925869104) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 1035953265466703912) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134706081112293) (lf 122057803939920) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 8781370836397368541204) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 783713206178758790) (lf 3309885) (lf 8707709964190497603610) (lf 783713206178758790)) (node (lf 3288703017) (lf 1135030264486920288) (lf 3288703017) (lf 3288703017)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598604) (lf 9395798028) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10805780631) (lf 3219847) (lf 9445723845626832846880) (lf 10805780631)) (node (lf 4362543145) (lf 810743593928343580) (lf 4362543145) (lf 4362543145)) (node (lf 8120967241) (lf 1112492471583473678) (lf 8120967241) (lf 8120967241)) (node (lf 8389599349) (lf 6493920524759159963662) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191075032088930599054) (lf 1026907585788018718) (lf 17180917828) (lf 8191075032088930599054)) (node (lf 1135011022429913260) (lf 9371720695450234617886) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9371954918371161129118) (lf 1466436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792886373586534460) (lf 8707709957593427836942) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15503581351) (lf 1035935128759353396) (lf 1044943972181000260) (lf 15503581351)) (node (lf 1630279) (lf 8265042159511796252716) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 6051171644292049518604) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304359002361) (lf 7305703368091958116372) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1044916484390387732) (lf 1597603)) (node (lf 59927477723149) (lf 1008913531800387648) (lf 1062958370958999622) (lf 59927477723149)) (node (lf 57729796874309) (lf 9298113871936450363438) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032805) (lf 7305577262904345001996) (lf 8121032805) (lf 8121032805))) (node (node (lf 10134659219) (lf 3244363) (lf 6493992592248802672672) (lf 10134659219)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 9298276029010826690656) (lf 14295916691) (lf 14295916691)) (node (lf 7449976937) (lf 8117414146134136815628) (lf 7449976937) (lf 7449976937))) (node (node (lf 33537319477275) (lf 954870333587488792) (lf 8781442902787499622436) (lf 33537319477275)) (node (lf 138001394393243) (lf 900822184887795740) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 999897533499818004) (lf 14698569883) (lf 14698569883)) (node (lf 9298276040562678857908) (lf 720654010268516366) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 106113677910169) (lf 123158389325864) (lf 129757942218856) (lf 106113677910169)) (node (lf 17114325167) (lf 954858784151683112) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 1112516663121346608) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513899808129212) (lf 1062927584633421838) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3293467) (lf 8117288053041151606810) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 1135017070347386952) (lf 1071984262045827152) (lf 8707709976289488437388)) (node (lf 1695939) (lf 9298059835337991585850) (lf 1695939) (lf 1695939)) (node (lf 136355080077512) (lf 8559982881516640485388) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 130852622024736) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 1008893184392282140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 806241099718197260) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657903665) (lf 8707754992490189996044) (lf 8657903665) (lf 8657903665))) (node (node (lf 51131384569877) (lf 107214463729692) (lf 8781650068370359042084) (lf 51131384569877)) (node (lf 68723570860077) (lf 963886874261880860) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928845) (lf 12013797408) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410315284664) (lf 8191093037137563779086) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1017911383462019235) (lf 954870334929666092) (lf 8560181059691454447664) (lf 1017911383462019235)) (node (lf 141300197744817) (lf 1035937872303685672) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772475619) (lf 135805256138820) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824383) (lf 693635711844433940) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1155085) (lf 3391797) (lf 792718201376342042) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1026938372113596502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7315497029) (lf 9372081002112122585152) (lf 7315497029) (lf 7315497029)) (node (lf 8389501029) (lf 6493992581253686394892) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893319) (lf 3539313) (lf 1062937480237973536) (lf 10268893319)) (node (lf 1564839) (lf 783720896249823260) (lf 1564839) (lf 1564839)) (node (lf 5839167513) (lf 1112519959240359948) (lf 5839167513) (lf 5839167513)) (node (lf 2056439) (lf 8781650055176219508748) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326811) (lf 138547794247708) (lf 122058407919676) (lf 122606352326811)) (node (lf 139101174472891) (lf 1144039658134208540) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 806241101328810020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846119099) (lf 7305703364793423233038) (lf 16846119099) (lf 16846119099))) (node (node (lf 98967590576290) (lf 1008913530592428078) (lf 8781695110963702595632) (lf 98967590576290)) (node (lf 9445602263833815416992) (lf 1144052852273938472) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099008067021611234) (lf 130853897093200) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 8658083937) (lf 738671708118220820) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 7600842271574514024582) (lf 3440961) (lf 1071941381092048922) (lf 7600842271574514024582)) (node (lf 4362477609) (lf 1035953271707844708) (lf 4362477609) (lf 4362477609)) (node (lf 5302181903) (lf 9150548947436481200212) (lf 5302181903) (lf 5302181903)) (node (lf 9298226494919463764140) (lf 122055186694156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416458905) (lf 3441021) (lf 9445795903220870905888) (lf 12416458905)) (node (lf 12953526453) (lf 963865983540641820) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449786155080) (lf 135799216144398) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8389566565) (lf 8117234003248553295886) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 129755660517446) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 8412670147600688250910) (lf 4362592303) (lf 4362592303)) (node (lf 6510338141) (lf 14765416540) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 78070694838286) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10920724719606218145828) (lf 878307492936286266) (lf 127550328799300) (lf 10920724719606218145828)) (node (lf 127007486189767) (lf 8412670155297269645356) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 639588117464072204) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969537) (lf 8560081965106489327636) (lf 141304358969537) (lf 141304358969537)))))))
set_option maxRecDepth 524288 in
private def p40172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x486a912c47708ea48929bcc09d016d4dde75c80831f194dd600e8450a69716ac9a553738f8615da9b8c0ff00a14dbe3db8698a6db1c2c3d0536b8eaa0c929b4c3e90de54d9e18283d4a6cb160c299536381fa0baa9b0c0f90095209643c88249093235442448af91ee22ba9afd28f0a654d7628887b70b4e15da9adc7150f354d5602c9354a6b3017405092b6a6af016c9aac03500f1019e235805b00cd4d4e397872b0af54d4621c8435269f1cbc3958570a69b0b6c3778606a6971edc2bb477d8efa1e24379534987820f441755347886e10f49a2c29d053600829a1c5930b4243c299ed33d2686161c2c99246a6874cf4919857f24754cf62c4859f0b2a48aa98ac0fd009d4b960b0816505d5234e0f692548af322fc46945758af211042ba52c581ca13423e4c72b07364b92191c72b0f910af614c8361057e0af419181d701420082517c7470e461f4c34687aa9457017414c933c8fd34b143f48a2b0fa228ba3f4c7dd0fd22a7254ad315144e1fb454a53419c9604ac863533f8b52152a451c8a308654cf61cc83228e7f1ca439f47438e521d0a99dc06f1e8d26de4db8941067e24e24dbc34106a626da98bc05900b63d1c7398085229149ee12b81f70d2528760068973860a0122491c44d088a15dc0c68570920b4c5c482491b8e5249ea0ccc30924f5063602e805b072603a40ba4187830e28744b98922830f061c0c6891a830f06640c353398cee08e218bc295020a0c5a99bc295062d4cd602e805b12fb0b54168817492d70df41c1896b10ca25f2999c90712094cc66fd808f1ec14cbe2878153021120a6414888991ee2222996c10924da2072995c0e92653126c2694915904a21e4448488391062214481486191de2182437c90710dd06360c6891492e706140cc8972a64f0e7412b53259dee3fe40428e18a647021486c4fbd82563ef2990c061020a384298fc5d10de54c1e97e82a8a5c31ca49704a9995321f7c53852d5873e1a5a53cd2d50fe21fbc50e44c194f21302982c7ef260d49ce1669273109d29e69828a78a63b0504805530f827e38ea432c39b261d206640c886485530a4c154531b8e561d3c3e252f1815a017402c92f100ba0164097811b026638ea98cc29706d20bfc38b82bea62f241c47453158fca1fc45155313a606081a42ac8dd10a94c4602e805b0ad605da987c05d05321d6c195530d9c9239f40908e3094f328bc3f98a78a61721fc476c8ef11d94c26389879ca60f1f6453c485b80de216a4b6c1e30479061e0c3896c85870a5c16153058fb61f7450e52eb80ba0a64975530390aa23744785301852e0bfc15f52ff8666041481c4fb59f6a04a47e652fd90be23aa97dc9c30fce27420bdc0dd072605d20bbc17705c205ea978d2f1027a4be60938e2ca59f0e849674fbb9f7604ac80452f78e2e1e7297ac7170e9e1e72979c81911054bc602e80591ca63f44091903ea5df4244769811d21e54bb62dd85dea5d70e3c19152cf80ba016c07492cea5d31ca438692e705a61cf2470c7290e220c0c39e481b9036238436952e78b76182242fc8fd10bd4b963ad87c890cf206c43382cca5c721fc429c8ef10a5231e48388c6a5c31c2c39e48db91ba236a96fc1371f694b7637582eaa5b71d3c37952d98e360b0296bc24b05d51e663a7879904521e7296aca270fea29c2969d2d30fda1f4c51752d394561f8454e52d1825604747e852cf8ade05fa966c2990e561d6c37949b3936607240e389f29367271c0e589b2a5970a5c15e42c1852e0b02964c059258f44048a8821d1ce54b1654a8a990fae289a961c21f22850c5614a8314a58308e41b381e284bb1d3c3e3425b84b60b7c12e52bfa57602e295ec1b903f54aee446883391aa20ca95cc49b09794ade28b8112a56b05740ac81170f470a6419286df05d50aee14b82ba8f3f1e8c36b879ea5670a643aa8328a5631cbc070849b09a12f4614c8322933b1c543d04995933a26a427789948bd31ca45e845e38e5a07cc2e0860687bf178c36c85e887b70f7c16883da9ee7381c7d281411ee54abe38c85dea55b20041ca87c8a557016403352a9879e0efc17552a780b208c4236806891a32344445c8e711154a9616f83d6a54711ac03352a1860e1d0a453c88911ee229a42dc247059a216c477886888130f9420444c1953229c43f18a26897312e436d84c0a53f1b5c37484b6955b088c0344aab95562ab455884d915654a7606484bc97a70c243a14bd186121d025e7cbc317a22f4c26c8bc897872f0c5e784dd17892f0e27184ef17852aae5548aaf09ba2aaa554c4e309de2aa294dc05b00f54a660fb85bb0c0d4a5e386873aa52b0f8444383ef09521532949c2ff07b14a46410928f91aa22ca946c3e108be173401683f0a5171c4c37952898c921142943c0f901954a1601683e107e2074c941c88f109b22fc42652818a321bca93fc39d05d549f628e8450a4f71c2c39f5279805a07f42e581cea4ef0c141ee489391ea224a93ac011009949ce4838866a4e30e44130526b87421d3c935482791ea209a937c0f705d549b647a88389097207c473884aa4d71cac2b587f90f9149a6246869aa4cf0e6c3ad8326a4cb124403f52638e561a44930c1f70c19497e308862317b5497630885b90b9d496e1778293039a0d0c153525981c2134292bc2ef065e0eba92ac5b90be1) (ReplayFast.packedGroup 6 0x1e72a25c435088619eaa24c079007a0baaa23c49b09a151164469443906602faa20c5c50cf550fe324867aa87b123c2bb410b8a16042aa1dc28b27b60a44125926f269550e62848530a4df03fc9375437899a03b2a06c509281950d6a1983eea863172c20a9430a85f50bc1f854339126221aa18c3f10bda50be443889307f950b63998c84a857176433d54298abe509e45e8898a84b1c543ce5413a826507aa11c22300c950863db8570a83f02740938108864f1d7c193541d81c6039c010541b813a0422a0cc15d022e0c9446294178dd21b5ca0ac4bd0a99197623580688cb712c401584630cba196c29a88b327b9504e41c93dca823003c025540f910e142c434540d8afe14c293ec48d24f9502e01d8020a8130c04965540781de02e2a02c4352555070e9ec8048801702fc0e1800aa807112c3495401847a0a429ffc7cd10194cb60dd932ca7fb0f4c0d353fb87a606ba9fcc4ab07dd4fde0dc8020a7eb0f4c14753f390ea243a9f8c13d0046018a9f7c603257923de28e88f6a7bb12c41fa53af8f6e203a9d6c50b013a042a9ccc5ed07f94e0601d8048a6f702840895373877a4f729b5c0f900914d76128929a905320a4038534d8a1e23f29a5d3dd00914cbe2448406a65b174c2fa85c2902b124403e41c5838a2052968c48b008201fa95ac0a101994a762fd81faa52b006c065525784160a4292ac5f908114896245804100f12ab614c93ac9553118494a490780ba4ad247ec023265923ee24893ae91ef12349a548f589224e02477c48d26e5239e02b932e91a71c9446948e582464b42471c71d2539237602c8aac91ab13ec55447ad8e4a49522f9c7250be517c639285f087df0f841f743f387c20fca1fac3e107e90fb61f083ec87e30f841f84319852a0c62189c29506251cd639087348e471c8c3d647af8e461eba3d4c7230f511eae39187aa8217015c08543f987c60fe21fec3e307f9042602b8108854f0a4c15342ab85260aaa038c05500e10fee1f183fa919f0df492b406380a6018a462c29926d52216442937a9187123c9cc488588e6489243cc48d26b921d6442887490bb221442e4857910a215a369c8ef0da5205e4778816801721e4005484190f2210241ac879106921ae47b886a917f237446248b791fa238a455c8fd11f522a647e88c290e323f4438484391fa210a42cc90710b12116483884490ef22fc43b48a191aa22aa44fc8e71151225e473889690d323d4434481591ea205244ec8f5116d1b4e47286d28c8f233c3234433914210ca44dc89f086521ae44e843290d3226c21942cd90d60b3240bc8690599002e40b800a902b205400552e980ba016c0bb52e7a55610e408941998e520662517c38b145d4b1625192c484bb1cac12e46318c624ba295bc72d25cd4ab639592aca543017495b52978e524a5a94cc729254149963969298822b017408a411180ba044208bc05d022d046602e8118881b0f94206407780b601da930c05b24c901fe02d807e8f8b1cac3e2432b85320caa194c29906511f3639587cc8f8f1cac3e3411380ba044a253c3e7094d019602c80648e831ca43a0473d8e521cf239dc7290e751f2e39587ca81570a7405542bf852e0afa304c72d0c11496e39692608c1b1cb430646058e5a181292cc70724b5181e39686068c171cb4305440b87ca102a203c3e5080d170e1f485c2837f0a6c0df407980b601e2034c05900d125ae3979258899f1cbc26744d78e5e135a268c72f09a1135639784d480f7124403d46e58dca4d321c0c38112d522f646a88bca65b014c091809d265a018a9f6c60303f503ee17580fb27d70ac406553e9891211429e4c51527914f9e07f8048a7cb131c21983fb113a23dc44a53e3886a11042a353e184924af29efc24905d54f5e07c93d6a7bb0f349ecc03727b14f6e1de824f051d4f6601c82eaa7af03349eac00f00914f4e042915a80f7016c01f825300f54f463198692a79f1c4c3d053cd85fe0c1406553cb82d60baa9e4c5130de54dee9bd847b08fa48e29e3c281158d4e569e3813527294f1e7288129207921b6166888510d94db6407936d102120ee47b883aa78b4f14096813920794f16872811f21094f0e00d80cea78318fc31e85bb0c194efe39b8812a733016c28e816f27314ef69de8e4d1c6a048474f53bda77a047409b9072a77b43440959038a777085c73a4dab9b5636b417553b987ce11428f5d1e50ece47aa9dbd3b7025a04fc77753b79dfe049478852678532499a9daca1f14621f6c51448b3916623544465399a732044a9d9c75906454ec601a8048a75f1ee412a8698a75b4dac2a5432785320e6419353aba75604d408f81391c754eae9d58141025a38b29d5ce53025240fa5e9c72917a54ea614c8326864b0a6419244d38e5e134a465c8ef11954e9e0d681a9060a0f5a9d2c0fd00914e8e39c880c91c7238c36953a1814203429cfc0dd073a05d29cec01103c14e6e00881dea733003c03c5397811a3b129cac11f1c714a8e02c92a2a727380c9c8c08d1e454e3e2cb8530a71b0b841ea532b8e5e4caa9c5c80f10160c1c1ea483191ce20c241cc83911ea221a9c4c10105a609629c3c03525354e1601a804ca6531cbc99453838ca2193c379538182ce4d2a03ec05b00f94cfe288933ea6ff4d24175873910254df60f182b105d54dee91292210902)) (q (ReplayFast.packedGroup 6 0x22c66755a78106024467f55a58f1e1522ad1c3cb0f1e0dca65fccad197d568622f85c7083e0fc2acfc91500c54a0e73080851e69365e437831499e320e40844cbf9b2e33c40428cbe995b32b4041809119f932b6665808b19594066755808b1bfd39ae1f881d5a506075264ac5d1279131c66f9809d1be131b62ff840c98d71c741604ab39be2022c7104ab195623a54705808b1d952ac655891cb010a3da2558c09101063e7a557d01f08224062553ce6b0b9a3b8a552c08b1d252a8e0488f6689fb13f476484551d6113f6230845b23fd13a63c387190a91138627084e909fa2a942718aa689fb13ac2728c7089d313846358aa309f631b2270c4e109d22abc27b8ab089d313f427c8c9489c3138427384e915655676019847f00e130fe1a88339187d566e0418f7eab3300acab25591962a2c8c19d8b54977b56445de54a7889610e433b48198dfa529a3bbc70306a20aa43bb88191205565e47688d8ab2b21bc47c4bdb8c56186c63c462d8c3218a43168bda9acb1cb4395869298ff18d43a04aab8b8e17246b248d59556235463f84e509be321263fcc7f09e2325246ac4f511aa13ac63d55938c664adaa87c0d3019a0a5ca8755918c5218b43108bd8977b2ef4311862b18ed2ef65e0861f1779563e2638e90ab1b190c23b8868a96b03bca5a486b8a1211d4435454f80660ff22a4c5490872153aac5d28f0a6d56262638500ab0f045ca9d81128ac31e9c2b05585913a221aac1c4c72b0300cc1fd557f8a3a057c2b953ada75a02fcabec33b0a6955ee3b78534a83f142ca0f5579895a5032abbc49126ad55d64598534916b210445a5573903a018aab8c3ef2adf22cc298556d81420574ab5d56103854d2e07c83bd269555a603b824924dd559e23692aaa8335064089556588aa0fbaab1c42700a1558607e82af0195557ea029386aaa70bdcaa954eb88da53aaaaec03526b91a0636b873e8cf319e421d8680aab71d3caacc5652559555e28e8114aaab159495686e912d507c6010934503e20baaaa9c20725c74b8c1d9527f8dd61b7c0fb927e8ea31d443a98450aaa30e2c3d5554f84aa059403e5255884a00ec92a554d88d6151aaa5c74d266d4ea61c793a8aa931c042968774a8c30104a3055478e8e1eaaaa2c6d50dc612f2aa1c6490cf955063a78322a6cb14249b2553f8a22123422852698f6e49a2a9ec4a7291954de42a8862a9e353c49bd45cf840254dc2e7553b87322312a9cc44b0cf554de4548850aa6b112c2a355338b4e5082a98c4c3284154be0af81a8a8431234a10552d88664a3c297552b82be4deaa94c7290c71522e340867b0ea2522aa93c21d22c554961128290aa470feca7384e501715486247816700f1547e3c585ad0a96112c33b551d82be06b2a8dc3d305215466285886aa87b059ca1e55178bfa0baa93cc02d0b9649e494183f0aa2b121c20455138a3a05f2a88c6490d3153fe38d94feaa1f027c175550da9c603749d841cfa506073aa85d3df2a1305c403c55078b7a07c40df5505891e01e2a81c02d0b9a0fd2a80d29f064953fe0ee92caa9fb1edc34954fba6aa0e749c354f9891e05cc9aa54f788ba12c4a2a88b32871529e17a87348853027401594a7257620bc214926d021153d622f83eea9e7152c2a387150ea21bca1cdc75b07361f1aa78c399022d51560159454a9df123c0b79354a9db22ac3b954eb845601a2a74d28f0865539e27684d907f54e3e255938ea9c700d4a7193de82db05ac0b694e585d6538e07e93b0914f0fbc4538500a9c3143c2408868a99b00d4a6693b0a9bf028401081b905d605b41268076a9bb0474287814b0abe22e445d883b112e042400283faa7bf01e49ef929aa9b7129c37954d9884e4e12a6bc301057d4aee25794a725760fbaa47d48f00c5535605c88351169534e129825505d55346259948ca99f05c40b982eaa99b01e494d80fd01ea4f7e1ce93dea997128c26954398b0a50e2a64c0a1022d531e22881170eba0c92a62c0a32987132425354c183b60082a5fc49100f14e6623e9398a79705b49e554bd81424dec2a694bb822e05b446254b987361d6c19254b781fa4f62a5ac09b017152ce00881e2a963219c4278206a95f132c25354a387ca528aa53c4af294d52b607a82eaa957011417554a9813a02e2a53c0f1017152962348791096a153293ec05d24f951eea3d86f2a4ab122492a54a38c924fa2a50c8331041527e3c5891a838b071405f547d8e2251f2a4ec15311f92ab65568116a9370044a42549981961c74066549782ce123c9ab5495892201ec9729356a92716b42a5535d89224d72a48c6710521523e48a83f0a91b1934a45c64b0de5522606580cd0e3a4b2aa43c5ab168152160ef81e10bba0afaa41c8971161520626383faa8ff4f24379864d08a151d602d84910c921764a3a543188fa50c2a3ec3030e7d51ee05184a6a8f3006c0f05477853e034aa3ad32d28d551ce0ad807ea8e3147c379546fa5ca0f34147546d919222a42e7546b88d219dca34c79127731dfc9e493b90de5519e1cb88c4a837048ca0d54658c92089433d545588ba5152a31c49126a95186245929aa8bf12bc1f7545d882a515aa2dc46928b31e2c33b54578b960fc2a2ac4b107dd50ee112943aa8a7204c408874f0f9951461cd875b0f994c7e2eb931ea89f16ec303544d8fee) (q (ReplayFast.packedGroup 6 0x1f5c54081991509063643f887b10c2214c99982a9040e4c1437e860f0f9e1d0c54040f3a5d215444d082f704fa017402d80f3065a0db41b08a85140e25541be8191075a21ec999965915124c4496783a114d6297c0ba84e501ba249a079c0591456281c4aa8191066620dc9e98e4c81ab268402e8059002e016c07981c103c60d9cb17823b140e098c142829513c207ac1c2884512ee06341c9817514be035406e8727124e0bec93995e0908b01bc941883780b63c62079c05d00b2016c11c823d050a0d9c1ae83b713c227cc503895503d60e14079897700de060c0828f0481e70bc4149805d00b606340ba8a5f01aa03743938867124e20dc0c780af01e505ee02e805b2cae21144d9817b12ed26ce4e38d9713664a0e0c18954908b271cb25801703c24b24b2b8a21050e21144b68977031226cc10e90bc93670164724496d80ba016c9cf4845802e078402c805b108a391c6fb808925a5211602d909d06270204798414392da288442289b3028629ac00b800d0626088402481e301fe03e415f871d25050c4e1898059136608f44b68a21028629ac226843d00ba25540d880ff01f259747108e39024e3b142a5878f12363b3c3f98a80acbb29ac2c9844d087a016473e859f0a961e3c7434313828629ac24c8059136608f44b68143065a098c510818100ba595c07c89552cba59241b68a0713e60df417783ad10fe21ec430886f06260aa47df86fd02562a0480d878f03310c4e0918312acbb2554535844d087a0174542854b0a564214091901aac4f142c47e49b3938e26cc6cbc06112a926ce0a18a6b1b2e25b451092d31342595c07f80f9136631ac160928394961c442778a809367271c535844d087a016402d89f313660d0c941859f0b2639c4b1f8e66a5a7016473d4d97802e07824b6ca1d12da271cb259317138e050c53583d3078e4bac24c8a0722b60cfc8c68a850fde246c540496d828600344b68977033e01224b6ca6b00ba016c6cb828512da2784b17849900de281c78792c1820a25526cbc059002e4b0411d4143801a050c0d28048908b268413e931690874cccaa342cb9b2e21ea0aac68d0fc21d34aa8414394420a0c00689a1262e0a3c0248a212cba017402c805b034225dc1c08955028608840a28a07066604148ad8f0b010a38d20a2c05d2c4d050e51082f70506060402c823d065a0eb443f887b10fa214c99988451156050c0a28155020a04ac503886506ca0d845448a8525a627cc3a387030ee9055602e805b02aa3c5478782cb0d66081a0a2c059047a0174042966120b1050e17b828300b208f419683ad10fa210c43d93332cbe59840a18145015a148c25684b9149559860828153140e21941b28a892cb22a12b2fc05900b637e2b2ec017138e592c0f0965725920694148565b873e1f2ab2cc7d70e471d1c3915657801a0122b2ac3970655594e14089a092db016400b83c712d959463f683b4ac9f0e5c34c564d802e51f40f1564b84ee26823ccc70b0f31592602e83652565591e43d9645a6661eaab21c8ab11d5212e42581d2a5f70d9c1b492faac83017402d8177089a11140c688070ff615c2b1fc78f0a954c163a6872295334c1454c563d8e9a155c39156378e2258daaeec8172bb958ee1c983d8830f06049748186a5c70bdc9718200ac730c0c15f563786061d02b1ac3030e224b2a97dd2fb139958ce227843d044a19f2b18c40d084d58be1ad92ea948f295453a852d148d58b63c6867cac57214c1005629a666213ab13c39717a158963cb867c94ab5894294852b14a958964a4852712bd588e1f283e72b7158863fb891aac3f056c97392ab001e10d403c561d8e1e17a2b0dc7bb02d215dab0ccbd30091585e213804aac2b1e5437956138bd206c2b08c2ad03bd583e1168068ac1b0c0415d560b8126437ab04c03b009921ae22b886aa73300cc9cc5607849649bab02c4490041580e1289460ac030864031451f81424dec28f92a12bff526425b80ccabfb00ec20455fb8b761812afcc0ef0afa06baafbc3c7036157d60ae81a6abe70574a8055f1844e0192af7c0a502b2044aaf6c2b303bd57ae1e58378abd306e40ef55e7813e03d406755e58bba17543795539887254e2af1c2f50555578617d81fe90db0a541c3886c8be716e42f955df86d61e7a9bac05d0a420c7c9ba55dd92161c8aaedc5d908da08c4a1f55d983c2079c0dd82b50de508ce236823300d1575e285812102115756230802707dd574e1f788b30a5d574607484d0ab9f176433c55cd82ce4892ae5c8b12b93222c1f655c78f1a19e2ae2c3c3052152ae02194aaab8705bc08c55c181ba15caadfc8ef0c1956f6a9b82aaa7d30f949f455bb860a0f62adcc0e109a556de0e481cb06b14dd69ba8116ab6b045c0898399064956ae00d81e2ab0352cc024551588fe56027a1c125013a239a7a0c56b07421f2a612cc251e6e3d042e38f42984b30942e585cd1f6130967c385c91f092fae269951509a10316062802097d30d241a6833d18492b865f48bdb15c20cbc5724bdb97d20ccc19c8bea9783087cad54bbf97b62f0430b8bbeab670894aa155b188be11547654bed89a210325f4cae317d20d145f655af84264b0c8a855a385320a5cad1558fab1e3a2a9dfc787277d56b610e9102ab5708648864c6b819231aaad4c0df01b60082ad3d5a7195e) (ReplayFast.packedGroup 6 0x50409e8fcca1a3434409d8fd0aadf55bca2a56bb893612dab5cc13b2d6f12bc031891507dd3ede094813b1f6d5abeb57910ead6b09340b28076ad67515441c941eab9b518412682492b9a122c02084250812101c028872d12d61bc493756b1878e0f4c8b356af84324592b56c3cd0521347625584af1a395aae07c93b0ad5308a43cb8678ad4f5154b52c91527e159f623487972cfa5a7287cc5810b3243e2b51d461049a0924912848b07ca00d402d965327624d1407e94e32cce5a86396840cad3f109c026569d84525892a3fc46928fd5a6e09b9438ac5f10d4b1754bb814252ec9bd569988ea5a5e2878868ad2b142c2849086aa17123c01a950aad27166c2c7918ead230a5c14c8376ad1f0a7414c811681c7038c06e80caad1b163c2d29246ad1701e40b593dead13213c42c8246ad0f123c0b78078ad0b056c950800f00f15a0e05082b301a15a062909470acff00d49b0567d8896152ab3dc7330a0959e6247816700f959de00f81deaceb123c03f5673855a079ab38c71b259559be36b86e70bc959b602092252cce1032a24d2e5289159ae128828aacd3192c30356678e5e03a417556658f1a5502a94c72d2a512bde58d868d15ed598ea5681c2acc311a43cb933eacbf56ec148565d8e261792b2cc48b084d595e2579598aca703d49d8564d81ba4f7ab0dc0dd0201537615981e6a8370394a0d41cf805a073aa09c02b28254aee01592ba97d311eca6e49b3a63626ca5edcbe917b55276287949cab1b1164ac6551f88d2547aa18c02d286110a608d84288cb710bc32d54f7844a53da960c45f25813dee22e8f7a94430bd451055afa52e5932ad6c5ab2c350aa63f282a8ab0711fcac152c3865a56ba5dfc217258518b63168bbea8bb087cad65437805a5172021c043286d50ae112942aa7bb00ac9ee4a4b8726292a3d6c6110f5905ee17a817aac970e0cb2c454f88fe153a982c3892609578e37e95e298db12246364c7f8e1e31faad8c4612b6159262d695a4aa07117ca81554b8712552aaa7c4912a9d4fc623293f091ef057c47b48d38c2a234ab07c46b2c1d0b2e1b482caac7b200c0cc4c6b860231aa994c0e126514cb6327932ca58b1cbc962562f888619f2b12c4692c4958861e38290abeb215448054f788d217640f3946503c206e40dd86790f16578400894f6abc31094306947d0c7153dea7b804eaa57145c2a5552783424a82a7bc1990c7d097e1c8825ea9531b6c39f54818f2e4da2a33c5090abd506e07084cb2bfd4fde25584132ba94ef638d85dea7574d8407c92ff26e657d29cfc0f925694b5696a8692a71f05741de81aca6d3145c2a65335826653da988c31b02ba044297fc04d00724bf69378050a5e3057c9744d0999c6021468452e98a3a044a969c58b098e11ec2af52cfa83612bc41e888b2ba94b260a3824100e14b062579502a5070e7412c527b86121cfa939c45d271d411625685309ef712aca064ea7818600826cbc53b08a12a261f393689037206c47c4a85823652a2540c70f0e7529f61f1850908f621a2535c56b06450c9e28e952a821f043c19341cf839e0fc252fc49b099d292e0cf95ba94570d94a33469b87121d3418a93f30f551a5634d84430d2928860bd92fd1031281e050811093e70f9402293f693c311eca4049c781c204024d9c7cb0f920e541ba49a18e961dd24bbc6ff0e96197c3b9496d80ba01644aad3ab2779249e38e80c929ad1eb60f7868b0f59219622684451246067c2bb485b8df21894422c2fd0e6920de1ce82608faf1a0c3d543ad871258f21c0c44f088a016c93d825a86db03a40bf42fb810a4632154c6f70c561cd20a2c7030551035606a9653262d035606a844f087a051433d417b8dfa0a9a0a2c0d5089e10f433b80d5044a08a44d082632c92281c0a28a21050a27840c68a8102f60b2c4f9833912a90b2e17f81ff8e2e4b2a0c6c805060e246a0bdc38503d60a5439082fd22b61264535880702f61f643558a892ab649ac52f897701b2216a0a2c0d504525924503818d22b60e8c1479649140e0df44d082f7052a098c0a28a890fc21d340c682cb075d0636199895482f7016402d8f7b010a3a9a0a2c49914d60bdc1cf926b0ff2550412e89770aca1a4452f8a7d0e4e03640f6861b2961050e7058e5701123b2a079d1032a4e39d206ac143134205ec06a8a2104fa0bdc0798977070206240c682fb150a05141968361075a281c4aa887b0e9604144379336828b05ec06a8a2105f62a140c489a105ee09f402c823d03820db45038865028a2a244f087d703d60ecc43f885303fd0db60c4805d066a4b0481c42fb83120174b24836d140e4bfc4aa418d828605ec06a8a2101e625dc0c4838113420bdc13e8059002e27cc0f19657047a0cb41d6887f10f621f4430886f1156063417d8a89106e0aa437e870315022a141849620906f27cc5108189106e21143f68a84908b1f3c0cc8955150202d497887f3149615045354837940e01741b98955020a4bc43c7904485f70634503832d2582552a0c6c32d10ca0d945448a8512aa1c0c3a387d705521dd429192f081e7050c02e805b01e6281c1cc817501ba595a079c059028605ec00b80d5144203cc0f1823d065a27cc9748551266a268417b827d00ba016c1be965701ba25b40ba810113c20e8405681eb1512063446787cf0fba)))) (q (q (ReplayFast.packedGroup 6 0x367648287aa9a570bfc1754d139b3a34ac9a68d12aecb35c46b99494aec3172c0e75757837206ec30657558122019ab99c20f22195c860a388fca8c7104c8dc4067adc6019aa09c50b28254a0e020848b081251840fb928282db0abc069406780ce5ccc0b697572c3e4162033d75700ae5ccc03397612eca4894bb394632e42142ca219754aecf5d5cbb292252ec2117c03380572e660f84116915b2ece5da48e291cd237212ac285812d0ede5c0c4568534aed35d9cb9994432ec15d9ebab94632ecb051cb99816d2eae019c8c196b32ec75aac7f55761ae664622bafc6432ebb1204b4b545f8056517abadc0a3096d5d662d4851111dd5d5eb998e7aaeab117c1f09117239a46e49469703110d5c8691886a5238920fe04e8125054a042441f883d01de5c82348c6910c7122d6ba488b5283d5d4e1b9929f06555d462c0974fa8aa22ccba4c50b0962049c29857458562034ab99c16d2e665d14ba486bb2e9b1a8c8a9574b8d464752ba4d74522a21abc8d25745ae8a01ecaa780351ae635c4b975747a92e4532ba2c6bb00f6553c01a94632e3a1b0c024926f0342067c394872b102237baba1d1d1237617b48ea57418e5e1cac2ba483f824a02740d481b1028e0e8c084883f107a21dc4188359017e1d8c254854882cb122c20492250bfa059497e5733ae6639cab9fd31903c514ce3b7812d0a6509763fd825cae7b056c95057338d765ccab9dc927057e1c5c2a457398dd21f32b9bc05b07ca122ca30922502ca4b940f881f7258a1032b9ac39107ad5cce0b68cd919b600d43578ee92e63553c03d972fa4de01229bcc2a526f15cb622f83f111a32344333572b880e18cc206571b895e405ab81c64308fa21a2542c4af15095bfe1ca87caadf7090434a55318a0e54c2837c4c720dd5a66a2a84b10266562eac5888c86531d7419455d78c061032a7ec0a102f153eea6186f28cb30fb432c852ea9f31ef43b0546d8d221032802c5b928da17c26afc0572d3122de45b88c911a505b60b68d7d02da35cc0498d4082e31e84406416d82da45240b696e31abe40140b894438d4a462a9f5c6b5230d05c60b893a51af61244a7d807b2e02518a9d2d2a32da505c685a849129f601eca3193eb02e200d46bd93a4a7134e247f553eba9de3fac22f93899b4a41629aac0fd27d542a60dc81e2a0df03c4b8f500582da39ea6d2c09d02364aea000c0012e45366e001926d2bad357e8c4816dadc65c0cb7d944302da1aec856458f8b0e3692280c5cd039d10a62e685c7215105b622a803500b6024c9d880ef0d661adc351842902da140495180fd01ea163c6af8d9b223e476c8e191d5005a131c25588a69b371244a31807b27965c6a280c09308524a8c8a6914b266a3f920b6c0ef08aa07046cd92a301ea163c0b691db23864754263850082db1244a31807b02da5c6a6cdc0ef08aa366c8ed91c3200616846d2c4c72e3d366ea3180dd09aa040495182ed06020c242c785b109722f3c104885711e6366c25784ab1ff5366e6428819186510a635186b72762024c01a805b091e53e4a84938729b2369421492a301fa357c175825322a5357e37886dd0dde4d146af8d9b096e179c2e684ab149910a62479355028e5424a77810106120c14802906d0852400a802c48f26aa051ca7792a3200a1edc837880c9b4b4e248a99385091e4d54a7c803500b601ecb8096ff268a369431994fca713123c9aa81472a1253bc080938906120c1480287b7101a5ca4837c7631fca168422a9657095e10a44469065251e04cc29b5005a0de10a480257298f6e169c4085389891e4e1ca8494f927115c96b2b8fe4adff123c9c393552a1253e401a805b2dfe5ca4b9254fd889253f2981d3030e695ca607e80c3255610dc0f85727852e5c9614d81e2845b08b4032571ba9f605e49aa5443ae3642f2452c88d054a0274a2145018956229c2808001114a5c8e44989e0ae4320c405b571f805612bc453416d806a05b4b8ed34725555c6e0499150ae3300b4a2b5717886e01a2b8ac0f5013e0332b80d6ff02da5c02133c27504ce2e82b89c0dd05d55c4628084c71cfd5c3e07a809f01d95c0e9c284252e1e45449c284252e065c3e35d970d8d66453ab85c20b00c95c269e59358ae0f1acc35191deae0b142c0909272ae07024c85e5701aca605e22c7c58f2685545e21293152a2e1022b7dd6fb1ce55bfe01a817127495bf600d81deadf7024c72453a5a74a0baab7cc25525a15af624596bc9bb3372420a8dd8adef00d402d83e526895bd600480be814b037405292a082e709540b99260ade717ec95e56f18562077ab77c5790ccd5bb60a5850f0abd50e60999438add702840655439896250e2b74c51702295a5e02b9696a50748949419460adcf461c20a9178adcb3b2420a8eb8adc7103c9c256e181263a4ab6fc51729915b762578fdeadb712bc7f556d9895e408a96fc13502763f3a81fc05b006a4d12472c8e525be04bc09e903ea5bf239496f8fc0adaf079cb6ad31905215b4e85a91851fd64cd48c156d1852e0a6c0f256cf8562079aa70d0b9217e538481a4d25825604dc4618d24ad9b04d40a090e4ad97086488356c9a522018aa84c03d2a115b1e897933522615b16285812b0a655b0e1e38378ad8310e4225867cad7f00fc9ef56bd8e5a1cbc020840ca1a3056c08a4fcda1a2) (q (ReplayFast.packedGroup 6 0x522416882ff0362069c2d485390a7e05fc24994c6ac0f03e4024800f0196033401b868f078e5884afb8361051e069c2d48539022e0e740bf468fa91208f4b56456981f2012401c8013001a003c02880cd0196526425b829728fa1b8c376849d2696179c14781b1034e18e4af085af0ad21a3c22855f5a2b61adc8b3490781f2032c1588517120e4d627c7c12902823c447c7832713c23e92ab6d56b1df25a9c7b8556b8276050477f52318276018a3a4c22129b900c61e39778800f00c400392310e914fbe207960925814c462078050a5af02148c352c1883a5b9a918c40f009a00ec04296e69ef31ca4395881099df4d149374579809215e402841d3828e01c2018c0071ef200c40e98667843a021488341d3804e1184042976907e222444128063230e074c2d691832d4e0504095915b1fd603e49fe80f91afa35ecab6905883a7009c230976907e2224441280630ca60f7c1e981b1035a03e40e984b90cce5a9c0958fbf0956057c641857f2039074e329805f03a61e3ca004667804e11841f88891104a018c0d880f91ba6375480d8123210a1a7c9c7828f2c0e5e42018cf790062009c23086531ef2001c61283f1112220941e980630cce33f467f8cef0b5a3e64b53814102563bf48ad8f0f244303e405093112ad533be0d880f91dfa5a9c09d8f9922b61e3c0e947499e9e199e00386b31ea915e601d84268a0314040d8455984964fba0e9c1d30a9114969ed92d68a0303740d641d3ac3a204a018c21d1e61001e1e9846100be014c1f0978d051e0a44120820b19de5e0c88385cd2e36001c207805101f200c42d693bf03a6223c4438579104e462c3218485035a21a433381470a0e1d8cace80710a96152401784352572101c8bc41d38ca6540c2549649047900c62e6820b004e11841f080310c861214292950309564b0480d4031a4625db481196a52a05001eb8d91070b9a0f4c148820b051e090430787cf04c6009c230805307c24a34447888711222134413882500c6156429185ad035a051c8c58643090a5cb443480710e92001c018850103a60bc43818351040e57d43ba4559804e11841e982910416221c4498827051e090402983e12f264884ace9515028e4ff40d680f90b565e44b8197250ab248aabc9c02708c20f84212803b26c25e4432184850a4b14948c15791a4625a9c8115221a442486432184850a495c6e88383d3051e090492a93db04965e449469503081e014407c84132e355e46443882722f235f46bd959d24de051c9fe578f8b5a57dabc1cf4f19df0214bc1978f07a60a3c92a93db049610749468887113a33bc6768f4d24de11cc9fe81b1028e15f42d585ad1ea63d442639466af1f5e34798452580a6223c44388910af221a441286670a4a018abc6cf792f0e5dfc042978b882645e2bc4d68102315dfe20e84131f193de61e992571ef15dc621a85729ef35dc47bc83d3052208842d6977b004e1184042915b2db63facbbf94f4aee30f4c92b8f7907a60214bc484ab2ee15e260429182af0f1094b045771804e1184a7a8891104a0a4403182212ee15e16013846127ee5df60a0959e9ef30f4c92b8f790b5a0f4c01384612efa5e0c148977b04423bf4b5c915aaf071a8c7ac577d9ef23d3cbbe85ad07a60a4414793db0442092c67b8cf52f0349bc0d8577d8b5a0f4c01384612efa595cbbfc13b2b3d5df677a977b81f206c2bbbd26f03853de61e9925707a6009c2308f791f320a44110915b09560504acf94f49ef30f4cbbb8f78aef308841484f799ea2009c23084ab29ea2244412829100c608840a086a31ef15dde1e9802708c20a449ed828f0442092c7a896a72eee018c40f888b095653d2bbbc14102563be467b8cf51e1603e428f80a102b203eabb6c4ab24615d962559182aeab093c3dc8694ae9b18fc31e85bb0bcd5d1e0fa81f0ae4b009c2308891104a018c443805307c2190cb8185252e5901060208406a97b12ac7e8544385665baa689c5172979019e033944322a1019ebbb97552886019cbb68d13006a525c9d893e72e4a03dc443888d2e6e224c419976501de10740139779095e018405c80050d46470c4f091da9a275db4bbb944300ce5d342488461292e4d5c0a3815b2e8e344cb988d2d269a3452ba6d4432e9a5d52bbcc6a320055c9620e9724a13f023c84f5777ad565db6baa8067011e510c8565755a292510ea219755231155ce091975d2ae55d8e80f9089269a48d2a21d76300ce5db4baa821708c2009c9d880f92dc60fc4a218891092220949ab806302b63fac0918d351a6e5cc2bb1d6e300ce085cbb680352eaa118401393b101f203dcb9b9763092201ecaa7935702b63faca2f8891104a018c0918d351a6e5cbab9bc03527ce525c1f296bd207e5cdabb1d75522f25db4a4b93b101f203bc2e685c700ce085cbaa8461004e5ddcaea8887111a224444988331142209403197630d4a408c91c84c713c25c7c28180050b12288405e576380ce04ecbb15777895e5d8ebaa97632ed944ce899925522555dce21a8441091e4f8cbb9854caeeb43ac2e690a4aedb5d54bb690b4a707112c2539382ae6300d4b9857738f1e16d2bb8c14122b55dbe8c2975d20b155ee25885092af553f604f94fcad2f11ecb4b575fa26e5d7c826576d811a019abb5c3e903760082bb4c5cd0b8e44cabb3c1f70c15) (ReplayFast.packedGroup 6 0x373c003865308c2009c1f0805304c65ebc8ad90ed214a5dd46a78d531aa235348708643251a542c23e972d012e221c87387650eda20b44499703098e14341fc85ef0da55ebe6e780070ca6017c35192af047a0a2abd3d7a72e12469c6e78461004e5f0c18997a7ae12469c6e7800708c2009cbda97af2e12469c6e7800708c2009cbd3928d110e22444138893104a018c92a805f1e46456c9ca96cd21c2028428b8117022611fc019854f028e01c42f5824129721a52bd7d709234e5ebcbdd8dcf08c2009cbe1d28d1122209403197c1826a456abddc3132f5f5c248d38dcf000e118401397af2f6b5e9cbd8d28d1122209403192dfa5be456abd7d709234e373c0038461004e5e9c946888711225e1c4138893104a018c02f8f2322b643b487093952d9a1214019854f0142145c089868b03a55e9eb84800721495c2604797b4a9eb092cbd351a7a8ba373e3298007234e0884bd694f51b9e5eeaaf0d0e90d3e43b2a7ad7ad2aba5ebc2308027217e5efc8d382212f6653d42e283f111222094031812f2bc2408c3509024abc35eb48d382212f6242faa7ad7ad234e0884bd993852aba07840f381b9037657828d3d7bf217e5ebc230802729ea0fc4448882500c604bc7f5802708c25ebcbd690bf2f7e53d41f88891104a018c08e8137234e4ec407e8d7b230641646be96df2e120d74124828ea34f55748c586a105220f248d354f58b9a5f04bdf90bf2f5e118401394f4af835efc85f97ad006a001c23080272d46594c9d8912b01de03f46b38d6927be542c898858b098e229c25484ab2ee644baa7acfdf025e018c40f888b29e95efe04790bf800e42d4bd6955d000e1a8c85f4dcf8442373abdec72d0e5218f2bdac007010a3c62bd7d7ad0ca6082cbd797b52f72001cbddd385084e4ec491280dd0202584415683c32ce616f42ef871306f15ee6b5194d8af6b082cbd797ad270a00d400384252f6a5ec495d57b7852e0a6c0ef52bb88c2009c030808f22f25b6c7f583ef1b4a4aec4439059000a224c4f0968723095ec6af6829b2f62023c6be57b5af66557485a90bf0d564302bd9c3c905215ec69d882b32ca603f4af482eb049a0a2abd7c21d000e42740479106af335eacbcc57adaf4a5eae04097a9811e3d3abd3c24f05d55e9600397999e32021485a564dac9a01e2bc9c13700c55e3e08b976f81521bcab79cb3d0cbe2ce2acfcfcd2b3d54ee9be863924b60fa4a29c5bf08a14df648d873f0e1e153201ed727002200f49be52af84a242fa6ecd3592dbe54ec9b44d2b852e34aa6e7c2b30e9257b400d81bb255e03426c8d18b0c865dba6c7c8931039362e01f96f29a6f200ca3e49079bb2107c2088dce800f5e4cbcc8007006a241c03b8049033e0a3a483c007006a5ad4aae94970ca609244839385009200c469b83d31b16514c2d68171034249bc9ab843f207d05c636a86df0e5605c26c5c7290c6e5c9c9374d37800e00d40248d3704925ad46c78d9124dd241e02f80070ca634dcaae96ab04925e948d383d3052208f401a96b5120e3fac6bd8d7d2d4e49bcbc79182920f34dc00394972aba5aac12497a5234e0f4c01a96b5120e1ca439c97a700ea1a8c6c58ff324de5a9c9fd85ad23295e9e9ab86a32f45241e35194531fe616b448357a58416087cb588290a34f469c351918caf4736346c592e4af4305040949084af3f45e4bc29182af3b143c9674409806a5ad4aae848b2d7a5184028840904921b9493753ef8f9e4fbc358923eaf3748940b09736af33001cbcbd3852762109c07b9736af2b1734b965793881e4e140035791883a104c90d4d37800e557435b8d36af1b0a3c0cf8076922b11849f8891527b95e0e446883301814fbe34f86a12481001e003978327dd5e2e38d94d6af071074bc3978a886710cc9478534881700ec2055779810a5db668d915aab3b0904ace540fa81e5152bb4d4ab099a103298ed39d26d53ece09d91ee85f74c748134007800e0bec7d98085231a02143589186ae37142429756d98b9a171c8854fb39f663d3ab5ccf0f02463bf27d9c00705f63eca9eac0f903620f349ea94889f671acc35b8fb2ac0f0d8c08b46678036034217dc2fb2e36199c17d821f2e3600c49e9552f827605048164907ad4e465217dc9072e36001c17d4907920e5c6c0428d378d42462a483d71b120e001c329805f1a6e581c2b4c46f0ad134de92a8027010a34dc8ad83c7051e0904a7a8887104e224c7f591792b3a051ca9796a7230554be0d685a92b064612a7ad4f5251a5b7269bc0851fd6346e01384612d71241e018971b000e5e1cbb48d1b05f600c40428d370062456c013846101f24f5c02484a9001e00e4a7a8891104a241c03181290d42423269bc461004e02148ad8d3711222094031813b0d42408a69bc027010a53d435096d89a3700c42308027010a456cbc3976927b65de4443889111262094031813b0252346c07c8049001e00e40658907052e0ac469b81c29a375e1c80b8d1b1a323efcac185172bde4074bb685a92a5d5de6013808529ea12a49eb96daaedb4f6c97f80ff008e49bc29296f2aed3009c230808522b65da40a08063103e222cbb294f4aed3009c230921900665d94a7a88871122224c41289e100c648ac09d812920360c9c842572581f20142b8dc0071eb61adc7a756e7a6e60a42b52c0cb019a))) (q (ReplayFast.packedGroup 6 0x82cae74fe78626339498e802708c23f9c2e283f111222094a7b8ef525be018c9eac13b1e914c766ee8fac9fcf53dc77a96a925be3f9a002c00513c13f9e68d8f489fb33f9c10c8fd8a5bf3d2410c8f30a5931764b6b95ce9e430b4c790503d83ce51e4a9c960699cb339404b97089aa3025c8c44ce5812e3d5a189cce506264b5a29fc1472b3912d6a0480cc862714fc672831308c2009c25a93d50b8a175c1f888871122209c449882500c6021404097871aa25b3487090e522b611fc0199583025608a4873903d0516147405092c902253546bc380f91bba4f5c024915b096e003c6a88129093a4c7496f53d5a7aa5e1ca3d808522b63544040978521c951ee1148cf705220a2c1db83c31f1d4f566ee9787010a4d96bcf915aa63b4e7c9bd95f3022d4b7ebc290849aa311840138d5124323ea6bbe83ee896b339429f8461004e12d42e285d10bae0fc44438827010a02047d490b529ee03e49eb80490966003c0068013005e032ca44829705ae0f34a3f828f034e11c496444b58a7e12d46728f6f810a020485a4f2f8cf219eca1f82910516192c0c6925b0c713c8616882609e2f1c2c3ce4ce788d252942a6877f28f53396189853f1eaa5e1c78b8f6f19ca339c8ad8f992f0a3e32673c08f0a1a3c94bc28f2099cb3dbc78b8461004e08a467b828b05220f241db83c31f1e17141f88891104a018c96f808f1e5e339c67294b6a5bf3c8c09b8f989e5f023c6738ce51e5e53d43558f2c9f1f54a433c87930596063431c81f71f1e12dc37896629f1f5c54068829d05d53dbe07c8049005e377478b978708c2009c7b783ef1ee712a49eb4f6f88c2009c02f88871122224c41280631f1e3dc47b7812b13c23c2c1938f729e2f11840138f171f5b3d3c0478f189f5311a411496a90f2e5a74b60828b052217442eb96910a9a550c32683b709661bcc7bbc2e704c13c5e23494f72f0e03e49eb80490952003c0068013005e00dc1f7888711263774b5286492a7e3d4c4f08f4c9bbb08a4b1044b581f2012400780cb052e4f5c25984b508d253dca9496a9291a4f542a086769ad304dc0a08f1c9a0b11840138d0382825b243b5936499eb11a4b6f935907325aa419288c50c9a19da674c2292b8d15a6225854c8a7f0c4c29f80970ad2021491e4aa9871e0a3a2b4c569012e11840138aa907de221c44880850102224c412978721d648bc031921f0256560c8458327246d2aa604b84ab010a48ba2b4c09708c2009c040856907de221c04288932f0e376c6ee90eb243e03e4ac1934b036216a491b456989524f5c04b97028a7f0c4c04b8fb11f3e025c2b48d051a06009c04796fb1e5608849b597871eee00bc9b98f952f0a3ea49eb977b0b5214e429f8541155115a6230802719d20fbc4438893012e5e1c7ca8d051a06017c7cf808f1e5603e49a58049036200bc4f08fad0b5216ac2b44aa995525c8c7d64ce98952025c7cf808f27ae3caa189cce906264b5a674cf5506275d7c67a820b0626176498e9798862708641058313010208641058ce9010a4292674c0f92d5a0a440248085077a359c6b493d8862733a467592df06263c5abbac76b0a6d5d7ebaf8081012e023c7cf575f8416025cb7d9709810a4622b81c08521d55bee7958d031a0a4b7ab73cd650ed95b6e28c857aabc304ac81a53d3a51e3dea67accf501024f4aab6c425080d4f4e9e98cf48af303e42bc53d3a7a6082c0429621216952de07a81c2a34f42dc2cc90c099eb5ea467a4cf78bb21d2267ac20b234e3c7467b8cf525bf03e4918d6e70091469e10596211e31373e3cb84690cfd158637184b688fb121428781530ac1025e04b8dcf000e1184013847d234e5574918915b2bc204d4031881f11160fc42e397b91a36407a918c08f0d66469c23e80971b9e001c86997b91a363f4a8d3c47d012e373c23080272f4a5c248ad813500c6207c44583f10b8e02047ce50d7809a52dc0284fc9aada018a2f7d7b705160a441c892a92b75025e04b8dcf000e11840138fc90bde4b7c8ad821f217f018c40f888b2db60fba2f7c08f000e55746e790bf0bde346c00380971f9517be04785eea17f087c04790ae9f933f2485f8081000e373c04b915b043e346c7e750bf9b9e025c8ad821f1a363bf2850c5eb2df53f260478fc89faf02147964fc99fae3f2404b8007010a346c7784fd79b9e001c2864fc99b9e001c10f850d811e143204bcdcf08c2009c23e97bf217e456c09a8063103e222c1f79765012e009c230847d217e373cbdf97ad22b604d4031881f11160fc42e2972707de12a440e93b101fa55741f09529299a542c21a8d131b21354625592189a9b51f439f870d03c51db617594f5051e1d961ca86988da73504a8590b88bdf1a8c86b450d810a3c7223ecdcf043e456c047821f1b9e001c85740979b9e118401391a7012e11f4286928d11222094031812f026a3f9a286cdcf234e025c286915b1a363f7a286c08f08fb025c8d38dcf000e1184013850d2f6211f2286c0972f4e55748d38dcf000e1184013850d251a2244351882521ae48c47eb450d812e469c23ecdcf000e428468d8fc8812f5e9c01a955d234e373c230802707c25a8cb2993b101fa025c047915b026a018c40e881f11160fbc94684a91ad2359c89593df2a165e1421a9131225e344cbaf4097a76203f4b51955d00d6) (q (ReplayFast.packedGroup 6 0x533a797c4270b6a352a6adc53b29ee4ec40b58249270a0894693c4272d7a34969128be981ba17ba29dc16b2dc614ec5f48d451a4a5ee47e54d25845200d4247807902de542412696e308c2009c14883c31aaa3e3c2e283f11122209485b80631a4a04ac69394e29aab12e44728d49a82e2ba26a2c035091e01e40b7816b049a09249c2955d00b611a428887970a96159c6a2842707ca1034b3484509a8b1e5c2348229084a3cbc148969d0bae0f0c326832b06ee153416080c927612fa629d8035091e01e40b7816b04924e14b718461004e557402d8be92f723f547da84690a220fbc25485470ace109c20683e528a6181a5f4c53b091e54249c296e3084a2fa47ea8d451a92538a5f4d385084a14ec0b5824d27623554b2f955d091e016cb71803500f205bc5f48d550a22356aa23d6230ae1356e9d880fd2aba016c6ad84690ce254ea6adc469006a01e4b718461004e016c6ad83f10b8a54a433b950d08924d126adc891104a55ac0314d558a2211a42d396ac97d314442348461004e3ed41f883ef0b8a12a4a948f2f0a8e15342d3866d0efe1e44a9d8451059e2a2229dc16b049a09249c296e32aba2fa4bdc853b0452303421385b51f96352e912848b08d21e5cb64854b02f2112c16a82dd1b9e4994b364c0d84525eca29ec78b101d14eeb71938502d62fa4bdc96591faa109c29d955d2dc600d403c8fd508d20934124853d0a2e54e40bc926501d2103229ec3e5006a01e4aae805b08a2192c303840d01d24b14a6381788a774e14213803500f211a4aae816b049a092402d8c0d0896145c0bc82d505ba03a4b3692650cee14eca4f853d01ba2352606c3e508d21144325866d0c0e103407494470a992fa60b5824d04924e1401a955d00b610945f49653276203f496e87cd1a9608a414883c90b6a43547c78633216a42dc87c89c5182230349a286891ab60baa6a5c24d04924b7401a83252b3e0284b6f95f91a8a5a2c6a4cd571a965e146a34d459a923554bc28d44abf3110403a8118ab3f016c0bc8079087e4d14a5ecd4105d52fa6b718be904520a441e485b521aa3f2aa0bc4af29793f2e85b96a71f95435623487972d82152a5f4c03517d201e486a82912bf2012286ac03517d201e4aae96e302d63f54234824d00b60a149d880dd02f2040428b82d7059e0c24a0b85b521aa152c1f484490ce251aaa0bc4690f162034a0b87cca1ab11a4228866d0a952fa6aae96e302d63f541268249270a00d45f482912c5e1e2c81cd5bb00912fa622084351faa10941428be90b6a01242a590392d221e4431c860d0dda12f42a34fd588c2009c7e68063103e222c85b94551f952fa62218441086a1e2c33b854d0bae18dc25e973910191ddeb7180972b3e42f20b5c16b04160a2a0b5c77702d64ec407780352536123c21a94612dc6025c23080272aba43547ea90bd011e487c91b858b098e2fa4453908b09525a0c8ad97851bb248ba3bbc03502d64a6c221843528c24e14a15842682d743f4b71809702d61ddcacfc08f23111dde9d880fd006a4a6c24794612f72594c26a805b087e4d142218441086a01dcb718461004e0a2c147822907260f640bc80a10042073c448882500c6023cbe0416badc6025c85e90fd276203f401a929b091e5184bdc965309aa016c21f93450886110421a8077270a5b8c04b8461004e5574131828b051e08a41c983d902f2028401081cf112220940b58062839f0fc41f785c5095219dca9484a70f0a1de49e581bd0de505ae0d980a10f9e183c05694bb022e05ac33b945103d207cc2e28637101616c4291909d039e4a1417882070eee215c47988df10321b146538689195543fe68596a71aad43f601a9607009140e6220843508c2009c2e2867107e2152cacf4fb5912220940318fb5024604ec81c416b82d61e8c08b50d588c2009c87f809721fa346c14783c921a934a62f2871b0e324f0a688c14725ca34a4688979d1b015bee01a8077033e0a1ab6ec39906555b263cb952aad5b1e2c2a55615a1321aac84d50ff825e5ada87ed0eb21fa1aac87f4fd5a042023c7ea4a85950a41623c1c7832c295a4618485b52d215a362cd968cad4b1674915545d825e04dc80d52dd8dbe4b725e0d45d17815a460cc873f0e1e1512b03c0352c0d59ee48a8d18ac0f01dc14795f981ba57ce18281009fdf3fbc25891909ad335a479281351ee1567625980a3019955ae81a8129215d544e38c84b723e31bb42f25077a0ee04a40a09092a0ef41dc09591f0a8f7544c08b531d9fe25a9c8c94bc19782458a96bc5952cf544460f394792c0d3eb6a2a888d251e20cc25896b3013a5d240a395f901710c4e18992d706263d527b7c3f10b8a19e2189c3131ede3eb27f3c21922213f26857821921393ea604280811f9d0c4e7d68ce5062637747f394091f525de4230820b05220f4c030808522b6086489796dd227251543b585952b153ea66ee8461004e3f24042901b22b64c747d45409844a4b2298ec4ab20353f2610592c91f913f9e6728ddd1f5a0c4c23080271fce4c74042915b027642fa98ed4f71bba021496fd6cb22b53f9e7d68313010a3faa7e4c08522b608647ef4fad99ca0c4c7f38fad08c2009c6ee931d28be22444128fc904164b2496f531d88c2009c77e8eff1df212acab5859307de2234448928f104a14dc03192df0ec6) (ReplayFast.packedGroup 6 0x73e29e96e3039e00d402d843f268a53ac0528249049a32f40b541cf806a016c29e843f268a123c2218441086a5a8ca7580a500ee356ca158d132762594c424828b051e03bc07e84d529fa05e41148a4b004235146c381cf005a39726c3c88d1142392473d8e791cfe39f4b4984ab2b11356ebdc853c9a2700d403b848f0886110421a853d2d4653ac05294f72762594c424969d051e03bc0bc8d13149633d4254878b0b8a152c2be8d5b07da0fcc22a802d1cc9356e44688a12e2239e21fac88b07e914f6b71853c9aab5b94208841f1d7935462088e789a8b115422e8ec49a4f0404024453da9d602946a2853d29d6029401a955d1aa201e40b78d271d023a143548e7a9a4f53ac0529385084a349a6a4cd491cb13546247848b29d60294693ce491cf6385c73f8d271cf1352e2c5906e9a9338a476f8d271d8114f6a7580a50a7a351622a8e7a9a831af4776453d814a53ac29e4d278b4241ba692d60d00a12f06750811f1ca9212601a824d00ee0e4c147453d9c6239246d28e1683ab5c642e581d4818b048c83940a5818a5aac052820b018a588442440a5adc6025c052853d2639029642480c5078e495c05246d39112517a052c0c510920f1c29e80352d6a525c9c296e3012e557405284272d7a122c91294612d0a051c0b082490da6462493787772c2a2f04818979d249d02960628849078e14f4a4b93852dc6025c23080272aba109469280a5206248a4927945f095e161c2638891114e209407780630eee1b9409196149a4b14f4b718d50814b349c0628849078e14f401a96b52dc6025c0ad86e52e7a029403b829d1a4a0924b9786ab1bdd349eaae80c5292e21241e3853d2dc6025c5e080f71a4a585469386ab2065349e230802702465ada692c0352d6a4fd4b2495a30f1e16b4124954526fd2f0604b8777034e58540a386ab20665e7492848498a7a00d406296b52dc6025c5e093b11092082cbdb96fb04922fb66c3972e978314f45e088498a7a5b8c04b91631a363fc229ec0c52d5614f2372c15b034d14f606293850a7a109cb5e803500b65ad41f29461049233bc9d846d38de21b945f6453d818a5574a048ddd0a7a082cb5792df05221aac1e98fe72d6114f60628ddd2dc61b4c0628ddd281200d4b5a94972dc64ec407f80f71a22092496e83251a4a4d5c0ad853d10913496688824901ee00d4b5a805b087e11049a2926f0dc21b8c0df802121a202aa29ed6e32d4e00d4b5a955d292e03dc07f8d1104924b743e68ddd033e0684bd18d1b0d5636ac29e91669a2300d4bc64be98e720c2c16186d70e2e4ffa424cd0f1a211dde1e9853b8b5a06c20cecfbb025205047e040c5818a1dda0b5d65329c903160b5824d04924e14062820b033a3ed429d92c92f6e35549d8453b833a0314105816b270a3ed496493b10492349a0cec0c5041614ec0b5824d270a5b8c2308027006a35042478079028e05bc6a28d492d46109c9d8829101de03f41d18be91f1e17141f8888d1092023c8c18d250b2e06726a4cd41006a123c03c816f0a765b8c230808f271135166a08035091e01e40b79509018a082c29d816b049a092423485111a8a4ec407e92dd06562fa43cb837718d615326a2cd41006a123c03c816f018a082c29d816b049a09249c296e32aba016c5f48d4b1a913506062820b0a7605ac12693852dc611840138d411a8a5a8c21393b1181a0a4407e85b52cfa3e3c2e283f1111a4a3c0479185230612acb4d4d45adc63514b69808f0a7535166a080c5041614ec0b593852dc600d46a28d4b884a4aea6a2c24d049255742138d4b181a16d26a0c0c50a762fa604792de818b03140b58fb527624e1411292c92f6e093412484272d7a48946a08be89a4b047409b9084818b3cbc062853b270a5b8c21396a31a4a35146ad4f2f9f9208a4062853b02d6093412493852dc6557421396a3181a3cbc6ad4fc9818a14ec9c296e3084e5a8c69240c58a7605ac12696e308c2009c0628fc90452351414883c31ab63e3c2e283f111222094031808f026e460a6adc08f1ab53f26062853b2dc6349429d808f006a123c03c8d7b1afa5432062c53b02d60934b718461004e03141148c0d0522023c2da83c321aa356c7c785c507e2224441297932305356e230802728ba42fa062d385084a14ec0b5824d049200d46ad8fc92ca64ec407e92dd064a0314b6f829102f256ec03c878b2c5d3f26b718d250a75356e0479364818b016c23496df02f201e421f8441268a0bac3709529037e19c4062854c9a4b023c369d76d1fd514ee369853b041605ac7da92c92f6e4ec41268249270a34946aac4271a835af491280dd2b8a0baa692c20b1f6a4b249d882491a8234942134d498f2e1444234842707ca1144325864d0c0e0cac20685670992151425e86dd0e3a599c1e183708da714ec7e4820b05220f0c6a485511a7e1b4a6a4c53b1f92082c14883c32aba42d4606816b049a0924b7185b51a92469c6aa96531a7e52f26aac4b9282e01845a04d499f921184013805307c211a4b4e96a92d9219042e283f129c2221a29dc16b270a5b8c01a853b044a5edc6ad8fb5259243fc6a48d55084e122cae2968a9f6b0894bdb93b1049a0924bdc965301fa1764a9482ea9a933f3425c8d489ab714ec11297b702d6093412493852aba53dc6ad8c0d084e3cbcb5e92252b8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d42c786a31a25163e2c793b09a2700146da407580ea029400294231ced02960528d11800a35e266cc13d27e24a44abc40a5814a55740029174814b00146bb80a48813056c03c84410231052e22c8457241102960a5840902965aac0524af782522a1601296008e93116c8b5414b82961aa43a448c188ce1164755484b8d0a0fe20a5c14b000a45c2420c841118121264da81cb1391052e0a594eb000a45cc351874888e3038426a414b800a39dc42480051096212423380a5292e5734321800508e22a1457b86a3201a47f48fa814b20f12bde1e380352d6a056cab486e4950b029401a96b51092194c9d8926f049208f4b7d48bb87a65002425c21d2209212600280a522e6001473b8005109245aa2c7c0350b1d212601a96b510920924b974849851e0f346ee82bb006a5ad4a4b80052aba01dc14593f5028e056c10587cb1fd2116c424813b15ee0a9435591289093479c9a6907080eb01d43a440a5814a1d26002916a8b1708a4ae24471839e38740148e62839f00940118fdc82970f8cab940a5800a39dc03ac005011e42c2020c13b054a212c0314005806a5574052814b000a01d46c68041039d01d666e934711b901060a5800500824ec407e80f52dc600d49b596a3014a55749ef950b1176212423884350e9223747528ecd1d82396476f8a851c85001602093852d46109c0a5942300ea02942c58cbd0009162e66c86a3199500160a58041276203f4b71803526d65a8c05294cd2a1611c445d88490e9234448ad8eb91ca23b1c71c858b0009344605280750d463a0a542c5a100092126020814b276203f407a9385006a18cc42493e105d522ee020814b299a10fc9d880fd01ea00d402d94de8297052c0e7d7b90081052e0a58075006a5c7444b8041276203f4b2981cf0295225e39686d50dc21ca441dc5e70c7110269d880fd2ca6073e01a940527bd052eaae80a51d0a052cb558040829701d4ad880412dc65a8c05283e12762594c07780fd029639946678ccb1d963ae46898e51005a542c321928d086a110476388870b16131cb4b88a71c7212a42558ec526d25dcca5d414b80ea02945428477005a1a8c02093b101fa03bcb2980752b625b8cb5180a5006a336466d8e571d7e542c9ef85a11dba10d426388a7095212ac76a97731d4600146ec8e40800b131c0a596ed0a1e047c45c88bb1076225c002810880831024a1196e3039e0294aae8ecd2dc6073caae80a500ea3ba40208bed8d663b92020d55d2dc6073c03a80a51dd2117c66e8cdf276200d4020858fad6a2fb49374409aaba1024b71910f039f163ca1180750812073ca4b858f2546587c68886a3220d344689a8fe3227a41446c8913a8b1f073c9d880f72e6e03bc01a96b5292e01d4052858f17da1a8c6678ccb24dd2fb668893b08b1f56c47658e271d7e163c76e4a858d4639b20e7c40900ea073c5429423226a42947ef845f17da36948264beda9de4a8cb634a858d46073c204942300ea44320e7c0a51cf61a8c03a95b1014a00d47658e271cae4e146d28e412d0e1aa40e784251dc5102603a955d08122a14a4b92a32be2587cb718bed1b564a34446928f08be3fcc8b29195233a4174093957a9b57490c818924d249e42646c8c4552ea12fb62048a852c3e525c1f0955d17da117c94688870d4636425f6c409150a00d4b5a80752abe09246c28bec950b00d46a48a852aba462c6f78dab150a557435991a09bdf36ac542955d23161024bc3845f150a557487e92af1fe646042d08da520de4174a77919c9b572a1403a955d23492a1601a8a851a93103c0264a85950a3524351869f230d361e24795089a932a1403a918900ea1aa48cf4cb381ba0122542c409005a00d402480ef19664a3444688330d463fac85a8a8529de4e92659c075196611548c44cb380ea462401a80751a925a1c6598ff09a9301d47f884092f0e01d4955846b233642f48bf969320dd32ce82d8da521791026aae80a508123a12020ce591c5200d407885a11b4a5c7c72184c32d0e352424584250081102605284090d4639ea204c075014a3a0a0e7c1cf0d463b720e7c5870d46395c8378ebe80eb073cb5580752f2e073a03ac07529d60294a048e5c849b38a472196b31dad01d60e796ab039e01d49ab815b028e4e1c12480352d6a53ac052955d049a10246598e291d9a337c66e8ee51c865acc9378ed70d7a1ddc7764cb3849a53ac0528cb28813073ca7580a5081e10246aa4cb39cf62fa63548e80849b53ac052955d1d0a55740e794971bba01d49ab93870492070401a96b529d6029465980ff049a0f4c5f44cb382c214f241fccb519660baa03ac48b039e01d42138051107e34461248d10907f0294a75848b00ea073c213805101ee03fc01a96b50a7b32f465d82ea80eb00b401a81cf292e53ac052955d1bba01d4124807727ea0a3c688828b028e056c0d180510416103c1268e291dbe390c75296b30a1e20fc76b4075806a073cb5a94eb014a01d420780512f7a49bc20e8cca80eb073c6ee8441005a53ac052955d197a14f403a8e291d9a390c7528d5b813a0494b2b84af054a511229ec0352d6a056c9d8926f053a044a03ad4eb014a32ec01a81cf2d6a49bc29e807528dd14f60e794eb014a4ff4126ce7b0d563a1a0e7c53d039e53ac05296530499344e6678ccb29c5093665e8cbb29c5) (ReplayFast.packedGroup 6 0x162427f43f58b9a0fd2b03c0270282523ab00d2551ed54a2602d84912511537e09394deaa6b10eca9a54ed860e4df2903c6fd103253b447545c98b9a1724903528dab0650cc94650a38b7a06fa61ccc39065e315a214c429214643eaafcc45d2bc712acae58536a12f425c9399248a6bf117c94695cd111a10bc9af55cd805a5e525c7c6d72b992de65bc868d171d576637686d9096d2f6630d8bd8a157187c4bbc9770e692f5e31586170c3e2f5a851d0a32156172c86f55d58c225712851c5c70b92428aae6c6e70bcd57163449594ab475654202c68324b503ae9628021080a03ac26a559f8e9a565e34695958f561b24465c8db12191b3e34586c911b2232c47685f10d9e1cd2554cbd1072e2aa2ac4c1f30b8206faa63cbd1064a028429094c6ab0b056c9ab557380761094025546787260f5a420c4c71081507ea4195789083507c4209466a57f02740158123257e5752ab5c4132b050fd610e83f4a4c309549305307893e127408b48a5825a00b4a2a84b11149304646588d892ef565c36448838fda0cd41d7888312ed302e3a5877316ef565499b43b583d609b410343b18726068c0be42c5876a0b141d84b758dfa4c1c40c49b1875e4c2c40c49858aa24cf24c0c98104f209ac4c24981930209bc4d84b7396e630245ba855b18212dce6058b730aa62dda605c5550aae302aa77c137025e402245ac45d11694b0e96194ee87eb11841fa540188d25002964c20f259133662328cd8a7df1adc9f7556988ba5d22aaec45d2e9d553635d9706a1f3166c87c541388ba504aa10c5a9284117fe2ea85fea9e30284a784dd98e1237628d3c389234d052e22a814aa98b1464a6241cf804e073a7ddc45b1f7554ee0b49758aa6f00dcb875517883a595aa65c2252b9d0aa617e82a8a7bb11749ee40e581ca532a6a7cd3f1a9d376e6768dda838b00a40e254c780ba531aa86d7272bb153ce22594f2a4e705246cdc5970956117428592732ae2366c456550b814253c45ed540588f65012822c4570b264112a84c7b10d2553f60a9850f0b0e4d92a10c5112a993636955815f0a3a10d46c69556a80715548af44c38bd6130c3db9421091a500aa7bc03b2a2d53be5df9162a9cb00d4b9752af82922afa7dac5d11f6917fe0dd85ff255d538e118867a87570eac8b34443888619daa70c7670ede459aa6fc02b1f59533610b9732a97b03e40d354bb82822a12a4fc24b049e5e02a49c2132f0951de10796a6a8df003c026545d895616545fe513b841e085c89d4fa59f4a473c0418ed0a8a7493c12c5439a8523ab42568e1ca85312bc2558e22835f0e441ce81aea84f1fc4a134c5b8fb21f843e98c5aa84f1fb465543f5804e0fd2553d427154d0fd61fa8062a84f171c2e58e6ca82f1174a1c540b88ba104c2bf974ea80b131c2bf93f72b0a519a18fc521063d4b4e4f0942725a550063c59492a7ff59bc33b53fd82be4a829d7c5ab275d4f863c69542a74b1194b625389a8ee0d629c3c0352ce94dfe0f985c10c114dbe0028312a6cb120c26394292a294cae05795e2a63b18ac40c52bb81c21004a658609008e07cc01051a9860e1c34890c8090e7d3f060d295bb07b60e441454eef834a0c144e34dd985e602cc15548b78e4a16e445b4d319a62084c10791209a6346a410c9112994358bc34c4bdb897202849aa805d0ac23f0494f93d917b6032407a82eb0372078c010871915112f6e25c80a1253e5264a2184b7093a37622b0c6d50ac12c760958d3095c304a409d8eee866f2b845ed8337161a0cc4587433786860cdc58e434d869a2c5262ccc59257631543f08ca0a59308648a152bb8fbe1fd462e4c598fe21fbc3ec8c5883cb0acc0f240df81ba037c03c4ba19d3e386c0938e3497274aec5c9826917414aee136827717c50d3619b834d16454abe32585c2a50f1fdc34952578a2250849958878a49f4a6c1ce8078a3cf52cc02751a78e9a0c528d2c4690f16550a8d0c4a301ca02aa8cec70f0e7d2e7614182731739466e69f8db4a3030e541c78760a13333b469f800719f133b684c808519da001484c80911ae1426684c95671b0945d69519174a2ff0a5c14e928699f3021467c4db3a4aa36ca8bac6dd0de20a5c14e84b701a1434628e8299053a4342894c48d26dd40ce1129032a1ff1924234953e85370a6c14b85d903c543f60028066a1ab0a6414b822721a90a1e1308286a1ab0f1c1b750d182be0462204c299053a102285fd099042635d284cc2db05b20b3c16e853ca0df08bc819c5d903cd34fe81980931a7d414633885e6a06740cc67680891a7d40ce0028d70a06301647e44ff3883a33927f3c2232f6d36ce20e84171b653f7611297b69fab11a4a514fcb84a2124432486969f930f9414d829d28153f0636e86f1096d2cce599833b16393eee232846123f53ed62eb947e863f028418f811680eb04e403a4f8f8e361bca797d2330b0a48ea76ed537054d230622f88c09d7f2a149488536992b175c64a4ea38822025a720c11d20f537be220854c9a8b11846a24dd9864a045a6e0c02f07f520be449882e9b575e0c1f74da586025cea6c8d31905113636a5c857a87eb0fd440f4d138ec614da688c2212f65163e17e8200814b04fc03ac76f0a6d0016aae8005014a371c03a80a5000a55746e2858e814b3444052800500ea163cbdb82251b82)) (q (ReplayFast.packedGroup 6 0x54bea11952e8c53183cb1b8628aa5f255408b8bd724cb1104b5f525f967a2c7c19f8ae6a4a3180c324848914a21a62625cc4b0c56185c56b4c4b95b2186c5b04a0f8cfa5b04a9e49d1872632924dbc575158a457a4afc9b713a2283c19e895e978707e401d8608976315342db4a63894e1d843794a518e560e5469549a986020afc36a829714964aa40dc967c934b067cb0d462994a226a431489a50516077418087a303ae03545de8a6303f22f0c7538bb1057d2f0e31589a2976318a415c86db1352269414581dd177a1e8c49394c7034a5a1c3158bc2972b18ac56a4a638e5a18a430783011a560ef4023810101865dac75383e50c1126964d48629021a0c041428391151a1e8c38d82bf0186508c4d281f51a5618ac30b8ad7172a298c5d849a58c56185c4d389a52ce926a66258a8d13521e8a546c3910e5a07dc69549a98c52312c3078301052e1c6c15f80c324a218b40238a8d0c3626a44d594c0951b2a3454794c0a4a31cb4a7a92649897312c1454ca597ae05d263cc393077a281c4aa4c4b94a218a40eb81dd044a03545418b5b177a54bc528810d18960c0498c8ca50682458c358916707a60402531c061067a330a310c6110c42187c63c4a51a4a22944314925f03ae1ebc531952f808e3a9a3d7c5c50c3e1eba531ca63298f0c04080547ba6463c7c0478f7ea647020499154479c9e3aac0448dfea6f73b2c0448e0aa4bf18a42e281e10372298c92f8a4b2b760e442e2939d00ee508c987d79925d739ec96ece49011237e292fc5c5052e4aa439687a2a4a317145de524da73a013291cd239249a38440968e22a49b04949875239827606728f9c301052e0afc36a8c7724dd328e5678625167531de0dc81e094c7067c1de8a510b8a18a408683010f461cb469581b903f2298c21f844109ce008408a8a99857e1b6c0554a638c5217143d183bd0e5a34ac0fb828b044a07e40cf96b503722ef4207892728460f4c0d28a510c1e0c0407c9693057e4c646d286db0dae1b643e3860513e61004055957f1532298c5628c77241e49449239685205d31de35386bd24712a66307916727de458a531ca631532339463ac1410276403a54cca711daa171c7564a71827e38a43558e2094c754bc7158ed91dd65a1475b4a518b8a18a44938301001a005c02c843d089a24140f08225050a1e8c3968a51057e4c6436b854d12da06941de83d3148e34acb4987c71532459ca978ed894a31cb4227844d087a1114314860f124e0c0414b82b901f225b42a3854d100e56ec3cd82df0dce1db43034629860259c4b1a87a3124e0b2c314843d089a1534180967101aa4b2c36d9635124e24144b681a5132a18943138a7114a228ec26c968714c524164ad8625126918a648291f28c3331d430c8629194531d663b861718e947ceb06830125961b64b1a96710c1e1e8c30483e5177a100cac48ea6920b583418096712c6a4b2c36c890509ce1e8a5ecc1372d0518565b0861515b12f5ea3d8110946b2d74592833f15d9139e0f984e6920b1e8c00f801307ca183c0fb96930c091ebe4d5862315050436180838f021a5ab496547a397ae497c5ec8ca28ebb14b42958a4889cf07e475342498272086c3b7935e821b0e3c1808297064a1b7c9ec810c821f1dbc482410d84924bac180838f064a4b74a63937b17a2043436b82bf13e61b7c3ae86e72972231408787a3124e3a9c0fd843f086e153434c969106020f5421b843f057e0a5cadd89270d321814a1594470f5e078431984e7000a05f2273c80b0aa2159cb5796c923e61bdcb6284dd09ce28d28f9ca531536273c4f2852d0d1a0d4c8f947af901610fc14b830103ba5a2c0be85510ace5abcb6487af14a62a6c54189e50a5a1a3432f924c8f5f1bdcb6284dd133229643d789daad8b29a44ee899b0f5f0bf43d754478c6a435a124c301071e0c9496e86d7057e531c1ea875d297223149bd810f2b761e8c9758927050a07d412494231d4e05f421f84370cfa1534a2388090ace5abcb6296c994ae5b1e53384dd152d5b16b6296c7137e0d4c3319162ad8f14b426e89c106a6018474f56c594a6273c296866300c23b52b57c94f129613744ae4d57843e1dbc5794d479a8e32dc66981391985351e6a38dad026a355a6a3c1370282351aa63c19f26f75abc1c794c726f62f42a63c441088e10e4a6356b780c22dca5a7c38f06492b165628b4f1696156c5ab4b4f8aae15545a74ac5957e2af42a98ac4ad6b00fc1248076a7531d549d456af86020e3c15f96ad8dae0c92b51ce8f01163812acdc0831df14066b5190190122566ab51ce89235a02147ae569bad3646dc35191acad371aec3529202ad2f00fc03b569383f64a74301969ead23183c30256878802134ab42c76f027e12c45a3568395d62bcc2938ae8acfb0c0415f871b03c11e8e0dc87a2aceb5304b38566f90de469ab36c4131ef6520c4f056578a121604b2b566981f2147a53ec5090b0211742589455110e223453e928f0cae14bab2fc41d22b559663288450acaf04f422d8023082212c4ab85653a5aa5502b0fc45d29bd585639d92970e1619da482d15b120a3a6c751c005010a3db2482d15b120a3a8c04b8e74a3db39340448dfc9d47106420f91e2920b47a48f68ea31d411be637c861f0e691ebe34687d907161cd448287ae8eaf1d5c3e244ff898e) (q (ReplayFast.packedGroup 6 0x281c0cf800513a1170e18085c3020131d60028e0913534dbc7c245c386020afc38d87110dae1b6c98c819d0bde103c08681a5077a067c1e996e92aae0c8c3b6896b04162b149f7924708073b8481796a7241d06760868301033a100c2e1960d057e26a438d876c8b87100c08680c3140e5b7c08b819f0872170a201c19d00ca100a5e0c3011a565d1c1454ba19c7e3a840968ed2880718a42018bc1034a2c7407c8bc0963b36940624a71826a04a481d496d9c1a20fe0448e588f370c04913476d940e0444a3c960c8ba720fc2e98b1d1b59174e0a081291a71100e2f7810d0602100c38d967103b618dc2ec82bf0ba60b8c36f872b0eda1e6c3d0880b149656ec5039423107e25b4003907692db369c0a08db8907f0b9c1718cd3107e04b4661479b8602100cb3881db0e360afc2e9876d018625b42f789270ee2011ca604771886e111c2a3476d85c625b42f78927034a011cadd94231d4e201c6a38437088e15322e9c30108061c6c15f96710ba6076c0ce896d124e0a5c3b693c905160e4469581f51d4e10dc54485470a9a1dec7e0476d8602100c38d82bf2ce2030c0ce810d06020a5c14583911a5603e4a974403833a0a5ca9484030c7258d40f0947d03724aa2201d383033b100c0d28521033a03e46d24521a84603e4b06419d821a18a42f7840f050a100c1de819f07a6148407c80c5a4721db40ce813d01891db691c8ba08a435ba408a8a072aae110421c844b2766583403e92ab0d320894290876d0ee204fc8ad91670d563a923b8cec51db21adc76a476d9c36388c5388e2a8a430c4c63a87708807043418085210872100c08b875381860402201c521087610dc21a896d0bde18a418082970ea6255487994232c1a59c496596352a521b6431c84e72b121db475384030c191d4e290843712da11ac23485ef0602011c0808ea703ae08f2290c9270a421d4c95589550a9a111c290875312da17bc314892706020a5c2a48511008e04049558ea701862f040eb96752a5258d42da953d0c711d4e49393690b870c04080810d06020a5c06192ab18f2351c6ab8d2a8a430434180871703fe4c6411280c30b865b7c08b85210f41170e18081ff2846075c932822503ba4c6438b896d0c52249c14b8bc112aa54a42a39535088e1d4c9e4879b0b8654f627392a8a4cb4c644b685ef008e201c7538a4b2b7610fc2239623072a47b62bd85b492db17bc314810d124e0c0402d8015088a016402e843d089a47b493281a513a225b45e0854d0e2e07fcb1e880703ba0894add85b50c721e6c1ca857b0dd25a1a932d1ed089a10f402e8059124e0c042a3895507a649940ff82252bbd499602e8059089a10f4493854712aa291c07c805d00b248e4804907302463a7a8f6c44d087a017402c805b0bde103c314810d124e47b42a6895f12aa06945238e9f062647928f6c927089a10f402e8059263247b44038fc0a3db151c07c89548bdf17bc006804c9eab42ec74080811ea9424609481412121402e01d92c08a1b456c28691ec9aaf281c08b819f24ca274259dd00b1d4204f48f74771a3ca3a6c09e90068ad310ec2b445ef8c52043449382970bde1b5437a87170e221c6ca9e960d0186355cb6f92a32afe1dc257dcae916420cfc5a34771a54615240d285230c7e1dc424b8afb23fd1dc65678b3b163e2cf4b7982a90fca1d2cb218770aaff15240d2863f1781467e9ca915a95cf2b3c59c81c915cd355e2f7953d2c1a1b5414b934b2afe54f4b0680c30bde1c6c38887170daa18a4086892706020a5c6ab83bf21ad355eadd82df1aae18fcacf92ab045610ec21a876d233d567eadd839518f24fbc57d92129aaf0e441ca837b04c619e40328c791aae4fbc8b3925f2b3e28d2abfd53d2c1a17bc36a8297034a435c1df85b695f700144e88a071782435c1c88afb04c60dec1ca959f16b613cc5a1553d809a0c042f786d5057204041de80391a55489e6d281a5020117be2f783011d6f03e415f4d01abea458a2f7c301057e340408696df01864b2c3148927000a508c4e89227178217bc142804d007645c49608afb800a2bec55c936f2afd17be18082bf1a024b2c49392271d6e17bc92644078816101c24485e28bdf0c0496582bf0186177c370976b051607d42f752278602492c913863d27072a34145524b8e7e06344048548a44f5ef414b81dd21ae18fc1df873e9d6f3adc6804bc1a44e2f0471f5227a44e41d409a9040a44f04a408e90d2a42b1ca4395880a9d6f0c049658225000a0a2c026839103ea56ec8d282609a030c049658d012b760e449c18eb6a3d7176431f4eb7821a56ec18082bf2596508c63c947d072a18a48f58eb71aae484c0ee863e9d6f1e7c75b51eb8f3e0434add8301057e4b2ca118c7928fa0e441ca862923d616dc9f751eba8fa508c8b3828b04160774026863f0076492c7739785244d355e3cf8d571d6f3adc90a91eb22c548563b5876924113ade5b287d916d1355e3cf9167241648546ab8eb6a7df4fbc3f587d316ad4fbe5b287ef16a94e0e112828a966f4e0c34c4b35966a2cf42938b36a1e743cc8699075024247ba879d53d208204b4879519fa3464fbc8cf559f87d62d1457e8b491642125c3ec959e9a030c0496586292cfa5ef46ac8005284634040408cd6acfb0c0414b83bf21ae0afaabfc06f1c1154f609c811f2121) (ReplayFast.packedGroup 6 0x18ac4224ab98c4e0c040ff92a70f3e2014403825900fa0e4c528830103fe1c5c95387a10dd24aac2148ab895871a3424c9594957f2b0c317818b1e312ae627784d912d62d32313c07d04b20e4c0398a51033a249c31383db034a51f455acab515722af65b284ef16a92ae6a3e8ab916ae2c045a987d122aa09b45694ab989de149c5618b670c5e1f542ab8fab2cf2491a55acb4115fa2d1c5a487d522aa09b45684627823e2a6403e825907260b8c039819d052e4d24313955f156a24cc4938abb06022afc55c8ca3259658d44db86db15865e1c26e95b915792afe27984ed1586202455f4ab5823e0a5c12c82e3269201ccaaf892700fa0674ab38ab515fa2c2459c8acf184a37bc044814920c537be84b84ab21853096043808b212e12ac86c4acf984a2b3c2558def212d2ad603e811f052e096417193492ace0674039839315324aac0328437156937be0498f62959f3e7c3b78f98956b0c04a7f955f124e08dc6518ab5159d30967c3876f1f011db6591903b16a9189e307830104b201f41c98073033a557cb1b86272ce2559c3b68b0315822b5455ac26d26751db63078c250c5e1894564806f156918be561806f160d189e3078def2c6e0a5c12c82e3269201ccaaf8301124e016403e839314a20674086806529fe075c5bd8047159e1db4317862716b537be14b825905c64d24a634ca380b2011c01081d700c92b3e5688ad5159e2b2455a83eb00de42c47ae80931efd047e12c8393021a047c2258114823f09641c9810d023e10e408a49b7936e328c043808b21d1328e7ce80931e512ce68ad914301263c724dbd0cb1ece02248e447dba1ce43240458f26823f09641c9810d0222003c08f804c8edb328c59c411f80e6043412c8393022a1104088800f00fe0c0450382bf0e361c44054960d0a2e4c64aab807d14a20674207896b023e4a9c33f820b02020e4c0d283c1136e2b147d284030ed62d943ed8b548c432d4c5a8862515a5047e0868259072606741808a07057e1c6c955823b0ed901f612c8393021a0c0403e81a5023e281c08046198c42186208fc07d034a37bc21d92ab023d37be180819d00fa06941ed8807023e37bc03294ff20864a8c782504388da19da6f7c07d034a047c032819d00fa069408f92a31bde0c04a7f8927021a0674528807d034a0f6c403811f00b2202412c82e303ae43cc0238b7b020137be32982369aaf10d46f7407d84b20e4c0868d5720ee281c03e811fa086415408f81291c91415671881352069410e73a9055023a42ba782cf0522c604e40969042a1eb161c9a15093a12614a42958c88a127320c2968c9a9e0b458c87a811f21252dee15c80c3052e3a9cbb584470892588c531407d80b2043412c839320ee281c0ce8d5705c601cc528892706024a8c9558065086a10dc21d94ff00fa2dec0ff81d70d323c1475350f3977a18fc8794f05831a011c01d8bbd278243ca5bdcb7b205e3c7409693c51e0a022c81b502f8306064c5be852d17112dee84b818303262dec5c48341205e450a84bd0c721ca022c7924f1da286456c0458f1ca0ef355ca634fc1ad463b126abc259072601cc0ce810d01f236946ab92ab086a10e403e81151b4f369c6dc902f276e3f04045901aa05f3dc4045915a9f834edc092808b210936e68a18ffb024a41926d3cd811b4e022c8a1813f025a3ee26d3d3b71df2049c7854d81a2b604fc0968fbe9aaf369458e8111022a003c22094731a66355c0a0813d2b36450a6abce17027e39d2699ce7d1a66020c8a1813b1ff534ce77f813b1ee131e68a18ffb02763a3a5e0d143028204b47194629990e327c26e8c968ba72f142968bd4885310d421c857684b30c040ce83d51a561b5475b407394a20674086892706020e4454683d51a5606940cf872f0daa5d0415f8a070c52095c12c8073178210a42e9956700ce369c6dc812d1a652f06a9a86928c530c040ce839107aa067c2f7c257297e09620dfc3012c1a4b2c75386d9037d170e0cf839302f114861c881f51a5506762f78047033910a65628d80833b31e47e0843b086e10f421a83011d4e067496581d7037229441458391151a1a4c0028260833b3f0421e843718f23a9c0d983010b862a64b3a85ef1782114c21a819d081e18a4493829f052e1b5438b871127be152415c8d5708da019410595890a4218e48b884292215355e63c82b90b862a641808fc10bde1c4421e84371d4e59d420786292b1218e48174a998602030c54c49d1833e27425e0cd57077e3f0421b843d060217bc02381a50202030cb3a843520ee0a2c5e08a8d0e5e54a4b1850779aae20247e08437087a0c042f78047034a040406196751d4e06cc00284530b8606742078629053e0a5c10581d725961b5495484e70c72442c817917108d611b4214d285184a10a4b6c90969aaf17bc0d2840f0c5216dc9518d56929325244ad503b867e2baa3edc7db16d140be8b8936f1d01011602284892bad3f0663c92ab0bde103c31480f91aad36b65908b2709de2c8a6abc00525d6355c9b790b09aaf5eac9754949929213bc4a84d399296588c4a784dd09b22574890895298f3170c18082bf0db602ac38d87110daa17bcb06819d124e0a5c0238101077a47cc937828503ae4af4b4396af004225244ad84dd1299170e08685c32556508c21c94c92c19170e08685c30186)))) (q (q (ReplayFast.packedGroup 6 0x4194503811518f210e4955411f80fa0c040ce807305be0f5c3e783d5033e06940f4810d124e047c6438c8f188e2e0c5e5810505fa07fc19e8c0529fe3224312885b11e2215424c828104020704b068a0720c507fe1409142823f0c040ce807305be0f540d289270a9201f41eb87cf033e043408f8bc5190a2df462086f7070e04141a0874b266e450c439887504ee23b44818bfd10b60c64a7f9092823f01f4180819d00e60b7c1eb87cf07aa067c08689270a56047c5c08c45070e04141a0874b266e41cc43a8a0712060afc37a8318823f01f42958301033a01cc16f83d70f9e0f540cf810d124e1bdc08f852b03fd0c661a089a0823f2db45d68387020a0d043a58b77134101f6180819d00e60b7c1eb87cf07aa0694086892700fa0c6408f8763075a2d045a28ad10dee211447888db050212648a186cb15f6197ca7f8b42875b0c040ce807305be0f540d28927023e1d8c2a4831900fa0f5c3e78b39075a07a45a98ad3159e0a0417e9312875b149c2778ad903ff126414091c4823f0c6403e8301033a01cc16f83d5034a0f5c1738927075a13b430381ff26321fec0dc811f07fe3a9c2908afd160213bc5834607924e2192276c301033a01cc16f83d5124e2a342768b08875b0c0416f83d5034a249c1d6886509db069498c894909ce0ffe4a5895309de25721d6c30105be0f541eb87cf034a07a40df8b6515b62d545b182fd04da126436743198602067403982df07aa05463888eb6823f0b7c0068381257901f6307963702a20c040ce807305be0f540cf81a5124e01f45469697023e06fe07c9318823f18842a481bf023e0c620a8c301033a01cc16f83d50e363ada039c1510c1e58dc039425992ae0354010411f8c4a2d745818ac11686149c037811e837f2d145b28b070c5e2b64293811f84da3d8a03ec07d0c2a2d6a03ec07d15aa184c56b407d8c3a18945ac407382a201f4039811f0e360eb208fc07d02a2312c3078301177a1bb408f92cb0db2011c30483e5037d047e03e81510dda2ef4625860f04b20e4c0398a510602047c15f879b0db2181c304848908021a64225857b020206941e0933d0c41047e27681510c1e047c54c825905c601cc528810d124e011c1ff46ed920a03521ffc2b9052e2decbb5801f26fe178c95d83ff166d13b60a8807d00e6067438b890d075a1884039825900fa054438b9319075a2ef41c9804700ee03e455f861f17290eb63078c4b256e16ec303925125d9054618081510e2e13b41d6462796821bec5a944ed900a1cfa1d6c19d02a2243403e825907260b8c0398a51021a0a5c276876d26921f3c18081ff0e2e249c1d68627006a01da313c37b136e5e1c3138a350fb610a42ba84d30dd21bb425088ef0a8e18343d085d90c710eb61d692d12f0e26da52ac68d2aa1189e591862716ad28d60c584ef15751db60ce81510eda4c62486c1a5100e0f6a276c07d02a24c640ce8b5309da1f3c3b6c0f907b513b603e825914a22d9c0868b270e9a01cc583837b15862c1c493826d15b20c662778ad082a30c645288151033a13b43b64865957a2d1a3b6c319124e05442a4807d04b20e4c0398a51033a0c0408083c1156913b607c880b07b50eb62a8847115890c660a8830109da53fc1d6807d04b20e4c1718a51033a043449382970e2258d415f81d70e7e4d24b1b97870eda11c456283188edb0e4c17188650aea2decadc80470dda1284adf863a8633152418c90f11da202348e7431986322dec01a8047166a5e4480c431994aa25420a8c30109da53fc03e825907260dec0398a51033a043449381a507b61f3c404876d02a22bf455b8b0b160e2c0c3828ac9108a23a499987232a8e15442ad86830d122bfc582896b08e21bb4200863f0c0d0546180892706f653fc3b6890d164a2b045af8b4316b62ce456a874b052a1c840f582fd108a23a4437933310ce1c8c0a88318921b0c04493837b29fe1db437f890d16ce2b740f582fd108a09bc989490d8cbe1a34517890d11b609cc362476d96522da45848b4716ba2d943a687050d1a1eac48588ed108a2b6a276c3ad00fa01cc528819d021a13b42e28a3515f230943b681a507b619e43e78ca315e619848a84ca3919619949618e9491972bd43468a2f0cbe232c362476d924e2bec2e285490eda328c293914a99472bcc739867925853096086807300fa0eb40ce84ed146a2be4134807d00e6328a5a4d1432776458a51ad1430b8a328c9dd867922c513b61d6807d00e629440ce810d09da450c5a49635184a28d4651cadf04de2b1a5a4d143124e0c045a48c25960609a45764b49ace2257c51ad3bb22c617648b0495f95e62ba457a8ae315e22b1c38087d12cde23a442244ed80fa09640868927146a2bec27681a507821db4a3e84ef169113b608683012ce21c6c15f81db124e01f457d819d07b6257c40484ed0ed92d3631b963689db13b4b1b863724bd257e493810d00fa2bec4af825905c629445bd8b49008e13cc92f4b49964e2d9419f8af095f32be4584833f15bd2ce637d870116c92ae617e81eb04090eb695183ac8c4f1d3459c43ad80fa09641c9837b00e6294408689270602189c38b81ff03824a9c3cf87a10f9e201c4028745167236b455c8abb15fa2d245a28ad1075a07ac17e826f0c5658ac4854b3996ae2c045a08b5315a61bec3468d9d159f) (q (ReplayFast.packedGroup 6 0x298c3ea8ab7973209b45f347d58fce1f5460a4a639f56020c76c456384c60adc03f807306ce0d6c1b4832d06020f74023837b07260e541c8806500ee18a42b1495fa276298a314c26904ee2ea45cf8b6b15922e9c5d18b9b174a1c143e886650c51158e08f85b7063f5a0c4af8b92823f047c72980831e490ade03f879b00e60d9c1b4830107960f241dd810101860acc0238563156e1cac15b8ac312060c7c85b4ac380ca2ad44c08a639daa0844733431f80ca240c0499396856f0d9c03282b705660d6c1b48297262e4b1c53a831f1586452c5ec8a629587431c725903702565a0a55bc36910150c7ea64831f28e1260653189811cb9298e7258597258e5a0c5fe852d181d260648182770422395c2cb85d38ba62b4a481d683148e240c4afc52b120b14a46024903972627140f848cb9d1e1b3e72980931d8906760ce90c7012243922fbc08d011e36622b1c07306ce0c041e5810100ca0acc06183bb07921f3c03f879b06b60da419688010bee04743d1865d119611042238563158607c22b1d10b25362f5c31786cf0ac63a4a465c07306d20d9c32e8301020217dc159811d0f46019415b80c300fe1e6c1ad832d299218bc481801f15862b5c2b192c715be2bcc4658aec8ac7442c4af94cd0ac5240e69c80208cbb4c5c1c08980823b01cc15b80c306ce0d6c1b482970e5a2a3469581f3023a159c3b08a890cb917de03982b701860d9c1ad8369052e18e4a948a8d1a5617dc0f9811d0ace298cb11865d89ce17064c093168acf113cb02411d889a111c010407f80e60d6c1b48301052e240c0d288730ad228d408e807f088e144c28a851112d64ab42b380c3056e492c31f80470c7254a401085c11209159e48181a5298d01fe48181a500e60d6c180807f2992040203fc07306d2240c0d288730a9a10dc51a8d5706022adc2d381010186159c9a9865d006a2b5c03f465d80e6240c0d283670cba4c3a573c31328f5159e1c9856702e92b5e1c881f0957f39940448df6956f01cc1b48903034a21cc08e8a351aae15a418081010b6a20041dd95290ea701cc15b80c306b60da4180829714ea53dc2388a62823b240c0d283010ea604722b3c00507b90476180807306d2240c0d28873146a2adc39796232c6e04742b384710b6a00ec1dd81f1004234aca3081f30f4626da2b3c1a50b4e159c1ee8391270e26dc5de87a30802109a2b1c2111dc50476180807306d2240c0d28873146a2adc39796231dde0acc1ad96df056e58dcaaa83670cba15a414b83c9076e00142da8d2b14ea158c27387610de653143d18427023a442a55bc07306d2240c0d288731aae0d6c55b872b15ce10e456b8005157e27442bd4ad780e6240c0d283670cba1ca43968ad695cf01cc1b48903034a21cc1b3865d156e1ca4396854d0a222afc56bc7a31587367c6ac808d19ad2afe0d283c90b692ade0398903034a2adc1ca8a5106d221cc51a8d57157d0476740811d258247fc20b91f6823b2b9c18990dd023a41f255fc301052e4f6408090d7084e0f94273840c956f01cc48181a506022adc15b8100957b35547584ab780e60da448181a510e628d46ab856906b60c0414b890514ea0e4c1dd91ed0a2216d255ad4cd258d29d61f482971a564f640de8020946b10f4226854c920b4f24531490380e60da42a48c6b06ce31dc03983690a92032414b890307725514937490380e60da4439854890eb3fbc8b8462fa5de18bc71f8137208121ce18080c90201219e159810090cb2194041808d1e5118be31792ee8d9f1b3c432d0cb01023d9a3edccb71982024c667479b80e60d9c1b486788edb390486d46ed9ca63b140448e048d9f083c4af462f824204ac72a44ed807e13b2314c105181518566428c031792323c03082770a563a3a309ce23203602447fd46078c0e04ac0938e2a8c0f3b64091902c89db0b7c17384ec8be7435c080419d811a0672276c05b03e24a6a0ffce511c7207fc70143ad837e0eb404680831e450eb68628f6120c607fe8179272837f023c04880851e35067604791c482a3174c314852d17fa31ec13b80612b1d047e04680871c09043604891fa80fb2d745a1852716a101ce180819d00e60b7c1ea81bf0602067403982df07aa0544180819d00e60b7c1ea81a5124e1524086811f075a01f462484ef189d01f603e8301033a01cc16f83d5033e043429684ed03fe2eca276c07d0602067403982df07aa069408684ed09de2eba276c52d0602067403982df07aa067c08681ff850207fc08180f91b710ffe0338f62875b047c180819d00e60b7c1ea81a500fa0f5c3e7819f075a14b438083410e960c6447f88f911da21bc07c82bf0e360c5c1ff84ef16de216c5c343ff833a450c180807305be0f540cf828116e10c5e1c38316875b0a5408f8301033a01cc16f83d70f9e0f540cf81a503d20eb464f8bd514ee2e2453a87210df60bf41c383ff09ce327430e884511d223c4463886710aa036464b84ed2596070410244ed8db61c6c2698c9b07ee17ca1ffc2fd0602583415f81c10e36326c312885b11e2215410243ad823e0c040ce807305be0f540cf83ad09de2e321d6c07d023e04140ce830100e60b7c1ea80f9021a0674180807305be0f540cf81a5124e1524294960d075a2c74953907b00ce369a1d6c529022204540078441087201e49558d3283ff) (ReplayFast.packedGroup 6 0x2a34577475395e22b3c56343158ea601cc196836906b60d9c0ce81a510e61f3c400876d0f362da418a88e90fce2b6a18ac74d071221bc99983150f562c243448a8d16c51e6e3a586630ee62ce437b8b448ea701cc196836906b60d9c0ce81a510e61f3c400876d11fe23e448088ed10de236c3a9879b0fce1d2c1548315160e2a3462587d48fcf01cc3e781a510e606741b48b650d9e2d1a3eac2790552198c5b08b670d121b123cdcaf105522bca3a9c8f910de01cc196836906b60d9c0ce81a510e61f3c40087530edb2b8c5948b2b16422c9c331874716721dcc47f88ed05522b2a3a9d1a715b90c561c28314823b34ac0fc811d0201091613c862b05fa1b3c47488f110b221541228c19151a3134371c1ed040d091613c868d03d60e2c122410380e60da419683890e9a0c5caa593050f56040c2a885c316f22a343448b8a8d9f1bec56746658e9a21bc99983172a964c145c181030aa2170a314c1a5060218a4080421d95e22ba45798ae3158e1bec10e8ace8c5301cc1b380650c5201cc159880107760694439807d0e360d9c1b485690b4e589433286e10bcd19960398369146a355c2b482b3018601f438d8301052e29d49e487530bc118a631481a50cc9158eb1185628ccb1b3c048808d21c918a603983c92295067603e8b4d033917de73e914b041e44222f9c2330bcd04de09b95e08bdf1db475645d38bde39f2191c395064507c61c8852103e1158e1f48437141e179a295c3950ffe0f72293c02b27ba12c4bc144bb8c92328208dc8e50a4e38ec711811b1ca505463ac9280819338dc75681271c3901fe74c87671d2901f6039836700fa31ac63b80c90e3a01fc25d81511a5513ce2fb8d430122354a25dc07300fa032418083b90201054637184ba82930484957410d8a562cd203ec15109e601cc159810d0f360d9c14b80650ac601f40a485d321fa4dec2e68abe8ba73aac0498e89076e435a2b1c5d309e601cc1b38065056604343cd856300f9174e07c84f28ac7395c72785cd1c8d052666d8cb90b9a331a03ec07306d2158c03e81a509e60d9c0328151018604341ad938513a2281c0a48e4f1c5a12ac5a18b7f020a310a0a4c5d3095638dc6ff812102922b022e9cb4303062dfa2b1c4f300e6043403f879b06ce019475680f90ac513b650394c913a24f2c220844709d9158e87e86ec89e70c0427981008a4f149c97c8e128a4f04cc0908e1089e7149c08681510f3601cc1b38369034a0f1c279806504d2493427bd2c704223972279c073078e149c086807f09ee39f411684f289ef01cc1e581a5021a054403f836700ca3ab4a3e942909ee2fd2293c10d00fe1e6c039836706d2531c0d2852704d2019476a4527878e0d9c1b480650a4d14ae295852d0a5231ca295cc690a563182293ced50a4e3a52279d14b0422442210ed6431341043608681a50ac6054403f8073270a16dc1e4863f177a2192086c07306ce08742b18151021a2fe45ff84f3182504360398367043a158c0a8810d17ee2fd42778bfa821b01cc1b38369043a09a42b1807f09ee0fac08683c721b6023c8fd410d80fe043227bcbfd09ee300a086c10d235d08762b181510f3601cc1b4821d00fa018459a85d307d6018459a807d22e619945aa84f716c9174e5a084f71689168e0489200843b054403f879b043a017c03f879b00e60d9c2d1924d12be44622d1c07f00e60d9c1e38005249a429c0408f3c8ac705440cec7110e5201cc18082970e7e0f2c1dd85f282a301fc3cd807306ce0da418081510e521c4439f83cb07920eec404810101860acc02380650ac62ad4134819c8ac701944c088ca870f072488542b780ce2ac2136d0cb2392023c749415184da0adc03f807306ce0da40a8838704d105460a882b700fe1e6c2b191d323ae1adc8e24563881e158c03f879b00e60f1c0028ce526463e022b1c07306ce019403f8e7c84db054415b807f0f3601cc1b383690602158c13685d300ca18a476c8e8f1daa0f1c33281011ca60acc2d18e6703922f52314c07f0f3601cc180914b078e040415985efa212087610e91928ba70adc0a8856304da01fc8a5807306ce01fc15b81510ac609b41e3800500ca1bb418080730f3601fc15b81510ac609b41e383b70202030c1ad800517ae103c67285d3241647ec2cf8b508ba733943b6456380fe0e1e0d285b684db103c3cd807306ce0d6c1b4830104da040406182b300ca100c963800513a201f40e483871d0e391c73687670b3a40bc5aa4387800a339484e80811e6d0c7e69e8cb9010233aa03ed09300f909b6039836700ca01cc1e3879b258e0ee41e3836718ee35cc6954269ad0609a44828c0e84d314b42958bfc82a301cc2b183b9033e069413182b700fe0d9c1ad8369065a011c032815118ee17bc5288077063e09a413b862916d60e1c5cd415180e60d9c2b1806501f2011c1dc819f034a0adc03f879b06b60da418082c10daa1b6c36b826d151a05444af852784ee100e20185d30a56149c568440397962f542948ada82a303e40238263081e1f9c481968301560454aab844112d64ecc5b9840d080605443ea89048fcf098c3f38ead00ce3f023f3c263010602447cc806723f509b603b8ac3063e0c8caab80ab12062e4c531826d0fce2ada136cb9704da2f92561c95f04d209dc5c98ac90a562e9a18fc31f1726))) (q (ReplayFast.packedGroup 6 0x457c2c9813f0b9a1dbcaf145f39a3a117c2638dcd1a2e36a42c38509027e55ba2f7cc7d0cbe32022e9d4332ad50b9e6b880051fba3f9c6ed82e71ae236d40038cca8b83170469f85d30bc3332c8188dc88ba7174c6a745c19a9e34fc6eb919b1a7e174c2e0814d0de20b741fb84d71ae2001416c817d0dde1b746658fe729d6131c2f38d671bb617345c245d39a7e02042e0cd71000a33f22ddc0811a9d159e3db936c8207040c2848dd68ac714249b242398ca608e2283cc5b284e317a279c1a300f113b66b18d0d1ad61dbc2588c8889cf33b46e444bba1323f9c66e43ad8dee2ae43e8831590ae23cc422411dadb22aac6de407f9bb601fc08e8cbf05ce33f466580811a9e001c6da42e785b60b6416782dd213214f208ec005023901fe656807f01220672134cced1af5067687e8db4823b43f46c9410385320a74283850b2b8634d203fd0fd198901f62cc859d21b101ce081807d00e60da41808297023a0ee407c92d900fe15240ce954527b106762a4871b097a0f9c289849f0a9610f4a60407f823a03e425c8297060201cc1ad811d033e0ee407c807d25b2076c0ce8103078e0f2c1b3806505ce0c541b483ad0502455403f8e8f1ff609a4201859f238909a609190652aae04549d996b7239d01fe8aa82690b2a100c0308e19095a1854643873300fe1764749440396822d2c26e8b52875b0a5c180807306b604740cf83b901f201f496c81db033a040c1e383cb06ce01941738bcf062b1cbcb1193d900424b14aab91a085cf0da498b84b912922654523805b04ee4bec531411d80e60c04433811c848b13cc3ed411fa28a085c73b411d848a01cc08e83c90206067403e871b06ce0da463595a503fe0b9c08f803914a2202a173c949148e17dc4de89c309de27320ffc3e9089209aa08fc07d06024b6406180210b7a06cc635810300e60474ad2824507921f3c0ce871b0b8a0d9c1ad8369065a0a7c14b880b0e562b5c2769275081e179cb17929b13a2047c1348403203209dc1d681ff1c9608760448dfa823f17dc10e811f0bde44646a29284848b01cc1b38064823b0c040398867023907c61f384370a9612fa0a4c1491c263ea47784149829237c40448e2082933ea40478efc826f1d84544411d860201f496c80c318d6067438d807306ce0da414b84bb076e047409b863d2f7a34ac2b193d903e600842b3843d0cfa0c5209bc11d0c1e01cc1ad829706020da41b3807d0e36067408192d918d6030c25d83b7000a2f5c4e8840f008e019414581490ace04dc2f3826b0cfa10f401041498a92005c00f81f12e824cf45738cd3196a32dc0a48cae823b01cc1ad830100fa4b64061829706d20d9c38d819d020631ac25d800513a20914023828b2a0e047438d85670bca04de1ad83b7000a2f5c1b4854906ce0a5c37086e714ea53d43e3843d1292248c33e8137267a270a122c3b725b20a5c12282e721ad091638d836706b60da45288d2b0e5e1cb4ba08245158a18b46f444bb87ba0b8c16f83950722158c2e084bb09ce011c01a803b256e18b44db44e785be174a25dc2df05c612ec02384e6897718f42dd85e709765e1c9e045d385c6158c273d0a30041040e0d283010202040c0d2887300fa1c6c039836706d20acc27380470ba616dc51a85e707d216f475345d3ad822ec423485b6848b1cb437097bd0c5a17cc12285e089cf01cc1b3836900fa1c6c0ce81a510e60acc27381030b6d139e2b49625062b5d341ef41378ba604dc986426b886e19f42f34245ad82532431785692c49047611983de82070694439819d00e60d9c1ad87cf079220043148315020614b408e872d048a2e446038c0317de300415483890d12210c47442458a5a0d9c1ad8369065a198c1358d431b42139c09996c11a5a532468a411d8c520c54081852d100201cc1dd83c90f9e0694439819d06ce0d6c1968d2b03d20914331826b09ce04745d68c4505520bf43159312823b197437b8c91023a552c6458871151a24245178c1c8cbb1d2c3b98c0b11fe0e244768c9105522f32273c1210256392c11990cc84d709e41358bcd175a2e7c546869b0d122f1a122cb91180e300c5f782a905fa18ac3a386f7071223a447888eb2666215445587ab040e1a943b9411d87121a24aa593f32a8d040e03981a510e60da40818bcb00e60cb41b481a510e61f3c18a810306b6311c4008c930cca213c0ce8c8f06ce30141dd827905fa18ac10381e903da34ac3968c8c8207200403987cf033a0d9c1ad836902062fc46278c51048a2ed2081c80100e60eec1e481a5033a0da40818cab023a34ac39784dd19310476180810105ce01cc1b48a9d153e0d9c60b83010186139c0f88ca917be1a54611868b04f2454a081c3150c52200403983bb0f9e069403e832d07121d3408188e90d9e1eac48488712a9604840958127023a1d4c32e8d2a8ea71c6c3708d0b196e0acc2f9465d80e60d9c40083bb079219740d2830105ce040403982b3018620041dd81a510e601f438d836706d20c0414b8a750ac617cc0f886951cb10476400807307760f240d283010e5a0472367c19d00e60da434686890ea61b3c6108a8d194d1d4e039836917ba2a345d3410390de4ccc081431580e60cb41b4835b06ce06740d288730f9e20043b6831515e22bcc57a86f70e960e243a988e926661eac517868915be) (q (ReplayFast.packedGroup 6 0x3e4b068ee11c560a9405e89ed013a12e49fe8e4497172dfc8aa811d0a4a183c8c68b7d170e0c4ca758449086e50ac738802d1c1e115425484ab17163b624c0c449086e08a44c04b8b87ca3b0c6718449088e10dc1f48019087e51ac2e285d707e24ee44438545112616a4a8a84c71dc114965c0860f16fe45548c68b7d170e0c4c08e8449002610fc1f28e0f19c63b0c77593e7009203e407b8e2b2a2e221c449854f0bd61a8c77685250d2d2e2617e8af8970f2dfc5c2c00522a92d1e22386d7168d2dfe21b8b7f170a4aac7674b8596fe2e046708ce3002610fc0458e0f249e539403d86af1dd92e0621b92aa96ff0f9404892052446104c0489205002610fc0418fa32b0a01e4a90908f028e48ec28796ab259e40925bec3e5083a105c8fc4b7b81063e8a5bcc3e500265a7a5bac12516e92dde52484fb14a52dd622e802b11c92dc6009961889f70f9c1f284fb09c6247cadc8a4296df137427a892096db0f9c00e80f92bfd2dae2a9896296cf004c9b54b658956252a5b1c08322a92d864a389ff068228b2247c48f00b6146cb2c4b5f81ea010a5aec1d700412cce01d956c8ddb3b1472986ed012600147474b17962e1f9458c4b2996660cbc1a38b2896b304ec5424b5180ba145c7ea4b4d8a16049c8224b4b8b525dea5a4c5992ee92d1e23486e90efe505259cc29d2b692cde069975b01952cd62ec8e80853b0a7405495e496570b4c15f95e8964f117428485832ba52bf635e9154941f283c7de900e956f1174ae9413588ba5a62098cafd156e04d409c81311c452c9655c92b70d252c8e22e957527b92c8640286ce963b146caf249a993523d9a585c5e3289e078a2dfc6090c1616fc3e1848d0d312c262f282250bbd2c1e0709686960b25f4b1d4b03871609ccacb4aff85ea1be257ecfcd156e384c09f8e5290e321c48664afbade2006c9aa4ab795f653bc55b8e9e95f73f347264af9a606082244dd5c911352bd631995fa95e70bf417a8baa95e30c141c8868705d603842bd4aef8cc2458a576c18b00de3c8a30ac2a70c2a4972571c65f0d950816178820495bf1fb413f83ae95bb2e3c33893ce95af18ac0e38a20959b0bfc1b383d495970e441b5828507a92b2617c83b326161be2562c68b0f5a30443644ac3a6260aa2560c70f0d9d0bce1798144923302d40588918957f0bfc1b383d695731a4c0fb8698956f04cc09c8e1a956b4dfc30483e900412aae32486928b8703742e145c9a41217248924a9d8ef219da27bc4f7156a3a0a10acb492586085473944f7956a13da53ec9a1251129d63c682b3045e57aa531c5ad2c7d28d651a9400939b1c3cb09412f824641640978123206a04ec5238005010a3c2c0028ddd139929461e593ae948f048c0489052946b3254a8f4a0f827a048c842809120ca00140428f1093a3104ca2f49cd9fe63c324e1c6e90dae1d7ca0a49bd85aa0b440be46698cd219bc22849a18a2611342208fb4932b0bfc0f1498191fe19f24afc0130099248eac392b283cb08bc0f2490985ea2dd2483c44907d20f9c21f85db0c66542437949058e2a12da481d27b009d24063bc8785151123fe3c08793151123e638b82be91cb027428584b128aa221c446926d10664a3c9d648cb8ea24d6a2b6c56d2ba122fe1c9817c917b1424240952c914b12c41f08531115a22c4434888b0c8251049ee48a381e2141244cc79f29c2322243ac7ff0f8d21ce9988f1a90e3098c86f887100ce3caa438c08b21d5219e0458f2a90cb024485a484b8842517a421c44b294a5342075c05901d51f9e92781788fb711cc26385870abd1f56ad481008fa31924b4e479b812242b23b6c067037d1d4e013812b0a1655c2378c6b321751bbe3c086f28dd719242d891290b6d1b86140828315991b761c7880706be0f622a1c5431b2d1b3e183873c8d370c1c404919c8d0f0e74b8946658e1e49ea32ec7112c7118a638883030581185645f88628be71c3c95c42058e0e072cade82048937126c5f545ef8eae4c6c33e442b885e10ac2bf84ab0a5d1706263842f085a161c2e088bd0d0e15722e0c417098e10b444c884a8b770f4c9d744ed99da36d225dc541096d0b6e32184851145047613484bb1ae20014329811d000e34fc2dd8cfc823b32ec08e86831ae21bbc36e82db1fce53ac81885e70c1a13b416c868305b6001413086dd059e18e439f93f50b8116ee6ed80070b7513b66c2869f1b0512ee08e8db50d4633b208ecd7704d2047425d84ed0b8334fc6bd44ed9ae243440038cbb1ae23f9c818917521aa4a8c6bd86dd0de212fc37786530bce13b46d9890689db343c6bf9455111a4a3c6ae84b1052e173461a82a5093255a469744bb823a35c40028ddf1a7e12ec86880071ade34ec66e903122ea43549518dd11a4636bc6f28411114904766b880050b8204746ef8dc51a0e37ac6768055000e33748189175254637446918de505cf104453e411d9ae2047465d82e7000e09a2173cd71000a33e46da411d9aee1bac6b890d50dba53ac95187a10dde0b9c2f38ddb22ea0a5c08e915b1a32359c6e982a50b9a1dbc61d411d9ae253ac6ed86eb21aa1b7495187a122ea1bc425f86ef05ce179c81885ef023a13b46ba85f30d6634822f9c6dd0de212fc14b82a5186a1acc43a45ef88be1b7437884bf05ba135c6d98d1d0bde17cc6f18d1f1ada) (ReplayFast.packedGroup 6 0x2e7c6228a9f017a0fa41f383e50e0a1c3431889ad259a2a4461182f704fe07b450887250c362ebc93d829506fa299c49680d729611c16622807d017a2a1c5fd8a570e0a0fac51f8b710c1e18d44d6947d15220bdc13f81ed13f616e40e582010b9e300c4274bfb87ce00745fd4a6b874229aa623c3eb14d931163f680bc988727c405a8a48923324644f680af123d30ee60887df14613096223843707ce153438784bc98471fb43fa8a7698434d740bb47e38fc64ed260ecb9f01791ebe223801d022e1ebc0894c198e2a0f9c25b4c1789ea137448e96231435305635c811c98270fa49de4c118fea1f8453d47f38fea2e6a3f1c7e314f61f7453947e38fe61f8c54d4c0f802635225d7c3e707ca2eba605c3e9038e07244fd8a87180f1c6c2f34c0581ba15ac0be4c03918e1a844694bff87d22ffa600c01f28fa077a5ffc70d0bcd2fee332947d0e1e032c25e4bf9834a2fde009804897e31c541f384bc83e3111c38781f097df1fac4a94beb817a007406580d1034a19943a44be7803e0c1c6a64b8b803e1c4c5c54be586d24a4a03ec0bd00fa1adc8b5407d80fa45ca5efc449087e1d961c8876497bb28343f28a1097b3197c4e44bd793a62ed63f289ce9753004c026840f15ce511a08fc11f22e5283e21b92ab04751ebe2b587c88b47168c75945258f5e1492064ca0f019113ce009843f09e5245e54587d915050b1e4fc87d913f9082652987d914b101f603e8281122d080e10482c70405212642481c7039227d2538c417235501f603e9144922f2f5c538870b0e522f64224843707d20f9c00c843f003a246ca3e8199059e245c47f946913122f1c25b898b1332033c19780b3200d29c65388ba907d20f945da8bdd24c618e25eec0bd17b226ac3ee89ae976b2ed405e8ba317ae2ea432983e70e561d3c276931e97b32ed44c644bb8e2a12ea5ebcbb5017a2f5c4c64a71976a02f44c68a7117af1fb44d64a71817a01f45da898d17ae1ca44c3870b0fc209c44d78d9314e12f5e4c687f113552f1e3948449086e0fa400c843f0eaa51a478b4bb5978e26bc5da80bd179f1f645e4c18d13552f1e5e38bb500fa1cac1ca83d71aee23fa5e3c01312e52ed605e89ad089210dc33b87e50fd626ac8d4899e976726b43f289aa97532ea48b84bb185a64a925d7c565099d2eb6547861f14fd2ea603e80bd0d7e1af48d64b958e5629c63a78a88936b34c474d8e89041a398a491ca8f0fb22a4a3e0c9e50fca279a2ebc449086e19f41428b9e861b10dc1f483e72cee1794a45422b810a3e2203ecb7904c601f46bc811d130101f605e8449087e01f46db8d650d56371a03ec07d045653ac755422b80fa112421b80bd061a08ac2eb867700261f045cf89038c6e01323e0c6ab1d6a1124009843f050a1a5c3ccc6330099175e03e80bd061a08ac22484372856098c08e83e9003e0064009843f28d219c43558eb50bae0a145a39511253a37fc1ca80892e5e393a2ebce9b1cc6082c224843f0f82175c1528e1d12061a645158799131a072c5114903803a1d3ca1280d08f8302f497b96350e9e2e8a2ebc0bd175227aa186c43700d239da03ec07d1d46456a03ec449086e50ac03e9123089210dca158085000a3cda03ec263023a112421b83e9003210fc18685d728d23eec002807d10462a149918d6880fb02f4186843f086e098c08e83e9089200642eb946900fa0864a1588770f8258d43858a890eaa29c44da87990b6e063450f47c1817a0c3421f843704c604741f484490032175ca34807d0ec608643e08671172a16dc5398a6d133e1fc4adb47c1889210dc1f3867b174e1d3c98f407d80fa47ec2d290da8baf0c34131811d089210dc1f386770bae4c7c3e080bd0026248c5cf86371205248e0098049060a56ec17081008f8302f422383e7002610fc1f289230e9216d45cf80492b7256ec52587c10af52eae2248447060e46041ec4b47802610fc142929a924718dc98a873e8e930d5c53987e514ed0c36131811d089210dc05e844707ce004c00e8bab0cee175c98f830d27ce012439f80f9168e045c5078b9686af1fac3f78a9686ab28e43f58a3e861b0c340a0813b06aa2d9c807435596ce2d1a186c30d10ee208c3a48a84861b02f4a5c8ba5061a08641ab83550ed645b405e94b9174a111c21b892329da2e5a5d5c43f086e098c08e83e908920064a348fbb0ec6086401280bd088e00745ca806310424a3c8b6916b0b324e94ac390568f3302f419789b90fc21fc45098799141926d63b180bd136a0d645d4c7e10fe227f43cc89f8974f27543ec89ce97472e8c3f087f115352e963f087ed153d2e8e51887d914512e7e5cf8a2d0fca28a25cfc7f10fda2a5a5cdc7f114e52e667a0807894e3111c00e811714e12e5e4b087e512b92e56223801d172a561c8f2812b20e12e56223801d028204a4ac3907a972757144e54b91888e10fcb11857a971b185c30d89aa970b3b0c8718081011a2e147cb4b8b8e2e078a05ec0bd2319248e223801d128e0d444918a2c970f08dc0344b7f854a39aa5bec71d058514964d1862b150502f62929155017a430404480051eb5149605e8093218102f68bb8b79231a11545be8b7f023a45542248437002600741f2860f170e0c4c29294eb2856383c6718ec31ce200b44c0916717160fbc443888d112620cc024958301de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf41318206870f2a1c4d683e9003e0f9406b827f145a2a7c14292630c72274c0f08386808300a402049a58826352a4c0d17f2695173e16e85ce8b7b04fc2de48758afa30ea27dc4ef09f5212604f8b5e8f8f193454e47c1845258b20a8c72b02a1101e01d84068ebb1f84a1346c7860a2692295c3070a55036e06d8a9884a7094c6c546b18e162c822b6c4a10ad909761ca825c815f1d8c0574681ad565c02332c1271f5918c622e940e808f011c6774615805636aa020c2190081075601681d4807f1174ab8403d807e00f22e7c2d52ed116f6231957a89b710eca7943b5af7a4f02090c12124e50e8e0908d9a86af169c92b407588c601d21aac5bd1a5105c63948170867f45fc9d5426f9fba50ea09bc0af135a004c06b8a2d0d06112421b801f087e0f9409b86530cfa19dc14289e70d2e18c454b82fd0c5609bc24b8a3f2d26564a137c2630d8e236442983b4826f04dc057826f13ce035c516827f153e01f419f8b8100264d746078ce51c0601bc4bd81a30ad616d219fc0af04de279c009935d026e035c516807d017a1adc24b8ce51702382c9bd806f1cae068c4bd426f80264d74057813701ae28b413f8a9f00fa098c08e872b017a10dc142806904de1adc24b8ce526f6395c0d2923084df10dc034807d12be103c6728e7a826f02bc06b8a2d017a112421b8a7706ae04dc142867d093209bc386895f0c6e1b3a137c9d3135a007c54381e10cc2072489a4137817a02bc53b8357089210fc34b843707ca18c433b80af09320f943188a87002626b431181370c6a013209bc07d003e238491e81e32db102be05e833f015e1d22079c1cb151502be05e87e5026e02f413f833f06aa0e5407980af0f820e8c1ee82d304de0fa41f2860f171a182454743a384c6047405e833f026e09fc1aa83950e5603cc00983a3130240e21d1cb8112be103c03e8013015e10fc94d8ce5067e02f43e0827f06aa04dc22483e907ca0e8c30786b10d4e382c774806f0d2e25e4304856b05ca0ec21d1c95f081e01f400980af087e4a6c672833f017a03cc22481430ed21a8432f86630d6e2a0c5eb8ecd0d2e18cc1ef82211d4102be19f80bd04fe0d544af840f026e03cc03e843707d2004c21f83e524c62a3c05782850bae2e345da80690cc6050c9ae8b9885e7004c21f83052c99050e1898142815f0cfc09b80bd04fe0d541ca80f307ba0bfc4fc83e507d2498c5478bb303da0c144958b8d05da0f6c196895d015e0bcc43188550502081a137c33f026e02f413f8355072a03cc1ee82ff13f20c144958bb305da0f6c196826f03d6081c428885f12ba02bc17943558fca2a6a19fc137060e1ca4079827f07d20f9419f8bab07b20b6416f8395071e2f7c544947d13fa284c30686f50e1a0cec1a9433f867e04dc18380f304fe1124223843f003a0cb44af8b710c6a18dca3e873f0dea1b5c1a983950a5629ac43a8697050a044c1958376839b21244d18989039a260a1a9c9af15262a2c4fe865f05e2072c30a433f867e0d4c33283a286a702f419f835501e604dc183827f06a614ac394839507b2098c08e8981088e10dc00f854509b62ffc11095ed0e1a111c1f483e7003a4b3408b8b8102362fba26dc07d017a1fac6238a48867f03cc09b8307017a09fc1a9852b04c604741ca87290892111c1f3843f07ca0cfc94c95b90e7e18d436b83230f8e15cc34b80dd29e90cfe09b8307233a03cc05e827f06a60e541ec801f003a0cfc26d88e106ce18dc06681e10c51136e3f589f0867f0a7c0798137060e02f413f83530a561ca41ca83d904c604744c08447086e00742a280cf0fd6292449280b3067e1d744a9433fa052197c3588a6d0c6e409a0f8c1eb03da278a09bc0d7017a07c460e80d7026e27ac38180bd067e285c5b886370c1e18d44c68a23144a0bc40e581ed0cbe16e42e786ad20090cfe06b827f14622ebc50d8bfb09b62862155c4dd143104dea3e8c1c81e7035c05e80f3026e07c63f58a1e826f03cc06b82ab17f6286413f8a31175e286c03e8447086e004c21f801d128e1534296813728fa49ec5e981a113d60344386860f00f24aac05a8a231dfe388c1f5808306263fea09bca1909be2472079cbf9055609fc22383e7087e0f9407982e105b20e541c9838f026e0ee453d8a1312fe15dc38884d713fa29a419d940281e703cc15581f12e2e02f419f8449086e19f460084f6867f1fac4e241f181e60aac05e8447086e2afc2a58beb03e21fac4a98c430eba406c3618ffa81e72e0405e827f06a60ef4155830701e61a0443a40f38556112421b843f07ca03cc14286970c6219dc15580f3078e2f9c11e40f3867e03ca1a9c7eb14f50cfe60082aa81e70f1c13f8449086e19f4155963501e652e4223854b17d60cfa079c9d513fa0d3c079433f888e007408b833f01e6031449d433f867e24ec1a089b8867f0d4c19f89428557307405e8bf90e9109fe05e827f055504de224844705c60e3c09b48c997ee1f4e1f388e28e0b21541da42ab8fb21f4c54b427f80fa02f413f870517f62324a3e8ba513f61c2494c91a9150e0fac1558a3e974b1f4c05e42ab8c6a0aaa464c7d314ad0aae03e80bd0fa62a1c4fd89ad15220bc40e5868911a62324257885f05551c163e987df14ed0e8e009804e84ff035c05e87d31459035e05e80d70f4a2e9206bc3a3017a) (ReplayFast.packedGroup 6 0x2b0a1cbc0af0f9e1b241cb89e90a5b1a2c5494397815e1f3c3a38b030d12278a154c8d911ae23b499982a913ca28bc54d43618c1e02bc3e786630cbe259c4ea89c9071a1d1c3198b928697070432985e684b31ca4529422184422de409b80af07ca0fa4147880d24c618e440981450c1e098c223843707ce00741a582f704c221fc12c94b9259a1d6c19687192caa59442a68113030215ac2d8425985ee098443f825906c22b0c506425985ee09621b0c2f7059207b456f833514150d2e5148a2505fa0aa40f6931284c323b442982a9040e07b4547425986fa0cd456f4221802601341318137015e2de40a2828f04421ff4394811d07d20f9c39b86f30892111c3b083970e8a183c21b8013087e0f9420786370c6a001402486770d260984b1181e904b2289450d8a3114461a2437f865f1b1222dc262922884b302bc3fe872904c604741f483e70de61d143e782f7040e2144455825907062a2c37f865f0ee60d2c4b1425984c602bc3e78437003e004c00e95530302064457392ab26f6197c12c422187d204dc0578b790e6e0f9c40792cd028a098c1108497093228e450f8a050c6e0bdc1be888314d908861f48137015e2de439b83e7101e4b341f2828f24c61ca4131811d0de60a440a283610a5a456c114822704422e3c511863b0cbe103c9008ecb000a3392296c3e9026e02bc5bc873707ce4b345b043618e52098c08e83e907ce02bc39b86f30c1e0d84502819b0a5a0d2c4a1452d815e1f3c131915b058a08a41108881171e236c5718a0886c30bdc3948263023a0fa41f380af0e6e1bcc30787cf06fa0cd4441915b075e08a4110887f171e214c3718a7e859b52e44064145826e02bc5bc82cd051e26341b080130092001430787cf04c6111c00e893703220d2c162887f10fa218447688ab028a2664380852d2a920c643a28747131659544d78397022606846024145926e0d2c05787cf0fa626241778145103202b44d58c2509710b361b08013009a103c5bc8005026e02bc30787cf07a620044d78747059a2e045d485d702862c0c3318987050a260a2ebc0050026183c026840f15ce112421f8ba90286197c35189a3070f4f444b642cd826e0d840578801135e1d1c0028b790026183c026840f07a62b9c3e78263089210dc21f94eb0cee19f43198285134e1a4c4c3868912da0b321b0c01300922de402696231336098c08e8137089210dc4cf849906c2175c33b8637070d175e24c962313360e141c3c4e313550e160578449087e1ffc31b8635135e268c4d386930d12197c9214361815e112421b83e907ce0f944098f79101e1cdc31b86f30cee268c3d9865f246e131c90f429593120d1c4c6426ba3f602147c04137935a09ac543829506c204dc311910a826f0d841358a87026e2a5c4d681cb2c6e27ea1b0c60f052a09ac54389ad089210dc1b089d300d219fc0e4895f081e1984893936f1cd90d86307829504d62a1c09b8a970e5226b41318449088e0fa41f383e5070a072c4fd82970e2258d4a3e86f307920d843e78961145a0a3c3b08a110322498c1be8a9103da554a1c2c60f052a09ac5438137152e26b4131895f0c6a2a440f6838513f658d4a3e83c906c21f3c4b08a2d142206441be92e2870b098c18b884f10a2214c46388a910fe1c1c13183e907ce18d454887ad24ba234c4f386a10d120a1405e8a9f145a1cdc96688cf14210c5e3078202852b04dc54b801f04d6078c3888303135a07040f0972704420afc14a873f0f9e183c39483e907ce1bcc3a2843711ba098c2248447002610fc18b8a2d051e0e1c54f8761070a2aa424b968b147e18d454886930d12004c9b58ae712d90e1e3e783e907ca498ca5c87fd1522284453b81ed06fa066c971438587d20f941c195952b8a1a0c92d8a90862f1f3c1318809050a1ffc53b89e7153e1264166c38b2b2d0a5609b8a97003e09acb1b81e284d704dc54b8449086e0fa4386826b161219f42ef426b826e2a5c0abc013120504de4d6826305fa055c09b87cf04d6279c0f5828f051618ac1e483cf29fe27ec989931c84d704dc4d682fd0e62098c1f483e50c5609ac142880d24c62a440f69313135a18ac3e782fd00261cd440c86fb13f60b3452b426b935a18ac09b87cf02ae0bf41318449086e0fa44e9867d052a0c5c13586f515f10c5e09b89ad086e112433e89d3052a18ac3e782fd04c659dc4648a570df62be2166c7d3009104de0ab89ad0e62098c1f483e700260f9405e80d704fe04745168a9f0e5604dc14292630e92175c4e98a910c5607b414a858f109e21bc16696770e361bcc96689610f5e1d14508833d062e25ec0d1856b18423d02166c44907d22e3c13595590e32299c26e8a56852b0704605413793ce09fc54f8137073628441c2829501ae28b41ca87cb135a07ac05e82fd0e421cc43a48f410aca18ac4bd8a6701b21c141664157935a0bf4390873104c62a1c312838713ce07ac42d80bd01ae04dc13f8a2d153e0e543e5839b0aa2284414a83850e923d042b2897b14ce01bc06c84eb102e0b3426e892d108e215452b81570b1e1f4c0c181cb162d216e4d6838713ce07ac543862513710e1e4d68a870c4a1cc413183e907ca0e1c3e7885b11e2236c50b81e903da2a4430692630d06203436282850cc2274a50bca87135a1cc4312838713731f3c42d88f110aa)) (q (ReplayFast.packedGroup 6 0x4c21f8305040e07a417580df0f3207b40f482fd03e205144bb868304bd163e06c815716f20ec4607820505fa183c4fd8a3f263a18cc4788a9110aa1b8a102c7cf173e1d240578205072a2ebc533838d09d624b21c6c1a524ed05ee1d88b790c1e055c06c838d135a27ec54b8c0f147e18cc54881ed0b1e214442b885f11e605ec40c832d0f9e2e7c3a483db034a2e5c995892c871b2de43078157015e0d3c3e7867f015e1f3c5bc860f02ae0e344d58a210bb70d4449b438d815e1f3c0ab834f071a0ec45bc860f181e2e2417880af0f9e183c51e8633151e07b4100885110ae217c46f82a70d8a0cb419d8689141a52e454d44c580ce3a221c6c65301b210dc95586a1071a445c72f8067010a3cca1c6c15716f2183c31d84c50bb60e3405745db935a27ec54b8af304061bf476e438d8d42036400f81df07622de42ed81570c1e18ec2629143086e4aac6078d7100261f3c308868b0dfe0e3402446ff8892111c21b83e907ce10fc00e811726ea0d742aa86f28d171a2c746438d8ca6019c097932501f221cc0df838c8d430ec406c8d7116f2004c03e8d9522260134483969a8d1733046b880bd120e19863518e96898b1314330834f06a219fe4c48b8913f119864d689fb152e1bf45c444c5865a1f3c3b48749040a1ebc26289fa8c77055c31d8b97017918ee5bc860f02ae1f3c49b820310ae23cc31d89fb10322a5a31dc34f17122572312c027291d18464c88a3f147a0d3c5c443b181b20ec421b92ab0c210ec600f81e3089210dc33b83b08c23007c0f18449086e4ce22ebc281135916e614089368b4f051ca0244c58672499c5ee4295852a26b21c2cb8d134e18ac547415782ae0a4e3868013009a012431b85e882af055c19680d9089210dc00f867703c60a4c1c2823f0763050c0e6911c870b036400f81e3089210dc33b8157065a2e1a149c01f03c6112421b867702ae0cb406c8237003e078c22484370cee01a40a181cd226a0244736415782ae0a4a1a9c4490032004c21f801d07ca2ae455a8692862f0a04141898c8527112421b801307ca01342138637062e19dc14980af05020a0c4c68809070a12644cf4293802601341f284270c6e0c5c05787370e520fa41f380d91ae21bcc3a287cf089210dc33b86350092588c1a98989134e266c4d182930e061c942dc865f23821dcc262881a86a7004c02683e5084e18dc18b80af0e6e1ca41f483e701b235c43798449086e19dc31a860f0092588c21f83b10932169c4fb89f513e21bfc32f87fd06a61a4c34491e08b4f169c38182f1015e29fc53681ed0ffa202410383531446214c1c1887f15bd0ec606c9143015e112421b867707ca472c8d691b90cbe019c4fa8a6114fe3d841788703098e07b41d88207238e288c42787b32666592c1a945a78396197c88e4317935a27ec543828105e21c1c0e58edd062d055e5bc801f02ae078a110c013087e08822b5c3e9180d156e1f483e7052e3e3a2a9c55315611556394872b1019154e0338dc31bb6004c21f807900ce4b948da960b240113ee541892909d62982278cbad0c22185c54144e380ce5a6c8da44df9ed6433c0408e968487418c8e68f61238e054c121896889a7125c24c8a388777021c0418e5087632e041e583979d1a0e3604090c484873d3c1219148870f2ddc1c384f509e229ca1c3c92509f624aa179c38712420bcc48f4387870e0bcc2728a48870f29742788a4281d3111c1f3843f07ca133c26980e90aed0d861dd823a869f1c0c37b89f885e7137c26c892484ff09fc0ca8197143d09fe48e819b12490886a29825a81af035c0578a2c840b02bc13f8a9e828b1264537414382862f644e941438cc6198454341378d06551a06ccbf7026e02bc11083d3079205145bc860f0f9e098c22383e907ce10fcb1180d90e5220243ff87370ae2047417986f30e8a0aa40a18a7b14ba25d41c6855b0e46457c4858853015e20241e4826304060704b1a89f105e20d3c10389c503d60a144ef414382860812154c0dd117d081621b83e512e225fc24c8553160647f490d896908260c4c14280691d8d050e0c5849921ce155c2aa8a6881b3088409b80af16f20364405872b04c6047417983d3079e0514307801306c229cc24c82a9028627941c38aed12f2586c06e804d015a01cc31989f9040a2a0a1c3c9e50932098c08e83d30892007c009843f0d2e2a3c0fd868b255243b406e818b12f1050e09b80af04420f4c5bc860f089210dc1f483e5050a498c034867d0286273a154c14503d607b415489e486c3098c09b8b790c1e02bc0a2962301b2202c110872b023a0bcc2b581eb03da0aa44ef84e313b90aa609b80af04420f4c5bc860f089210dc1f483e5050a498c034867d1396050e31e8ba90cc6103c0a140d9826e2de40a28221000a02bc1e9860f002601342078ae710020f241318449086e007c06c80dd07624aac2d38ba90a1a1bb43b781430cee19f4319828503f60aa206cc13716f2051411080af1002588c30787cf04c60d8417281e900e615ac5328a9b12f227e4393874701b20e342ad829305e257721b0c13716f205141108005015e0f4c3078013009a103c573880104c6112421b843f17022ea415482850cfa050c1b086630cbe1a8c1c389c8855311241f4843f07ca1a64154860d03e20e5c2b5896d13ca1a2c547456b85fa) (q (ReplayFast.packedGroup 6 0x8dc03e409787d20f9c1c285250e5a08e438992da80fb02bc4038c0f0d62047405e843722162e2c5ca8a9b06a608e4491868923be237477280af172a0d4c6f6880700fa004c21f80970626494c92784f3168e2f9418642378c561f648858b8b04432e54103c4f5125e1374b118a68816b050c14080af023a05ec103862b05fa1bec110823715f202bc0a18281023a05ec103822104be08e411b86fb07d20704165965d050202d453f81cb13ed097e10384ef0286081c37d80af050204740bd8221046e2b3c47888db10aa23a499982fd0c560fa453d825f04c20a4c14a8a6f03da1a24100834b0d890a561f483e707ca1cb457a925b0de6134c4ef874516050a4e224843f0d061a4c364863309a509861f483e707ca54a431c86f30e8a1d5452a8a0513be0e243eb925a84bf050c10386fb015e0a0408e817b044208dc17e862b0e261c5c53689f10487072c57c42378fb21fbc53d42218c5612a41f387fb172a02f403e87130e2e2e2c3f78a6d13e20fac0e58a39221618e41c384dd160e2972103c17b02860a0408e80af002629cc24c82070ff609745ca87130e2e2e2c2928a8313f2072c88591170d224d744f2828b1e760dac037897914962fda103c17b14e612640a18281023a02bc1f483e715361f7c05e82070e5a08e4307823704424a2c31f423987d20f941a98604846f050c140811d02f629cc54d87df017a02bc24c82070e5a0fa41f3860f0c662a0c11086f30f0e1c5c5c589f9039644bc255912284430fa41f287450eaa2c0c50689e50712568a103ca9b023a02bc224843707d210fc3498385151e1a248e68de1247e480c480863d0c72490c2078713012e179c46e8ecc840b1d541c7835f064907fe346852c82f706340574143828605ec4cf80af0fde2f220bdc0af02f626bc1ca81430f9e1cac1f483e7002601240d295bb071a16dc131811d0f0505ee0a18bcf015d050e05780bd100e20144cf84ef135504de480823681b3569c6798cc1010a366206bc27d0336431a05ac2fd03da187418a8206815f02d405780d9086e0f9c009804911c605ec06b92ab026d035e00980492c4602bc18083e5009a109c0a180d70aaa0a5c2248447086e0fa41f38677263e176414992d9101a204c67380f90f6616c20bdc01302f6588c024417b8ca6050c06b8555016a02bc14b80d9086e0fa41f3801303fe20340bd871b1826156c0ab92cd0f6a1ecc3d88069009a012431983010ca6111c00f8013003a138c12d81fb24de0bac26f80dd0d46046412141ff815e58dc307814301ae02d4009804d052618d40ff89ad14ce28b45438a5715220bdc26c81ed14ee081c3fe884f153e231c34488d283ff0a4c05796370026013431a82970286035c2aa83e907ce1c4437987450c1e02d43e7865f1346288c5308a4d14fe0bdc26c81ed14da081c3fe884f15164ccc1c181f18d121eaa0bdc17b03e2197cb6341f18cbe295a0bdc3e71506298427d84dd11c629320abc1dd0ad5051650c81911295050e22480af02f60d9c1ad8447170202d406c8157028a1d8421b84490cfa04dc122855b028505161ca80af02f60d6c2248367086e19f400e8447022e2e0417f80d907ba20042a5814512c2274c08d82b309ed0516057817b088e10dc17f839501b20f74400854b0f9e14ac5c0836706b6007408b84490e5619f405a801303e2260c4e7893b026e1bdc315862f028a050a0f8c663239621c40478e9482f702bc0ab80af05fe03641ea82e100e62fda0abc013009203dc0394137856e46d205ac0af01b2112421b831705fe0a0413d898306ce53fc33b8a0e815f04dc2eb817b015e0d442dc40af826e0c5c06c8b790c1e175c0ab834f03e22e040bd80b5015e1f3c51081c104f60a0411a898282f70a044c440b5815e1f3c4848a21038205ec1ae81cd03fe16e438c80b504f626fa0bdc0af079605ec2dc41f1850226aa0bdc01d088e045c05787cf086e206448488eb015a22ac08d85230a961dd418c88010e8e284a09bc3b116f2055c09b89ad131226ac1a7817b0bb626b405785c501b235c430783e722862e041e581f12186350c72582050e8a1d2c98f898b219a0d743318982840b1f9448482f50e6a23ac4558775240e198c48a41f1935a1f943078909015a02bc17a873511d622ac0f88801135e1d1c3ba8133126d07c6009899f03160124363896482f72de43078157026e26ac4d687e513120bd41a7873511e64bcc14a898d058a064449b413787622de43078157181e04dc54b89f9147a0bc4319817b14520d1c05787cf04c221fc162819112b905ee0ab813716f20ec46078a3d0c662a3c54b80af0f9e27e4178860f01b21124009843f07ca05ec54d86930e8e1a248e18261121601243d49623098e29920bdc157026e05ec4fc81c7139e2de41d88c0f147a18cc1788a97015e0704307880114e6126406c80af0f9e098446c86cb170208e209bcb790c1e03640ab83b1040a163c1a7884511e64bcc478885505fa004c10382c903da04dc0268633144a27dc1a38ade826f2de430782fd01b2055c1d88c0f040a163c1a7884511e2215410381e904be23a499980bd089210fc40081370c661a4c11081f0826f0b240f483e5148204dc1da461180ce3daa12fcb7901b2055c1d882050b1e0d3c05e80131026202c3958395028b0124307884511e2215417e80d91ae2) (ReplayFast.packedGroup 6 0x2bc0648105017a06640a1c07d1736287a082c07d015e0fa41f3878d00fe3de43be40c9819e02bc1f483e7020a032403e80bd0286060e3f78a28828706640574105820a1fd405e41198e521cac3f14105819e02bc1f483e701931e3403f877d172a111c21f934f00fa09140d680d902b60b8c174872f16da43f40648dbb16d6253a064c17f21fa0322067c0cf003a02bc223958681af28ac4df40cf815e033c07c9623183203144a7894b09b2254a067c07d015e25544a38953126e09f40cd80d7218630645b2407d815e10dc00f92ab019e046417083930306050c0828235047619c403e81a900e6078a03ec01907d2112408c82e305b210fc21b80af25560e3c0678183020a08eca34801d088e045c03e890d031504160c18013019e02bc082890d0091062e60c801d1296033406241058232050c1c78393019e10dc955807d015e0f9c0d481050e2a065a0a1c183088e04641ca8393087e0b4416f82d905c60b840678437255602bc1f383e507b6201c0a189010aee154c26b821512762dcc4e281932171060e08c8393071e0b6417180cf086e4aac03e80af07d20f9c1b58783041104660678437255602bc22383e907ce007408c835f06d6045c0c5819d07ba0b5c167818f03061e0c08d893a833b062c08c80cf086e4aac05783e907ce1e34122877d197e34fc0ce418b815e04641b5835f06d2033c21b92ab00fa0f9c1e5818b17ee067c1038209920a041600e8447022e252c4b78a01137e04140308e3304ee2662103cbf7015e111c21b83e70f2a151c0cbc0f90979062e00e8447022e0e340d1818b0196252c4b78a01137e24649904119819e02bc0098119100e0e340244119819e004c08c818da6ce012208cc0cf086e4aac03e80af002610fc0c68a4912961dc40cb8a590932456c103819f172201e408c4207803a033498c89190c2605047104197831a1dc403e894b019e02bc00987fb2a820f5c9d3952102be063c6d3418d96ce06320c7c01d279906365f880ae83171c541f3801d071a150406584be83070dac1b482d711fe59dc27b417b888e00743aa877b022e2552067c0af019e201c1e988050ff610dc955801302f62d1c142804d081e060c0c58f19031a4c8c672936f0ce214920c6c4991ca1062e21b92ab015e033c3fd8807100a0f4c0bd8b47050a060c0c9818a8307004c026840f087e112434c8a7b14e6267c4ef862b0d1a2ea49b7896d1d9905ee13180af019e201c08e83c907a61fec21b92ab00fa111c21f801d07ca05ec4a98a49138a1c54030818d031e060c492820712e906361f483e71c9a32dc19e86f30eaa28120bdc263015e033c403811d07920efc1e98437255605ec49d849922b6062c724821f0319062e03e894b019e0f2405788070ff6111c21f801d07ca065c0c589131266081e99485712b0e170a0c6cd53120243aa0bdc447086e00740c98e490932456c8cf8aad2d99033e06780bd031a05ec3ef87d914e506360678263023a02bc1038715172a02f453d87ef031a2a6a103c0cf04c6047405e807d015e29243ef87ef14b2294c0ffc70b1729033e131811d086e4aac03e80af07d20f9c009801d019e07ac52c894b0e560e5412e95410f5e08849ae80d113da07fc1e3826083ff4ea40628a010b520ce428641eb815e03ce1f384ba819f1e94131811d017a10dc955807d015e111c1f483e7003a1f64079836906be0dac1e3811703d61e0c0ff869b2c7a252c067811a83ff0f9c0ff41eb8fb21e9421b92ab089210fc39687291aca248c4ae8ba70d12018466f40f3815e03cc0f5879e83ff241410440f380fa02bc2a080f283d7098c08e807d015e112421b83e9003210fc0f5854104b251a20f5c263023a10dc955807d015e111c00e81eb14a6252cb1e8bc7019a045c06241eb983202ba0a1c2e305b224041b0411992de12643ef8557017a3b1c7cd83d30106471a079c18d14a502d607a807280fb02bc0c6807d0c1e050c14080af016a201c08e84a9088e0fa41f3801d01e6081c11b89f905e207fc100892b060a0694add81eb0dba2e04395926b02320a4a100c25f1bb107ae21f8013028602bc05a880700fa183c140811d01e6081c11b89f9040201e454d81eb13ca0bc40ff84a9088e0fa400f83e7003a0c140d295bb1596044c5c081df063e0a4e4ae80d104c31e0c08d420185e20a04100825f90c6215410142018e120a9c6ec832d149624aa0f5c70905e20a040f5838b0d1a0804427885110b2217c12382a71bb201bc196892b149625e20ffc3e907ca0b7c1bd839117be0e4c1ca89e50c1a25e40f581ff00de5a241004237815e02d4254801304420b84039804884434c64403801d17ca06940664207815e02d440380bd0fb2050c140807d089210dc1f483e504421c4c5c58639046e082c33d825f24c6081a12fc437041601a414584f6846f201c10383952ab613745b789c1060a06941b583d88443201c05e87d9023a0882079c807017a0fa40e082cb046e03cc38985e7172a19c416381c7174d08de0e083e913f2072c0e38a83139e1c4c828407d82860a0405780b5100e047405e86b100fa070416582370e2603cc4fc81cb150503ce0e082cb100e02f43ec80f32ab6097c0e584dd14c1097e26e89ee81e703cc163423783820fa45ca85e5058e072c48b407d815e050c14080b5100e04743588097017a)))) (q (q (ReplayFast.packedGroup 6 0xccc4ae40e9803202bc401801f151e1cb41f483e701d227e414b87170de503a600c80af1006007c547872d003a0a0c3fc8a9b0f9e0fa41f3829f01d2283414c877d12021bcc3898a83020a28ac0c18aef139d041600f8019015e200c3898a83003a0a0c3fc8a9b00fa112421f869913ca1a345c5828f1356072c88f40e987060fa41f288cf0e9a033e43d933302aa1eac20289e4803f007400c80af0ff21f3c06780e9020a04640ab801f13fa0e0c09b89f5159206260c8893e826f004c3cc401f8e5a055c00e82f9015e1f3c1f483e70dfa206447992f3119e007c389811d12021bcc2f3875503822be44c5401f8f9e046400e801f039a28841a183451275007e0ab801d0f9e206447992f3119e1bf417c80af003e28ac4c582431411007e00f81e30e5a02bc03e83e907ce0a3c6b8877d026d055e141801c823301f418b8019015e1fe400e872d0e2e0fa41f382970de61d540bd82f90f9e046447488f326664bcc1d9872d0e2e0fa41f382970de606440ca81890e8a258c489893314aa0c0406e927f127905163e98912828701f40a24119815e1cb438b83e907ce0a5c379877b003a0be43e780130df21cd437d929f0f322932082c0cf003a0be400c80af0ff21f3c5498283070604641d9887f11da1cd437d80f3149d03a6067801d05f2006405787f90f9e08e45498283070603a44fb8717020a23cc97983b3023306444ac41058f9e0fa437c873514fe1bec2ef8a4f0f163062074c2f913620d144ac40cf803202bc3fc860f0c5608e44d3401d80fa1f3c05780190ff228c400e88031452033c1f483e7020a1bcc3bd8c1701d104163e7807d003202bc4018a290e2e27ac3898a2305ea187c37a831704862632067c297053227ac4ff86fd019e242c4768acf1319033e3a6838907d20f9452a87ab019e276200ec07d003202bc3fc8a31089210fc3968d65144a1a246e3801d1bce01f405784ab01d3306450c401d80fa0064057872f1436200c514854105550066057801d020a02f43bd8787003201f41f483e71ef203a437941058032041460a8dda8033007403e80af089210dc1f48019087e1e2c05e811928d20c5c08e40e9a54601fa00ec4372556007206bc07d062d03263a7870b289902c61a282c4803b02c4131807d015e0fa41f3811d020a02f47bc818f0efa00749b687450eaa032406b8a1f14f628144ba817b0312050a06bc499015e02c4131811d020a02f403e818f07ce0fa47bc877d003a4db43aa915b00fa02bc0748c190326035c199894f09b2252a06bca1b09b22862064c0af0162098c08e8105017a01f40c783e707d23de43be801d26da1d543a288110e160f9406b8157146227fc24c8389032e183c58195952b8a276434180c8832f28c41f482390bbe2894aea8a2282af02c400e8263023a041405e807d031e0f9c05783e91ef21df49b687450eaa035c0ab819381d2306450184d91401055e058801d04c6047408280bd00fa063c1f380af07d23de43be936d0e8a1d5406b81570932456a0abc333065e0cc40ab893e831727f41f483e514aa1eac4eb86830d12496c4fb415781620074131811d020a02f403e818f07ce02bc1f48f790efa4db43a2875501ae066c0bd8811060658d40e0818b1276055c49b828f12ae1a1c31181e925c5062e00e80af01d2306417940d7815e098c08e8105017a01f41f383e91ef21df40c78a1f14f628140bd80d70287050c19989528287456c162916310f61a8cb2240d780fa287c0c88952803b02c4131811d020a02f403e80af0fee2e5438987170286007453989f114da2bfc47588f310be4bcc92c88cf138a2814515828e803b050c05780b104c604745ca87170e260f9c08280bd07d201f47bc877d031e1d3c4ce87f7033600740c58a5313da293424c8ac922b60dfc1be834313b6035c500401d8286066c21f801300f2050c05780b104c604745ca87170e260f9c08280bd07d201f47bc877d031e1d3c4ce87f7088e007406881ad022604c42869267206a25744ab8943061e2b220c5c0af0162098c08e8b950e2e1c4c37a83e7020a02f41f4807d1ef21df40c7874f133a1fdc009801d0742062c3e6868326ba03440c981310a1a05244ae8957127e0a8c24c90aa8327004c057874f07421f349ae83e704c6047408280bd07d201f47bc877d088e0074280958702fd062e05780b104c604745ca871707ce041405e83e900fa3de43be818f0e9e26743fb856f003a03440c5813102be03120c5c95d09ba253a0a1c0af0162098c08e83e7020a02f41f4807d1ef21df40c7874f133a1fdc0c58a1e820b01f4057810503fe050a0c7c07d015e3de4480418393f20d0c4e7417b87060df450941438fe6060c50f410590ea304450f40cf8d061a24064d25b144902c605780c901621c5438583868163041403e80c904fe06c46a780af172a02c448980e909ca253a058c0b100fa032413f81b11a9e02bc12283e907ce1df40674105816201f4064827f0362353c05783e907ce254c0828d47019f05ec37940b180fa032413f81b11a9e02bc22383e907ce007405e81190162287c4a980cf0de61d5408b899f206a09f49a040cf815e1c2c0a140b1817a1fd403e80c9036209fc0578c19123a251c00e80cd143214a40588fd0819301f405780cf01921c543c4870b017a050c3fa818b943213bc51440c9819e) (q (ReplayFast.packedGroup 6 0xf4c2b3435f8d661aa48f0435d8b3606621adc1470fb50d660028fa686a70014779435196ea5ac4a6f434f833e2dd4a6f859922860f2c8aa434b8f16485451a43498d661b048e94345ae8a543a1a1c4590b2612ac32c42cb891a0b2a19ed4c929e25402132c26518350ce611794dc86670e84a88432f85ee2cba18fc011006e14840ef42cb8a3619441284215892211a432481910526359410a8c9505950c663249458831719240c584911ac90c5e444951685ef0bdc8aa83a922850c5635d8660861f3cdc0029112861b3c1c87e904a860745cc87e8f5685fb123412f82f485f317ac555416d854a02ea07ed71505d603f40b642f7874a0eaa179c87705e50bd62468d6525020942179c20d054a1dac1ac42f180ae5462177c41f28ad0b2e3cb8676859308a43c09542858f4a3c5a4423d849e0a2c14783b70479004e0098b5c858b004c24742bd802619a2155c01311950a9e00985428547004ca0e429980261f52075c01301d50a560098ea68527004c9444285802643fa023c013008d09fe00994c084fb004c81f4277802651fa130c0132689097e009875084bb004ca9f4259802649f2128c01308a100860098020848f1edc2d84243a7b24a7211dd0f921ed08e611795ce840f00d4837804902d60ab4b0d4199840e1e6c0cc8237800a4c3a110d5392b0d02d611285d920665b3c05a81c2843f001411285d92a4a0a2c63b9270842b004c2349289134208d4a9c420984321892103c1991c9108060cc81ee83ff172cb0341f9837e392c0458df483e71e6c72541f18122450a0f7c79b1c9106660cc90b283d742842a74199833257c49518199284642c40f58411216e42bc3b78459213a00b410d85cd2e5a126421784ab2ba507b6aba83ec83d70664a7590bc83d31dbc10d81e8833306640e68f1883d312649af41cd811642b20e5c41729f9067e208955c833b12c42984199800a0664329806721610666ab38198833712ac2c9803e833343f486f4197894a57920cac6b32215064e2848581007d062e009864908da4a24248805921fe062c4d085f52086516cb298aaa832319242488fcb1aca17d40c54189844a40cca65818904a236420c7c5112a65062e00986490922016c2348a7d28d50626248864920660944112869905121d3c67b87fb25ed060e41896f482f71c749804157824e23920aac2a51865039e00980a12992044ca78817d137a03740739499057a032a060c0c1235e12bc7fd40c1895612b47fa40bb8182000c05d4145800a3cc20a1c013073643fc3e44137826e050c048808321b2019c7914143826e43143b690c2826f0204047808d1ec243f48d64119802607cc0fc8020820b2ef495b862c8047008c097806281e70f8c28493e481d3054c2c4936481af00e40fd40cf81023d8205ec0851ebd02c60428f66815f0f2c40940978c562e2203ec2d52719007e16b82e307ad00762cf8595225d00662ec87c680270064009860f003a02f405786bf023a025a00cc0130c1e00745b84013803e007400c807d015e035c00989eb1446033c5fd963d1432247418b80b11319033e03e8013003a02f400c8ba31452033c50c8baf09ba286a009c01d017a1fc40578019003e035c074926b050604745ca870b12f22a0c4fc843f002601e403e83e907ca2e2c4d581cb221618e493189e5051e01bc79940e98506007405e87e1003201f40578ba3151627f45fd963d14b224bc05889ae81af007405e801900fa02bc009871301ae04745ca8ba32c7a0122067c1eb003102c60e58200803f02bc38b8297172a007405e801900fa34dc5d1401d815e0064401801f01621c5c5c680d7052e007406782f9087e11243fc85eb0d261f3c1f483e701d20e0c07983af07660cb40c88195028a050c37d873511d223c499988db0d121eac4bb86c50e8a023c3798cdf0ca64a8c3d040f390f64ccc43f88ed003a0e0c06782f9003e1f3c39a86cd03e103a600e80cf05f2006405787f90f9e0a0c07480f311e64bcc1d9819112c503ce067801f003202bc3fc8617003a0be43e787350df603cc52c40e9815e02c438b8297003a00643fc843707d20f9c1bf817b13d21d541b18a2b0de64aac4b189d500c20d2466140b1819e007c00e8019015e1fe43e780e913fa185c141881911e64bcc4b18191016103a606b801d0706033c00f87cf01d2041448588ed0c2e2062082c0cf003a0e0c17c801f0f9e1a2430b87ab103226c436888e9068a231c2f881ed126d03a600e80cf05f2007c00c80af0ff21f3c30b810503161b3439a80e911e5041617c890f01d34bcc0c483b2819f007c00e8019015e1fe440187cf15360a0c3448383019e27e40748a0d0e9a591c46740e9803a00640578803019e27e417787f915360e0c00f8689050610fc22485eb0d261f3c1f483e705321d540828365145627940f780e90de61c4c2788a83158a1eb446692f310ba0ecc0448246820b1d5414c89f905de0e0c3e78449086e0fa41f38183139e0ebc43f887b10c24ccc92c87ab15061b3438982a70de607046d18db10f82179a067c019015e1fe44018a9b003e1a2400e82830f9e0fa41f382970e2e033c506875506c61bcc074c2e30649033e1c1874d0f56243c979810505ee26aa00fc01d003202bc3fc88030f9e0fa41f2801f15362a3c141838301d21d143aa8a0d13560bdc0678105875e) (ReplayFast.packedGroup 6 0x12a467a8147079a171414783ed048220a21b2c3f70332115420883651c2a3984a8b84af110e2234449928f2b0639a41d988f71cce39c42cec13f16910d961fb81990ca633b41b28e1708aa104473e8e75027e12c4a2a8557111a39fc94788f716923a1a1b2d3db07ee11a428b836506ce57bc2ef800f00364b142ce8cc319aa32c4aa284c7054a12bc618459da7ce1744b9741d38a4e01c41fb80890332377403881d3010a39da0e9c07107ee149c0448199010a194c676806b0c924f6c2fd80f926d6003c00680370c5238c40428e5d07ee02240cc936b01f21044042803308fe00b473e859d091a35949b9828f048212acab28887034e209c0e946298c9211a412e948902fe0f340d345fb80e2104404285fb018a184c71880851cfa185e24c819e8c2738547118e110c0300b40e445fb8a4e0fdc0388089033202143298ced0c9211a42cc85fb0b3a38f42e995168bf74f6c246825d1aca003400b93e7009203dc93785d1a9ea4a722cec411010a53f473f4599810a385a293d56700e2021425bc08b1ce50be622a841129be067c1e5859922a90bce5e081c98a16066a0e3d15511ee563a0a4d4fd1d2101c603884b70ba253ac03884b70ba208a4131811d0c925a7403582910516162c60683b705f20bcc6678e651d8a394476794f50b3a16dca5b84b928520524a2e8bc5026603c40e381c90a4d0bce30782f28ba308cc06744b780e2377425b80708b2b0ff48a445638106452225bd14904660ff60418e7a87e7452404390b480e3559c0384397814203e49cf93db29324a7c25b8325260d0be69918eaa80e301ac038930e85e701ac121c413062501c68b580711cf6098c08e806b0c1e0c4c2078143a4ea01449ed97bd01ee03fc93794f5048501c603880cf87760e5a038c06b203201c46a2915b006611fc067848d02860c9c20983f31f82399471c84ab005a142c09683ef007e221c2ca88931d9e0be41fe4143819e01ac80c80711a8a456c0c8814311ee0fcc7468fc11cca3b3c4e8813f074e0bcc447414383223514035915b00660f8c6d381431f8238e40e2c41316e9050e0158055010618140319117238a418c40e881f0962245404e88310389033e038806b2032456c06780f90286028428f85750826032c0a382ff036215f41f98fc10ac63b1a1f9c0830c0a07aebc291c4828701ac8ad803302863f047638e39025a59b20a1c033010647148e38bc12cd9033e035901900e2456c0198191019e3f04763813f2cd9033e0418605238a33648e340a98106471ca4e906280e301ac65f807107763a3406790c480e311a40359019197e036432480a900e203e451a841301d2017428b92b5014215d412880cb05fe5dec2a082352c5d03a607480830bf503a68e3906301d24552054c46900d632fc06c8649091a0974a9d85a9046a4bfc8d2867b0c6618dc2868bb114f22d8c767407180d640640c8802b08d232fc06c803308fe0fdc324860100ba145ca0095ef0826135411a867b0cfa171438985d10efe1bcc05484a7260e4a842548143028e0fcc4438827112607ac0384601832201ac80c915b0826180410591a50c0a17ee2fd8ec68c0b020c10c91168c03180468d8ec68c0300ac68d8e651c720a9404e8125095e55ac41780be8bf738e476780e98a1e03a20c8ce2101063fe20c4c191031117d60968e388be31ec4405426184c205aa2f3c7ef1661177e23482c30e3a1e442a645db8e3247c425e45d78f221dfcbb795868b8704bc0948fbe8b7300d402d805f04c208522cfc65309da08522c7d4750429033e6cc858f222e51d4067458f80be070410a80ce8aef363c4f045758142522217ac16911dd0b2e16582f48ae321b4323456ba8163b1a2b3c3b12ace380a2add5671c41155ea0f95828aa70c4c8ff4547a97254422a1c20f220d14ce8c2918322d642d499a8fea8a5b4f84a42452b80ba0284010450d8d2e4b5412b40c78a1a4eca01ec1bb00b600f4bb581e3052a031c1a241d791f612446b2805b007a14ac0eb82b100260a54051809f018e0d1437994d30c024af2295c1e30a524dfc943452983c64dfc3d1452595aa187c56c4521841a441a286c2df256e4b52034c20b231239ec236806886bf0d7c8ee44fb845e50fa0a8c1510ae913de8d980671ecd13ce15980ca89e34c0414844ef81f2558a272c22504de5a7c16b949a89c7001463a84111f090bee17d813d1f6507960f282b301f24a5226fc469290113763618e0e89b308bc6e744d78956171c1f644d3845e571a25fd53b07a63de40c788792e52058c39c94f52cce17ec93444bb844a192413786d50dbe3594a8d80310f3a58ba18cc4690631123ea53878505f9115e7078ce32e61114622b85812e3511266fc8cbd2e6110161fb8404888f334c66897311c0910fe2858532886f115422b8eac880b106455e434b8b5a0d2a08cc11915690fa625688a287cf37fca4b8eae87cb001470643b5a23659ac79f43b3acc20d921d8c15b2aed0ebe3148812875719248d2969d22cd0ea61d09260874b027409280be87371664707438d8d6e3bb21c5d56127b10e264c08b4a870f0a9409d80ba870b08647a4437f9eca0a147b5437d89563d8a17cc7b705f10dee7c3949724190dae3298ced04290d9e28b941886cb4ff42d4815f2aae0394a5c8574868710bc1a143638f861a621b0c5ab0596))) (q (ReplayFast.packedGroup 6 0x5a8ca149517111a0ecc94788f709a6381c6fe813f2819050e953829b0bb254a4b9890190c924cb40f58d450286024477b837d1ec6545c2c9813d2d4e2234105928f1a26573a0f5c4d908a5050e14d85d92a525cc47a7412380d201c414d85d92a525cc495390190d06048c9b58339001a00bc9ce820b08920fdcbbf802708c23d3c0488f0922865e140948f6300c615dc1bf412380d201c41fb829b0bb254a4b9892a720325dfc0918e031bf637cc6f89517111a4a3c5a6844706320eca091c02708c23d3c0488f091dee12bca2f809d02464afc44680ef1066012405f829f296501a603494eb000a4c3c0348263023a00140388f4b0286103c00294eb0c1e0c4c6fc4069aace01a402e83f70c9207ac24883b1118601ec01a8d65249e091413082d90402024c0478e891d1e3864748841126690b668a4806900ba07ac03d86490922359401a924f04c20ec416c83e684c300d413042d980d207ac1228d4511860ec416c8e511d8e26942ad42d9811a2192122c4690a2e0a4a0f5c0711e8e07ac03880911bf107ae80c81eb07ee01c410a80691c063cec7b08f99041e5dfcb538efd01f20c9c28f85a71f3507ae1fb8071042a32fc06c8a3505ba0ecc7a3406985b208cc034807107ee09140f58215092200d403c814706d60d6c1008093011e38cc7448e8f1c321044b59435b848a45241ad83e7a1b20234755436b892200d4927807b00b609821adc36b02360d6a1b5d035011a38e21adcd45092200d403c814700f60d6c1b583e71996533c370830500a10f9e046854321ca589c7e7436b881e0dac04683a30dd90dae87296b31f9d0d6e6a2835b0dda39442ad8ec70b0a22d21adc08d0a86439c9a68fce85b3559c16c42dd80e23d3a16cc06907ee07ac16c82010126023c73942d9846a25548a4915b0a424f1a10ac87305e64e4a0f5c06903d6016c2488215006a0b7416c8079050a05e20f5c07107ee21cc0f582f3812606620f5d39103d501a6038806905e608cc1b5835b203212449ab96ab028e0f9c048914487cf11cc75683e71c6e38742c0884086b701a43298ced0c920d6c1dac4910737553c03d80351aca5cba1adc06908220bcc1b5823300e20d6c7848dfb1ec6142c013812b03350d6e038806905e608cc1b5839b01223f046fb8df3005a142c048841108aa164c25595d32aca0ecc3b1888707964ebc44e94bd06b6381a1cdc39b01223c247b182f926490e6e20884551f8237c46f9802b0cca067c1e5839a86d708cc3298ced08e601c432484692cc21e5c1b5867701b240642e28c95146a1154208854b0a9a15f425483ed110e223444e88a107663c248aa8f6509fe143c26387d90ab90ece04884dc85e7559c17943a78b2655721cbcf091ec60ecc77b42f380d201c41cb96ab01b2406420883a705e63f046fb8df31bfa04b430042f3ad56406404880271e120bcc7b143a78ca633b451a83a709ba37ea1d3c4550122009c7848f3322862bdc40f888b1ee655921cbc3a7018a0ed44da8235072d0ed61d380c500d201c41fb84110a1a1244a4b9357046a058426a8397097217dc1da86130962185c59f84c71c790ed60488fd92592595c1da450d8a1a02447e08df11be62dd46fe450d9e123d8c99283b396ea450a1d3c06900e20dac80c8455082209046f88df71be631c46fe802b054a0494257944528bd09060488f33264a450c081c2191a3501a603880692d563d3a034d56700d201c41fb824102063dfc75591ad201a448c8fd90790922525c9ab8fbb041e5a54b90410387ee01c4ab38069048219246a283a70922525c6b281031c723b142b58e208207040c2a19148820712449ab814700f6553ca4b810324de014420783b32d4e501480e43b3a03642149a6922a8207374c0818d3511fa34621d3cf611c063cec77e8f99041e104cb5342418c9207ac2dc8f7f08c211a43cb86770b8a589410596b92efe1892034c07100d25aac7bf807100d25aac701915b04823d84a498f98848303e403883f70c9211a40f5917f042a3d8467f8f3b1efe3c3cbbf820f146a00b4230812915ee18947d18823103e17141d38877111619dc1f7876309524e22034c241018a456c3298235072e5b2c034439789722b1c57482810181090603882410b3e3dfa120d15b00e207ac2e184690c92118411a92df0cf61714209862483d7332c10a8e0280e301c42ec829b2a52090403885d92a520a6c0f5932d07660e5c03592a701160fdc04481992032104422a80850c92450c22983652d464c94060813f28aa155c4468e91251e23dc5a4915488a711a428b85d70ced0ece03892a70b290e5e117903d04710d9607c939f0a3e05745ed41eb80e2176414d952903d6090611294092a4a0a2c1c880b483d707ac045808500e24a9c73941eb80d601c495390190bb2192420981eb045e13ec19c8c772896114c0c8850d0bd6153c369889483d701c4953806b2032033c20985d922b609049b5800d273a082c1b28e7b010607aa1b2c64908d20c6412e80e88483456c03892a700d640642098191005609040628d450ac638e44728fc0848301c4953806b2032104c2ec864908d20c6433b80e90f2209740e9c00d002e0124a6b81e280e3149ca75852700e20fdc04481991bba01c40428e7703a6149c0388089010a115420883f7033200cc23f836501f24e7c1cb851f0aea) (q (ReplayFast.packedGroup 6 0x23ca7592dc8323093c1df828e82870a7415040a9828602a413e8d7d2e6102a60a18f4f032202a40ea81c68153050c7a78191015212ec0e3c1430ac5064605492a71cf6050e324865319da0ed40a181c703220756324969d06f9071e0a180a9097606420a4c0851e8d050e0548649029208bcb1280a902924a9c03483f70976071c07c814309e5071e80c96a3080a07541fb8dfb1d264c94a2a82f9110e38cc44995150d7a071a14dc08b1bf107de07c8517014253c49aa81c28293052405492a70116194c6768448829302a4953829b06fa01a420283971c660f9c99280f902920a142d4953b03ee2d2c50e83d682934a9c0a48dfa87cf0a6c1be80a9254e0e5c7199143024a02a49539019005602746fd803300d2101423983f7084e545ca7e8887111a3a444498833050a16a4a918a36872f01a405492a705360df4749851728022bf21bec0a900d20fdc182c4ef09c90a6e05492a70ca633b414d808b08910a6e05492a7097639ca0fbc48d0c9244a43db8aab03ee06bc12b41d581161b047044109896200ac01f40a981520754119837d092201a41fb83b1292e4d5c0a3839702120a6c88b8e651fbe448c82691310a8611849a6429b89224d5c0a394970762452473d820f22d61184bb18feb025e0a6a084c3f700d202a41be81d5072e12449ab8147292e0ec4119806b07ce0c1488586c10466397c1878fdb2092446c22d81cf148e0be404e850f269a042488c820b107a1e5c4458f6e87cf104420c8405012246ca182c3f700d202a403d81d5072e12449ab8161028e0ec4119954f060a024470b83e707da38c429e96b301fe0f1435e8e7d0a763a1a1f6c65319da12449ab8147076208cc03d954f19ae38fca24926f2d660f14769853b0d863b9a1f3c06903aa08cc04886c11d610c161fb806901520df40ea839709224d5c0a39497076208cc7398fe5229e4514829914d08b6009452382ef013a143c67841d5aace02a41d8837d00d20fdc0ea91491cf60e5c8ad85210b86461c182910683ab0df405483b100d20fdc0ea8397884e59fa0eac3970122385c72e80911cea0244202820d054a3a0473b81fd08aa07521cbd1431ce60e5c52391010432453c8a2841104c10e5e8a18ff51fb63ee47ff8fd908220dfe094826086fb0014054436b828209821b3d2df22b645ac9b797a104c2441a1add2c123fd0c462b080cc85bb05040958f0a815301a416e80a885470a8c17542dd81f20fdcab142d981f25bac2ba82ff034e14fc14741d1827e155a0c1c2a516b201040c1881e815302a46ee81d100d202a4a7582d909c637e479884191e963bd41c293d504c10b66701915b1efe3e7479d8efd25be04ec14d429f85b20a7c79842d9825e2b8477c429f870a09847a541d18152377405494eb05b2074414f80851cea01a4a7581d1053e021470b813f1d02021473e851728020bb214fd15b1fd604ec73d41d180d253ac14f808503a239d2150c46906cd0746034829f29d602142028e170542074473181931cce145ca0086bd1ce1064e22a802b09625154446928f169239c447b81931cd10746a758069053e0a840428e17080a00a415284951cee172ca1b888f110e223442688931066153c30d81d1001212bc05f42a180d20214740429fa9d60fdc8ad829f05ba0c44732912325be0a82188d4eb06224b7c73d4311a9d639eca7583f705ba0c1620d826122d50b7676491ff25824dba16cc0a929d60b6416e80851cea38c40928e1685bb456c2e18e7a85b302a4a7582d9010a39d4a7580851c6201a4a758085080a166474082dd041639dc5ba8e7d234a0bb635e8e8685bb01a40428e811cba01a4042840500520a9473b84550b9639aca1b88871126186c2a742d980d2456c14f91871cf64b7c73d916b0543105468d429fa03e3f7c8068e211fb20a6e20a82618b96085623086248153559c0544207872e3d720ffc3cb0b5d06de3c68a50815302a40c881b5896e37e20c8c085029f02447a340a9a03202a473d4143884e5042054c6830ca601a4054814322b6351465f80d9029e48842b18f9d1ec23cec7cc8f0f082a172c107812b0c49053e2b18f9d1ec23cec7cc8efd082a51da0a1cd4507c60fdc0a180f903223a347018fc11cca33347648d5500aa11fc2e5802d041a07f4b8c92791cd6221c00481b5036e0a7c150926d2dd638e4096850b0212042c434814f062215c20f5c12d11cd06460c88f9d1ec23cec7cc8415042607fa0c8c0830c0a445c8e291c90b961054b03414387ee07ac7468e651d9235540a18e20815311a403483f70c92081cb128797041619dc27785c52cc2406405485db09bd02a673d84610152189409781912d7102a623083f7082a2abc0548f9c840f0fdc277915b203239ec0f5c02708c207ac7ce8f611e763bf40fe8415041a172c5bf41eb88c2020c3028191222e472409d85cb082a18920a1c1fd041a0a940ea4123845e59ca038c67504be4bda034c0690bb20a6ca948071044a5024a92828b049e02d2038c0690bb254a414d92a7038201c430783f702460854248807b28ea00d494d804900f2493c3438681040e0bb41848305060212e409886e101822d145898b2d15a21bf43f88af8824701a42ec952905364cb4324812303d60d9403492a705361764a94973120321924996812303d6351403883f72efe050c2b38dfb1be2) (ReplayFast.packedGroup 6 0x5acc10684ab1c4a2e84ae980fd078a0abc3b1975286cf00147498e330b96504cb558e1885df3f5428a85130656134411acfd50a2611a43248c6d04ee51a433b95430e3608d41e283728403001474441ef80d2042c00281ef06d608020f7c16b02160014034836703de1154177809109224d5c0a39497000a46f4830934d2d563fda177c0691cf107be0028ea9012246aa0b5c10b11860e5c0f7810b048a194c676838502d6024c92a83b1000a09b20b5c02d08aa0bbc446928f012600140b5808f1d1d05ae04796bd006a00142488e91282e385c03d924f02d50e160f7838502150e5e0f7810b000a024c0478e88870b01a41b5c093000a023c74541ef82160ec40e6c00503dd042e0e6836b021653ac14e437f9d921ccc76740cf819e4e4c4394183804a12b40c141cd82160dac0e68f1929d6024c7a341cd8112042c1b594eb03990db621494b92aad0dae085930e86cf0e5c73c432f87b616d4197435180d202f2176c423258247da16ec0890331042eab3810a848310845ba420d883a066a0fed14501163d2a0dacf99122a3bf20d5d155238a34148e34153a45a49046829234829f12c4591410b829e0fb492a803b021606d43e881ab203207f43e88b5124aa0b740a98fa30d7e3d820a9c0832cc200ec83191c70842143c0a992cf26d63fe20fed255048106d61f6810b16a2053c92a81b505da4064120820d03fa3cea106d15b041a0b768e4829f81063e72106c21902b204a4787808320c506d60a7915b07da042c5a8925504c604740c982dd22d639ec23085c325be06d40c88f9c836b009c2308063103e222c42581591fbd064691a908902a65d8a0acc42104c1042e0a783ed24aa042c0c88cfd1c063cec7ce8f991efe37747dd84210b963d8410786252d4e04ac77e81591e1d0646085814f07da49540c881b5041a158c120cec91d1a1afc767420d9bba042a0dacd45036e377473d9255041a009c21080831ae247148e384ab0a1215fc01f8753027a418c0d9c1591ff106460a7916a8217053c1f6925522b6042c7018f3b1f3a3e647bf842104320daa085c14f22b60fb492a803b036a042c7dd81b30322083604191c8832306440fec083222d064601d85cb043206441a882190b96020cb0391c483670fb401d9255029e06d480c410b9cca3b247468ec51d5600b42e581fd041a10842558d4507e239acbb08887111a0a9400481b324da4a3c710852b1c7204b4285957d021506d673d916b230e4b7c7dd915b036a06442e58fdf0842346a0dac3f326c2103c1b341918842581c68d901a829f0fb492a803b029e06d40c887d1035609041638aa28483382435e8e0e832306d41f6814f16a249540c8829f1546406420f80910482450c799837f1e110a7e0c881b507da053c5a8925503260a7c2028f84853f108c14f4191836a053c1f692551c12064417682c683230fb492a81b51c12053c5a8865319da0b740c841b587da053c92a81b5010a1f441c28aa483571e5cb308b51063216b41e584e9101e204c2f285e90f7231b41b681aa870b1f443cb82c7063216b41e584e9036217a440941b587da053c0da82ed24aa02141638aa485db08d48d241b587da194c676814f05ba495404281b51d010b76244803b0c920a1400a801705ba03dc0b1804285bb4f9c6b296e729ea5a4a0dac3ed24aa053c5a8819185da0c642d6878b07a6064440982d50e1a1d020c8c3190b5a1e2c1e98191102605fc38685e927f5064e01d936a829f064c0da82dd1bba053a16ec0850325056607c851f2dd64e7c050949902ba056415785612d76082602282ea836b064c1f681b5010a111c10484190482495416e8aa3004e107c13084528413116c2028385083e3cf47888f710b9604a4104438585ba009c202841f08a60e14130445383923c1a223c193010a3d2a1a8c40f26c109069648f3504263cca0dac3ed032606d4042925500760d44120441981223d8a120caa326d6107c120435180760fcc202841f06a23cf47b881031dfd101620e936e86a300ec1f9841f06a2082ca8d83850d7a3d121a8d6a71de60dac77c42c78d822bf20dac19307da406422d803b07e606d40428f811e6e3db477d8f8b02822d6425682c7104106d601d83f311ee546c10580851f023bec66c8f82832706d46ee8e7707da0d4492a84890c9235943298ced0076064c20c936b083a0314309802b080a3a7c0e48e34880b1074309802b086e101473388e51c5d101620e840488330f4c73f85ab293e44a20c9d25500760fcc73f88f703263a8435e9166832723dc20e84051cce064c70a4405886e39f401684ab07de223494782ed1c4a16747734351807649542a8843706a216bc4c2841926d612e4062943916810d4621b87cf083239d421b936b080a442c7338e2f1c2a107c1a8441987e639d4202910b1cce385420f8193827e064a202c02d083a50a41f7888d251e385c73e83f7827e3dea1f9c0f927ce15d21f6c06922f201a473c806907d902a60548dca87db02147a643e7a56e1a521cbc20f228d02f605e9377237102f605e8e0101163a2a05ec09101790df623a84791f2102a6664808519f501a61fb80a900d2536218fc035249e0b540eac0df0385071e18f969e829b00cc0a692d2815302a40e381d5053b0fcc7a741d5815253ac98741c781520fdc0cc809301123d1c05483f70332))))) (q (q (q (ReplayFast.packedGroup 6 0x38c14b80fd091219246b282b1013e52ac9b540d78442456a04fc0e301fa0a5c04f9637056212243248d65296e0bac7aa86030f45027e07e80e3052e0ac424486491aca0e1400d809f05d6534c30180d6870b016c07e80e305620a5c24486491aca27cc340838481c7122432480b308320b441ce844708321924244839d0166038c01d9261019d106607e84890c923594b9381e3003606e406593552959038e24486490166038c168839d0832111e07c81a707830f04b9a83952a21106624480e30076106221bc489073a1f0c1f644198c920e7493080fd03c60124333961d253e07bc5038955080f05f47aa439d87420e7434c436790260d168a186c322cd038e3298ced091219246b280fd03c6006c0dc80e326aa0daa071c0e326aa0baa157c2af1d8a04fc71042af828204ec80d4221af4217d476241758aa63b22059c0fd097608840ba80b2844312241b9417582ea03f411296d506ce19e2059c175016612243248d6504c6047407e82250bfe08842ee8b2b03be006c11a823b05d64e0406e80e1080e12e4207833117a20abc2994331ad02044a11dc03b12e508d6a9280fc844303f411281e682eb12241b980fd0166456c24486491aca098c08e82250bfe0ec40ba8221046a0ac49ca8bd1295609fcb19894112720cc44a28be50ff6590455c836a844303f41128263023a12243248d650762032c57d95e9295905d607e822504c6047424486491aca0ec4059915b28ca0884b67843d272a00141c289f302ee05d406e823b068a173c2078c7f02fa3b249b791fe816703f425d80b288035aec07643f388b610da1f8c01703bd0e8e3db85ab10210e5e12795110f724bd20bec17d0a490d365a987d916ad05f6315862316b502ce0be960304c6047407e82250bfe1224324895506e62f441cb83a30bba02cc01d84b9055e52140ef897d0cba5e2c980804b05120614165827f08724684a3683ec855f12243248d650036005c16584390cde53e4a7d40b381fa0e8c2ee839702fa12241b98225055e25545e880b321ea16c4575834d162a17a45a982912b762b4c3e78ad6855f1974bc590f5055d0616488895b126224d44a2862b030a42ea059d0f5097216c45a08aa115d62c541a680b3200e12ac80443a3872e0e8a1f6c4890d2610042bd43a381fa0894b6b8678872f05f407e84892c060dcc5e889550c923594131811d044a0e5c1d883a307da00ec57d8849070a0daca7a801727d90fb607e822504c6047424486491aca0dcc1d8897d194a52ac17284cd0b9e0374071823b019a09fc63f895b129a13ac48843a382ee0e8a1d8c00f0036027c0ef82b105d653d49f643a384c6047457d838521ea16c44a8439781fa12241b986491aca098c08e822528ca5b3c21e94ab28f227cc1c28cb305d50e164f9836a86e703f4112828c86d70baca0d953682fb03f40be84890c92359428e8263023a0dac59c87bd15721a64112829115e24e020bec0fd097605f2199cc5b0a0e1d743f28c5c82fb03f4199817d06ce0dae112947904410d9e11285dd09e10886110867882fb0cccb0184890c923594131811d01fa08942ff95e903be0a340f3801b0bba5a0408989bd2cce05f425c80dd0b621d0446a433380ba12243248d6504c6047407e8225014227cc14683330562598a199c0fd0bfe098c08e84890c92359411281e70bba5a04177431fa786579c9b142ef8142542c06842af826212e42d88b4116a613d4550428d849e54441ca828c847712243248d650476093c199423bacce52ac99742358142017415c82b12d0253c4ac394ab04fe19e2100d68d047507ce25581ec83df52e4b278324839b192447d938a821304fc0844179ad02528a0b5c091237d042e1d18e3281fb559c0bc816b011a03f40e4810a82f303f473d416b81fa073485a81790216016c7e4816a839b03f40858005039a429488b8e65225e0ec4a4b8465209a44c42a191230256009c0f941cd82f203f408581c9039a351473d90b5041e00b492a83b1292e07bc9169089246a04ac0f9c06327a620820f7d183041e07bcb3f840f04c204ac82c41ef841e172c48a8fea839b03f48b541c9800a45220bcc0fd00d245e207ed56701f905ae02d82452d7a00d40028491039103f607e810b00d205ac0488e5c82d7194c6768005222a397c92a910b02d6444c20f8179213e00146b080350922016c0e4d54f26ae08d4a4a4179800a444c0139049223204ac0e4416b800a0ec484f40fdaace03f20b0c09302c103f607e808f01fa02440b540798fce01e20b5c17901fa042c0f7816b000a07ccb5e865319da00d4002849100b6553c9ab9495046a073410082ae846b3f5428a856d065608d2157c00522950806012850b025608320e6c00520a505e607e810b01220586002914481fb07bc92a816b0216001402d80fd030205840bc82850dda1074b7084552e32223494780932e0a38ca0bcc0fd021607bc0b5865319da0604b5e8035092201e4927831f02f1058607e810b0126080207ec10b01fa525c72440fd83de49540b5810b000a39dc07e81611caa1b047254161ad7a49543298ced006a0014248805b2a9e4d5ca4a807b02c203fc0e686c105de3b4a0e6c65319da3a4c74786bd22aa4d2429d40fd839a5af492a865319da1244aa79357292a01ec0a383670a4600b422a841d0d823b6c71f850f0b02) (q (ReplayFast.packedGroup 6 0x9d44a241978026065c1dc80fd03b7122401d8321045e5edc19a419781fa004c117804727c216bc0cb41b7845e077c1b8801706561d7ca5141978026011c32480fd045e19f43c093e1267a1774068873d09760bbc53c8c59032e1f240ed836e81a34a5c0dc404781fa1774244803b0642004c32484390cde4d1c02381b7048e1bac2db87b7157207fc3a0817d07922bc406883ed299e4c9a123c649091200ec190804d009210dc0d0926f07da159402241b9855a0f1407f830a836f1924009804701fa06dc0ff803b268e10e4117848900760c840268049086e08ec08082eb037257b211dc4cd2b8107fe07e8013007619bc11782ad12e60de20dbc03b268e10e421e8489064206dc25d82f5048e4a5c3de95e5099201142b9926f04da058c17583c50615011e00982a3008e07fc2d8404781fa177411d87410c921224151876500764d1c3378439087a0c841a2829907ba202c02387b1003606e4af282eb0996129ca5b84b885330d1411d864909120a8c3b280fd00764d1c2ee8321002608bc002829905660ec4af695e905d60c7c07a8401288605da14cc0fd002608ec15183c9267a00141a285dd0e8211b421c843d09724e0415482990202006c07081130236100a1a2c0fd0026192424482a30eca00ec9a38321045e0cd602482bf81ee01ccaf4926e847708ec151c0fd00764d1c3378439087a1774244832100260afc3a082a30b5e16c44068a75008e1ec43dc84b9003606e4af294af05d50a8e19a80fd0bba0afc00987410cde204c99e845300764d1c21e8489064208bc1968649068a4e0415182b301ea57a41b882eb0f92593a151d15503820a640ed828305450d1607e8013045e0a4219ac0fd0bba0afc00987410cde204c99e845309760bbe8aa822f04f60a0c5f942218442204a15fc0fd002608bc33782ad06f10a8e62a8c2b177218ac51042978c92359433c87930ddd0a561ce87c30af509e628c8b1c84db0ab40ed82a2848f10e42448649157210a434c943d264d08061008f2f21dd08262c8858321c9038e2d290f90b1a43c2059c0b30fea179a059cb530fe22cba04fcc5922aa0174569827915d501763038e45025e3f1a023c7b10f725794a558021014e128c104401381fa4a9c244801301fa177404f803b0166192407193010eca06349f383d7270206942ee822100760134023805d018a0872023c48900760c8402382472bd1038e00980fd0bba088404f80b301c609b2110c5e92701038e9c080fd0bba00ec9f382bf09120c842e285ff00d2192414a95e901c65bf49378221018a1254370833722850a562ee85ff09121924339867101b613a2136c09f016604c425c86e101822d14568862b04d9091e0ec86730ce217c40cb421d897225220cbc48900760c847e48021032e528a071c65319da04742f084ed1ba642fcb3d40d18076013a04fc09f0166122401d86490eca064c0c6409f807603f400980b3013e076c024936b052a016c067409f81fa004c244803b0bba02cc04f9297166e03e42db821d01c619bc984825f253e005406840e381fa1924b6082ef092a0cdc071421d8c920764338852b092a07be4aa8334813f03f400985dd016617fc2448649166e17a407c817d0ce219bc06d8495066e027a0bec813048e203206dc48900760c8402e8fc901b503b626580ec82f30d148ad40db80ba05e204fc48900760c848ad914305720244049821d1c99004e244803b064203f404f80b30c9205f41a088f9057e012402680130cee1b6c36b80db002a10e40f784e5022a0e740af804712d601120bec48900760c8407e8297013e02cc3248049009a078cad58017037213945e9821d27ce011c1ce83c1035a16bc974817c86830c0402442af855e456a14bc0fd270212243248d65013e02ccb9384e501ee0a5c9a4807321510a5e07e84890c923594059809f2702139410e97270bfe13743c283410bd205f6062817d052d137601d9727091219246b294a7275e137432e8013101a4b143dc804524dd13763248677087a12246b2821d09ba13a60628495066b1b8419a914289cb04c427286e100fa57ca272c4b901822d0c568862304d90bee59d82fb1c4a04fc76941ab83563a321a0c6491aca1e143bc968103de5e3a19dc33b187e309c1a08c2c89bb56ac2448113022e27cc9938546896f12241ce96f8892b52e4b278bd088a7114c64f87f118ad06ae0d591ac88a71fb43f587e518a90cee59e8b1f06762c4219acb29161a2c6419a8b0e835306a4a3381b0875b2b4c5aa8b5316ae18841d68b00888f0d9c8c643859a8a423c91987531d9d066e0428091004e066c7b14367a2aa022c0488e0e868f146ca7c43218e5e5a8212cc36d04b1035606a93170506187c51342b98572456a14fd1c9053e3b22139c27b050609cc5f042b9a286022c0488dfc852f461c8a7808b0122382210ed6f72e6107e60fc8c39189107e60fc8347067630f20fccc29066a30aa067c0cf037f07e40df8093043908861ce8d652f120c840f740138cee19e421e801282a701eca2440e386ce456a061cec902a647fa04fc4890c92359407e85ff01c60a5c15c809f073a5be41c280a10146030c37987bf0d320e440d3822088332e848489075025647ba203c41d23650e1607e80e3052e12243248d650076027c1ce96f9057217fc198936b04432554b1b8406813f) (ReplayFast.packedGroup 6 0x177433782ca83ab075424680790026029c07e8649044a1d946b284bb00ba2f9434b937f03bd07c632485d50bba19bc1658a3b0c56263a0eac069002602f403c80a701fa192411284bb0202512c0f3876517c9040607e822500f201a400980a7036e55045f281df26fe1a54054805c80f303f4953807900d2004c07e81d5050a016c08095af084e03d450a87f11475075603c81d500d2004c05380fd03e208cc02d821d02d612343d1852926fe07841178070846701a400981f10179087647092e10e16048c0f3879d0cea0b120f8c1d500d2004c07e8225000a07840f3937f11c21e8c07a80428237099c1328bb880f308d40ea80690026029c07e8649041207c410e805b092201e408d80ed04422ae434986090db21b9c3ce82a718b10886aa083a1073e205208dc209045e136419c9539170a16cc888811b016501e6248805b01fa029c47092e10e16079ca5982d5024619d412f879d048a01e210ec64901fa07540b1820988da538a0f8c65300d2004c2738649076a058e11a816283ab192432980690026139c053866f01fa17542ee81d50596016c0f882090179075607e801300d2029c104866f03aa031e32484910526031c5924209a922029a100d4b327cd05ce01a949702e607fe1ed812307b905ae90e816b1d79037606e80bc83e3192402c846d0595076e0cc90e083ab4a9c05e41c7aed6536a0dbc2df072a0e441f34197a7b25a7a0a9c7651aca0f440a94187806a493c16a82e903a90616470842717a6479a053c0fd254e029a0bbc4910c920e6a053c01329b2029a0a8c15122b1029e053816380260d420a8d147042639e2080d2231d8602147cb40f585da4b048fa40eda4463b0c048915481bb4a9c07e40d5a2b607c474e40a7802603f432482252c5e19e46b285d50522017434b937f0c122f0c0ef82e5084e01cc025405d81fa089400981c680873af418991f680274954009401585ca134402240138ca609a40098043050a03f402e878b2b5e1e5c2448b5125661dfc3c88059002a016c288803b064217fc37984c9298615042598573014e25f458288f914f2459c19b8225019d029e3248489008600ec190801300ba1dfc3c880fd0bfe1bcc2648511052a0114b97405d8026010c142805b08d203f4ad98059019e004c234933f0087194c134805d008600ec009848901fa192405380d5234a1d94117818c81ab122401d832101fa004c23485ff0c920f6c26c960f0bba4f2414980ce814f122401d832101fa004c2ff80a7063217749e49400814f03f4244803b0642017402180a727ce0f041eb40a7845e0ee419a405d8086029c02d8059019e00ec00980dd01fa0174053878b002e010c9f395af01da03542a093d711f2078a06ac05900b629e41b380d5248103b607e8017007619c406d40dd814e016402d8043019e004c06e80fd063217742d6822081c3161c8d840df96f63b3a06ec0fd002611a402e80a7089a037400b803b03c60124493854c81bb03f42ee80a700861cec54a915523461b048c640dba7ce4daca4240a7891200ec19080fd002611a42ff864928d24fa404bc5150a26579433b405d81fa004c324822f2c49010e244803b064203f40098b5108d217fc324822529d61f440028fdd04de5194ad9804306e6469414481770bba1dfca3495410b6a58543798015002e13041d5805d29ea521407a80ec80bb005c0ef8301030e061481a81291cb5011e4ca83db2a760f5a021c4690912192411287d128ca35943b291a50bba0f642ff82cf05fe4f241f88fd48027004c023804300ba03f426985b701fa08bcb688489007617fc09181e706720ad402481012c3613340a8823a80bb017416882e10086011c01d80fd00260ce4693405d80ba03f4009804709a6010c07185b3045e5b4463b848900760c842ff812303ce0ce4a3c82eb056a12e4119804901ba038406f86790f02543419884a7023610e43109465136d017607e8013045e011c26980d0808703f4009822f008e5b4463b84d3091200ec19085ff03ca017425c80d10372025c06d926f05d6058c02180a7052d036e24487c302d2036c37984c92db5036e3248781063a0d1a068c8e103cd025e15a87930e3d017607e848900760c84009822f008e5b4463b805d07725cba02ec0fd008e004c26985af0912192402e839d0359017607e8013045e011c01d80fd09120c8463b96d12e5d011e244803b064203f4009822f0bfe177402393e101b6017404b92970b6e08bc32497b704f24fa400b80592bda046c10e4097802601740688097076e0e4cb7c819681c7080407182092d4a439a04bc0fd002608bc02393e101a2017401d809712e60f7204bc0fd002608bc02393e12f6e4cf42ee80d10d9e01742d985ff01b6122401d83210382192413194eb000a0f0c164817706462ae41b584b902362b4c3138b5716a61f6404b40d181fa004c117804700ba122432480d1051a12dc0cbc233019d034607e85ff0bba036c068822f2f6e122401d83210c92065c3c096652bca2ae434c82eb014e0cac148838104fe0dba0cbc0fd045e550a068c22f05a20ab40db878106560dba02ec0fd0bba011c009822f27c2034439e819700ba0ee40ed405d81fa12ec11780650bfe177406d848900760c8411793e10c925edc13c93e9002a005caf684b9298657943c087bd0fd2455402e89351272))) (q (ReplayFast.packedGroup 6 0x4f9c99e85af07ae0b841c78393038201249b58073075a56ac0888da680fb004401e801b044a00ec2ea85dd03ba4cf42d7817927ce01249b583d714960b8c1c795911b4e5a0408a401b807600f494c962f064216bc33c85dd0baa004cb7f801101b6012400d8a4b057e0cc41de844727de035c35e8418807b004c01e8071044a096c99e85af08a645541408b9c80e34a5c02e88e10076078c2f1873b0e86103436d82d509a1017621a8442807b004c33c85dd05221cec99e85af08a6455412d811b17e609c45f1401180224a9c01e80d8802300441dc822f00ba0f149ec82bf2c2d0046117803d002619e42ee801105a2096c39e807113660cca008c05d002206e40cb4011845e19e42ee873d2c220044b4f405d80ba08bcb17803b0641017611786790bba5b04009805d08d258942b485ef089e5234326854b093e2a046ee825b00fa0f141dc81a3022652ac195827f06ed01f6199807184e64552034c2bf03850176117805d078a0ee4a55833480bb00f411786790bba1cec99e85af08a60bba01ec22f2c41004e329864901fa004c01e80690bb24cb4273805d00b612441298d650086027c038807d0f0a0bf433a8d8705d64e741a081e680fb01a4009803d01fa1764996865309ce017402180710166062426984910f6e2aac3249129013e3594064807d151a52cc0c640c98f6e094c9d18d8705d502ce3db805b0c9216ac0b388f50852123a038c043007a0174009865300d2139c32484911aca062c07e818900b64cb4aed807102a203240ed83db05ee16dc07180ed12aa02cc59785a1244503b60b78258816719244aa8ae5016619d438582ca81c701c401e80fd0026194c03484e700ba062406483db0c92010c04f84911aca062c12995db1b0e0bac01a88c306822f440f740c980ba525c02140718c9200f402e8043013e004c329806909ce12446b280fd04a6361c038409f892209541b140718bb2048c1754043807a0174009865300d2139c32484911aca03f40c4932d0bb2010c3b2807109a6027c3c28779100e201437980c907aa4d9c17f81e70cea0a4c24e84a111a9027e01e80fd0026194c03484e700ba06242ec807109a6192424880430eca35940c595cf01920f545668307296616c404f81cc8193192403880130ca601a4273805d0922054c0214071807a017402180fd0026194c03484e7031217640ff4043807a0174009865300d2139c32484911aca062c07e85d901da010c269803500e2032404fc691253501c601e805d0026194c03484e70c9212446b2818b008604642d88aab03c22042021c0ed007a0174009865300d2139c32484911aca062c07e818904a6016caed85d90232038c0ed85b30442544412a804302a20bdc5f9867500e2097c0f19425063e04c41974043abb617640b9822f0672010c21c9111013d03b607e803d00ba124432480130ca601a42738d650316094c07688fb02ee05f439c818705d503b607e803d0c9201742488d6504a6004c329806909ce176407680350092061c1d4929b05d60c2434840ed81fa00f402e80130ca601a427381892bb607c419980ec83e3017401e84911556078631a938480bb004c034805d0c9200f407e84692856576c05e405d807a03f4aed80690026017405e41dfaa9a0d7a0ebc08b0765067622e819c8317062c2c741d588c6135a0dbc59707d10416307810482af00ac0ab40d580ae0352068d29701a105ce2ec84fa82d7118c21f416381160eea08cc27d2e610406239837c81bb117445240d587c218c2063c2df0b7d02d602a82da814f11943a9405d80ba03f401e85d9044a532c819944b06d20e5c01e80fd20661764a9494cb2632194c034801309ce02d203cccd9202d017601e80fd2bb6058a021c5d9045e010a023ce9d26de478a021d47d03cd00f6034801300ba010c32980690026139c053803d0ff6011c3c680fd0c92124447d8d65164a1a4c9bf9731132a0f5202ec04701b900f603c803d00ba03f402186490ca601a400984e7014e1e3410480470ef21e140b580350f4614a49bf81e103ae535c024403d80f2004c05380430f1a03f432487290fee017424888fb15721a4c9bf860903c600f432e405d80d2004c32480fd00f2082402e407981fa4a9c03c40a388ba07b203cc6490026010c329806909ce029c337867101fa011c3bc878d00f2016c24888fb052600d46b288c52bca0354252827f066d01e6009806900bb02f4023c0fd254e03f41128013014e010c32482350ff6011ca25869326fe0782023c043046a01a400980a70ff6192459284910152010c32980690026139c05387fb0c922c94222866f01fa0f3c1df82250ef2579402e93d90d2a04649bf80a30a59010e07e92a70026194c03484e7014e010c0b9805b050a031c07e8079043a07fa021c0a702e61e5c23480790d6203f40808285002e010ca32804680870a1432980690026139c053879701fa19c421380f503e226ec0218150820301a4009817308d203f408094650179040600980a702e61dfc03c83230f2e06dc0808bb1256e095c34a41018026029c0b980fd0f2e0c14080417380f2194c034801309ce029c07e81d500b6087411981df02e508ce07e865300d2004c27380a700f2075410e80c703ff124432487651aca5cc40ff40c78cde031a10ec2252cd50756034801303aa02f20efc6490baa) (q (ReplayFast.packedGroup 6 0x1a603480b30026462c3569148816753ac0598069000a3d3c0408e7a8167008403490b48157022c79640698d8601a401080130d56454c0028013015502c6105867c81571aaca75896c80d31aac01080130156001403440ab8042004c0478fd680d3023c867402180d21ab401040a9ad2a143c8424021804207243558068813f04f49f89291033901a60348013231501a636180690041025e009915280d3004c00291528043559c0348f4f00d20ff4010914900d3559c034407d81220a6a039c0851d2d01a601086ab002601a47b580911c1901a6042808b1d2d0086a7580731cf601cc009802100fa02ac058809f00261f3c131811d00221aac03487cf1c1a337c7528097083a02a471482a52a2e02cc44388932b063b042128d25185d02ce20e858d2a2e12bc3ec8887111a224c45095830a0a3b04077957281631af43558ee481571aac75a40a981f226049b5828f034e07d441b407d802601cc3e78263023a00443558e6e80e7004c010806908d21f3c131811d002201cc8ad80a9004e118403e860f0626103c055809700a25c94692946f01de03fc05880c30b862a1440f88310166421c9bc901c8167170c3d380b31dfa0a9458d40c38f9e145c950937d1496068462c40b38f4e170c542881d113a162423e8b1b054a3efa058c461204612bc5ac94a1070d02ae3078313081e11848ad91311e765c94a378fdf2d965274150904c80fb02a42308013004201a4039915b0f9e098c08e80110156086403e8f9b246a02c4b8c8261110e04ec0948827203a421c16c80f90aea486c01d93e68163108491a407d80e63d3c3e78263023a00440108073002601a48ad80a9015602c43d3846900fa118435381750166103c07c900b009502ce8ad82190322407c28b82a50276177c58d40b18432004c6f0923f0162098409d81292046423407c8cf506aa0cfc213803b0a5502c6210923e8157004c3e78263023a004403991370d4e442a054c07322d501c6307807080e7004c03986ab045501f63ab87c526364ffa034c7cf0f2e5a7411483c72d861d5ca3e83328043008473d8021003e1f3c131811d002201a48fe922b226237748ad933d0ed605042558ebe80d300843e78263023a00440348ddd22b6460cb658d0480d3008400f87cf04c6047400891fb22463774034915a8043004c010807d013f1aac76f407d80421f3c131811d0022004c355807c812f5bfcb2d828e80fb3ad47378ed7005a3774752876b083a12ac59340218026021401086ab1f5d00863e78263023a00446ee802100e71af4038c41d06250086042801f004209ac7b68069804a08646814021861e02147314011a54e01a422380690022008407c80710efe1e5c3c8959d01b21bccaf281bb27ae1504bbd8995035101c601080f900d2025c0f28071056216bc0d4407181f25602010c01100fa004c98d802108d21e5c3c8809700e218e4a949787092601cc33681d3054e51ac62c81bb2e7d01c6034801300e10086008809700fa004c98d809f0c725e1c01093192eae078a04fc07d00264c6c99e85af00424c640f181e70bc608bc3d182fb0699025e03480130bb201c203ec07d123651f4100407d8bb219c497088e1016501ce595867b0c961832038c07d013e0a7a034c225002654941de80691eee0a2a034c3bd009f0f3403440218b5e316200dd02b02563f12008c0130022176401084690cee1d5c325844b2b9e08c402e82392996111c00d804f0c720ccc5d8860c809f51f4a5993e726f9008600895cf0026532c118820b04720ae4223802103ae00f6356803c804340640d586ab1d2e475468291da803f3eec6a283f31d55006e212803b1666013c8f580ff295225aa008d2a7003611a40088013004201c45d880730926111c305801f012e153456080a9015619dc3268b4f084e4dc430c83d707265ba405e9019258201f40748f9c815719acb4f800d04a102a6010801b08d20044038801f012e153403986790cfa1774054948d0966109c0bd901905724b0419d409788d2112c04b407380220084038801300362ec4234803b27ce0f5c1708049034a01cc2a4854b16164ac4220840c80e3008400883cd00e2109c112927509de5212038c225004258bc1de803b00920c8415f4021aa4a111c00d8469002601c41998a950e561f2ca28875707421f142f782e10cee5ba437486d70dce076413b8493007600849b580aa80e302c4009807081531934192839906520b8c9ac814280374a9c008801b0572111c06480c3041602a2061c0130cf2027c59a80c304264722064c013003601f422340b3a7364f9a054c1ab0d7e030a01ececd01063e8200dc013007a006c4428225079a0ef433c85c5015202cc064924524823e8c76792050bda00cc7dd8027082a50ba064d69f1a124f62059c01b007a089433c85dd0d9e02cc064835b02e903262138013044a19e4afd862c8167006c01e82250cf202a435e8b35010a138a054c3bd079a02a4034403da54e006c008803d01620894009820b0926406415c844706662a543e587570f8a0b7c3ac860b04a219cc3d180c303ae47648e88d051d2502c694b8184813f1a9c35f91cc80fb1b0c16386ab23bd00f60098679052200f4b2d827322aa452435e80b1166900f614880d106664554009825b04e5006e9538011002600f4b7f92990076006c112825b00fa) (ReplayFast.packedGroup 6 0x3d84a31814c80070324000802f22924a8c001822d255610d405780eb2e1902be05791bb235e446403381511ec502be04f914500ff019c7a3845908ea01548a3807b81c600cc0794003a546450c03f80af017a5e1c00186b323a1000e8a2876f25460574255807b0d66114400184f71ffe22b41b2926d03d641a205ed2a3017a1a8c3598110817b450c057970b2546116423a85090b021dbc05e842501b25c9402a84b9018228cc6348bf52a5a2b7432a8c62817b02f4074c6b3236502f60a18194815f5e1c04ac423080d01fe951809f00fe02548dd91af00ce3d8c0e5958320ca22541b288891ff60304acc409580fe070404f91432546116423a818100be455428485810ede02f425c80c1015e0254416882b10a64ccc35186b304062f2c4cb8bc51326201c3fc952d176e2f3432283830f5502f68a1876f0b0214249518475023a4aac07c843508764f5c02484a90ac2003c01c803708a24d549a482eb115a069c44e8147073a1a8c2af84c7238502be0578ff503a246aa057c76f02ba038c7fb407f813e450c95180af017a01fc06cd143228a019c0a18f32817b4a8c05e91af02a2446205ec033254614242c0876f017a072c4f0936520be22540a388af25ce114405080c0817b1dbc22c80e2815f46ac8dd81432229027e20e8a7080ff0ffc8d7407b8a121dbc074406388420752017c00100fe00bc03184c5037d018e09b802f819201fc017800122aa01ec03186b302e901ee064800122aa00bc03f80630796116403d8e8f0b5a5924bbd81b109523a2470c80ef1aa2563c01580d880f701fc064800122aa00bc0318e8b1d12160428483cb00ce10446fd805505ce4c94a5e814726c9018e1e58459023a027c3c785ad2c9202bc0318555101e12a4387977b024614040d881ad0be612f439c80ef07422ccc37482eb0f9a01ec05e90190822131c01380d98b0e229a04fc0d902325e6c042805308b211d480c8f63264a0f842848581027a12c404f85310cb653a208cc03b26c2103c212979b010a1acc4d440d9810a036408c8067235e3fd408f8cd88233021480c80bd1ec6595c99240d9879652f40a396ab203202f4a028f6280ff000403f81371d1901fe0008e8d005e455406483cb08ce46b40338f6100fe16b4b2480af00c6048cbbd85f31ff22ccc0b991b880ff120c8d68027238a14242bf8167237201fcbc391c880ff46b48e284ab004e0f842338053023a171c210889b007e029c321813d20c606cc8e64063886a1104531402f800200bc03190191b2a0464b4d4063826e3a22017c067019e01fc033800122864554064817700c637ec0948e3301b200bc0e580bc81b338cc6fd80d9023a3a4c09280ed264904960158125013a568441c88e68253019c0318129005e02f420880bd1bf6036422f811d2b1e54540a888951cbe22240fb945f264904a63598e9280c7019c22f83e12286014c0138bbf010a05e4784850f0252018c40e881f1abe56344458f6b2b423d9c92a977f0caa08520bcc17b007605e4212804c82f7145caf78bbf00ce03642d69143023a02f420884d50b0e346c2639325181207dc11f4179810a019c3598f6682ef00048a4407f800201fc0644111a3a249548ea407fa292019c35186b3092e01fc0888175805e3a4a088c0852c0226a203fd14300fe02f422f8fc11bf61dbc071407f810a3d8c2848141033500be92a831480030004017807f2546168a06fc5ad0f1e0f2c0d68501101e0e840bf407f8d7645ac017c07f0d7600bc03fc00125460ada017c02f00ce0a72017c06700024a8c06f80012546117c03380c9005e01fc06c9787017a03b40888ab31c0605ce2e989d0822316b422f821701060444bbf8efd13a212bc68d888d22b622841e580af03621cc4077850281db16b4bbd80ed26d505be9518e7a805f0004033802f2546020c35a8ec882d7024c433400182d60004045830282d700048c4416788ba12acab584132869000635d800082bb16f4459945481d312ac2bf8ab6800345ac8c180012f0e4faa017c6b51f390006064850900ce00bc074822d22b61dbc0ae80011f190576116915b0ede117c071917881d3019c7a780c922f203a48834153827e053a075c425166657f4ac480ea82a3104c94641438956540c459811a80035dfc255857f02362adc00088ac81e7195c07940e38066015423d80e281d35d94ab594332a05038e209956b01e6520c215402f8d7639ec8b5806701c6032405e813701063e640178143010611ec44981112efe3704074402f80ce020c7cc80bd042e05440178143910e4fda017c02f08f6019c44981112efe0fea098c4a10946045a071c6bb019200ec09880e30286019c0678e7b02a3020c79d85cd26d606d20a1c8c11d56406409b848b244a56140a39079269a5aac8064131807604c403380cf1cf603a610b80831f3203a4255857f26c20d9420780a71e1d04c675590192f3604da095c01b2af1048e2d683cb015e2734b2440799d7201e490c40af8b5a1e3c057411582ba0c6c08a411b8a12118c2bf876f0a5d044e1e586e48223131c7c640fd99b24092076c039006e4d22074cefd19b23e62071c211042e3992064d14d230a022c0648f5281b712ac2c99517027e562a068cab70cae226a064c06722dd030e2129384816705aca738534803702cc00d8e28816704bc76b81271c85)))) (q (q (ReplayFast.packedGroup 6 0xaac264818e80fb16a40af9557267e08140d640798b0e3b6a03bc3d30b5a203c40994512c6a07e2039c0730d523502039c0691dcd008e355802280bb12340af851d25d2555c02e94b9255615ec21d86930bf2039202ec3c7044e0a4202dc76f08ba1734a81805b111e10bcb77405b88ba55d4a81403d88264fe2017c03b2bfa102c24d93e280430144a379526800701dcab44001807a000c0008021292e00bc00995670d5601cc7b5403da29200be017800300020084a4b805b002600f202dd5670005014e5e9947d252e5602025c47908ea381a021c4791c01000e021915100061adc0004043800600be36180008033117c09680530caa010a001d14923121ae4000c00100060064a4b8f5a8033000c02d9154800700bcab380010006525c2a8805d009601e4bc3801880f302547ae4019800200bc2d5801900ba4a8c03c8003292e5dfc03e8f5f1ec63c2477b82f9040d01f60009497005e16ac00c80792546000c7a885930d763e54781819f1e29012e02e802f254600040019497009601f47ae807f1ec501f636086bb1f61012e02e802f2546000403c85ab0006525c2a88019009601f47b486b309ed01f60a5807d012b1aec1bd407d80fa1b0404a405d80ba5e1c001805b013e03a48da409f805e4a8c02d805d000601fc1a491d080ff00bc00080792c12103c00181df11ee01fc359906b074e400203fd069074e3ffa03ec6c10d76492202ec003005e4a8c0008079029616ac00c809f011601f4060807f236a417c7fa91af169a5a6c456889300b901fe1f184790b56029c44a854f00ba01fcba591d280ff01fc351868520d6035480040a7915e2224acc90011ff63ee41a182f0813f022c04f40959e263c040ab94df07963dd2025c417009501fe801834f20d901f68d591bb20c23fdc0ab94df0796450a02ec54f0986545202dc08b000500be0178e7300060004a4b802f0291012e7be841f1f2500be000949700fa000e8a480032ace463400085ab00064a8c01783cb2a3a5dec8c192a3097201740258feb024e4162025c283165900be00080032546460c03c805b007601fcbc38d8100ba456c8b5845d005e00ac04a876f014e142c5ba809d0a6a103c458804b1062501a053c6b5211102568458241247900be22e90211f7e407c3b7850b005d01fe2d592ab02be0db202dc07900ba4a8c25c916b0b5600646c0915b00b61d8c03f921f1b92372c84190170a162dd40a7840f0b8a173497f912b05a2013447c94b280ff11742d58019292e3fac209815728aa422c7878887111a1a94449928f211a5454a98853480b711746c0915b0b56016c90f9083202e1dbc2858b75013a00ac643853509f2535202dc45d1b02456ca4b805b0826055cb42908a80b711748108fbf1dfa1dbc02b850b082611fc02d865503d90066955851d02be006497440798b564aac07c9175086a10e49a881b12b5a0f440e1407789f202e202ec4ad09564032001c0032291016e1f084ab0865014e3b783e30a160bc44348895115a02ca001c0031cf5010e3b7850b03e500be25584210b8e07b200cc0e52ee1000e00094970005000600095670031007e2c3802e8033006473980190002010c00f86af1d0900be26384170b8201da011c6a91dcd007e73d80198002010c3298053003233b4017802300b6221400f809f22aa01740708d95236246dc8d585c1098e01dc51a91ae80ef0f8c284886b112a22e41fc86890ab901763298ced0696194c676805b013e116c02e91cf237a164c25593f7014e2234833928f02b65614b348ffd027a5a9c03f853680bb009c3298ced00b6027c2c3805d2376142425580a7041a418409e815b2cd23fda02ec587004e194c676805b013e116c26396ab0182229c07793b080b700d421296bd02c9008e01780190002010c02d801f22aa01742d684690f1654ac02196ab22a6453435483e108b63ffca8b888711222094011405b805e00d400c800100860244b55805b00bb46cc35491b680b7016c8ed86a923b1016e01380c1012a5594446928f08b6161c02d815b00ba1aa48e890692aba3ffa02ed0030256475202dc45b012a009c060956508ea2234947888707c212e4029922500ee109cbb38c652e8614247bd813d10d2400c2e08ff6805f00640a4801f812200668a4802f01620064000918d04fa0d2a00cc0b1005e00648fe922b2d564074bc3979104f65a9a00cd16b016200bc00080430032491499e9233090212ac00f96e30709007e284805302b659a4ac2902501fa10d409e820b01b9006600c80a92d564e149d8840f01de007c80d9085095e4afa00fc027095615fc053803f025e3efa00cc03500b6056cb3484092b0a489425c84350882007c2ec93b100324f9ca25805d08e254a4117878511f256ac0e3401f82b6489400f80792306131c2098027095615fca4988a722b603bc089407980f2083c89540b1af2e00ba011d0691ffe5d740118641016102f62c08509021101fe3b1820b2c5d00be8a4800381063d3a000c00122a2000c017800100fe036407580c90112019c05e40eba546431a06cd2a32389032695191ae817b4a8c7b1407f800202bc0648001000601fc8a480bd01b202247ae40d981121a8c359861124aa13da05ec6a30d66433c92a89b680ff01fc057c067228901fe28480af0332027c044807f1eb902be86291ad2372) (q (ReplayFast.packedGroup 6 0x22544449517196238a471593db27ea0f4c2d6824b2f01008673b90fd1bf200a400d8e7721fa00bc35186b7112e0084131811d1cf2054402b80ed1ce10086131811d24aa008475280df1dd9015e20e958302a2225418b8e14805f0cb401780f926d6003c347402f805239dc35186b7112e00bc70a8e2902a2495470f402f865a098c08e9517110e49b4449956b005e49540108f431c8500be45d8ec28043109402880f7004200bc9c785fd25f900a600d802921fa019c02b80790d66508caf891612216050c9519190814f086c258813f00b501e6359919880cf00a487e8079005243f408e804300ce00a487e930e80cf019c35186b31dca335c9ed92ff029a109a03cc2630085019e01490fd0036012c20e806700f21acc0738e091da6015428480b880f300a487e804300522a9c1ef90fd00361acc07580e700f238240448e5507a616b4091977b1d4203a425782a519062df461b4067803639fa032c26300020bca014c6b322e1006e0538093014e006c014806500ce0362053c01b00520004052d7870331019600081fd228a024c06181988053006c014806700af000435989b68087000406740298036053c00090b08037006ca11801b00ca5e1c3078029020a010c0cc80a706ba015c20e800501120924af88f4880af107402b95f12205015e00282630aa20cb43b78139026a029402b851d01425324a78958729720c9456d8b690e8a1a8c35b82032c521ea202bc0891e720c342398056814f0014079404380360194bc3802904c60474af8804300ba029cb2f86a31a02047c05440a7815a1dbc10d841d014d02b620e95f122065e1c02e80051e62015423c80b1208d01760af805d01ca4b9a021c18100ca5e1c02140a581120d4a032c0290036041405280ad018e019400282270d663dd404490d2818f01943b7820b032a1bc42cd8139083a4d7a056c0ad011242da056c6b306b102961ef80292db2006c08295f1014a15e425c85930956320c2d58898814f5734216842f086202e2052c01b2be2060401481050086457401d93e72be2064c1ef96d909720aec7f69109095e0a9461a404384c60462014c01b2846006c0828043014a00a40029787024a0662014c0292be2455a02ed5f11b1900a635186b7112e029c014805c814f03e44c081b10b5645da02ec263023a404c08f901480531adc351859308b202b409f84ad00de12e4458883100520174a4392168053098c08e9105054a00a405f809d20fe047c84040a580865e1c0028263020a3e04044811880df12b4052404380360414021806f000a1acc7c2808921b901be037803b26d64f9caf884b90576029c3599010814f164caf884ad0d6e1acc90991e9221616ac0aa406f884e098c08e86a30d661adc9088dbf24264bfc12780c72ea9010e082916c803708dc02197870035010e03786a317da044c075401b82ba01bc1e38e7704c6047408280a7003600c444b823d051e092c93781110251006e02180310035010e0ab856127ad006e6a880050086006c351838c803712e4a1483c70b56546ca8e820b020e1a8c24c801b26be39ba083c3e108b21d8c40787b30f760cac35184990cbe195c1268e43148a3104083889a814f3544213810f00622a9c1ef80a6821f03e40ab94110621029ea1480a680df052c73b8263023a041408d848d021e00ec92a83211cfa04ac0a6936b049e0ef40b487c3285212e49fa879f29c2014c60f8c531706324c647806f0fba115a095c11b021e49540a4410f8236098c08e812b021d010e2398042821f39dc6a8815d023604142378427021e0134028800d01f250a425c8c6906c21e7a0aec1051cf9056e07c81af0385015e02b80b082af098c08e80fc829f024c8a24105a5460412055c09301550416082814f02ae019c06741579c9e06fc04984c4829f4a8c082814b800a4b72092c0891e95041600085a904c60474082803b090e0c84092953b029a052c1e395f701ee03fc93781ad29ea180c02281fb099215bc0de84db0d39053601d8263023a4f9c2ac977682970494082925500024a8c0a4c8bb01d50496082978725461acc3518ee4820b0004131811d25460494082812b823e04a635b8e86809f098c08e804f05210496951811b8d463a12082c10525463a02082c11b0c1e5a7c01c81250c1e109c0298104824b183c951969f006e00e421393710a7a00041e985a902d206b208dc00104c606042918119823a066400086a30d661adc08c811b2322465c08fd3db07a64fd42d58f790746092c39c977682371adc00092a30b52046c25f8e8682374a8c00080eb024622ea08cd19525463a1207ec3c7297a03e40b480fd0091044e1e385bb074604443c485e882230f1c2d581b081fb003c1c540f381123d42075c6b30d6e3b9a074ce270d663892073d10b0d6639b2070c78b0b5a151206ec09301b302247a340d1981a16ba064c5930b42394a060c7972d5258bcb95407b80aa01ea05ec01304520a1a05cc593095611541f0802d0b9a0342059c5090b021dbc22a83e10956046ca9686552b9502c625585930a1611541f0876f025a54b432a95f880b3016495580650872039a03fc46b267e50842d4851100b212349a782ab00fe0d5a054d05d22ca443c09681e8814f12e4631409f9cea39fc05e8e16812b04b4106407f88d6016412e864f091250842d4933f09b6) (ReplayFast.packedGroup 6 0x3b2a074c0191d9d039e00c901e8133006404c40e5803248f2070c019243d037e00c918881bb006487540db8032408206cc0192359034600c91cc8193006491740c7803248b2062c0191d8d030e00c923a817f006490040bb803247f205cc01923fd02de00c90d8816700647f540b180324072057c019211102b600c8d7c8157006482c40a98032422a052c0192099027e00c9234812f0064874409580324522049c0192305024600c9178811f00648c2408b8032461a044c0192319021600c8f4e80fb00648c5407b8032405a03cc019243901de00c921880e700648914071803244c2037c019227101a600c90a480cf00648834065803244ba02bc0191fbd012e00c816e808f00648c3869f2311010e15e81e68083006485a4037803247ea01ac01922d500a600c9204804700648fa401f80323aaa00dce7b003300a4047804b0052006c00f801900263e2402f8023008500a602b8093006e001400f80190026559c74b40238052183c202401f803e023c0148023000a00040204023803e023c0118035003d008e011801f00e200a201ac091008d007e00f95670031007e02b8093006e00a40618065006e00140338e8f095600d474880010b62032423b8e8b2b1e007c5228a5f14b500d602b8067006e019404980051d1e107400280352a0a230c0a3810a80cf4a8c02b803701260014739406580ae058401b4057806e012e0028001005201060cc84250032004c9414037806e010406e4037808200da023c01b00023c6a020c019003653ac6fc4029805201040238005011e000400c80130122433a023c029003600640098f58808300a402080470126001400080190026559c72c4047800a025c00c40418052006c00c80131c1a53ac00080ab1ed500a63578028806f000400d8f18805300a404780192ace00dc3548e92806f00a4047801929d6006c0028df8805300a4017c001215900a600d801929d600a420e86a918e900b606895f680530014011cf4b00370214045801b00324a9c014802300360064009821f1d2d00a600d8019254e006400980231d2e20fc01180190026006c1128ee52a363502011c089010a006c0358019254e010c00d8019254e004c10f802d00324a9c009821f044a546c011401b8112021400c803729d600a4009801b003200dca758029005d00de0148e48805f1abc856402d8032004c72c86a91ca900a6016803700020064a7580691d0e000400c806b00264fd47908029000200646ee94eb083a010407c802f26d5010604f8e7c806f00b401b80410002006403494eb1d0d010600c84690002004c1e993f50b5a1e2cbbd93bf101e0e7c3e686e90eb212f40704037803200b400094eb002601cc091878b17d23b7c752858700ed00b600c800129d6004c742802900320004a75802d00d61aac74380010032377400983d30b564fd47bc8f210082547401b40418032194c676815a806f006400094eb018a50a425c8499168100b6014841d006e0064234800100fa5984a758031005a39d47188d5b1c2d00de00c800129d63972018c0f907124dac16b802f801e5222014c01900020086a758e768033006401090fd0052098c000816a805300a401090fd003202247ab4009854a009c05d80b707d6002402040298052008487e8ff3005200c4a11802e806300a401895f1005d00c624b84990062006485e40318032458c010802f006e012c9558439008e015c016803120b5015e00c910c808f4a8c023404b804212ac951801922c6115425c804b005a0fbc4468833251e015c955843900ca00647f84065854a04fc05f8b1301360aec161811705a25ab202bc021005a00c4255845500323f0c15280db07ee1d8c3b59095213616ac1e983af1865012e01084ab08aa00647f180db027e04243b585092282521c89e4047867a4e7a01bc0192546464a018c50b012900be00c8e828053006400090cc804345cc00cc019004200a409b8019004243f47f94029800e0002010c02101220062010c019011e008401490c3000a3c7a014c02100620002010c085003300a4bc38065004200640578f468043022400c8001014a00a200dc08b219d006601094230036008400c802f00620014af892a31ea205140a18f48806300147a5402f800a3d4a00cc0212846006c002802100525e1c080802f00320154bc392a32be200c401b80470a12050cb2f80b8808f5e1c8bd4037a25a440c20e80b28063054420895f100aa440c05992a322110066bc382dd2f0e45f4af8915f005e1a8c95197872f22463c3b78055000a040401980190b9a00b410d972d085e02e200cd5f122be4a8cbc39791231e1dbc002810108b244fc00c80db27b6413c7f092ab273e028421c9501022d00be8b780892f0e0664017978722d100be24b84992be24a8c8b6850908b2560c0e59365112a051c457915720ae59a40378fe8804339dc87e8043004239dc87e8181261d008601480a5003600a473b90fd1cfe098c08e804b004200bc01886a308920f92018d7870c1e01546a88459006e02cc03d8031008d00de6a88ebb2b06072c44a8e3b11120d94a8b8e22805f39dc87e8df9005239dc3518e8524aa39e40a88e5c8043006c73b90fd1cfe37e40148e770042098c08e86a30d6e00bc07c936b0eee003c01c80371dda338c9ed80fa805f1adc35197871aa239e4131811d2b06))) (q (ReplayFast.packedGroup 6 0x1b5c94f84b527410046af880f3027212ac2cb8075005222c444580630022104ca1180fa802312ac2cb95f101e601d4458889f115a224c09c876f2bf2171400894232db100462cb9255002218e42f5854f01210046af887310a0a03bc024800f0022088c9ce4011ac6a032a003c00701bd0026209842101c25e1c07240078956165c00384130842508c00880fa800f165c2558009002e001c031401781ce04ccaf8801901e500262cb860f24aa005c004807a802f165caf880f30492005c059400b8102006a001c003010e025400580810005002e0059423003500662cb876f026a57e42e380e68007000c0204017826603c4015859708ba12ac209801d026a185444687670ede228451081b6801700d4001801b01ae12ac00584ab29d657c4079813900ce00a406f400b88ba01a4a7580dd2be2190c079876f00150046a818007911a4a3c03a8006801304d4af8876f01e5001eaf880f280070004001818100d6006402f8009000e1a0c10f857880071a0c0018007002200640c0806b00be002429184b9003e14242bf80350956009c1128523043e005ca8d803b0b5e01345fe840f00c200fa00fc2250a4602c410f84ad2a36027c02985af267a50b40614019800200442918007000606040358683003212aca758009018a08942bf821f2a36041402985af190a15e425c40198042001a008c18100d6035c02f8009000e000c0008fdd044a546c0084007800e0004a118001000e57c4079805f01ae00d4001805501be117425583e10c861dbc00580710afe22f2005c5cd2a06086c4684007801a002cad883e1030201ac004800300aa1a0c0008007018a035c075857f0956190c45e87670ede03a468880f2800f000400c8007015e0392005c0d90106007a001c06b0302002c001802da8460002001c03500d6060400592a30d060004af894eb0006064c07c9725084e4f5c9b595d9001e00e430680cb293258d441d4003805a0604035800b000257c407994eb00be035c018978700ba040400180a901b607140704003895600a402b80a50056000a018c0e72216029c072402d830201ac005860f000253ac02340298436016a012c45d01c5007622e803c8017006c004800b0d0600d400cc60f0002001cbc3821f04860382005c0090036002c01a84ab004e11942918683000215e425c801700760134024840f01de0c4c67283ef044a546c44688a125ae022200bc001003a109c960969f015e2eec01c82252a36182c0298c650c3a319a005c01b001200d400085790016121c01d804d081e3394049822527ce012428885a908d25984a42933f1b4a005c021400b8af2000400e8427015e4dc493a8225290a598404940038c8612ac22e83e1090a015428580d5024e02740058869106a22b4001400d84c60002005c46301690026020800100ce006c004800d04c6047400580190051007603c8243017100660c9860f084e02fc00c80f3078e03e4a0880cd03621584a8980fd19d216ba00cc141043200640ac881d012e008a00cc4652975002e131811d0036019c004800d006e3eec0058077000e032407b80f900765e1c9f380c7003203f4016401981e608642ba801902b1002e01994310485002602080010166006c0068067001212b423280831bba03cc025881f106200940778051081e040c01a4009801a002c00d80670c1e00c46ee80f3006e0c4c00480ef2621002e000800d0036007404580b3039e024c25c8065078e12b409e8055006a0f8421094552d4e587c4468891015620cc9478f7b011e057c9788abb013601b40054065827a119407981830b9600d2025c109150a03ca018c0c9000e00da00ec1cf2216019402b84ad08ca04f4039842128aa5a9c446820b10664a3cabc8071003a03cc1e3961f014a057c97894b5034d00760329455111a4a3c256801d2a3601ba00ec065003a5dd2012c10902da03ca006c00d004a033c05b860f00960c4c121840f2c12076a012c001001a0094025860f005303fcb92400d80820094000804b04c6047407c8777005200c400640ad881e4d8401d802fa58203d420d80b8801b1a0c0c9846901f21ddc017959d084e124c26793612822138400680cd0a7209440568842806359840184029821e02bc3538028805f238454080d2804b0094017800102c500960598067004a183c02580bd021602dc12181db0076183c189840f00a203bc00480f30452162c4e380c08217183c6ee80f3021601440778035001304ec230831316b25284004410b8c1e03fe2078313006902f602580410107037c0038034804b0094000804b010642b204bc8930215009601280ff012e010411484df0f2e145c1e381152d861c7405e82d30581025e0258111012e012c05790b08223043c057803481ff019c025808b016603cc10c813b02210096033802502260104114879708d20f1cb61837513865b740d380ff25b25aa2089c04b0232044c86e8fd321f612bc09783f48233043c05fc0af0d3e02fa012c067004a012a089c0af0d3e437a057c42119c9009601280f3022613f405780b901ce2d6425782a5103e20c41d2411381e608647db811182b200d2087c0b9000e0392085c41b2731035e02580928033006406b410980320aba083c0192d29041600c837e820300646c040fb803244ca07bc0191ba903ce00c915a81db006476640eb8032) (q (ReplayFast.packedGroup 4 0x408e8007001e57c403f80f300220c9c0498067006a12ac00a802880230004af8811d00fe024c0798067006a029c059400f805a000a003c00b0022001c3078003000257c407993db012600d4955843508763594007808f0ede050c01280fa801f088c0274007801e004400580030002508c0018001001657c407980930ede041c00180352db2001c0a98421015a039a003c76f000e005609680aa800f5b64003400f8022002c0018015255610e400b860f2bde135402f8181000257c41319423112e03cc00785af267a1e7c049876f192e2f5404c882d10a6080c00c8143011d006605d84c70045003e9ed95ef2d1e0f4c9fa824b29ea5cbc39c800f022e561c16640178006002c00892ab08725a3c00a8427005e0004af894232e4a0f7c25c80170b5e4cf43cf8c6f021a5b642e4401787a605c497f824f27e90056001800b0022122400092ab206200ec21c843b06424f9caf794f527ea16bc9c782eb0c06011400a869d0f9204c2008d2a30017000c000801b0106000a003c4ab0145000e0208007001653ac00880870005002e00580118026001e04380068007000c068400b8102000c0764007800e4a8c0054007812a024c01a800b000e0026001807c800f01ac0038011002e02a40048120802f57c405080590a3a508ca788117064a) (ReplayFast.packedGroup 1 0xb0012000c0028001000e0102005c003000a0252004c003006a559c87e400380060212003c08d0035000e004801301be000c00680030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40172 : (runProg 6 (evenMask 217) (s40172,get4 s40172 0) p40172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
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
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,Z7235,(R u1 Z3 1)⟩,⟨Z1011,Z4480,(R (R Z7745 u98 98) u104 104),Z1011⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨Z2633,Z6892,Z2633,Z2633⟩⟩,⟨⟨(R u8 Z355 8),Z3617,(R Z7361 u98 98),(R u8 Z355 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z4682,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u37 Z1972 37),Z5794,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2805 u120 120),(R (R Z6967 u21 21) u85 85),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3877,(R (R Z7489 u21 21) u85 85),(R Z614 u108 108)⟩,⟨(R u91 Z1423 91),(R Z5108 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2245 44),Z6156,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z2952 57),Z7049,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z777,(R Z4254 u84 84),(R (R Z7603 u21 21) u85 85),Z777⟩,⟨(R u27 Z1559 27),Z5282,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2437,(R (R Z6432 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3193,(R Z7131 u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3376,(R Z7269 u104 104),(R (R u65 Z34 65) u66 66)⟩,⟨Z1132,Z4530,(R Z7774 u104 104),Z1132⟩,⟨(R u44 Z1832 44),Z5584,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2659 56),(R Z6909 u104 104),(R u56 Z2659 56),(R u56 Z2659 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3666,Z7400,(R u65 Z437 65)⟩,⟨Z1318,(R Z4914 u78 78),Z1318,Z1318⟩,⟨(R u121 Z2102 121),Z5851,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2861 56),Z6988,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z675,Z4092,(R Z7512 u98 98),Z675⟩,⟨Z1489,(R Z5129 u78 78),Z1489,Z1489⟩,⟨(R u101 Z2322 101),Z6218,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7073,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z810,(R Z4290 u84 84),(R (R Z7628 u21 21) u85 85),Z810⟩,⟨(R u91 Z1598 91),(R Z5333 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u44 Z2453 44),Z6484,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3209,(R Z7150 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,Z7303,(R u65 Z127 65)⟩,⟨Z1148,Z4588,(R Z7814 u104 104),Z1148⟩,⟨(R u101 Z1895 101),Z5673,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z6929,Z2700,Z2700⟩⟩,⟨⟨Z485,Z3757,(R (R Z7422 u21 21) u85 85),Z485⟩,⟨Z1357,(R Z5067 u78 78),Z1357,Z1357⟩,⟨(R (R Z2169 u98 98) u108 108),Z6056,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u56 Z2878 56),Z7007,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z691,(R Z4142 u78 78),Z7565,Z691⟩,⟨Z1510,(R Z5158 u78 78),Z1510,Z1510⟩,⟨Z2367,(R (R Z6300 u21 21) u85 85),Z2367,Z2367⟩,⟨(R Z3102 u108 108),Z7091,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z883,Z4340,Z7657,Z883⟩,⟨Z1642,(R Z5379 u84 84),Z1642,Z1642⟩,⟨(R u121 Z2529 121),(R Z6558 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3253,Z7182,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3566,Z7334,(R u8 Z261 8)⟩,⟨(R Z1200 u85 85),Z4628,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1912 37),Z5754,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u56 Z2766 56),Z6948,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3833,(R Z7453 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),(R Z5089 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2228 44),Z6098,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2936 121),Z7030,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z755,(R Z4184 u78 78),(R (R Z7584 u21 21) u85 85),Z755⟩,⟨Z1531,(R Z5184 u78 78),Z1531,Z1531⟩,⟨Z2406,Z6356,Z2406,Z2406⟩,⟨Z3155,(R Z7110 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),Z4398,Z7685,(R (R Z932 u66 66) u84 84)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5420,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2589,(R Z6624 u104 104),Z2589,Z2589⟩,⟨(R u56 Z3273 56),Z7210,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,Z7242,(R u1 Z15 1)⟩,⟨(R Z1015 u4 4),Z4492,(R Z7756 u98 98),(R Z1015 u4 4)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨Z2644,Z6897,Z2644,Z2644⟩⟩,⟨⟨(R u8 Z362 8),Z3633,(R Z7373 u104 104),(R u8 Z362 8)⟩,⟨(R (R Z1249 u84 84) u120 120),Z4690,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u101 Z1996 101),Z5805,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2811 56),(R Z6972 u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z640,Z3882,(R (R Z7495 u21 21) u85 85),Z640⟩,⟨(R u91 Z1430 91),(R Z5113 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2278 37),Z6168,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2956 57),Z7056,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4264 u84 84),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u8 Z785 8)⟩,⟨(R u27 Z1566 27),Z5296,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2441 44),(R (R Z6441 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3197,(R Z7135 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,Z7280,(R u1 Z43 1)⟩,⟨Z1136,Z4544,Z7794,Z1136⟩,⟨(R u37 Z1875 37),Z5591,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u56 Z2664 56),Z6915,(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3727,Z7407,(R u65 Z450 65)⟩,⟨Z1330,Z5021,Z1330,Z1330⟩,⟨Z2117,Z5868,Z2117,Z2117⟩,⟨(R u56 Z2865 56),(R Z6992 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z679,Z4100,(R Z7530 u98 98),Z679⟩,⟨(R Z1498 u85 85),(R Z5136 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2342,(R (R Z6244 u21 21) u85 85),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7078,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4302 u84 84),(R Z7633 u98 98),(R (R Z825 u72 72) u78 78)⟩,⟨Z1622,(R Z5339 u84 84),Z1622,Z1622⟩,⟨Z2465,Z6498,Z2465,Z2465⟩,⟨Z3232,Z7160,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3472,Z7308,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨Z1180,Z4596,Z7837,Z1180⟩,⟨(R u101 Z1899 101),Z5691,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),(R (R Z6933 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3786,Z7429,Z501⟩,⟨(R u27 Z1371 27),(R (R Z5074 u78 78) u84 84),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2207,Z6068,Z2207,Z2207⟩,⟨(R u56 Z2884 56),(R Z7012 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z726,(R Z4154 u78 78),(R (R (R Z7570 u21 21) u85 85) u104 104),Z726⟩,⟨Z1514,(R Z5164 u78 78),Z1514,Z1514⟩,⟨(R Z2378 u78 78),Z6314,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z3111 57),(R (R Z7096 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z896,Z4348,(R Z7663 u104 104),Z896⟩,⟨Z1647,(R Z5387 u84 84),Z1647,Z1647⟩,⟨Z2554,(R Z6570 u104 104),Z2554,Z2554⟩,⟨Z3260,Z7188,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3575,Z7339,(R (R Z296 u66 66) u72 72)⟩,⟨(R u8 Z1204 8),Z4648,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1939 101),Z5759,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2784,Z6954,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z557 91),Z3858,(R Z7464 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),(R Z5093 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2232 44),Z6114,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z760,Z4200,(R (R (R Z7588 u21 21) u85 85) u98 98),Z760⟩,⟨Z1539,(R Z5192 u78 78),Z1539,Z1539⟩,⟨Z2417,(R Z6372 u104 104),Z2417,Z2417⟩,⟨Z3173,Z7115,Z3173,Z3173⟩⟩,⟨⟨Z936,Z4420,(R Z7693 u98 98),Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5431,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2593 u98 98),Z6676,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3277,(R (R (R Z7217 u21 21) u85 85) u98 98),Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3315 u120 120),(R Z7253 u98 98),(R u65 Z26 65)⟩,⟨Z1108,Z4508,(R Z7764 u98 98),Z1108⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u56 Z2648 56),Z6901,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R u8 Z369 8),Z3641,Z7384,(R u8 Z369 8)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4704,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u101 Z2000 101),Z5815,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,Z6977,Z2850,Z2850⟩⟩,⟨⟨(R Z665 u78 78),(R Z4050 u78 78),(R (R Z7500 u21 21) u85 85),(R Z665 u78 78)⟩,⟨Z1457,(R Z5117 u78 78),Z1457,Z1457⟩,⟨(R u101 Z2304 101),(R (R Z6184 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),Z7062,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4276 u84 84),(R (R Z7619 u21 21) u85 85),(R u8 Z791 8)⟩,⟨(R u91 Z1584 91),(R Z5318 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2445,(R (R Z6448 u21 21) u85 85),Z2445,Z2445⟩,⟨Z3201,Z7140,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,Z7290,(R u1 Z100 1)⟩,⟨Z1140,Z4552,(R Z7806 u104 104),Z1140⟩,⟨(R u37 Z1887 37),Z5617,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2675,(R (R Z6919 u21 21) u85 85),Z2675,Z2675⟩⟩,⟨⟨Z472,Z3745,(R (R (R Z7413 u21 21) u85 85) u98 98),Z472⟩,⟨Z1347,Z5033,Z1347,Z1347⟩,⟨Z2135,Z6036,Z2135,Z2135⟩,⟨(R u56 Z2870 56),(R Z6997 u98 98),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z683,(R Z4122 u78 78),(R Z7541 u104 104),Z683⟩,⟨Z1502,(R Z5145 u78 78),Z1502,Z1502⟩,⟨Z2351,Z6252,Z2351,Z2351⟩,⟨Z3052,(R (R Z7082 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4314,(R Z7647 u98 98),(R (R Z829 u72 72) u78 78)⟩,⟨Z1630,(R Z5358 u84 84),Z1630,Z1630⟩,⟨(R (R Z2483 u104 104) u108 108),Z6528,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3239,Z7167,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3509,Z7317,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨Z1184,Z4610,Z7847,Z1184⟩,⟨(R u101 Z1904 101),Z5707,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2740 101),(R Z6938 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3813,Z7438,(R (R Z510 u66 66) u78 78)⟩,⟨(R u91 Z1379 91),(R (R Z5079 u78 78) u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2219 u108 108),Z6078,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2923 57),Z7022,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z737,(R Z4162 u78 78),(R (R Z7575 u21 21) u85 85),Z737⟩,⟨Z1519,(R Z5172 u78 78),Z1519,Z1519⟩,⟨Z2382,(R Z6319 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3136 121),(R (R Z7101 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z907,Z4362,Z7674,Z907⟩,⟨Z1651,(R Z5394 u84 84),Z1651,Z1651⟩,⟨Z2568,Z6594,Z2568,Z2568⟩,⟨Z3265,Z7196,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z326,Z3591,(R Z7343 u98 98),Z326⟩,⟨(R u56 Z1210 56),Z4662,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1958,Z5771,Z1958,Z1958⟩,⟨Z2797,Z6958,Z2797,Z2797⟩⟩,⟨⟨(R u44 Z578 44),Z3862,Z7474,(R u44 Z578 44)⟩,⟨(R u27 Z1396 27),(R Z5099 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2236 44),Z6122,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2944 121),Z7038,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z768,Z4224,(R (R (R Z7593 u21 21) u85 85) u98 98),Z768⟩,⟨Z1548,(R Z5205 u84 84),Z1548,Z1548⟩,⟨Z2429,(R (R Z6402 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3179,Z7122,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z973 91),Z4444,Z7720,(R u91 Z973 91)⟩,⟨Z1735,Z5452,Z1735,Z1735⟩,⟨Z2616,Z6884,Z2616,Z2616⟩,⟨(R u56 Z3282 56),(R (R Z7224 u21 21) u85 85),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,Z7261,(R u65 Z30 65)⟩,⟨Z1112,Z4520,(R Z7770 u104 104),Z1112⟩,⟨Z1824,Z5530,Z1824,Z1824⟩,⟨(R u56 Z2653 56),Z6905,(R u56 Z2653 56),(R u56 Z2653 56)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3647,Z7395,(R u8 (R Z379 u4 4) 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4726,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z5837,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R Z2856 u120 120),Z6981,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z670,Z4072,Z7506,Z670⟩,⟨(R Z1473 u21 21),(R Z5125 u78 78),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2313 101),(R Z6202 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),(R (R Z7069 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,(R Z4280 u84 84),(R (R Z7623 u21 21) u85 85),Z796⟩,⟨(R u91 Z1591 91),(R Z5325 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,(R Z6464 u104 104),Z2449,Z2449⟩,⟨Z3205,(R Z7146 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3441,Z7296,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1144 u85 85),Z4564,(R Z7810 u104 104),(R Z1144 u85 85)⟩,⟨(R u101 Z1891 101),Z5636,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6924 u104 104),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z481,Z3752,(R (R Z7418 u21 21) u85 85),Z481⟩,⟨Z1353,(R Z5063 u78 78),Z1353,Z1353⟩,⟨(R (R Z2165 u98 98) u108 108),Z6048,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u56 Z2874 56),(R Z7001 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z687,(R Z4130 u78 78),(R Z7545 u104 104),Z687⟩,⟨Z1506,(R Z5151 u78 78),Z1506,Z1506⟩,⟨Z2356,Z6272,Z2356,Z2356⟩,⟨Z3096,Z7086,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z859 65),Z4324,(R Z7652 u104 104),(R u65 Z859 65)⟩,⟨Z1635,(R Z5366 u84 84),Z1635,Z1635⟩,⟨(R u57 Z2490 57),(R Z6548 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,Z7176,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3536,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1196 u85 85),Z4620,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1908 37),Z5737,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2758,Z6944,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z531 27),Z3828,(R (R Z7445 u98 98) u104 104),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),(R (R Z5085 u78 78) u84 84),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2224 44),Z6090,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2932 121),Z7026,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z751,(R Z4172 u78 78),(R (R Z7579 u21 21) u85 85),Z751⟩,⟨Z1526,(R Z5178 u78 78),Z1526,Z1526⟩,⟨Z2395,Z6336,Z2395,Z2395⟩,⟨(R u121 Z3143 121),(R (R Z7105 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z916,Z4380,Z7678,Z916⟩,⟨Z1655,(R Z5405 u84 84),Z1655,Z1655⟩,⟨Z2580,(R Z6614 u104 104),Z2580,Z2580⟩,⟨(R u56 Z3269 56),(R (R Z7202 u21 21) u85 85),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3613,(R (R Z7354 u98 98) u104 104),(R Z348 u72 72)⟩,⟨(R u56 Z1214 56),Z4670,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1962 37),Z5780,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2801 u120 120),(R (R Z6962 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u68 Z602 68),Z3873,Z7482,(R u68 Z602 68)⟩,⟨(R u27 Z1401 27),(R Z5103 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2241 44),(R Z6130 u98 98),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2948 57),Z7042,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z773,Z4244,(R (R (R Z7597 u21 21) u85 85) u104 104),Z773⟩,⟨(R Z1552 u78 78),Z5233,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2433,(R (R (R Z6412 u21 21) u85 85) u98 98),Z2433,Z2433⟩,⟨Z3186,Z7126,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z982 91),Z4460,(R Z7740 u98 98),(R u91 Z982 91)⟩,⟨Z1786,Z5467,Z1786,Z1786⟩,⟨Z2626,(R (R Z6888 u21 21) u85 85),Z2626,Z2626⟩,⟨Z3293,(R Z7230 u104 104),Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3302,Z7236,(R u1 Z5 1)⟩,⟨(R Z1012 u4 4),Z4484,(R (R Z7746 u98 98) u104 104),(R Z1012 u4 4)⟩,⟨Z1801,Z5478,Z1801,Z1801⟩,⟨Z2639,(R Z6893 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z356 8),Z3619,(R Z7362 u104 104),(R u8 Z356 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z4684,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R u37 Z1973 37),Z5796,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,(R (R Z6968 u21 21) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z618,Z3879,(R (R Z7490 u21 21) u85 85),Z618⟩,⟨(R u91 Z1424 91),(R Z5109 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2247 44),Z6158,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 Z2953 57),Z7050,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4256 u84 84),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u8 Z779 8)⟩,⟨(R u27 Z1560 27),Z5283,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2438,(R (R Z6434 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3194,(R Z7132 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R Z7270 u104 104),(R u1 Z40 1)⟩,⟨Z1133,Z4532,(R Z7775 u104 104),Z1133⟩,⟨(R u44 Z1835 44),Z5586,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2660 56),Z6911,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3670,(R Z7401 u98 98),(R u65 Z441 65)⟩,⟨Z1319,Z5013,Z1319,Z1319⟩,⟨(R u121 Z2106 121),Z5854,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2862 56),Z6989,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z676,Z4094,(R (R Z7523 u98 98) u104 104),Z676⟩,⟨(R Z1494 u85 85),(R Z5131 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2329,Z6226,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7074 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z813,(R Z4292 u84 84),(R (R Z7629 u21 21) u85 85),Z813⟩,⟨Z1606,(R Z5334 u84 84),Z1606,Z1606⟩,⟨(R u44 Z2454 44),Z6488,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3210,(R Z7151 u104 104),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,Z7304,(R u65 Z129 65)⟩,⟨Z1158,Z4592,(R Z7815 u104 104),Z1158⟩,⟨(R u101 Z1896 101),Z5674,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),Z6930,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z488,Z3776,(R Z7424 u98 98),Z488⟩,⟨Z1358,(R Z5070 u78 78),Z1358,Z1358⟩,⟨Z2170,Z6060,Z2170,Z2170⟩,⟨(R u56 Z2879 56),Z7008,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z692,(R Z4144 u78 78),(R (R Z7567 u21 21) u85 85),Z692⟩,⟨Z1511,(R Z5159 u78 78),Z1511,Z1511⟩,⟨Z2369,Z6304,Z2369,Z2369⟩,⟨(R Z3103 u108 108),Z7092,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z888,Z4342,Z7658,Z888⟩,⟨Z1643,(R Z5382 u84 84),Z1643,Z1643⟩,⟨Z2537,(R Z6560 u98 98),Z2537,Z2537⟩,⟨Z3257,Z7185,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z272,Z3568,(R Z7335 u104 104),Z272⟩,⟨Z1201,Z4638,Z1201,Z1201⟩,⟨(R u37 Z1913 37),Z5755,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u56 Z2768 56),(R Z6949 u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3835,Z7460,(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),(R Z5090 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2229 44),Z6100,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2937 121),Z7031,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z757,(R Z4188 u78 78),(R (R Z7585 u21 21) u85 85),Z757⟩,⟨Z1533,(R Z5185 u78 78),Z1533,Z1533⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,⟨Z3158,Z7112,Z3158,Z3158⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),Z4404,(R Z7688 u98 98),(R (R Z933 u66 66) u84 84)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5424,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2590 u98 98),Z6654,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3274,Z7212,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3311 u120 120),Z7244,(R u1 Z18 1)⟩,⟨Z1095,Z4496,(R Z7758 u98 98),Z1095⟩,⟨Z1815,Z5487,Z1815,Z1815⟩,⟨Z2645,Z6898,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z363 8),Z3635,(R Z7374 u104 104),(R u8 Z363 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4692,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u101 Z1997 101),Z5808,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2813 56),Z6973,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z643,Z3883,(R (R Z7497 u21 21) u85 85),Z643⟩,⟨(R Z1446 u84 84),(R Z5114 u78 78),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u37 Z2285 37),Z6176,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2973 121),Z7057,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4268 u84 84),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u8 Z786 8)⟩,⟨(R u27 Z1571 27),Z5305,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2442 44),(R (R Z6442 u21 21) u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3198,(R Z7136 u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,Z7281,(R u1 Z44 1)⟩,⟨Z1137,Z4546,(R Z7803 u104 104),Z1137⟩,⟨(R u37 Z1876 37),Z5601,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u56 Z2665 56),Z6916,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z455,Z3729,Z7408,Z455⟩,⟨Z1331,Z5022,Z1331,Z1331⟩,⟨(R u44 Z2128 44),Z5872,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 Z2867 56),(R (R Z6993 u98 98) u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z680,Z4112,(R Z7531 u104 104),Z680⟩,⟨(R Z1499 u85 85),(R Z5137 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7079,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4304 u84 84),(R Z7643 u98 98),(R Z826 u78 78)⟩,⟨Z1626,(R Z5350 u84 84),Z1626,Z1626⟩,⟨Z2471,Z6510,Z2471,Z2471⟩,⟨Z3233,Z7162,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3491,(R Z7310 u98 98),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1181,Z4598,Z7839,Z1181⟩,⟨(R u101 Z1901 101),Z5695,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),Z6934,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3787,Z7430,(R (R Z506 u66 66) u78 78)⟩,⟨(R u27 Z1374 27),(R (R Z5076 u78 78) u84 84),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2211,(R Z6070 u104 104),Z2211,Z2211⟩,⟨(R u56 Z2885 56),(R Z7013 u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z728,(R Z4156 u78 78),(R (R Z7572 u21 21) u85 85),Z728⟩,⟨Z1516,(R Z5165 u78 78),Z1516,Z1516⟩,⟨(R Z2379 u78 78),Z6316,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u57 Z3112 57),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z898,Z4352,(R Z7664 u104 104),Z898⟩,⟨Z1648,(R Z5388 u84 84),Z1648,Z1648⟩,⟨Z2557,(R Z6572 u104 104),Z2557,Z2557⟩,⟨Z3262,(R (R Z7189 u21 21) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z300,Z3577,Z7340,Z300⟩,⟨(R u56 Z1205 56),Z4650,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1940 101),Z5761,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2786,Z6955,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z558 91),Z3859,(R Z7465 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),(R Z5095 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2233 44),Z6116,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2941 121),Z7035,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z761,Z4206,(R (R (R (R Z7589 u21 21) u85 85) u98 98) u104 104),Z761⟩,⟨Z1541,(R Z5194 u84 84),Z1541,Z1541⟩,⟨Z2418,Z6378,Z2418,Z2418⟩,⟨Z3174,Z7116,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z941 27),Z4428,(R Z7696 u98 98),(R u27 Z941 27)⟩,⟨Z1726,Z5432,Z1726,Z1726⟩,⟨Z2594,Z6682,Z2594,Z2594⟩,⟨(R u56 Z3278 56),(R (R (R Z7219 u21 21) u85 85) u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3316 u120 120),(R Z7255 u98 98),(R u65 Z27 65)⟩,⟨Z1109,Z4512,(R Z7765 u98 98),Z1109⟩,⟨(R u44 Z1820 44),Z5496,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z373 8),Z3642,Z7385,(R u8 Z373 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4708,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2009 u104 104),Z5816,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2853 u120 120),Z6978,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4052 u78 78),(R Z7502 u98 98),(R Z666 u78 78)⟩,⟨(R Z1468 u21 21),(R Z5118 u78 78),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u101 Z2307 101),Z6186,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7064,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4277 u84 84),(R (R Z7620 u21 21) u85 85),(R u8 Z792 8)⟩,⟨(R u91 Z1585 91),(R Z5320 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2446 44),(R Z6454 u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3202,Z7141,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,Z7291,(R u1 Z101 1)⟩,⟨Z1141,Z4555,(R Z7807 u104 104),Z1141⟩,⟨(R u37 Z1888 37),Z5618,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2676,Z6920,Z2676,Z2676⟩⟩,⟨⟨Z475,Z3746,(R (R Z7414 u21 21) u85 85),Z475⟩,⟨Z1350,Z5039,Z1350,Z1350⟩,⟨Z2150,Z6038,Z2150,Z2150⟩,⟨(R u56 Z2871 56),(R Z6998 u98 98),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z684,(R Z4124 u78 78),(R Z7542 u104 104),Z684⟩,⟨Z1503,(R Z5146 u78 78),Z1503,Z1503⟩,⟨Z2353,(R Z6256 u98 98),Z2353,Z2353⟩,⟨(R u44 Z3069 44),Z7083,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z830,Z4318,(R Z7648 u98 98),Z830⟩,⟨Z1631,(R Z5360 u84 84),Z1631,Z1631⟩,⟨(R Z2485 u104 104),(R Z6534 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3240,Z7169,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3510,(R (R Z7320 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,Z4612,Z7849,Z1193⟩,⟨Z1905,Z5723,Z1905,Z1905⟩,⟨Z2753,Z6940,Z2753,Z2753⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3816,Z7440,(R (R Z511 u66 66) u78 78)⟩,⟨(R u91 Z1380 91),(R (R Z5081 u78 78) u84 84),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2220 u108 108),Z6080,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2929 57),Z7023,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z739,(R Z4164 u78 78),(R (R Z7576 u21 21) u85 85),Z739⟩,⟨Z1520,(R Z5175 u78 78),Z1520,Z1520⟩,⟨Z2388,(R Z6320 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3137 121),(R (R Z7102 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z908,Z4364,Z7675,Z908⟩,⟨Z1652,(R Z5400 u84 84),Z1652,Z1652⟩,⟨Z2571,(R Z6606 u104 104),Z2571,Z2571⟩,⟨(R u56 Z3266 56),Z7198,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨Z345,Z3593,Z7347,Z345⟩,⟨(R u56 (R u8 Z1211 8) 56),Z4664,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R u37 Z1959 37),Z5772,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2798,(R (R Z6959 u21 21) u85 85),Z2798,Z2798⟩⟩,⟨⟨(R Z586 u4 4),Z3864,Z7475,(R Z586 u4 4)⟩,⟨(R u27 Z1397 27),(R Z5100 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2237 44),Z6124,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2945 121),Z7039,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z770,Z4226,(R (R (R Z7594 u21 21) u85 85) u98 98),Z770⟩,⟨(R Z1549 u78 78),Z5214,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2430,(R (R Z6404 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3180,Z7123,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z977 91),Z4446,Z7721,(R u91 Z977 91)⟩,⟨Z1736,Z5457,Z1736,Z1736⟩,⟨Z2618,Z6885,Z2618,Z2618⟩,⟨Z3283,(R (R Z7225 u21 21) u85 85),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R Z7266 u104 104),(R u65 Z31 65)⟩,⟨Z1113,Z4524,(R Z7771 u104 104),Z1113⟩,⟨(R u44 Z1826 44),Z5535,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2654 56),Z6906,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z406,Z3661,Z7396,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4728,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z5841,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2857 u120 120),(R Z6982 u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z672,Z4078,Z7507,Z672⟩,⟨Z1476,(R Z5126 u78 78),Z1476,Z1476⟩,⟨(R u101 Z2316 101),(R Z6204 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),Z7070,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4284 u84 84),(R (R Z7624 u21 21) u85 85),(R u8 Z797 8)⟩,⟨(R u91 Z1592 91),(R Z5328 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2450,Z6470,Z2450,Z2450⟩,⟨Z3206,(R Z7147 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3443,(R Z7297 u98 98),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1145 u85 85),Z4578,(R Z7811 u104 104),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),Z5641,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2696 u84 84) u120 120),Z6926,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨Z482,Z3753,(R (R Z7419 u21 21) u85 85),Z482⟩,⟨Z1354,(R Z5064 u78 78),Z1354,Z1354⟩,⟨(R Z2166 u108 108),(R (R Z6050 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u56 Z2875 56),Z7003,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z688,(R Z4132 u78 78),Z7554,Z688⟩,⟨Z1507,(R Z5154 u78 78),Z1507,Z1507⟩,⟨Z2358,Z6286,Z2358,Z2358⟩,⟨(R Z3099 u108 108),(R Z7087 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4330,Z7654,(R u65 Z866 65)⟩,⟨Z1636,(R Z5373 u84 84),Z1636,Z1636⟩,⟨(R u121 Z2516 121),(R Z6552 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,Z7177,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3539,(R (R Z7329 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),Z4621,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1909 37),Z5750,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2760,Z6945,Z2760,Z2760⟩⟩,⟨⟨(R u91 Z541 91),Z3829,(R Z7447 u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),(R (R Z5086 u78 78) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2225 44),Z6092,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2933 121),Z7027,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z752,(R Z4178 u78 78),(R (R (R Z7580 u21 21) u85 85) u104 104),Z752⟩,⟨Z1527,(R Z5180 u78 78),Z1527,Z1527⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨(R u121 Z3144 121),(R (R Z7106 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z918,Z4388,Z7680,Z918⟩,⟨Z1656,(R Z5409 u84 84),Z1656,Z1656⟩,⟨Z2582,(R Z6618 u104 104),Z2582,Z2582⟩,⟨Z3270,Z7203,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3614,(R Z7356 u98 98),(R Z349 u72 72)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z4672,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u37 Z1969 37),Z5789,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2802 u120 120),(R (R (R Z6963 u21 21) u85 85) u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z603,Z3874,Z7483,Z603⟩,⟨(R u27 Z1402 27),(R Z5105 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2242 44),Z6136,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2949 57),(R Z7043 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z774,Z4248,(R (R Z7599 u21 21) u85 85),Z774⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨Z2434,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2434,Z2434⟩,⟨Z3187,Z7127,Z3187,Z3187⟩⟩,⟨⟨(R Z985 u84 84),Z4464,(R (R Z7742 u98 98) u104 104),(R Z985 u84 84)⟩,⟨Z1787,Z5470,Z1787,Z1787⟩,⟨Z2627,Z6889,Z2627,Z2627⟩,⟨Z3294,Z7232,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3303,Z7237,(R u1 Z9 1)⟩,⟨(R Z1013 u4 4),Z4488,(R (R Z7747 u98 98) u104 104),(R Z1013 u4 4)⟩,⟨Z1811,Z5479,Z1811,Z1811⟩,⟨Z2641,Z6895,Z2641,Z2641⟩⟩,⟨⟨(R u8 Z357 8),Z3620,(R Z7371 u104 104),(R u8 Z357 8)⟩,⟨Z1229,Z4686,Z1229,Z1229⟩,⟨(R u37 Z1974 37),Z5799,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2807 56),(R (R Z6969 u21 21) u85 85),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z621,Z3880,(R (R (R Z7491 u21 21) u85 85) u98 98),Z621⟩,⟨(R u91 Z1426 91),(R Z5110 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2249 44),Z6160,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u57 Z2954 57),Z7053,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z783,(R Z4258 u84 84),(R (R (R Z7607 u21 21) u85 85) u104 104),Z783⟩,⟨(R u27 Z1564 27),Z5286,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2439,(R (R Z6438 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3195,(R Z7133 u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z7271 u104 104),(R u1 Z41 1)⟩,⟨Z1134,Z4536,Z7789,Z1134⟩,⟨(R u68 Z1854 68),Z5587,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,Z6913,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z443 65),Z3725,(R Z7403 u104 104),(R u65 Z443 65)⟩,⟨Z1324,Z5014,Z1324,Z1324⟩,⟨(R u121 Z2109 121),Z5860,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2863 56),Z6990,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z677,Z4096,(R Z7525 u98 98),Z677⟩,⟨(R Z1495 u85 85),(R Z5132 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2339,Z6234,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7076,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z822,(R Z4294 u84 84),(R (R Z7630 u21 21) u85 85),Z822⟩,⟨Z1620,(R Z5337 u84 84),Z1620,Z1620⟩,⟨Z2455,Z6490,Z2455,Z2455⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z7306,(R u65 Z130 65)⟩,⟨(R Z1170 u21 21),Z4593,(R Z7817 u104 104),(R Z1170 u21 21)⟩,⟨(R u101 Z1897 101),Z5677,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2708 37),Z6931,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z489,Z3780,(R Z7426 u104 104),Z489⟩,⟨(R u27 Z1363 27),(R Z5072 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2172 44),(R Z6062 u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u56 Z2881 56),(R Z7010 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z695,(R Z4146 u78 78),(R (R (R Z7568 u21 21) u85 85) u98 98),Z695⟩,⟨Z1512,(R Z5162 u78 78),Z1512,Z1512⟩,⟨Z2376,Z6306,Z2376,Z2376⟩,⟨Z3105,Z7094,Z3105,Z3105⟩⟩,⟨⟨Z892,Z4344,(R Z7661 u104 104),Z892⟩,⟨Z1644,(R Z5383 u84 84),Z1644,Z1644⟩,⟨Z2541,(R Z6562 u98 98),Z2541,Z2541⟩,⟨Z3258,Z7186,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z3570,Z7337,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1202,Z4640,Z1202,Z1202⟩,⟨(R u37 Z1914 37),Z5756,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2771,(R Z6951 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z554 91),Z3837,(R Z7462 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),(R Z5091 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2230 44),Z6110,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2938 121),Z7032,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z758,(R Z4192 u84 84),(R (R Z7586 u21 21) u85 85),Z758⟩,⟨Z1535,(R Z5190 u78 78),Z1535,Z1535⟩,⟨Z2414,(R Z6362 u98 98),Z2414,Z2414⟩,⟨Z3167,Z7113,Z3167,Z3167⟩⟩,⟨⟨(R Z934 u66 66),Z4412,(R Z7691 u98 98),(R Z934 u66 66)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5428,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2591 u98 98),Z6666,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R u56 Z3275 56),(R (R Z7215 u21 21) u85 85),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3312 u120 120),(R (R Z7249 u98 98) u104 104),(R u65 Z24 65)⟩,⟨Z1106,Z4504,(R Z7760 u98 98),Z1106⟩,⟨Z1817,Z5489,Z1817,Z1817⟩,⟨Z2646,Z6899,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z367 8),Z3637,(R Z7375 u104 104),(R u8 Z367 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4698,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u101 Z1998 101),Z5809,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2815 56),(R Z6974 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z656,Z3884,(R (R Z7498 u21 21) u85 85),Z656⟩,⟨Z1447,(R Z5115 u78 78),Z1447,Z1447⟩,⟨(R u37 Z2287 37),Z6178,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2974 121),(R Z7058 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z787,(R Z4272 u84 84),(R (R (R Z7611 u21 21) u85 85) u104 104),Z787⟩,⟨(R u27 Z1572 27),Z5310,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2443,(R (R Z6444 u21 21) u85 85),Z2443,Z2443⟩,⟨Z3199,(R Z7137 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,Z7282,(R u1 Z45 1)⟩,⟨Z1138,Z4548,(R Z7804 u104 104),Z1138⟩,⟨(R u37 Z1880 37),Z5615,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2666 56),Z6917,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z459,Z3742,(R (R Z7411 u21 21) u85 85),Z459⟩,⟨Z1344,Z5026,Z1344,Z1344⟩,⟨(R u44 Z2130 44),Z6030,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u56 Z2868 56),(R Z6995 u98 98),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z681,Z4116,Z7533,Z681⟩,⟨Z1500,(R Z5139 u78 78),Z1500,Z1500⟩,⟨Z2348,Z6248,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7080,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4308 u84 84),(R (R Z7644 u98 98) u104 104),(R (R Z827 u72 72) u78 78)⟩,⟨Z1627,(R Z5354 u84 84),Z1627,Z1627⟩,⟨Z2477,Z6512,Z2477,Z2477⟩,⟨Z3234,Z7164,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3495,(R Z7312 u104 104),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨Z1182,Z4600,Z7840,Z1182⟩,⟨(R u101 Z1902 101),Z5700,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2734 101),Z6935,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3792,Z7431,(R (R Z507 u66 66) u78 78)⟩,⟨(R u27 Z1377 27),(R (R Z5077 u78 78) u84 84),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2214,(R Z6071 u104 104),Z2214,Z2214⟩,⟨(R u57 Z2915 57),(R Z7014 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z733,(R Z4158 u78 78),(R (R Z7573 u21 21) u85 85),Z733⟩,⟨Z1517,(R Z5169 u78 78),Z1517,Z1517⟩,⟨(R Z2380 u78 78),(R Z6317 u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u57 Z3118 57),(R (R Z7098 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z901,Z4358,(R Z7665 u104 104),Z901⟩,⟨Z1649,(R Z5389 u84 84),Z1649,Z1649⟩,⟨Z2560,Z6578,Z2560,Z2560⟩,⟨Z3263,Z7191,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3579,Z7341,(R u8 Z305 8)⟩,⟨(R u8 Z1207 8),Z4652,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1941 101),Z5765,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2788,Z6956,Z2788,Z2788⟩⟩,⟨⟨Z560,Z3860,(R Z7466 u104 104),Z560⟩,⟨Z1394,(R Z5096 u78 78),Z1394,Z1394⟩,⟨(R u44 Z2234 44),(R (R Z6118 u21 21) u85 85),(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z2942 121),Z7036,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z764,Z4210,(R (R (R Z7591 u21 21) u85 85) u98 98),Z764⟩,⟨Z1544,(R Z5199 u84 84),Z1544,Z1544⟩,⟨Z2421,Z6382,Z2421,Z2421⟩,⟨Z3176,(R Z7118 u98 98),Z3176,Z3176⟩⟩,⟨⟨(R u27 Z945 27),Z4436,Z7701,(R u27 Z945 27)⟩,⟨Z1733,Z5443,Z1733,Z1733⟩,⟨Z2600,Z6696,Z2600,Z2600⟩,⟨(R u56 Z3279 56),(R (R Z7221 u21 21) u85 85),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,(R Z7256 u98 98),(R u65 Z28 65)⟩,⟨Z1110,Z4514,(R Z7767 u98 98),Z1110⟩,⟨Z1821,Z5507,Z1821,Z1821⟩,⟨Z2651,Z6903,Z2651,Z2651⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3644,Z7389,(R u8 (R Z374 u4 4) 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4722,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u56 (R u8 Z2027 8) 56),Z5820,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R Z2854 u120 120),Z6979,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z668 u78 78),Z4054,Z7503,(R Z668 u78 78)⟩,⟨(R Z1469 u21 21),(R Z5120 u78 78),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2310 101),Z6188,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7065,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4278 u84 84),(R (R Z7621 u21 21) u85 85),(R u8 Z794 8)⟩,⟨(R u91 Z1586 91),(R Z5322 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2447 44),(R Z6456 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3203,Z7142,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3420,(R (R Z7294 u21 21) u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1142 u85 85),Z4556,(R Z7808 u104 104),(R Z1142 u85 85)⟩,⟨(R u101 Z1889 101),Z5619,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2681,Z6921,Z2681,Z2681⟩⟩,⟨⟨Z478,Z3749,(R (R (R Z7415 u21 21) u85 85) u104 104),Z478⟩,⟨Z1351,(R (R Z5057 u78 78) u84 84),Z1351,Z1351⟩,⟨Z2162,Z6040,Z2162,Z2162⟩,⟨(R u56 Z2872 56),(R Z6999 u98 98),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z685,(R (R Z4126 u78 78) u84 84),(R Z7543 u104 104),Z685⟩,⟨Z1504,(R Z5148 u78 78),Z1504,Z1504⟩,⟨Z2354,(R Z6262 u104 104),Z2354,Z2354⟩,⟨Z3074,Z7084,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z833 1),Z4320,(R Z7649 u98 98),(R u1 Z833 1)⟩,⟨Z1632,(R Z5361 u84 84),Z1632,Z1632⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6538 u98 98) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3241,Z7173,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3512,(R (R Z7321 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,Z4614,Z1194,Z1194⟩,⟨(R u37 Z1906 37),Z5735,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u56 Z2754 56),Z6942,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z512,Z3823,Z7441,Z512⟩,⟨(R u91 Z1381 91),(R (R Z5082 u78 78) u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2221 u108 108),Z6084,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2930 121),Z7024,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z745,(R Z4166 u78 78),(R (R Z7577 u21 21) u85 85),Z745⟩,⟨Z1521,(R Z5176 u78 78),Z1521,Z1521⟩,⟨Z2389,Z6326,Z2389,Z2389⟩,⟨(R u121 Z3138 121),(R (R Z7103 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z909,Z4368,Z7676,Z909⟩,⟨Z1653,(R Z5401 u84 84),Z1653,Z1653⟩,⟨Z2574,(R Z6608 u104 104),Z2574,Z2574⟩,⟨Z3267,Z7199,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z346,Z3596,Z7349,Z346⟩,⟨Z1212,Z4666,Z1212,Z1212⟩,⟨(R u37 Z1960 37),Z5774,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2799,(R (R Z6960 u21 21) u85 85),Z2799,Z2799⟩⟩,⟨⟨(R u68 Z593 68),Z3866,Z7476,(R u68 Z593 68)⟩,⟨(R u27 Z1398 27),(R Z5101 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2239 44),Z6126,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2946,(R (R Z7040 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z771,Z4228,(R (R (R Z7595 u21 21) u85 85) u98 98),Z771⟩,⟨(R Z1550 u78 78),Z5215,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2431,(R (R Z6406 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3181,Z7124,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z979 91),Z4448,(R (R Z7733 u98 98) u104 104),(R u91 Z979 91)⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨Z2621,Z6886,Z2621,Z2621⟩,⟨(R u56 Z3284 56),(R Z7228 u98 98),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R Z7267 u104 104),(R u65 Z32 65)⟩,⟨Z1114,Z4526,(R Z7772 u104 104),Z1114⟩,⟨(R u44 Z1829 44),Z5556,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2656,(R Z6907 u98 98),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z411 1),Z3663,(R (R Z7398 u21 21) u85 85),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4730,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z5845,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,Z6983,Z2858,Z2858⟩⟩,⟨⟨Z673,Z4080,Z7509,Z673⟩,⟨Z1477,(R Z5127 u78 78),Z1477,Z1477⟩,⟨(R u101 Z2317 101),Z6210,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),Z7071,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z800,(R Z4286 u84 84),(R (R Z7625 u21 21) u85 85),Z800⟩,⟨(R u91 Z1596 91),(R Z5329 u84 84),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2451,Z6474,Z2451,Z2451⟩,⟨Z3207,(R Z7148 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3445,(R Z7299 u104 104),(R u65 Z125 65)⟩,⟨(R Z1146 u85 85),Z4580,(R Z7812 u104 104),(R Z1146 u85 85)⟩,⟨(R u101 Z1893 101),Z5656,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2698 u84 84) u120 120),Z6927,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨Z483,Z3754,(R (R Z7420 u21 21) u85 85),Z483⟩,⟨Z1355,(R Z5065 u78 78),Z1355,Z1355⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6052 u21 21) u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u56 Z2876 56),Z7005,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z689,(R Z4136 u78 78),Z7558,Z689⟩,⟨Z1508,(R Z5155 u78 78),Z1508,Z1508⟩,⟨Z2361,Z6296,Z2361,Z2361⟩,⟨Z3100,Z7089,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z872 65),Z4334,Z7655,(R u65 Z872 65)⟩,⟨Z1640,(R Z5376 u84 84),Z1640,Z1640⟩,⟨(R u121 Z2523 121),(R Z6554 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3251,(R Z7178 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3543,(R (R Z7330 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),Z4624,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1910 37),Z5751,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2762,(R (R Z6946 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R Z7449 u98 98),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),(R (R Z5087 u78 78) u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2226 44),Z6094,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2934 121),Z7028,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z753,(R Z4180 u78 78),(R (R Z7582 u21 21) u85 85),Z753⟩,⟨Z1528,(R Z5181 u78 78),Z1528,Z1528⟩,⟨Z2403,(R (R Z6350 u21 21) u85 85),Z2403,Z2403⟩,⟨(R u121 Z3149 121),(R Z7108 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z927,Z4392,Z7682,Z927⟩,⟨Z1657,(R Z5410 u84 84),Z1657,Z1657⟩,⟨Z2585,(R Z6620 u104 104),Z2585,Z2585⟩,⟨Z3271,(R Z7205 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3615,(R Z7358 u98 98),(R Z350 u72 72)⟩,⟨(R u8 Z1218 8),Z4674,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z1970 37),Z5790,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2803 u120 120),(R (R Z6965 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u68 Z605 68),Z3875,Z7486,(R u68 Z605 68)⟩,⟨(R u27 Z1403 27),(R Z5106 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2243 44),(R Z6138 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z2950 57),(R Z7045 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z775,Z4250,(R (R Z7600 u21 21) u85 85),Z775⟩,⟨(R u27 Z1554 27),Z5278,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2435,Z2435⟩,⟨Z3188,(R Z7128 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z1002,Z4468,(R (R Z7743 u98 98) u104 104),Z1002⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨Z2630,Z6890,Z2630,Z2630⟩,⟨Z3296,Z7233,Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R Z7238 u98 98),(R u1 Z10 1)⟩,⟨(R Z1014 u4 4),Z4490,(R Z7755 u98 98),(R Z1014 u4 4)⟩,⟨Z1813,Z5480,Z1813,Z1813⟩,⟨Z2642,Z6896,Z2642,Z2642⟩⟩,⟨⟨(R u8 Z361 8),Z3632,(R Z7372 u104 104),(R u8 Z361 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4688,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u101 Z1995 101),Z5800,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2808 56),(R (R Z6970 u21 21) u85 85),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z634,Z3881,(R (R (R Z7493 u21 21) u85 85) u104 104),Z634⟩,⟨(R u91 Z1427 91),(R Z5112 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2276,Z6162,Z2276,Z2276⟩,⟨(R u57 Z2955 57),Z7054,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z784,(R Z4260 u84 84),(R (R (R Z7608 u21 21) u85 85) u104 104),Z784⟩,⟨(R u27 Z1565 27),Z5292,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2440 44),(R (R Z6440 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3196,(R Z7134 u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3382,Z7279,(R u1 Z42 1)⟩,⟨Z1135,Z4542,Z7793,Z1135⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5588,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2663,Z6914,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z447 65),Z3726,Z7405,(R u65 Z447 65)⟩,⟨Z1329,Z5018,Z1329,Z1329⟩,⟨Z2112,Z5866,Z2112,Z2112⟩,⟨(R u56 Z2864 56),Z6991,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z678,Z4098,(R Z7528 u98 98),Z678⟩,⟨Z1496,(R Z5135 u78 78),Z1496,Z1496⟩,⟨Z2341,Z6236,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7077,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4296 u84 84),(R (R Z7632 u21 21) u85 85),(R (R Z824 u72 72) u78 78)⟩,⟨Z1621,(R Z5338 u84 84),Z1621,Z1621⟩,⟨Z2464,(R Z6496 u98 98),Z2464,Z2464⟩,⟨Z3219,Z7159,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3463,(R (R Z7307 u21 21) u85 85),(R u68 Z176 68)⟩,⟨Z1173,Z4594,Z7836,Z1173⟩,⟨(R u101 Z1898 101),Z5678,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2722 u21 21),Z6932,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z495,Z3784,Z7428,Z495⟩,⟨(R u27 Z1364 27),(R (R Z5073 u78 78) u84 84),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2175 44),(R Z6064 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u56 Z2882 56),(R Z7011 u104 104),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z724,(R Z4148 u78 78),(R (R Z7569 u21 21) u85 85),Z724⟩,⟨Z1513,(R Z5163 u78 78),Z1513,Z1513⟩,⟨(R Z2377 u78 78),Z6308,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3106 57),(R (R Z7095 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z894,Z4346,(R Z7662 u104 104),Z894⟩,⟨Z1646,(R Z5385 u84 84),Z1646,Z1646⟩,⟨Z2553,(R Z6564 u98 98),Z2553,Z2553⟩,⟨Z3259,Z7187,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z3572,Z7338,(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1203,Z4644,Z1203,Z1203⟩,⟨(R u37 Z1915 37),Z5758,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2778,Z6953,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z555 91),Z3854,(R Z7463 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1391 91),(R Z5092 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2231 44),Z6112,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2939 121),Z7033,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z759,Z4196,(R (R Z7587 u21 21) u85 85),Z759⟩,⟨Z1537,(R Z5191 u78 78),Z1537,Z1537⟩,⟨Z2415,(R Z6370 u104 104),Z2415,Z2415⟩,⟨Z3172,Z7114,Z3172,Z3172⟩⟩,⟨⟨(R (R Z935 u66 66) u84 84),Z4416,(R Z7692 u98 98),(R (R Z935 u66 66) u84 84)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5429,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2592 u98 98),Z6668,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3276,(R (R Z7216 u21 21) u85 85),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3314 u120 120),(R Z7251 u98 98),(R u65 Z25 65)⟩,⟨Z1107,Z4506,(R Z7762 u98 98),Z1107⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2647,Z6900,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z368 8),Z3639,(R Z7376 u104 104),(R u8 Z368 8)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4700,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u101 Z1999 101),Z5814,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2845,Z6976,Z2845,Z2845⟩⟩,⟨⟨Z660,Z3886,(R (R Z7499 u21 21) u85 85),Z660⟩,⟨Z1450,(R Z5116 u78 78),Z1450,Z1450⟩,⟨(R u37 Z2291 37),(R (R Z6182 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),(R Z7060 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z788 8),(R Z4274 u84 84),(R (R Z7618 u21 21) u85 85),(R u8 Z788 8)⟩,⟨(R u91 Z1580 91),Z5312,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2444,(R (R Z6446 u21 21) u85 85),Z2444,Z2444⟩,⟨Z3200,Z7139,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7286,Z88⟩,⟨Z1139,Z4550,(R Z7805 u104 104),Z1139⟩,⟨(R u37 Z1885 37),Z5616,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2667,Z6918,Z2667,Z2667⟩⟩,⟨⟨Z471,Z3743,(R (R Z7412 u21 21) u85 85),Z471⟩,⟨Z1345,Z5029,Z1345,Z1345⟩,⟨(R u44 Z2132 44),Z6032,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u56 Z2869 56),(R Z6996 u98 98),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z682,Z4120,(R Z7540 u104 104),Z682⟩,⟨Z1501,(R Z5141 u78 78),Z1501,Z1501⟩,⟨Z2350,Z6250,Z2350,Z2350⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7081,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4312 u84 84),(R Z7646 u98 98),(R Z828 u72 72)⟩,⟨Z1628,(R Z5356 u84 84),Z1628,Z1628⟩,⟨(R (R Z2482 u104 104) u108 108),Z6526,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3236,Z7165,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3508,Z7315,(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨Z1183,Z4604,Z7846,Z1183⟩,⟨(R u101 Z1903 101),Z5705,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2738 101),(R Z6936 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z509 u66 66),Z3809,Z7432,(R Z509 u66 66)⟩,⟨(R u91 Z1378 91),(R (R Z5078 u78 78) u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2217 u108 108),(R Z6072 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2916 57),(R Z7015 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z735,(R Z4160 u78 78),(R (R Z7574 u21 21) u85 85),Z735⟩,⟨Z1518,(R Z5171 u78 78),Z1518,Z1518⟩,⟨(R Z2381 u78 78),(R Z6318 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3132 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z906,Z4360,Z7673,Z906⟩,⟨Z1650,(R Z5390 u84 84),Z1650,Z1650⟩,⟨Z2563,Z6586,Z2563,Z2563⟩,⟨Z3264,(R Z7194 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3589,Z7342,(R u8 Z308 8)⟩,⟨(R u56 Z1208 56),Z4656,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5768,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2796,Z6957,Z2796,Z2796⟩⟩,⟨⟨Z565,Z3861,(R Z7467 u104 104),Z565⟩,⟨(R u27 Z1395 27),(R Z5097 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2235 44),(R (R Z6120 u21 21) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2943 121),Z7037,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z765,Z4220,(R (R (R Z7592 u21 21) u85 85) u98 98),Z765⟩,⟨(R Z1547 u78 78),(R Z5201 u84 84),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2427,Z6394,Z2427,Z2427⟩,⟨Z3178,Z7119,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z954 27),Z4440,Z7719,(R u27 Z954 27)⟩,⟨Z1734,Z5445,Z1734,Z1734⟩,⟨Z2606,Z6708,Z2606,Z2606⟩,⟨(R u56 Z3281 56),(R (R Z7223 u21 21) u85 85),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3327,(R Z7257 u104 104),(R u65 Z29 65)⟩,⟨Z1111,Z4516,(R Z7768 u98 98),Z1111⟩,⟨(R u44 Z1823 44),Z5508,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2652 56),(R (R Z6904 u21 21) u85 85),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3645,Z7392,(R u8 (R Z378 u4 4) 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4724,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z5821,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R Z2855 u120 120),Z6980,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4060 u84 84),(R Z7504 u104 104),(R Z669 u78 78)⟩,⟨Z1470,(R Z5124 u78 78),Z1470,Z1470⟩,⟨(R u101 Z2311 101),Z6198,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7068,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4279 u84 84),(R (R Z7622 u21 21) u85 85),(R u8 Z795 8)⟩,⟨(R u91 Z1590 91),(R Z5324 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2448 44),(R Z6462 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3204,Z7144,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3432,Z7295,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1143 u85 85),Z4562,(R Z7809 u104 104),(R Z1143 u85 85)⟩,⟨(R u101 Z1890 101),Z5632,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2687,(R Z6922 u98 98),Z2687,Z2687⟩⟩,⟨⟨Z480,Z3750,(R (R Z7417 u21 21) u85 85),Z480⟩,⟨Z1352,(R Z5059 u78 78),Z1352,Z1352⟩,⟨(R (R Z2164 u98 98) u108 108),Z6044,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2873 56),(R Z7000 u98 98),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z686,(R (R Z4128 u78 78) u84 84),(R Z7544 u104 104),Z686⟩,⟨Z1505,(R Z5150 u78 78),Z1505,Z1505⟩,⟨Z2355,(R Z6264 u104 104),Z2355,Z2355⟩,⟨Z3089,(R Z7085 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z840 1),Z4322,(R Z7650 u98 98),(R u1 Z840 1)⟩,⟨Z1634,(R Z5364 u84 84),Z1634,Z1634⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6540 u98 98) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3245,(R (R Z7175 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3515,(R (R (R Z7322 u21 21) u85 85) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1195 u85 85),Z4616,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1907 37),Z5736,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u56 Z2755 56),Z6943,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3826,Z7442,(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),(R (R Z5083 u78 78) u84 84),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,Z6088,Z2222,Z2222⟩,⟨(R u121 Z2931 121),Z7025,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z749,(R Z4168 u78 78),(R (R (R Z7578 u21 21) u85 85) u98 98),Z749⟩,⟨Z1524,(R Z5177 u78 78),Z1524,Z1524⟩,⟨Z2392,Z6328,Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R (R Z7104 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z914,Z4372,Z7677,Z914⟩,⟨Z1654,(R Z5403 u84 84),Z1654,Z1654⟩,⟨Z2578,(R Z6610 u104 104),Z2578,Z2578⟩,⟨Z3268,Z7200,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3603,Z7350,(R Z347 u72 72)⟩,⟨(R u8 Z1213 8),Z4668,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z1961 37),Z5776,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2800 u120 120),(R (R (R Z6961 u21 21) u85 85) u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u68 Z596 68),Z3868,Z7478,(R u68 Z596 68)⟩,⟨(R u27 Z1399 27),(R Z5102 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2240 44),Z6128,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2947 57),Z7041,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z772,Z4230,(R (R (R Z7596 u21 21) u85 85) u98 98),Z772⟩,⟨(R Z1551 u78 78),Z5221,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2432,(R (R (R Z6410 u21 21) u85 85) u98 98),Z2432,Z2432⟩,⟨Z3184,Z7125,Z3184,Z3184⟩⟩,⟨⟨(R u91 Z980 91),Z4452,(R Z7737 u98 98),(R u91 Z980 91)⟩,⟨Z1765,Z5466,Z1765,Z1765⟩,⟨Z2624,Z6887,Z2624,Z2624⟩,⟨Z3291,Z7229,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R Z7268 u104 104),(R u65 Z33 65)⟩,⟨Z1115,Z4528,(R Z7773 u104 104),Z1115⟩,⟨Z1830,Z5557,Z1830,Z1830⟩,⟨(R u56 Z2658 56),Z6908,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3665,Z7399,(R u65 Z434 65)⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨(R u121 Z2100 121),Z5850,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2860 56),Z6986,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z674,Z4088,Z7510,Z674⟩,⟨Z1483,(R Z5128 u78 78),Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z6214,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2998,(R Z7072 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z809,(R Z4288 u84 84),(R (R Z7627 u21 21) u85 85),Z809⟩,⟨(R u91 Z1597 91),(R Z5331 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u44 Z2452 44),Z6480,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3208,(R Z7149 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3447,Z7301,(R u65 Z126 65)⟩,⟨Z1147,Z4584,(R Z7813 u104 104),Z1147⟩,⟨(R u101 Z1894 101),Z5670,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2699 u84 84) u120 120),Z6928,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨Z484,Z3756,(R (R Z7421 u21 21) u85 85),Z484⟩,⟨Z1356,(R Z5066 u78 78),Z1356,Z1356⟩,⟨(R Z2168 u98 98),Z6054,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u56 Z2877 56),Z7006,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z690,(R Z4140 u78 78),Z7559,Z690⟩,⟨Z1509,(R Z5157 u78 78),Z1509,Z1509⟩,⟨Z2366,(R (R Z6298 u21 21) u85 85),Z2366,Z2366⟩,⟨(R Z3101 u108 108),Z7090,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z878 u85 85),Z4336,Z7656,(R Z878 u85 85)⟩,⟨Z1641,(R Z5377 u84 84),Z1641,Z1641⟩,⟨(R u121 Z2525 121),(R Z6556 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3252,(R Z7180 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z247,Z3564,(R Z7333 u98 98),Z247⟩,⟨Z1199,Z4626,Z1199,Z1199⟩,⟨(R u37 Z1911 37),Z5752,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u56 Z2764 56),Z6947,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3832,(R Z7450 u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),(R Z5088 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2227 44),Z6096,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2935 121),Z7029,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z754,(R Z4182 u78 78),(R (R Z7583 u21 21) u85 85),Z754⟩,⟨Z1530,(R Z5182 u78 78),Z1530,Z1530⟩,⟨Z2404,Z6354,Z2404,Z2404⟩,⟨(R u121 Z3150 121),Z7109,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),Z4396,Z7683,(R (R Z930 u66 66) u84 84)⟩,⟨Z1658,(R Z5417 u84 84),Z1658,Z1658⟩,⟨(R Z2588 u98 98),(R Z6622 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R u56 Z3272 56),(R Z7207 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z352,Z3616,(R Z7360 u98 98),Z352⟩,⟨(R u56 Z1219 56),Z4676,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z1971 37),Z5793,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2804,(R (R Z6966 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u68 Z608 68),Z3876,Z7487,(R u68 Z608 68)⟩,⟨(R u91 Z1421 91),(R Z5107 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2244 44),(R Z6140 u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u57 Z2951 57),Z7047,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z776,Z4252,(R (R Z7602 u21 21) u85 85),Z776⟩,⟨(R u27 Z1558 27),Z5279,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2436 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3192,(R (R Z7129 u98 98) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R Z1010 u4 4),Z4472,(R (R Z7744 u98 98) u104 104),(R Z1010 u4 4)⟩,⟨Z1797,Z5475,Z1797,Z1797⟩,⟨Z2632,(R Z6891 u98 98),Z2632,Z2632⟩,⟨Z3297,Z7234,Z3297,Z3297⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40172 ok40172)
