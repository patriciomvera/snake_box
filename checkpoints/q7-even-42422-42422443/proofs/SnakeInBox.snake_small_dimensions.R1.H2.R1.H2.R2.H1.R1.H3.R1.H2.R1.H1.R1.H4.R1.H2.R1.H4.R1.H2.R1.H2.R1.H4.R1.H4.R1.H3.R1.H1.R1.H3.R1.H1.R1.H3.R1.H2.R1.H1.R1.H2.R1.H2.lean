import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162463) (lf 8191246178216592326704) (lf 57349)) (node (lf 15503581351) (lf 1117018061242564708) (lf 15503581351) (lf 15503581351)) (node (lf 4362592287) (lf 1144050653250650224) (lf 4362592287) (lf 4362592287)) (node (lf 62129856913457) (lf 846753699786473484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 122891) (lf 878297595049787416) (lf 122891) (lf 122891)) (node (lf 97318390243469) (lf 9150296715071022415900) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925259) (lf 130853897093134) (lf 1925259) (lf 1925259)) (node (lf 1153058410315284712) (lf 1153006175592333326) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642899) (lf 1035935127282958366) (lf 14429642899) (lf 14429642899)) (node (lf 417827) (lf 6862972508620426952734) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 630578717441228808) (lf 1826911) (lf 1826911)) (node (lf 70927023808625) (lf 8707601874500905631764) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 4228112399) (lf 1135002772938129454) (lf 4228112399) (lf 4228112399)) (node (lf 1531963) (lf 810742498443296812) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 8781442887394336833544) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244331) (lf 8781695098869074690074) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3244397) (lf 8781713125362212110384) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 139647305891952) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114325151) (lf 1062947927477813256) (lf 17114325151) (lf 17114325151)) (node (lf 2007219) (lf 7305757406889440149516) (lf 2007219) (lf 2007219))) (node (node (lf 3288457229) (lf 1135014318682636312) (lf 3288457229) (lf 3288457229)) (node (lf 26941189349391) (lf 8412490002516081475612) (lf 26941189349391) (lf 26941189349391)) (node (lf 696403) (lf 891811143516471332) (lf 696403) (lf 696403)) (node (lf 16846250171) (lf 127550328487950) (lf 16846250171) (lf 16846250171))) (node (node (lf 828746454143238280) (lf 864783496760524840) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 134702859460773) (lf 8486367051903113101342) (lf 134702859460773) (lf 134702859460773)) (node (lf 15504023779) (lf 891787497707782152) (lf 15504023779) (lf 15504023779)) (node (lf 17249050817) (lf 846758099712180244) (lf 17249050817) (lf 17249050817))) (node (node (lf 532509) (lf 864793392365174842) (lf 532509) (lf 532509)) (node (lf 35738222026781) (lf 954858786031042606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117020816129425576) (lf 9445795890026731372552) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522869) (lf 846766895805202468) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 8707908146763358076998) (lf 2483200005)) (node (lf 8560118005452542083208) (lf 7822176175558769311768) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620231151800) (lf 1112497969007476748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389566565) (lf 1071933684510818316) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130854635823270) (lf 7084360458003596869660) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976533143) (lf 98418102566960) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067180221) (lf 1062952873400696846) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946378261) (lf 810742500255236140) (lf 1946378261) (lf 1946378261)) (node (lf 1515671) (lf 6641611585233067819048) (lf 1515671) (lf 1515671)) (node (lf 130307766132901) (lf 8707529810309797806088) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162383) (lf 738675007189975066) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 963875882702389312) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570810909) (lf 9298185936127558189114) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792429613) (lf 6051198665889813790732) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522881) (lf 8781713118765142343716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 864774698855563288) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 1071933685114978316) (lf 15503909063) (lf 15503909063)) (node (lf 991351) (lf 891794094777597966) (lf 991351) (lf 991351))) (node (node (lf 117110136348821) (lf 756691608145297438) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 9150611967044938924060) (lf 62126769446953) (lf 62126769446953)) (node (lf 1007707) (lf 999907980940656710) (lf 1007707) (lf 1007707)) (node (lf 115457138711701987074490430) (lf 1062977062656868366) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1946329101) (lf 1144008872681259052) (lf 1946329101) (lf 1946329101)) (node (lf 4362543145) (lf 8412580081105698816040) (lf 4362543145) (lf 4362543145)) (node (lf 131407277777063) (lf 8191093033839028895752) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293467) (lf 7305757414586021543962) (lf 3293467) (lf 3293467))) (node (node (lf 8412526040113757855906) (lf 1035944475614822484) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557138589) (lf 9372081002112122585152) (lf 106115557138589) (lf 106115557138589)) (node (lf 69826572574823) (lf 8191048000041778364428) (lf 69826572574823) (lf 69826572574823)) (node (lf 3244363) (lf 1044943972181000234) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 9445624775231123537968) (lf 155655)) (node (lf 22542605918217) (lf 1144039659006836836) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341883) (lf 806221308240166920) (lf 8523341883) (lf 8523341883)) (node (lf 70926084186161) (lf 1044912086343565324) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1269899) (lf 864774700667502616) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 7084306414808068325404) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 98416223518740) (lf 5302181903) (lf 5302181903)) (node (lf 1153058410315186360) (lf 891802890870751246) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253401) (lf 1116999920575774750) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 9371729702649489375262) (lf 1466531) (lf 1466531)) (node (lf 12913288357382577569822) (lf 630578720528236552) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 70926889590849) (lf 81369766379540) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122608365592731) (lf 837768496066019380) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178124558541550665770) (lf 8412670155297269645356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13282160193960349040680) (lf 8191201120230085984264) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522861) (lf 891802890870800420) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3211631) (lf 8707755018878469062716) (lf 1597579)) (node (lf 128104984289447) (lf 1144050657881211000) (lf 128104984289447) (lf 128104984289447)) (node (lf 70922862567473) (lf 98415686041612) (lf 70922862567473) (lf 70922862567473)) (node (lf 2056419) (lf 8707709956493916209164) (lf 2056419) (lf 2056419))) (node (node (lf 106505) (lf 878288799225069596) (lf 106505) (lf 106505)) (node (lf 34637770743823) (lf 9297933718055750565916) (lf 34637770743823) (lf 34637770743823)) (node (lf 696341) (lf 98418102239274) (lf 696341) (lf 696341)) (node (lf 70926889607277) (lf 846773490995822606) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 32437673631771) (lf 1026913083346157608) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 9371810767442782191646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8634112179769926238370) (lf 1062924286097997832) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293443) (lf 9445624759837960749076) (lf 3293443) (lf 3293443))) (node (node (lf 2885984291) (lf 1026927929907249210) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449960491) (lf 738667307118739468) (lf 7449960491) (lf 7449960491)) (node (lf 3473719) (lf 8781496945983028166692) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 1153051255569743960) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7084324427007554584600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630403) (lf 999876089398845452) (lf 1630403) (lf 1630403)) (node (lf 7852564533) (lf 8781650055176219508748) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688749) (lf 7084387479601361141788) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553853078) (lf 1112516663121346608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664527037) (lf 999907975236206606) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15944730714125) (lf 878307491996762156) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564839) (lf 7895990182247599030312) (lf 1564839) (lf 1564839)) (node (lf 9003074085041039229092) (lf 6936669400828223897608) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490067) (lf 792718200034115610) (lf 3490067) (lf 3490067))) (node (node (lf 125905692565667) (lf 1035935129564659776) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899516968988) (lf 9298113881832055013440) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13429788191944845590572) (lf 7305577262904345001996) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 891809487940616234) (lf 3227973) (lf 3227973)))) (node (node (node (lf 891803995751907463) (lf 3441023) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 33538393350181) (lf 954846691403137048) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630345) (lf 98416625664014) (lf 1630345) (lf 1630345)) (node (lf 2040055) (lf 1062930883167813646) (lf 2040055) (lf 2040055))) (node (node (lf 7822230218758660702340) (lf 783713205909569566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 9150620974244193681436) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846151899) (lf 135805256138840) (lf 16846151899) (lf 16846151899)) (node (lf 141304358887615) (lf 1153051255569743886) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914386186389) (lf 864786795295408174) (lf 103914386186389) (lf 103914386186389)) (node (lf 8120639529) (lf 954855487496159272) (lf 8120639529) (lf 8120639529)) (node (lf 9076870068535266394278) (lf 792708304429465608) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 8191246166121964421146) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472861) (lf 9298185950421209350228) (lf 139101174472861) (lf 139101174472861)) (node (lf 110620845065368920025317422) (lf 9445426597056309575692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162451) (lf 1062971565098647594) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9518673074317735018500) (lf 3457381) (lf 1071953475720118320) (lf 9518673074317735018500)) (node (lf 57728185999397) (lf 1117019160754192486) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 806225706286743560) (lf 12953575599) (lf 12953575599)) (node (lf 13577380161132188991536) (lf 6936768482219049484300) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 774704907278172292) (lf 963877532842246168) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 9150341751067296202780) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 1071938082557026324) (lf 5839167571) (lf 5839167571)) (node (lf 8523833451) (lf 1062939679260966926) (lf 8523833451) (lf 8523833451))) (node (node (lf 48929945329673) (lf 1144021518340046878) (lf 48929945329673) (lf 48929945329673)) (node (lf 33538661720085) (lf 9150395795362336374814) (lf 33538661720085) (lf 33538661720085)) (node (lf 17114587351) (lf 8781280757807751200776) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002361) (lf 6936768486617095995412) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122058542669978) (lf 963877534721294388) (lf 122058542669978) (lf 122058542669978)) (node (lf 855787295844221082) (lf 1035922479812231212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108608659625) (lf 9445579717244617195528) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457327) (lf 1071946878649974820) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 1153024867290513468) (lf 7158066364012550996100)) (node (lf 101716168319113) (lf 7084252369413516525592) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691421873) (lf 1112470481216372748) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859763) (lf 8191246158425383026700) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 7895990175650529263644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134154714497172) (lf 122057803939882) (lf 134154714497172) (lf 134154714497172)) (node (lf 8658067565) (lf 1044931877552914446) (lf 8658067565) (lf 8658067565))) (node (node (lf 85232590957988797898440714) (lf 92368305782824) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516153) (lf 9298185920734395400222) (lf 516153) (lf 516153)) (node (lf 59930430971941) (lf 6051198663690790535176) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 1153002877057957908) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1116994971498381370) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 864790092018352180) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040943843) (lf 891789696731037708) (lf 16040943843) (lf 16040943843)) (node (lf 3178813) (lf 1044925280483475492) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 9445795942803289505896) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 7822203197156533583896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 21743960068) (lf 1044912086343639052) (lf 21743960068) (lf 21743960068)) (node (lf 16712114389) (lf 8781713105571002810380) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980840616371656237074) (lf 85771236016156) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7583703087) (lf 9297996768450533867548) (lf 7583703087) (lf 7583703087)) (node (lf 66526426882073) (lf 1112519961656279088) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606910140) (lf 122052099637262) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 4093878299) (lf 1026927928967725100) (lf 4093878299) (lf 4093878299)) (node (lf 2023591) (lf 9297942731852075089960) (lf 2023591) (lf 2023591)) (node (lf 1099008067021611172) (lf 8707556831907562078216) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3227925) (lf 6936768489915630878746) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 1116999922857476160) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472891) (lf 9150611986836148224064) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104127639725) (lf 8707529812508821061644) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162439) (lf 1062946276330831914) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92919001325703) (lf 702645114081869848) (lf 92919001325703) (lf 92919001325703)) (node (lf 59927477755949) (lf 1134990677303492632) (lf 59927477755949) (lf 59927477755949)) (node (lf 745551) (lf 108863664209934) (lf 745551) (lf 745551)) (node (lf 2039929) (lf 84665214124046) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 837756401438113822) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 9298275991627431346204) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1126021967331868826) (lf 1062971569863491678) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099734106302) (lf 6936669407425293664276) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86321998758028) (lf 1026916381881040942) (lf 86321998758028) (lf 86321998758028)) (node (lf 12416622745) (lf 1035920280788975656) (lf 12416622745) (lf 12416622745)) (node (lf 1908841) (lf 1044909887320309768) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 1044919782925336602) (lf 3326245) (lf 3326245))) (node (node (lf 6912598055) (lf 1035945575126450262) (lf 6912598055) (lf 6912598055)) (node (lf 139100905906333) (lf 1144030862041284692) (lf 139100905906333) (lf 139100905906333)) (node (lf 139654017663206) (lf 7305649320498383061004) (lf 139654017663206) (lf 139654017663206)) (node (lf 3227993) (lf 1153051255569743914) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 8781650074967428808752) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 136348770959472) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819325087) (lf 1112485874110955528) (lf 12819325087) (lf 12819325087)) (node (lf 2023669) (lf 8560081960708442816524) (lf 2023669) (lf 2023669))) (node (node (lf 3154370575) (lf 107212585173016) (lf 3154370575) (lf 3154370575)) (node (lf 1062952877965025420) (lf 6641602571436743295004) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430134419) (lf 98416626171930) (lf 14430134419) (lf 14430134419)) (node (lf 16980599003) (lf 103358119886862) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094446217) (lf 878297596123529256) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568007182266614972436) (lf 837756399626174494) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2105567) (lf 738665108095483912) (lf 2105567) (lf 2105567)) (node (lf 141304358969537) (lf 8560081965106489327636) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 253977) (lf 107214464221236) (lf 253977) (lf 253977)) (node (lf 1126004372998078618) (lf 7896071250339426730030) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16712016101) (lf 1152996279988191240) (lf 16712016101) (lf 16712016101)) (node (lf 3375413) (lf 8707655926492527198244) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73733) (lf 3482023) (lf 8781695117560772362300) (lf 73733)) (node (lf 128104984289417) (lf 9150296712871999160344) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728433) (lf 806241099718197260) (lf 141300197728433) (lf 141300197728433)) (node (lf 8389599349) (lf 9445624755439914237964) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 878300893853155356) (lf 10134659219) (lf 10134659219)) (node (lf 104465417232550) (lf 9150368772665060474908) (lf 104465417232550) (lf 104465417232550)) (node (lf 52232775721031) (lf 130853897093162) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389500989) (lf 891816085010481166) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043618172539944263818) (lf 1135014319756378152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93696104730989123072213014) (lf 7822194198753371848744) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 107598678076773038304280612) (lf 7305577260705321746440) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 9445795896623801139220) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 1144016569262653498) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 1116991671688364084) (lf 68723839311917) (lf 68723839311917)) (node (lf 68726792478821) (lf 1062926485121253388) (lf 68726792478821) (lf 68726792478821)) (node (lf 3350935) (lf 8560289139485441769508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 26941055131661) (lf 7822257240352062128152) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 1062947927746248716) (lf 1630279) (lf 1630279)) (node (lf 16980549813) (lf 738671705165299726) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516339658901) (lf 1134992877333479452) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477613) (lf 8412670146501176623132) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248486494232) (lf 1062952873400696883) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 70927023726655) (lf 140746079010830) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 4093878285) (lf 1116987274916986924) (lf 4093878285) (lf 4093878285)) (node (lf 4362543157) (lf 810740299420041256) (lf 4362543157) (lf 4362543157)) (node (lf 61029808365639) (lf 6493992579054663139336) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162395) (lf 8560081968405024210970) (lf 3162395) (lf 3162395))) (node (node (lf 125906229502117) (lf 1144021520621748288) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399599773) (lf 1135012667536048192) (lf 103916399599773) (lf 103916399599773)) (node (lf 138554371817644) (lf 6493947545257412608012) (lf 138554371817644) (lf 138554371817644)) (node (lf 3293511) (lf 999902477677985834) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342520453) (lf 878294296514854936) (lf 11342520453) (lf 11342520453)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794243) (lf 127555362160654) (lf 1794243) (lf 1794243)) (node (lf 113643749955258445950812216) (lf 999883785980035086) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671562903) (lf 954849991749959710) (lf 10671562903) (lf 10671562903)) (node (lf 105564995961000) (lf 6862945487022662680606) (lf 105564995961000) (lf 105564995961000)) (node (lf 191321063718940) (lf 630578715562180616) (lf 191321063718940) (lf 191321063718940)) (node (lf 2105473) (lf 6936714443421567451156) (lf 2105473) (lf 2105473))) (node (node (lf 1302559) (lf 95666840666158) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 7822203208151649861676) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642343) (lf 6936768480020026228744) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457321) (lf 8560289133987883630618) (lf 3457321) (lf 3457321))) (node (node (lf 15503532199) (lf 1144031966183538774) (lf 15503532199) (lf 15503532199)) (node (lf 9298023808193998979228) (lf 1117018059967430756) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129856946281) (lf 8707601870102859120652) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244381) (lf 8560136023695180660784) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 8560181059691454447664) (lf 155653)) (node (lf 15503515783) (lf 1117018065000661092) (lf 15503515783) (lf 15503515783)) (node (lf 8523358271) (lf 1144052852273938544) (lf 8523358271) (lf 8523358271)) (node (lf 70926084202545) (lf 891789696731267084) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 221195) (lf 878300893584719896) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 6346436651858344083484) (lf 130304007577765) (lf 130304007577765)) (node (lf 128657491771530) (lf 140749501890574) (lf 128657491771530) (lf 128657491771530)) (node (lf 9445854497302812360888) (lf 90162772344846) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546503) (lf 86870747643934) (lf 10671546503) (lf 10671546503)) (node (lf 417811) (lf 7084333437505344225310) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 6493884492663606050824) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 8781388850795878055956) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6375596047) (lf 1135014320159031342) (lf 6375596047) (lf 6375596047)) (node (lf 33539064422427) (lf 9371756731943835041836) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500738601) (lf 9445525674049088651272) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260715) (lf 9445795899922336022554) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3260781) (lf 9445795912016963928112) (lf 1597575)) (node (lf 97318121824421) (lf 139651063988336) (lf 97318121824421) (lf 97318121824421)) (node (lf 9371810785588751483038) (lf 1071931485487259656) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2056439) (lf 846753701665669132) (lf 2056439) (lf 2056439))) (node (node (lf 122889) (lf 1143997877564981272) (lf 122889) (lf 122889)) (node (lf 61026184060971) (lf 8486276978811053899804) (lf 61026184060971) (lf 61026184060971)) (node (lf 729173) (lf 999897534573559844) (lf 729173) (lf 729173)) (node (lf 16846119099) (lf 129749620178958) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165338640520) (lf 878307491728326696) (lf 101165338640520) (lf 101165338640520)) (node (lf 134702859460757) (lf 864777997390446622) (lf 134702859460757) (lf 134702859460757)) (node (lf 15772459235) (lf 74772696383496) (lf 15772459235) (lf 15772459235)) (node (lf 17249018049) (lf 8560136008302017871892) (lf 17249018049) (lf 17249018049))) (node (node (lf 532505) (lf 878307492936286266) (lf 532505) (lf 532505)) (node (lf 68723839311931) (lf 9298113871936450363438) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 9445804897225986129928) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 8191201135623248773156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 3506547) (lf 1062971565098647640) (lf 172037)) (node (lf 8560118009301034123400) (lf 6420241640352802766872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1153027620231151792) (lf 98415686647820) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8389566549) (lf 1152998479011446796) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 954848892238331932) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 810733702350274588) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 135801497911344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719085) (lf 1071960072789655566) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378253) (lf 878300894926897196) (lf 1946378253) (lf 1946378253)) (node (lf 1564851) (lf 6862972514117985091624) (lf 1564851) (lf 1564851)) (node (lf 134705812644005) (lf 8781316786604770230280) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211535) (lf 8191093043734633545754) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552483) (lf 963877535526600768) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570745373) (lf 1035930176393625658) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314408036) (lf 666609713483513868) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3547567) (lf 9445795905419894161444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 9298023787849274884120) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503777927) (lf 1153019920293822476) (lf 15503777927) (lf 15503777927)) (node (lf 1040503) (lf 81369766199310) (lf 1040503) (lf 1040503))) (node (node (lf 6641530511650192507012) (lf 878294296917508126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703081) (lf 9298185919634883772444) (lf 7583703081) (lf 7583703081)) (node (lf 745499) (lf 1062958375723958342) (lf 745499) (lf 745499)) (node (lf 141304358985967) (lf 1071984262045827086) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 4093878293) (lf 1144021519279570988) (lf 4093878293) (lf 4093878293)) (node (lf 4362543129) (lf 8486367057400671240232) (lf 4362543129) (lf 4362543129)) (node (lf 131407143526599) (lf 8560027915313891016712) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326235) (lf 846761398247063578) (lf 3326235) (lf 3326235))) (node (node (lf 8412490009117514285188) (lf 116557561593940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472885) (lf 8486529211176512684116) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129856897071) (lf 8559982881516640485388) (lf 62129856897071) (lf 62129856897071)) (node (lf 3260747) (lf 129749620555818) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 999895880608448560) (lf 286727)) (node (lf 57727112241189) (lf 1144039662764933220) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341871) (lf 630578722608611336) (lf 8523341871) (lf 8523341871)) (node (lf 70926084153393) (lf 1062926485121482764) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1155085) (lf 878307490654584856) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 8412471988117571960860) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 999897533499818004) (lf 7449862223) (lf 7449862223)) (node (lf 2056315) (lf 90165859352590) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 1134993976845107230) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466515) (lf 7084360459103108497438) (lf 1466515) (lf 1466515)) (node (lf 14967070935) (lf 8190984947447971807240) (lf 14967070935) (lf 14967070935)) (node (lf 70926889525313) (lf 1044916484390076436) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 104464276209814) (lf 878304193998700596) (lf 104464276209814) (lf 104464276209814)) (node (lf 94905178124558541550665754) (lf 954857686519414828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044840) (lf 8560136001704948105224) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359023) (lf 90165859401764) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3244399) (lf 9445624781828193304636) (lf 1335443)) (node (lf 101716705222821) (lf 1144052853146370172) (lf 101716705222821) (lf 101716705222821)) (node (lf 8657575997) (lf 76973800013836) (lf 8657575997) (lf 8657575997)) (node (lf 2056403) (lf 8781496932788888633356) (lf 2056403) (lf 2056403))) (node (node (lf 3288440841) (lf 756690508633669660) (lf 3288440841) (lf 3288440841)) (node (lf 61027123585067) (lf 9371720694350722990108) (lf 61027123585067) (lf 61027123585067)) (node (lf 16376307922) (lf 103366105989162) (lf 16376307922) (lf 16376307922)) (node (lf 8389615725) (lf 891809487940616206) (lf 8389615725) (lf 8389615725))) (node (node (lf 85231410240267290920763402) (lf 1026927928699289640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759956) (lf 8412670147600688250910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 1071931485486956552) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1044916484390453268) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 1035935129162006586) (lf 11208532131) (lf 11208532131)) (node (lf 33539064438813) (lf 837768494254080052) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040960235) (lf 76968632631308) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 891802892078989348) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 8707908159957497610334) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 7822194189957278826520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 999897532962947084) (lf 1728707) (lf 1728707)) (node (lf 7852433461) (lf 8707908114877520871436) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801187861) (lf 1026906486276390940) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 8412553052910864777244) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 1062947930162167856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975724) (lf 1044943972181000206) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537051025429) (lf 954870334929666092) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564823) (lf 8412499016312405999656) (lf 1564823) (lf 1564823)) (node (lf 1062977070778040484) (lf 693629115311538184) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522835) (lf 846761396367867930) (lf 3522835) (lf 3522835))) (node (node (lf 125906229436579) (lf 105562445316160) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187765) (lf 9371900858127027437632) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788193594314358828) (lf 666609716570521612) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260741) (lf 96762929217578) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995657) (lf 98417296834574) (lf 15637995657) (lf 15637995657)) (node (lf 2089207) (lf 1071938082556772366) (lf 2089207) (lf 2089207))) (node (node (lf 7822230220957683957892) (lf 878297595452440606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 1116978477548830748) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070875) (lf 129754385449048) (lf 14967070875) (lf 14967070875)) (node (lf 141304358756543) (lf 1153052355081388046) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103914386186381) (lf 878307492130979886) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 8486529186987256873000) (lf 8120639513) (lf 8120639513)) (node (lf 9076843046387410583718) (lf 846751500763217928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 8560181047596826542106) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 103915996946589) (lf 1035944470044786772) (lf 103915996946589) (lf 103915996946589)) (node (lf 110621361578709332567638062) (lf 738667307521572876) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3359063) (lf 1062977062656868394) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1153018270220746800) (lf 1106053)) (node (lf 57727112224777) (lf 1117019164512288870) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 806234502379896840) (lf 12953575583) (lf 12953575583)) (node (lf 1007733) (lf 7305703363693911605260) (lf 1007733) (lf 1007733))) (node (node (lf 85771370446980) (lf 1026904287253135384) (lf 85771370446980) (lf 85771370446980)) (node (lf 846773498580074636) (lf 9297915703657241051164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12470404365078758055954) (lf 1153019920830693396) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8523833403) (lf 1071946878649925646) (lf 8523833403) (lf 8523833403))) (node (node (lf 5972893705) (lf 774711504212951080) (lf 5972893705) (lf 5972893705)) (node (lf 64324987297813) (lf 9371756724247253647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 17114587295) (lf 9445363544462503018504) (lf 17114587295) (lf 17114587295)) (node (lf 17249067261) (lf 7305703368091958116372) (lf 17249067261) (lf 17249067261))) (node (node (lf 122058542669974) (lf 1026919680415924276) (lf 122058542669974) (lf 122058542669974)) (node (lf 1126004373065261234) (lf 1116987273641852972) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16712016103) (lf 999873890375893000) (lf 16712016103) (lf 16712016103)) (node (lf 3522863) (lf 792723700276658212) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1089541) (lf 3375473) (lf 8560289152679581302844) (lf 1089541)) (node (lf 128104447385737) (lf 7822122132363240767512) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744829) (lf 806234502648332300) (lf 141300197744829) (lf 141300197744829)) (node (lf 1728691) (lf 8560181039900245147660) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 783712106397941788) (lf 1543675923) (lf 1543675923)) (node (lf 91277957943850287122137102) (lf 8412499009715336232988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16376307860) (lf 127555362160682) (lf 16376307860) (lf 16376307860)) (node (lf 70926889492541) (lf 1062946276330831886) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 102815008792731) (lf 107213658914856) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 6420241649148895789096) (lf 466983) (lf 466983)) (node (lf 7047258149) (lf 666607514460258312) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 8707863083279293595668) (lf 3383707) (lf 3383707))) (node (node (lf 29140078370853) (lf 1116999922454822970) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977629) (lf 9150611980239078457396) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846282987) (lf 76971719639052) (lf 16846282987) (lf 16846282987)) (node (lf 3277117) (lf 1062939679261392932) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 21744091140) (lf 1044933529236733964) (lf 21744091140) (lf 21744091140)) (node (lf 16712114357) (lf 9445795892225754628108) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371454885892) (lf 107212853608476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416605737) (lf 7822284264148849655836) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 103366106218556) (lf 66526426865689) (lf 66526426865689)) (node (lf 1139548161054703804) (lf 127550328864782) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1946329101) (lf 1035935128222482476) (lf 1946329101) (lf 1946329101)) (node (lf 2023575) (lf 9371729708147047514152) (lf 2023575) (lf 2023575)) (node (lf 1892455) (lf 8781343808202534502408) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7305703371390492999706) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 1135012668542779456) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916399665325) (lf 1035933474928508992) (lf 103916399665325) (lf 103916399665325)) (node (lf 139104127590573) (lf 8781316788803793485836) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211591) (lf 1071953475719790634) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10268778631) (lf 878287699444989976) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416781) (lf 6198817663272125448220) (lf 59926672416781) (lf 59926672416781)) (node (lf 876623) (lf 12013207566) (lf 876623) (lf 876623)) (node (lf 70926621024345) (lf 792718200033984526) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5838659603) (lf 878304192522305566) (lf 5838659603) (lf 5838659603)) (node (lf 864788446912544936) (lf 9372062967922403770396) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8389353557) (lf 1062977067421630568) (lf 8389353557) (lf 8389353557)) (node (lf 9445881521099733975230) (lf 693635712381304852) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103364630364308) (lf 1026927929101942830) (lf 103364630364308) (lf 103364630364308)) (node (lf 16711622837) (lf 9150620980841263448104) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243941) (lf 1062924286098227208) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375401) (lf 1062934181703254042) (lf 3375401) (lf 3375401))) (node (node (lf 11342766243) (lf 117660831318102) (lf 11342766243) (lf 11342766243)) (node (lf 7084401006900703232156) (lf 9372081013107238862932) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407344877742) (lf 738667310608580620) (lf 131407344877742) (lf 131407344877742)) (node (lf 3277145) (lf 7305757426680649449520) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 8707908134668730171440) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 136352529055856) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 17114325179) (lf 846775145363636232) (lf 17114325179) (lf 17114325179)) (node (lf 2056437) (lf 8707655913298387664908) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044522893318) (lf 1116976279800709144) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1062952877763625100) (lf 6862963500321660567580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569875) (lf 135800021516314) (lf 14698569875) (lf 14698569875)) (node (lf 16980598971) (lf 108856349114382) (lf 16980598971) (lf 16980598971))) (node (node (lf 828746454143238280) (lf 878300894658461736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447573) (lf 9150422816960100646942) (lf 103916265447573) (lf 103916265447573)) (node (lf 2097374) (lf 74769609375752) (lf 2097374) (lf 2097374)) (node (lf 17249067201) (lf 8707655917696434176020) (lf 17249067201) (lf 17249067201))) (node (node (lf 4362330137) (lf 1116999922052169780) (lf 4362330137) (lf 4362330137)) (node (lf 1548349) (lf 864786793483468846) (lf 1548349) (lf 1548349)) (node (lf 136904835899561) (lf 8707863076682223829000) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 8781442902787499622436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 9445777904215524180028) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 9297870665461944008728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197695665) (lf 846775145632071692) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121131109) (lf 999876089399148556) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 837755301926486044) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176731410598) (lf 9297942725255005323292) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 48934106488855) (lf 846775148047990832) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419772) (lf 103359999082510) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 1144021519011135528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515699) (lf 8412490009113151242280) (lf 1515699) (lf 1515699)) (node (lf 130307766132963) (lf 666607517547266056) (lf 130307766132963) (lf 130307766132963)) (node (lf 3244301) (lf 9445804903823055896596) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 1144021520219095098) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311901) (lf 1144013269855240244) (lf 68723839311901) (lf 68723839311901)) (node (lf 68727060930661) (lf 1071933684510212108) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375425) (lf 8707863092075386617892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416811) (lf 837753101091291160) (lf 59926672416811) (lf 59926672416811)) (node (lf 1468229559387799623) (lf 1112518859728715788) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16443547861) (lf 81366679191566) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525703317) (lf 1135014318951071772) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 954848890426392604) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 1062952874139287612) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 1044957166320730126) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 237581) (lf 1116999921515298860) (lf 237581) (lf 237581)) (node (lf 3825639465) (lf 8412553059507934543912) (lf 3825639465) (lf 3825639465)) (node (lf 61029808136231) (lf 6936714436824497684488) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195163) (lf 8707655920994969059354) (lf 3195163) (lf 3195163))) (node (node (lf 125905692565637) (lf 963886881576763476) (lf 125905692565637) (lf 125905692565637)) (node (lf 139100906021037) (lf 1144019866925006912) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135037413930598572) (lf 6936669403027247153164) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342663) (lf 1044938474622779434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11342651529) (lf 774702708119928856) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723149) (lf 7895918118056491204636) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925315) (lf 135805256138766) (lf 1925315) (lf 1925315)) (node (lf 113643491687329514818043960) (lf 1044919782924828686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 963877533244899358) (lf 10268893319) (lf 10268893319)) (node (lf 105564995944616) (lf 7084306415907579953182) (lf 105564995944616) (lf 105564995944616)) (node (lf 191323345469468) (lf 5460866824533992112136) (lf 191323345469468) (lf 191323345469468)) (node (lf 70927023841401) (lf 738671708655091732) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2080595983) (lf 107214061568046) (lf 2080595983) (lf 2080595983)) (node (lf 12416524441) (lf 6862999537914772619308) (lf 12416524441) (lf 12416524441)) (node (lf 62129454243881) (lf 792708307113869320) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522857) (lf 8707863086577828479002) (lf 3522857) (lf 3522857))) (node (node (lf 11745419427) (lf 1035953271707844708) (lf 11745419427) (lf 11745419427)) (node (lf 1564735) (lf 1135032458745348196) (lf 1564735) (lf 1564735)) (node (lf 70926084202605) (lf 8781388846397831544844) (lf 70926084202605) (lf 70926084202605)) (node (lf 3277149) (lf 8707709976285125509168) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 8707755012281399296048) (lf 286725)) (node (lf 8486285992611741450374) (lf 1135032459752079460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228341807) (lf 9372081032898448162936) (lf 4228341807) (lf 4228341807)) (node (lf 70926084186217) (lf 76971719868428) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 352267) (lf 837753102903230488) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 6420223628153316507676) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 806241100255068180) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 792723697592205326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429708439) (lf 107212987826206) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 8486285987109820284958) (lf 1482931) (lf 1482931)) (node (lf 12913288357382577635406) (lf 6936606350433440595976) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 70927023743041) (lf 9445471637450629873684) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915343) (lf 1144009972192886830) (lf 52228882915343) (lf 52228882915343)) (node (lf 67624059232299) (lf 7084387488397454164012) (lf 67624059232299) (lf 67624059232299)) (node (lf 66528037642281) (lf 7305757404690416893960) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 792723697592254500) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3309933) (lf 891816086218522684) (lf 1204363)) (node (lf 92919941079177) (lf 1135043454868357240) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 1153057303420731400) (lf 1581121) (lf 1581121)) (node (lf 2023635) (lf 8191201122429109239820) (lf 2023635) (lf 2023635))) (node (node (lf 3288457225) (lf 1144021517937393688) (lf 3288457225) (lf 3288457225)) (node (lf 61026184060943) (lf 774704905331245084) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973385237) (lf 1062947929356861476) (lf 5973385237) (lf 5973385237)) (node (lf 9372081034554964132026) (lf 130849266024462) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 101165338624136) (lf 954870334661230632) (lf 101165338624136) (lf 101165338624136)) (node (lf 134702322458773) (lf 9150449838557864919070) (lf 134702322458773) (lf 134702322458773)) (node (lf 15772475619) (lf 999873890375286792) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410560) (lf 9445579723841686962196) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1297071879068287000) (lf 954870335869190202) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 33539064504365) (lf 963865985285799982) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449976939) (lf 666609712007069708) (lf 7449976939) (lf 7449976939)) (node (lf 3408183) (lf 8560136017098110894116) (lf 3408183) (lf 3408183)))) (node (node (node (lf 303109) (lf 3539315) (lf 1062977062656868440) (lf 303109)) (node (lf 8560118009301034107016) (lf 6641602569237720039448) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1153027620231119024) (lf 76973800620044) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8389566517) (lf 8560289126291302236172) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004497941) (lf 954870333855924252) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365801) (lf 9150395794262824747036) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 999897535378866224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 1153024867290284046) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4093878299) (lf 837764098019508268) (lf 4093878299) (lf 4093878299)) (node (lf 1466535) (lf 7084333443002902364200) (lf 1466535) (lf 1466535)) (node (lf 134706081079461) (lf 6051225685288554807304) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326223) (lf 8560027925209495666714) (lf 3326223) (lf 3326223))) (node (node (lf 99517145063587) (lf 1026926277485690944) (lf 99517145063587) (lf 99517145063587)) (node (lf 95507501207548606221221916) (lf 1116994970223247418) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13429734148749317144620) (lf 6493920523659648335884) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3178821) (lf 9445804912619148918820) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 7896161310237346398232) (lf 59927477723179) (lf 59927477723179)) (node (lf 1035945575395639430) (lf 1153057303689166860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974951) (lf 999880487445102606) (lf 974951) (lf 974951))) (node (node (lf 7822122132367603810436) (lf 774706006654812190) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583834161) (lf 9371972895929856196636) (lf 7583834161) (lf 7583834161)) (node (lf 6376087579) (lf 122057803939928) (lf 6376087579) (lf 6376087579)) (node (lf 141304358985919) (lf 1153049056546455566) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 4093878285) (lf 878300895061114926) (lf 4093878285) (lf 4093878285)) (node (lf 8120705081) (lf 864783494948585512) (lf 8120705081) (lf 8120705081)) (node (lf 131407143297191) (lf 8707601867903835865096) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 8560136011600552755226) (lf 3277089) (lf 3277089))) (node (node (lf 8412526037914533249156) (lf 116561319690324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557073053) (lf 1026937270790029396) (lf 106115557073053) (lf 106115557073053)) (node (lf 69826572574767) (lf 8707556834106585333772) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293515) (lf 140746079010858) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 1044931877553242160) (lf 155659)) (node (lf 26940786647049) (lf 126453166243942) (lf 26940786647049) (lf 26940786647049)) (node (lf 8523341855) (lf 1112466082901360648) (lf 8523341855) (lf 8523341855)) (node (lf 111225898279995991999184944) (lf 1071933684510441484) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3020136461) (lf 954846693215076376) (lf 3020136461) (lf 3020136461)) (node (lf 130304812884133) (lf 8486258964412544385052) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 1044933529773604884) (lf 6375989263) (lf 6375989263)) (node (lf 8523849851) (lf 999889283538255886) (lf 8523849851) (lf 8523849851))) (node (node (lf 1677893641) (lf 1135014319085289502) (lf 1677893641) (lf 1677893641)) (node (lf 1482805) (lf 8412526032412612132894) (lf 1482805) (lf 1482805)) (node (lf 17114587355) (lf 8559919828922833928200) (lf 17114587355) (lf 17114587355)) (node (lf 70926621089857) (lf 1062930883167993876) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122056462254230) (lf 878307492533633076) (lf 122056462254230) (lf 122056462254230)) (node (lf 94905178124557991190806554) (lf 8486529189186280128556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904835916005) (lf 8707709954294892953608) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408175) (lf 1044925280483098660) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1044938474623008828) (lf 1597587)) (node (lf 97318121808009) (lf 1144052856904466556) (lf 97318121808009) (lf 97318121808009)) (node (lf 8657575985) (lf 135799081385996) (lf 8657575985) (lf 8657575985)) (node (lf 2056371) (lf 9445579719443640451084) (lf 2056371) (lf 2056371))) (node (node (lf 401421) (lf 878294296783290396) (lf 401421) (lf 401421)) (node (lf 61026049810447) (lf 6862972507520915324956) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295908500) (lf 108863664209962) (lf 14295908500) (lf 14295908500)) (node (lf 68727732019261) (lf 96762929217550) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85232590831888008332066826) (lf 1035920282600914984) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 9150539910550412492830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7315693667) (lf 1152996279987585032) (lf 7315693667) (lf 7315693667)) (node (lf 3326211) (lf 1062930883168370708) (lf 3326211) (lf 3326211))) (node (node (lf 15235063971) (lf 102263910432826) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860077) (lf 7822284277342989189172) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726115) (lf 792710503452491788) (lf 15906726115) (lf 15906726115)) (node (lf 3359035) (lf 8707755005684329529380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8781695136252470034526) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 8412490000317058220056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1859779) (lf 999876091076919308) (lf 1859779) (lf 1859779)) (node (lf 16980582645) (lf 8781695091172493295628) (lf 16980582645) (lf 16980582645))) (node (node (lf 83417800140907063963435012) (lf 1026927927893983260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 837755300114546716) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882133) (lf 1071953475719815216) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445872513900345131196) (lf 1071965570347876366) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946378261) (lf 963877534184423468) (lf 1946378261) (lf 1946378261)) (node (lf 2023615) (lf 783718701655769128) (lf 2023615) (lf 2023615)) (node (lf 1099005867797004452) (lf 8191047997842755108872) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178773) (lf 84668301262874) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 107215269527616) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557187757) (lf 8486529200181396406336) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104127639781) (lf 8191020978444014092300) (lf 139104127639781) (lf 139104127639781)) (node (lf 3293509) (lf 999895880608120874) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2751668233) (lf 3539327) (lf 2751668233) (lf 2751668233)) (node (lf 59926672416805) (lf 9298113859841822457880) (lf 59926672416805) (lf 59926672416805)) (node (lf 1908873) (lf 12012830734) (lf 1908873) (lf 1908873)) (node (lf 2023655) (lf 1153002877057400846) (lf 2023655) (lf 2023655))) (node (node (lf 7822230220957885309060) (lf 810734803673841694) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783081) (lf 1134992876326748188) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 135805658841176) (lf 14698569883) (lf 14698569883)) (node (lf 140204578824415) (lf 6051225691885624573972) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 103914386137229) (lf 954870335063883822) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526453) (lf 1026913081534218280) (lf 12953526453) (lf 12953526453)) (node (lf 9076870068535266164902) (lf 74772696612872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 8707755000186771390490) (lf 3260709) (lf 3260709))) (node (node (lf 3154452519) (lf 1026938372113596502) (lf 3154452519) (lf 3154452519)) (node (lf 139100905971885) (lf 1117009263874408532) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407411994799) (lf 6493992581253686394892) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539287) (lf 1071984262045827114) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 8560289146082511536176) (lf 1138821)) (node (lf 57727649128457) (lf 1135033563021803622) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114341567) (lf 98415417835528) (lf 17114341567) (lf 17114341567)) (node (lf 958563) (lf 792710506137124876) (lf 958563) (lf 958563))) (node (node (lf 94567463469188) (lf 1026927927625547800) (lf 94567463469188) (lf 94567463469188)) (node (lf 1062952877965025444) (lf 9371702679952213475356) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698586323) (lf 806241100657721370) (lf 14698586323) (lf 14698586323)) (node (lf 17114833147) (lf 1153011673150554126) (lf 17114833147) (lf 17114833147))) (node (node (lf 84628054252196339615170568) (lf 878296496611885096) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93091568025198314593337380) (lf 7084387480700872769566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202699612375) (lf 666607512983814152) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002305) (lf 792714904183635988) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2080612377) (lf 1026927929504596020) (lf 2080612377) (lf 2080612377)) (node (lf 9224227824150620029082) (lf 9150395804158429397038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835915945) (lf 1062924286098604040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178801) (lf 8191147092427720228900) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 8707863105269526151228) (lf 1409359877)) (node (lf 101716705222793) (lf 702645112269930520) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197744817) (lf 98415686270988) (lf 141300197744817) (lf 141300197744817)) (node (lf 9224480056518695862450) (lf 8707754992490189996044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 878297595318222876) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221927) (lf 8486285986010308657180) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 129754385449002) (lf 1761367) (lf 1761367)) (node (lf 8658067517) (lf 1071953475719790606) (lf 8658067517) (lf 8658067517))) (node (node (lf 6862900449933387776138) (lf 1116985075893731368) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516135) (lf 6641602578033813061672) (lf 516135) (lf 516135)) (node (lf 7852630117) (lf 6493920521460625080328) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 8707908119275567382548) (lf 3211529) (lf 3211529))) (node (node (lf 55528357437477) (lf 1135009370007896122) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 9298185932829023305780) (lf 68723839311925) (lf 68723839311925)) (node (lf 1126030764565946594) (lf 999876089398542348) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3309885) (lf 1071946878650351652) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 7822230218754297856024) (lf 26941055131685) (lf 26941055131685)) (node (lf 178127595274244) (lf 1044912087350706188) (lf 178127595274244) (lf 178127595274244)) (node (lf 16980549861) (lf 9445804899425009385484) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371656237060) (lf 1116978478823964700) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288703017) (lf 864776897878818844) (lf 3288703017) (lf 3288703017)) (node (lf 1549304248486510676) (lf 135802303217724) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153060609204256956) (lf 129749620555790) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 4093878293) (lf 94567329038380) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361316282518) (lf 7084360464600666636328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731273482311) (lf 9445426594857286320136) (lf 57731273482311) (lf 57731273482311)) (node (lf 3326229) (lf 792718202718519322) (lf 3326229) (lf 3326229))) (node (node (lf 125905424130181) (lf 1135014321366990912) (lf 125905424130181) (lf 125905424130181)) (node (lf 103916399665309) (lf 9150620994035402981440) (lf 103916399665309) (lf 103916399665309)) (node (lf 138554371817700) (lf 6051225687487578062860) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227975) (lf 1153018270220419114) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342520455) (lf 711652313336627224) (lf 11342520455) (lf 11342520455)) (node (lf 33538124849165) (lf 6420178592157042720796) (lf 33538124849165) (lf 33538124849165)) (node (lf 876635) (lf 122057803939854) (lf 876635) (lf 876635)) (node (lf 113643749955258445950943320) (lf 846761396367736846) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838725143) (lf 864777999202385950) (lf 5838725143) (lf 5838725143)) (node (lf 97318457409704) (lf 9372080982320913285148) (lf 97318457409704) (lf 97318457409704)) (node (lf 8389353501) (lf 1071986461069115443) (lf 8389353501) (lf 8389353501)) (node (lf 9445881518900173848766) (lf 8191048004439824875540) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 103364630364300) (lf 1035923581135798318) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953526441) (lf 1116985074618597416) (lf 12953526441) (lf 12953526441)) (node (lf 66527500755045) (lf 1071931485487185928) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408169) (lf 1071941381092212762) (lf 3408169) (lf 3408169))) (node (node (lf 11745435815) (lf 1117010368419266646) (lf 11745435815) (lf 11745435815)) (node (lf 9298023808194401697964) (lf 1035953266137808996) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139654017663150) (lf 8191093036038052151308) (lf 139654017663150) (lf 139654017663150)) (node (lf 3342681) (lf 846773492874969136) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 8781695110963702595632) (lf 1138823)) (node (lf 89464347826474012186542088) (lf 138547794247792) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819226783) (lf 1112492471180820488) (lf 12819226783) (lf 12819226783)) (node (lf 2007267) (lf 8781442889593360089100) (lf 2007267) (lf 2007267))) (node (node (lf 1006739465) (lf 1116999920173121560) (lf 1006739465) (lf 1006739465)) (node (lf 8707709976289488437388) (lf 7084324429206577840156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043744303020015894674) (lf 98417296883748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114816731) (lf 5905924110) (lf 17114816731) (lf 17114816731))) (node (node (lf 84122707067016) (lf 837761898996252712) (lf 84122707067016) (lf 84122707067016)) (node (lf 101716973625493) (lf 9371783745845017919518) (lf 101716973625493) (lf 101716973625493)) (node (lf 6913040483) (lf 792708304429236232) (lf 6913040483) (lf 6913040483)) (node (lf 17249050873) (lf 8781442893991406600212) (lf 17249050873) (lf 17249050873))) (node (node (lf 532511) (lf 1135014320561684532) (lf 532511) (lf 532511)) (node (lf 35738222026805) (lf 9150449847353957941294) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241449) (lf 8781650052977196253192) (lf 15638241449) (lf 15638241449)) (node (lf 3424565) (lf 9445525689442251440164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 9445795918614033694780) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 6346436649659320827928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 869299194305118384) (lf 1112492471449255948) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121131093) (lf 1044912086343942156) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 14161191059) (lf 14161191059)) (node (lf 130853696299174) (lf 9371729701549977747484) (lf 130853696299174) (lf 130853696299174)) (node (lf 103367511432038939215151126) (lf 891811144321777712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224768237) (lf 999902477677985806) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8043618172539877081226) (lf 783720902490964012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564857) (lf 8486276985408123666472) (lf 1564857) (lf 1564857)) (node (lf 130307497681061) (lf 8191020976244990836744) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 6493992588950267789338) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 954868683447631936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 9372062981116543303732) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129722662957) (lf 1152998479010840588) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408193) (lf 8707908128071660404772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 33538124898341) (lf 7822284261949826400280) (lf 33538124898341) (lf 33538124898341)) (node (lf 1468220762757849094) (lf 1071933684510515212) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443547829) (lf 792714901499052046) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516071190661) (lf 1144000076588236828) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703085) (lf 9298113862040845713436) (lf 7583703085) (lf 7583703085)) (node (lf 778331) (lf 1112519962461585468) (lf 778331) (lf 778331)) (node (lf 115457138711704186634747966) (lf 1062971565098647566) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 499741) (lf 1135001673426501676) (lf 499741) (lf 499741)) (node (lf 3825639449) (lf 8486340035802906968104) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118798886) (lf 7305649318299359805448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244315) (lf 8781442897289941483546) (lf 3244315) (lf 3244315))) (node (node (lf 125906229436549) (lf 1026937272601968724) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100906021021) (lf 9298276011418640646208) (lf 139100906021021) (lf 139100906021021)) (node (lf 138554371768492) (lf 7305604284502109274124) (lf 138554371768492) (lf 138554371768492)) (node (lf 3162443) (lf 1062952873400696874) (lf 3162443) (lf 3162443)))) (node (node (node (lf 756688309476966532) (lf 878296495538143256) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 90673421238059478307602444) (lf 8412426952121298173980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1925339) (lf 129754385448974) (lf 1925339) (lf 1925339)) (node (lf 141303956283625) (lf 1062934181702746126) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429659287) (lf 1026907585788018718) (lf 14429659287) (lf 14429659287)) (node (lf 434227) (lf 756691606333358110) (lf 434227) (lf 434227)) (node (lf 1567320846086340636) (lf 5682227753418909384712) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 70927023841393) (lf 8191093040436098662420) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6375596059) (lf 1116988374428614702) (lf 6375596059) (lf 6375596059)) (node (lf 16711622825) (lf 7084360466799689891884) (lf 16711622825) (lf 16711622825)) (node (lf 66527500754985) (lf 8191147077034557440008) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 9445732849527552720922) (lf 3162411) (lf 3162411))) (node (node (lf 15503515811) (lf 125353654616164) (lf 15503515811) (lf 15503515811)) (node (lf 4362592315) (lf 1117019159479058534) (lf 4362592315) (lf 4362592315)) (node (lf 62129856946225) (lf 9445471633052583362572) (lf 62129856946225) (lf 62129856946225)) (node (lf 3293533) (lf 9445579739234849751088) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 8781541988576371720240) (lf 90119)) (node (lf 1384489) (lf 1135032463510175844) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 630578718045208584) (lf 4228341791) (lf 4228341791)) (node (lf 62129722695729) (lf 999876089398771724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155211) (lf 878304192119652376) (lf 1155211) (lf 1155211)) (node (lf 130304812916909) (lf 6862945485923151052828) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 891811142442729492) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521933496) (lf 846766893925957646) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7895918115861830975622) (lf 1116979578335592478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 783713204097630238) (lf 1532083) (lf 1532083)) (node (lf 12913148743045081579550) (lf 7305541231908302716936) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 70926889590897) (lf 792714901499232276) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122606218076311) (lf 1144021519413788718) (lf 122606218076311) (lf 122606218076311)) (node (lf 34638576050203) (lf 837764096207568940) (lf 34638576050203) (lf 34638576050203)) (node (lf 13282196226605860044900) (lf 846751502642413576) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 846766893926006820) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3342701) (lf 8191246184813662093372) (lf 1335435)) (node (lf 97318121824393) (lf 1135043458626453624) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362575921) (lf 76969236611084) (lf 4362575921) (lf 4362575921)) (node (lf 2023603) (lf 8560136003903971360780) (lf 2023603) (lf 2023603))) (node (node (lf 401423) (lf 711654512359882780) (lf 401423) (lf 401423)) (node (lf 25841409253391) (lf 9150359765465805717532) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973385237) (lf 1071946878650048548) (lf 5973385237) (lf 5973385237)) (node (lf 2072701) (lf 140746078633998) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 963877533915988008) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 9298023791147809767454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15504007331) (lf 1044909887320080392) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 8707754996888236507156) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 1026922978950807610) (lf 1335331) (lf 1335331)) (node (lf 33539064504349) (lf 1035923579323858990) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315742763) (lf 693631310173945868) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 8707709969688055742500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 1071986461069115480) (lf 9463472261)) (node (lf 32438747504683) (lf 6862963498122637312024) (lf 32438747504683) (lf 32438747504683)) (node (lf 1153027620096901296) (lf 135799081992204) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564565) (lf 8707863078881247084556) (lf 7852564565) (lf 7852564565))) (node (node (lf 46731190542357) (lf 963856091493089308) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 9297969746852769595420) (lf 3288719405) (lf 3288719405)) (node (lf 1108003719927611542) (lf 1044933531652653104) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224653501) (lf 108857557303310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 237595) (lf 864785695783780396) (lf 237595) (lf 237595)) (node (lf 1466519) (lf 7822203205952626606120) (lf 1466519) (lf 1466519)) (node (lf 1099008067021611234) (lf 6493947543058389352456) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3391763) (lf 8707601877799440515098) (lf 3391763) (lf 3391763))) (node (node (lf 99517413499043) (lf 1026927930309902400) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714830349899919622172) (lf 954868681635692608) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13429788193594314407980) (lf 6936642381429482881036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195205) (lf 846773490995822634) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 8412670144302153367576) (lf 59926403964941) (lf 59926403964941)) (node (lf 1908935) (lf 98416222961678) (lf 1908935) (lf 1908935)) (node (lf 974935) (lf 1044916484389896206) (lf 974935) (lf 974935))) (node (node (lf 7822230220957885309074) (lf 878296495940796446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 91882494649641645491191848) (lf 1035913683719208988) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967070931) (lf 127555362160728) (lf 14967070931) (lf 14967070931)) (node (lf 141304358887647) (lf 1071986461069115406) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86322065875085) (lf 878304193596047406) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825541145) (lf 9150449844055423057960) (lf 3825541145) (lf 3825541145)) (node (lf 9076870068535266394310) (lf 9445471630853560107016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 9445579727140221845530) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 1117009268907638868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472877) (lf 9150611997831264501844) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826438291503) (lf 8781343810401557757964) (lf 69826438291503) (lf 69826438291503)) (node (lf 3342667) (lf 1044957166320730154) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 1062946276331159600) (lf 286739)) (node (lf 57727649128485) (lf 126456924340326) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575611) (lf 98415417606152) (lf 12953575611) (lf 12953575611)) (node (lf 13577380161132323209264) (lf 1152998479011069964) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9887652997285959254020) (lf 954870333587488792) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 756690506821730332) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 1062947928283119636) (lf 7449731087) (lf 7449731087)) (node (lf 8389615675) (lf 1044925280483049486) (lf 8389615675) (lf 8389615675))) (node (node (lf 5972893717) (lf 1144001176099864606) (lf 5972893717) (lf 5972893717)) (node (lf 31339638464533) (lf 8486313008707584557086) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967070879) (lf 8707493781512778776584) (lf 14967070879) (lf 14967070879)) (node (lf 14167680481138641338432) (lf 1153002877057581076) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 999903581552459926) (lf 954870335466537012) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001394393243) (lf 9298185928430976794668) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638257893) (lf 8781496930589865377800) (lf 15638257893) (lf 15638257893)) (node (lf 3440943) (lf 1062939679261016100) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597603) (lf 3309935) (lf 1062952873400926268) (lf 1597603)) (node (lf 128104984289445) (lf 5829873772398985314328) (lf 128104984289445) (lf 128104984289445)) (node (lf 96718788228421268288241712) (lf 806225706555179020) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1859795) (lf 891789697939456012) (lf 1859795) (lf 1859795))) (node (node (lf 401417) (lf 774704907143184412) (lf 401417) (lf 401417)) (node (lf 91277957943850287122169894) (lf 7822203199355556839452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134154714497172) (lf 16576610346) (lf 134154714497172) (lf 134154714497172)) (node (lf 8658067573) (lf 999895880608120846) (lf 8658067573) (lf 8658067573))) (node (node (lf 85232590957989897477251082) (lf 1035935127954047016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857884217955877012) (lf 8412679154799943008286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7315726437) (lf 5682263782215928414216) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 1071938082557329428) (lf 3514795) (lf 3514795))) (node (node (lf 1017911383462019235) (lf 107214866874426) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723570860061) (lf 8412580087702768582708) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 846753699786244108) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 9445624768634053771300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 8781713156148537688168) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 9297933715856727310360) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 21744091220) (lf 1112511163147206668) (lf 21744091220) (lf 21744091220)) (node (lf 16712114405) (lf 9445777877827245113356) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980732527781374738436) (lf 1035935127148740636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 9150422815860589019164) (lf 4362477615) (lf 4362477615)) (node (lf 48934106603545) (lf 1071955129416925232) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609606975676) (lf 1153030364848504846) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946378253) (lf 1026915282369413164) (lf 1946378253) (lf 1946378253)) (node (lf 1368215) (lf 9150368779262130241576) (lf 1368215) (lf 1368215)) (node (lf 1099008066820260004) (lf 8559982879317617229832) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195157) (lf 1062934181702877210) (lf 3195157) (lf 3195157))) (node (node (lf 95119098552453) (lf 1116998270033264704) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115557187741) (lf 1026926275673751616) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307900350637) (lf 8559955859918876213260) (lf 130307900350637) (lf 130307900350637)) (node (lf 3342661) (lf 1044931877552914474) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098481635332) (lf 3309953) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 9371900836136794882072) (lf 33538393350157) (lf 33538393350157)) (node (lf 15570878600) (lf 98418102239246) (lf 15570878600) (lf 15570878600)) (node (lf 2023639) (lf 738675003700232206) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 1144000075715706908) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846119067) (lf 140749501890648) (lf 16846119067) (lf 16846119067)) (node (lf 9445881521099734106334) (lf 6493947549655459119124) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 846763051944411276) (lf 963877534318641198) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622761) (lf 9150611973642008690728) (lf 12416622761) (lf 12416622761)) (node (lf 9076870067985174806694) (lf 999873890375516168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 999883785980543002) (lf 3309861) (lf 3309861))) (node (node (lf 6912548903) (lf 1026938375871692886) (lf 6912548903) (lf 6912548903)) (node (lf 139100905971869) (lf 1135023662652325972) (lf 139100905971869) (lf 139100905971869)) (node (lf 140203773452463) (lf 6936714439023520940044) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211609) (lf 1153049056546455594) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 8707863098672456384560) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 1144040762276560998) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12819325103) (lf 806241099449761800) (lf 12819325103) (lf 12819325103)) (node (lf 111830139851395718072385586) (lf 8191147079233580695564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 94568470126730) (lf 1035935126880305176) (lf 94568470126730) (lf 94568470126730)) (node (lf 1062946280693858444) (lf 6420241642551826022428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698602707) (lf 1112485875318915098) (lf 14698602707) (lf 14698602707)) (node (lf 16980599019) (lf 96760244813838) (lf 16980599019) (lf 16980599019))) (node (node (lf 84122774184073) (lf 783718703467708456) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337364) (lf 8412553054010376405022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1144036915530088606) (lf 693629111150690312) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17249067257) (lf 8191147083631627206676) (lf 17249067257) (lf 17249067257))) (node (node (lf 253981) (lf 1035935128759353396) (lf 253981) (lf 253981)) (node (lf 1126003273486450842) (lf 7822284274044454305838) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15638257833) (lf 1071931485487562760) (lf 15638257833) (lf 15638257833)) (node (lf 3326257) (lf 8560081973902582349860) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 8707908141265799938108) (lf 2483101701)) (node (lf 128105521225897) (lf 7822131139562495524888) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171377) (lf 135799081615372) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007157) (lf 8781541968785162420236) (lf 2007157) (lf 2007157))) (node (node (lf 82814444134824463330082835) (lf 810733704162213916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131404458762415) (lf 783712104586002460) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106587207) (lf 130849266098218) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566573) (lf 1153018270220419086) (lf 8389566573) (lf 8389566573))) (node (node (lf 8043492070650799079562) (lf 1116999921246863400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 319511) (lf 6862963506918730334248) (lf 319511) (lf 319511)) (node (lf 7315693605) (lf 6936642379230459625480) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 9445777882225291624468) (lf 3293449) (lf 3293449))) (node (node (lf 55528894308389) (lf 1135014320964337722) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221912093) (lf 9150620987438333214772) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941613) (lf 1044912086343335948) (lf 1941613) (lf 1941613)) (node (lf 3326269) (lf 1153011673150980132) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350187) (lf 810731503327019032) (lf 33538393350187) (lf 33538393350187)) (node (lf 178127595274244) (lf 1112516660705427468) (lf 178127595274244) (lf 178127595274244)) (node (lf 16980549845) (lf 693635708220506126) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516071190675) (lf 1116999920441557020) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 9298023790048298139676) (lf 62125695672361) (lf 62125695672361)) (node (lf 1549287205854937112) (lf 1112516663926652988) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2089087) (lf 130849266401294) (lf 2089087) (lf 2089087))) (node (node (lf 237589) (lf 107213927350316) (lf 237589) (lf 237589)) (node (lf 1515577) (lf 8412526037910170271784) (lf 1515577) (lf 1515577)) (node (lf 61029942616135) (lf 738665108498317320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490073) (lf 8191147086930162090010) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 1144019867797536832) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021045) (lf 1116998268758130752) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307833233580) (lf 693631311247785996) (lf 130307833233580) (lf 130307833233580)) (node (lf 3260743) (lf 103359999082538) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778629) (lf 878288798956634136) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723173) (lf 6862900449926877265948) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972554) (lf 122053777408014) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 113643749955258445950943288) (lf 84668301131790) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893331) (lf 878307491057238046) (lf 10268893331) (lf 10268893331)) (node (lf 105564995961004) (lf 6420223629252828135454) (lf 105564995961004) (lf 105564995961004)) (node (lf 191323345469524) (lf 1153051258992459884) (lf 191323345469524) (lf 191323345469524)) (node (lf 9408965512754617893054) (lf 6493992585651732906004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103364630315148) (lf 1035935128356700206) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953526425) (lf 1134999473396514856) (lf 12953526425) (lf 12953526425)) (node (lf 57731273498665) (lf 1152996279987814408) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424553) (lf 1153006175592841242) (lf 3424553) (lf 3424553))) (node (node (lf 11342766215) (lf 1135024766928781398) (lf 11342766215) (lf 11342766215)) (node (lf 9298023808194401697948) (lf 9150621013826612281444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139654017630382) (lf 8560027917512914272268) (lf 139654017630382) (lf 139654017630382)) (node (lf 3178845) (lf 8191201142220318539824) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 9445777897618454413360) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 138551552344176) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 17114325167) (lf 98415418212360) (lf 17114325167) (lf 17114325167)) (node (lf 2007251) (lf 9445525676248111906828) (lf 2007251) (lf 2007251))) (node (node (lf 122893) (lf 1134990678310223896) (lf 122893) (lf 122893)) (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 806241101328810020) (lf 1744981) (lf 1744981)) (node (lf 17114816699) (lf 122052099260430) (lf 17114816699) (lf 17114816699))) (node (node (lf 101165338640532) (lf 878304193193394216) (lf 101165338640532) (lf 101165338640532)) (node (lf 103915996881045) (lf 8412580075608140677150) (lf 103915996881045) (lf 103915996881045)) (node (lf 7181492323) (lf 846751500762988552) (lf 7181492323) (lf 7181492323)) (node (lf 141304224751809) (lf 9445525680646158417940) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 237593) (lf 1144021519816441908) (lf 237593) (lf 237593)) (node (lf 35738222026797) (lf 9298023799943902789678) (lf 35738222026797) (lf 35738222026797)) (node (lf 16712016041) (lf 8707908112678497615880) (lf 16712016041) (lf 16712016041)) (node (lf 3473717) (lf 7305757420083579682852) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106501) (lf 3391859) (lf 1062958370959065158) (lf 106501)) (node (lf 8560081976655523119240) (lf 7084306412609045069848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933595545776) (lf 891811141905858572) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121131061) (lf 1062926485121859596) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 864776899690758172) (lf 10403111059) (lf 10403111059)) (node (lf 130854635831471) (lf 6862999529118679597084) (lf 130854635831471) (lf 130854635831471)) (node (lf 103367511432038389123694614) (lf 1112497971423395888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224768189) (lf 1044938474622779406) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1286173) (lf 878297596391964716) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 774711502401011752) (lf 1515687) (lf 1515687)) (node (lf 134706081112293) (lf 8559955857719852957704) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326221) (lf 6936714446720102334490) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810925) (lf 9150449853951027707962) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727060930605) (lf 5682263784414951669772) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440961) (lf 9445777891021384646692) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 8412580072309605793816) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229558850871302) (lf 1071955127001006092) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16443416757) (lf 846758097832804366) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 1144021518205829148) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477609) (lf 1026906484464451612) (lf 4362477609) (lf 4362477609)) (node (lf 745555) (lf 108863664357446) (lf 745555) (lf 745555)) (node (lf 115457138711704186634616894) (lf 1071978764487606286) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537050976269) (lf 1135014320024813612) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639541) (lf 837761897184313384) (lf 8120639541) (lf 8120639541)) (node (lf 128108608643239) (lf 738665111585325064) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277083) (lf 9445525683944693301274) (lf 3277083) (lf 3277083))) (node (node (lf 6641602578041397330052) (lf 1026937276360065108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557138605) (lf 9372062987713613070400) (lf 106115557138605) (lf 106115557138605)) (node (lf 1957999) (lf 693631314334793740) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 1071960072789655594) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 783709907374686232) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 711654510547943452) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794187) (lf 135805524606990) (lf 1794187) (lf 1794187)) (node (lf 141303956185273) (lf 1071941381091704846) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671546515) (lf 1026927928028200990) (lf 10671546515) (lf 10671546515)) (node (lf 483379) (lf 6641611579735509680158) (lf 483379) (lf 483379)) (node (lf 191323345420316) (lf 6051162634893771505672) (lf 191323345420316) (lf 191323345420316)) (node (lf 70927023841345) (lf 8560027921910960783380) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6375596055) (lf 1116999921649516590) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 7822230229749414133804) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642341) (lf 8707655911099364409352) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195179) (lf 8707908122574102265882) (lf 3195179) (lf 3195179))) (node (node (lf 11745419399) (lf 125357412712548) (lf 11745419399) (lf 11745419399)) (node (lf 4362592303) (lf 1135043453861691504) (lf 4362592303) (lf 4362592303)) (node (lf 70926084202601) (lf 792710503452721164) (lf 70926084202601) (lf 70926084202601)) (node (lf 3342685) (lf 891809489148756016) (lf 3342685) (lf 3342685)))))))
set_option maxRecDepth 524288 in
private def p31710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446c43a8087002a00741bb8375033201f443f80992166347243aca2112060eec47a911b11d2110c8af8875088a103c478824711ca0f948ad88a690eb021c00a801d06ee0dd443a88e100fa01b4681809f1a39446e208911aa2bf021c74b915d813e37fa481ca2107761a9c2408089010e14648a8915b11ea229c0ba83e5120623942ec85bf1c36027c759515b8112021c0a3815b1bb10e2e17f81290715453617f838a944302240c6851922320eec353914f0f821d5c4e5484d81120d0419e818a8f8302248a643bb8776453c38586ff0f82446451047c18776453c385819d12050eee0ce8089010e1be428c818d22aa1f04487884d22b210bc1cd83bb02ea229a8acc0890a3206341b0835906ca0d8c47088ed120e21d4329859f0a9521363468663011214640c691550df21eec43288630dba177c15e88e90bca240a3e0d1550df2021c3d0871711e2240c483868f074619841b28639085e1efc3e0884f0f86213443086770d7616142bf85b70b7e238447e88e522af074414b515587fa100c47887a1121d454e4328862a2a302248a88f5702f63aba8a8c08902fa060c73947c790b21f1a8a7ceb7010e027c70f514d882611141a0818aa16f167c85b514b8e7e1ee43e75149883a0ae41a7818aa28f06740d188748f3b213c3ce514581920c5a3d6c8650f59450e15387a2914707d415c833d0479226e44d8703114545068a088bf033a229a8a0c197034223d289fc089227b0f5c86b513b83f215aa899c411226544e629d8634a26f441c18b50f58cd20df487a513587e205d2899c1f505da0ae2898c6690b361a0a897c1f505714426330835f221144b60fa82c0a25718ac3675115883e17ca3f5c6610c7a12f433d91210fd541c619c90710ee51e8620d91148e631cc43d0431785fa0c5a377c66b0d2a1bba894c8bf0e1a2342893c089031a03e4289818b11ba104c38188be8e5f022404383e102dd04563978114a24b0c141f1836d0cb20caa879c089010e43ca891c8f50e1a240a890c8651091447e88f87090e0e272a88fca1d0e1a274a887c3690cc2443a88ed10d043d1de641c8778a237111419f82b8a233022488bc5130319445604483070d3e0e62889c7bf2223213c42648538caa1b3a397c72f10a50cbe182832ea1ff022418390fea21f087c33d910d8ef220e4428510b86d2198417e863f0366442633d8315220f1e6c425419181f2104c0c5418d831a0d2c0c84ef1829e3bc2882c6590d9d440e39887c0a20314842a350ff881e0e4240cc839103143f6334864f21f60cfc341483d8cd2194c1b986828e671ccc41e8616a1f714842b550f98f7a1e6e42f879aa1ef1a7c37947a38e661e8c19c4777909e1dda409c865102543d63268682906f20e441b50f387d205d2878c62d06a943be34a8634a1db197419650eb8cd6107c37986f50c5a0ad41aa4a2b850e1b3a3abc7570e161bf44eb475793a61c14515472f8e5e1d5a874c3070cd61a7c31a4941928206d40d989929283253c0db8940a1cf0c14194432d860a0cb2870c08721c243968718fd104f237fa871c25f04c2386a7e3c27b1f8d0e2617f8388a1c3021c86fcf991bda099c7c250dd90ca1faa86dc6950de1436615f8d731a1e09846804d73857e09e412f8d72857f021c67f8d5704ce359215ec2bd06920afa3a9c7cb0dab20b43a94327860a0c9a368c6d50c361b4286bc3070d360e5a5aac36506be2d5286ac6690c9e42c2869c6550da618a42a450d1860e0e42855c66921a1154632b86d28a9719a485544478cda07f42938568824b152c30e8550823b04941a0811c8887111c19e8442a1a30df43288686a19f0dec091834f0481433619e8349048130065eb8bff0dfe3002865c65b0a8d432638d84150de5431e1bd8242a18b036c861c087009a024a860c3770245206e21d843506a916263e685890e571cac40d4095810e0a3c0278094904320843e4c8470f9142fe1bc8688a17b136485dc7c710b21fba3d3c2b306721e3c42787a6a17319a485bc37d0d1112ce297860517f112b6256861f096542d630d862b095542ce05780a91b591e4641c8790a10b0dec842424583f215b211fc23f067e0912858c37d0d0d42be06f84aea15b0dfc34450ab86fe1a1a854c2010a4215a2853c64f0d014296303909ca147021c04a424b810a092a850c8570ef9427e297803908a5427629785c4a1370db422050998502025284bc82d0ff5425629b8452a12714dc0228452a123195431a47858e561e12847c02f004e42362d58482a117011422981bf21131f343b7c8090edd421e2738634a10b03f40915083883a0d52840c5ab0bad1dfe42c877ea0d741ac3bf507f89d6120a83ec5a90546092a83dc64d0d0941e61bb84448fa3215c3e847358ed2216439a50778bfa171283ac5a70b8941ce19c879920e321943d1506988421a54834506f8506175a3a0c8570e8141b642b8758a0d721643a1476b908e1daa25ec491097941a633585130e261bca833c66d03f20d52832c6470b7a416a831c377023d418633585ef20bf08042b74b758bc607c41574b7396ea2ff42c08b7296eb15cc2bb8b74975f0d7c1b28baea0bb07e42b4505b8ae6147429c505986b20bf40dc83b10629415e07e84c4846f08dc1148354a0ab0194232505386b20e7421741cf8a3a15720e1c1c3039e00c233ac6610ce9) (ReplayFast.packedGroup 6 0x198c36e412b810604aa098c083026104be041812e825b020c096431585fa0c5218cc2fd0631026e040809a8f870ff4829408f80fe023a3dcc30720f51d1e3e187468f271f0c3c947898f861e223bdc7c30ef500463dc80108f6f1ee43db47878f721e1a3b8c7b90ee11d8e3dc87628eab1ee43aa47458f721d123d4c8590f511da642c8768816f202c05b480f90722042404c85f107d1cb642f872c9003217c42e47f390be203a3d7c85f0f5d1e2e432878a8fe3202443747b590121ed23f4c82d0fe51f9642387f08fab211c3ea449390ae124a3a5c8570e951c9e42b87268fc7215c4004617908a185a3f0c8430c2d1f7e420861689271fa424944778fc611da3eec7e108ed1ea63ef84768f4b1f9423b474b8fba11da19cc7a906711d263d28338816f1d2405b47478e9602da396c747016d004639680108e531ca400847278e4e0042898c52f0072458243ac66910e9242e205890aa1fb19b489d41018932040286dc66b21b543ee1be91308b1b163487e50c98cda43ea85fc66b21912d561b48b54a14f19a485350b18cd242fa854c6692161417e33690a8848b19b41224139811204e209ac089026904ee044813a827b022409e44658892119282ac44920a90e661838398872f0c1c1cb46f78cd61bda378c66b0de104de0448136893b112c24e4097810e025a048c08701211a1e33486868d0719a434146818cd21a0237ac66b0de9030618580c086570c14195456b8cda15aa82ec66d20bd15be336856e8acf19b42b350598c92416282bc66d20b915a633685688adb19b42b64529889a14a20d7c309035d024e04380928ebf19bc82b44c38cde130a265c66f0995131633784c4899319bc26446278c4e1d7a86ac59b21a9201e4168806905f2024417516380be01841aa516188a620842e247398f721ce20f4c6b909f507860f4801903c1457e24a84f0a2b70ddc1b680e88f570ce43e187aa8eb721643ad515986ea10f28aac15b028e376a8a8c27304b638023fdc7fb105a1f2a8a7c4a31da9410e2519042a2931a741c8511f8d72171a3bed11f0ef944d61bb9127023542b633490ac872b0c1c1ca4393860e0e4a427c20f05cd1d663ac80cf10ae1d32263c66f098d205e42788168f2f1ee43cb483f907e185a593c0f9083a062a531cb270332298a3d8d06d0f611d3e42c874ea24f0d2c21e512381f243023a8c8470ea144863ac911f90ae1f1288dc483223316cc2d88634a1ef02d406650b78c3a18a436950b38dce17d283dc69b07253f062268634944b0ddc21e49d7878e1df442b87b093a7428440e47b3905a1eca39fc7b90e7d1d964168764939f188436949c1a12e13ea4dec15d09f526e6337866b0a2d261629785331f811d7e1a286310ad116262c484528d8b20b43af46bf8d7e1b1431a498184fe0bc24bec5c712d320943fe496186160c24018495983de073a412c8091049243e1bd81228203040426246f38cd6106c87b43918cd61bca194c30707a60cac194839100a2071c05d803092171a3433186fd0bca1b72483c30501b20dc419549038112227e183889e91e3447c4e78a250e162862476c1a911d314cc84548e5811206323f3c7e708ed227e20c83909137105421f46858cd21a12444c89b11d121fe33490b68d1319a434443c3878622ec1d688ae87870ebc1e189448f83229c04c88b28eaf0ae410085f0877722243ab83bb113e21fc48585190f81227e44487570e421f04221911b07ce0f44474915f1137239412388f09113226c0cb8888913745443ab889b0a32446a44dc757077643cc4c0915f0a32110c1f283cf12ba091c4da48898eae0eec46c915f0e42110c88d83e707a222cc4578247117521fe1dd8089031a240a431d12110c5207e42c881e8eaf22241dd875710fe068c44f487f8eae22244768089031a213443f889b0a32453a44dc6f911f2068c44d48f98cd241ea3abc8ed0112063443f83bb0a32453c47c8757143923e604488ed031a456c28c914f01f2062c20c834d111223d443f808710ea457c47c8703224e26144dc8175048e0fc44b048f98112021c4be89b111aa091c0ba83f112b1222647688f501120eec04389d312d223e444480f9031610644d0915f048e456c4a39135117d23e647688f512d20eec4e98089010e457c0cf88bf02ea0fc41ee8947048e268247ac089229123b643f83bb08fe23b48a788f913a623d44eb91510a2e19bc0cc888910ea273c38089ca91f3453c1dd819d121e242c38189070cd221d48a348ed91da23d428c915091db451c37c83bb0112021c28c915122b645644859155114e1c740b88175120e030c06d80d9073623e4476842f0c7a238687c831690ff446443f91190776238438985191207454448548e191c244641dd8903033a242a481d14f223219ac43a89032246241a481c19d11c3446433583bb0112021c4e988f50e264544288887511c227044e784cd22b626f445f80db02e121fe8a38889033223d243ac37f20f51e860448413020a062a1ddc87f10ea240c8a783bb0d4e12040448087004e00548ad88bf02ea05c40cc888901b2447c4e589cf0eae19a485690b70f4216640f283f51443175414b48e181123ab40bd8f5490ff240c43f8445082a110c43a8089010e065c470817b013e3762470d14f0d4e1ac475988e111ba1bf446848e189020f942ec487f9206)) (q (ReplayFast.packedGroup 6 0x2dec1d083a716f949fe13d927ea50f0a0c91c4b7b95362dec1d98b84a50b32141888c9ea507098c1378fc71fa13e967d28e12a50309e41338f86a4ff098c13a8f8e9f8f099c7e340fb81ea1faa07bc0fb01ee00c20e0c20f0622070293ec76f037549ee84481c0a4f3083c1068d3ea4ef015402c8d069bef37dc29b8e4aa4eb1cc430b527380b2122404d51e78c7e479a938d111106949b632286baa4d715f457352638f5a216a92ec47d23f319b433585f09f7b01440714fb18b1e43227d2ce17097238527cbc7c723253d1604291f89dff016422f4d639ac63e5c0538e8e9ac7498c7a28eff24ba49b47de926b1ac6011c8518fb1050a12948c98fa50f961ae4937d09709fd49b693192691ac649ae0518e8ea4d3011c8ed5265850a025a437c4b909fb016422e40d390de034c1d484fca2e7138c8b94fb9894a46127c6c7fb09f93d169328fb924c6013492e926b1f7a430c8ed90a302da059c7cb82531f4a3d147c6842709c649a41c1812f0ec21ed41e386b50a323efa935d263218649ac0b38f44a4d7498c0268e8f2146029c7cb82851f4a1ae47c6925d09c649a4933c38324cd49a60bd8e8e8f6f1edc3ff5265a4ca3ec2933c12f09f61d8c3ff5265a4c6430c0b38f4524ba4802931cdf7013e3a3a930c4510ff613e292ed25d02b637da92ed25d027e430a92ec13f1dfe49746fb81551f4a025c0498285008e3e5c0578d62a4bf0cfc090525d82a63bfa18dc1190636038a92dc5a7049d496602b845ca4af00e441550a98b3e42a292ac2010ad1494e34a92518a2242fa09cc4eb0271493e018896103f60d52841c62d0c460804841524d8d2e1a64241524b88161b72924c575039d491e32690a8a48b18fc33d52438d264532920c3e1088148fe34686dca47b0fbc483523b8cb2241a91cc5ab0bb148de34a8390a46b137427d52338e9620742e34811809e2042918c7790f3d477e8ef8846a45b08649168538a45f11f42eb522d8fe61dd2915c677222610ba914c4eb244f059c423522588ee425c27b52238cd216828d2c5dd0bae1a5c8d2522184f23f7290fd18509ba47628ffc111019d1dc63b888268e93217c2d291fe8e5b1cb43a441bd835206f288dc44922354256022877d21294876297860722c1486e2758192a43316ac2fa51fb8cba47ea90bc3930d42120a90ad17d0a0d484e3039130a423128c8f543958d360e528f7c0830b4e1f9c3b1878723dd483e84481bca14b096c852520d8072482e25191d70ff61142904c4050f4d007e00f80e8a40f148431a477f8eb61dfc8f7d1ef02594816022853708ad480e2d3874aa403128c8f5800322cd47fe3ea87dca3fb01340b38092a3f7076487351f98b4e1ea28fbc5a704b6092a8fac5a7049547ce32d8634a3e305cc04951eba3d611428f7c00f049547b6254919323d71fec8c251e98d6213fa8f3c35f0ced479605a91d1808647428f1c0b5238d478634f841b0de1477e20c813aa327010c8c951dd90021aea8edc289214541ae156906aa3b3425c23b51d7894613e28eac7c908a141de2d29076a177114485d84d6a2cf138c8e3906d22cd42962d390a48917122c3a551d386e20caa8e8c4a723721d4c22851cfa352023a3aac7550ffd126624c84c6a39b02ec09d51cb890604ec3508392a393072c01851c782fa139409651c58b52092a42fc48710bd470e20d869f0725470601081e4a37f1dcc10f508d889242328dcc4a7237146f60338354a37702d406751b9821e033a8dbc5ab20ff022483f51b586e2048a8d9c04701251ca63c28728a3630a3c0278090a35f0a2404b40e78ca6039a8d6c0e30cbe03928d5c4870aae116a8d4d14b08a5469e2d791a58b5a18d28d1c0e301ca197c87351a18cba0cba8cfc1df03c61514195519d8faa1fe28cdc4b908b942be2d481a9215d45f63d4880281db121c8be40e786e61a1200bc0ed002e039a8ccc4ed0c69465e40a87f30a711ee620b87b8a0df16ac83751958952033a415c4a708a120a62f4882910561dfc3ea880b0016117a8c9c4a908a1464634a86f6a31f106c34f86f6a27314fc89c518d808e428a8c5c6c508ed462629585d68023015c00887cf08a1461e2718130a30b137427c5183a30211428bec53322f946063e887c4a2ff14cc229517d88a6155c3e287d108bd45ee2a085d6900f141c2c5c8070fad161e2c581b50b0d45e632b86cea2ef013c1408090a2eb14dc0d485c913a6092a89dc043227545ce05a814d025941ae04d906b0495172e35886090b9545c632d854ea2df06a4125516d92b21f128b5c063006145a635886090b8d1f963f287f8a1c7438c12551678fee13e28b2d16300f944ee2e2882120a544263aa8826a1c71e1c3f3480990122052857c2ad049542662518450a0fb06ac018507b82c200ec04750538952115a4acc4e30e9521be2718865816a04c242fc55708bd217622f85e90fb320bc3ec48578096215a42cc22d05f5215e116807c908f02ec09b4845844e08d41aa484381f2048a420c63f22111fae26687ea907f19944ac483984aa438a416c65f215d2046043909884930214124424f810a093a0e7c665039d1576332855c84a30214128424d810a0932405c08520f90e3617f838c897f199c25f44bd8cce12f233cc6610cf119de33086768cf7198433d46df8cc61b7a370c6630dc11b6e33186da8dbb) (ReplayFast.packedGroup 6 0x2c9e0448b26a5d7253c45f8015004e078c17d90e0a5c7027c74891bd84ce3a0a89fc63f2379436611681e29f1719343404a1d8bca1c14349924a9343383c72982611bf92626347914c92071a3436f401d929e224c0438027002a007449481e300fa01b486c4399882e0e62444c9fd05a20b94171888891e3105c2fa48bf858e0b6416a888992e22714899892890f702241ed90d68e7b1eec8a986dc829326844c483b5136900ee01d839b010e02240ba88888077052439e8889010e00ec71183eb10f60f840d1894691131cf404380890076377c6d98e0502924bbc45788711112388c1ef81a3117d22261cd83831176240c975473d8076021c4448f8b1b9602246ef8a1d1c86039c39e8a1d01ce00ec0438e43227e38fc4448f8b1b9602246ef88f107c205049794a1da5e22224043803b1c0a44fc71f825b1c2a10e47c5825325ea28742e092e313f94bd64448087007644fc71f92f11c0a096c70a84391f16094c2df85bd25c62812979c8d10b7e2362978c889010e00ec702913f1c7e096c70a84390112377c7c58dcb04a60fbc0a688d10b7a232c971d12905f544fe44482530902176436380e70076021c72188891f16372c12980891bbe12042ec873da24a0fbc0a6873c91133e2c1298087011200ec6ef8e050902388c12e8265070637cc71f917b1c7a17642eb8659227e44a444492f313593e2e043803b1c0a4bc471f92ef04a612042ec92f51c464b8c1f783e31f16390a97ac48104a6021c01d8e0525e238fc2ec913f0cb2175c0448ddf04ba0e0c6f989ad22f6074c71e888925e724742c289b0a5e309941308df3063e388a977c087011200ec0a38ddea5db0d3c16052e78d261b7a8a3c1831edd44a61b7865d03a60cb27c5c8bf11a21c3407388d49e9b194c44448e988261102444c3730d0d02861b9865321cd00ee0a4801d0142027c74e8889007623a412c825f1d5a215c745403b807600f4731831f1d1523a604f88890292005400e807d01424b9c047873b0f9223a24a2c1a9037523a6240846d1da645fc2298e8b0a5614bc0e68ed5115e0fbc2ed4889813e22160548d228e7b44a446a40a182920c3400e873d1d763f5c050809d1fea361c42b846d1f4240b40d4825f11d11cf60a4801d0e7a098c13a826f1d3a3f2c7c5809d10ae35b239ec09f1112052474e83830e7a23b44a290ff1206451c4a3473d8112005400e807d0e7a348c75692ed00da3d3444252ed811224747a6d0ff21a2105c17c48ed8902021c1b781cd0536439c32e86590ba922260a48089003a39dc7a688ed04b2097c7aa8f4110ae2222476c0891e9a39dc0a4830d003a028404e8f551a96215c2368f4111da3dc2973c08902864b9a974c3cb21fd4b8e24092e18d8e176296ec2610b520ab48ba41498112021c0a492dd1ced052697080f902920364044818b083a108497692e325c2022407c818b0826052406c841d084206349768143117e237404f92e911b21bfc28c8ed8a5db12040438e051b66051c45982ad0bea3902970c14901b2021c97092ed1b6605ec0a388a6a5db4b840a480d906e24bbc0a192ed114e4b7c28c8ed925d2236435a8ebb06460c7c3428e8b11aa097c38492f0a5d3052406c913f11760e0c75d831f07da4ba474552f1915e0f7c45f52e984be22ba970c0891cee021c96ec09f1bbd222604e8d4a8e7b02840558d2282934b844448371023e03e497492ed061a042444492e106e2047c1a580f925d24bc497784811cc600ec05a81492282033445391250daa4b7c39e92dd0a323b5422082870bb14bc697680ad1d594bbe74e92ed82864bae0bd88a6a5d30224973c09f1ced4b96044808702dd4b8e04f8e9ca5c302240438170a5bf05ec0be8ed091130dc404480871b9638146d98ddf25be047c08e834b069e03e40a0817b114e0f841ea83eb11120ae403d82faa5bf021c0448ddf1c0a372c1b8832b1c46186c1c1814b072e05bc45d52dd84ce023a96dc7c90fb94b66224844b2521226e1bc871911354b5e43f90ad00f94b561f28442901706a440552cf809e4b3a969c04f0516428a968c04f01254b3e1458090a59b0dc419352cb80b2217a964c0830b522562963c47b00614b163298906a553121c95448318bd21e1c41852c38a42159a960c4e302f604ba95fc785049d4af61c1815102614aee1b78326a5730c7c0ef52b7844a06ac0ef52b58172045c07452b38a8a14f431a52b186be0c6210bc36700da085a909c5a724251e962a0828f210111de04185a704ca0e0c23b87a50d8a1e14098800f24b54abe1488096a55b138c0a3812c83d3057426e81e8a55700fc22852a980ae117a953c4510ff613da952c41105754a8e3e688250b854a862a085dca53f1fe494ec7c9089d4a6e21b822b05f54826904824ea37b0d7c33c406580ca46f294cc219175b443433d4ad3882a4a4a529c21924620c62063cad314a6031c5d652978b06443a5d6c0c51759294e5298a30a52b11242414a5394a6032c52e529386ee1102948c0fd098d42161a5833d02454156487908520a94a3e8838318a383470403e401f8092007c03e44fd891213f2569ca3115820324569528d86223f0a945c6570d952ea628984210de92dee5bd8e8f0a5e3a425bdc5330a6e3b8254ec1ab08f211fc025806100610ede1db83bd07562ea254ccb7b25122a641ce8a9ca513))) (q (q (ReplayFast.packedGroup 6 0x47260ee91c8a5f3078489282faa5ef0c1418481e6a5eb08ac18e81e0a5e741742338568a50705dc9418174a5e3138c0a784faa5df35d41318d8ea5d7057c2538fdf811e452c2284f919fbe3ea41318f90a2e7138c26e8d4ca243464c89091729fbf09d412f8fdea5d312a42518c88a5cf464c8a5907aa5cb14cc971c1a91f0d47160d491c4891713742d4848aa58313940be812ea57b0c2c183813aa5731dcc3c582b2a56f02ec0b48051063e03aa95ac4ef23314ac633984d8a513006c01781dea50702ec09e52818cba439a922c61b0c521532921c3f502660fe2920c6c7246d488e3369222a47b19542a6523b81f2047a910c31f03c13e1e0228f869ae7121c6b941c180820702008c039002145d6130917492b3020c4ac43b7876e4a22076c04501d9459e0a39166a3cb05048f24a0586be2812909c4e32579483e0a392c0909b1c1c426486f891221ba8f6c0392131478e12d9212a3a70e6c9414fc784e63f1a18dc049063546ee13d9280a3370db4920517f808a45fa8bdc03722fd4556141917a816f0c0c05b474786061d1a829c04320a5210617e8840a22b104c94941cf8ae6073a87dc0492569085e1af8216a1e7012c95b4eff89123bfa86cc63f256140f61af9244a0631024921483f8aee20fa449c3e3112521d638e88749ecf196491e41018cde040267ac64f21f533362d4824e996f03e40c94ca78cba151a648d1150be11ca6394903098bb012c86c4c2380a24ae2394c7290102463461190a3012e0154019804d19220c0c18087270e9a04fc18182fd021a0332394cf67184601540538ccd01023174129830305fe0c041408289194e33d465b80370e52496a62ec09d18b93d9e0538ccd1ece40c604f8c5c9ecf094c17f830105fa49a41408cf5194e32dc92d85370f021dac02281be9e4b055c8f64ec58522428a716c4b9090a141a6c8c4a3255528265048e2d013e3b121bfc37f0d0916262ab8588941340c42518a091ece36443fb87f920da1f2422880031e4a4ab281dc043237136468798d91206246cc09f8a091ece40ae27191d69e4b28247b3817b1d8928268aa8a09207a059c792813f1d8a43cc6c8918d08da094c81d846920561224818810f094a14bc8c980430f8a1f2c3e887e9212e3bfc26c84f90af211d48b04a099d8a43cc6c892691411455687991b31b2144ce2519184a1ff035c0184fc188963f02879c0a31d8943860a091e2a15305048dd507d8ca21a02838c4dd090a1d2a7fec5f30bee10842d9851307213e1e90784529bab01340484d73810201643a44b2789ba122a504c0a71ff91ee61ed87b8940b085c88391e6940302ec09a49fd8892019c83e49dd890a466a4e2c6410d1e16ec35d49a78c920c5a4c9c089010e25c60ae9154929f197c06f91d29283036497241cf83e2178c0e749298c76160c487c3690ced23f62ef86dc91cb12043abc7570579232e3d68798917f097c1308e5290f71944854484d8c72161433b472f83da0862013c645062d0076426801d0902009c2eb42178c7e0c52013c01d0902175400e8283050e009c494887b134e085c4e287a114021cbc4498993074e43cc465489386da222632c90e68f431c7c1bc88f88e5f27f42c289fd21e61c84465872f0e02282483489408e5f021c81d8ec51c5a11b404e8d90842f21ec4d3801d13fa0a0c143802712520b0c2db836107fa1cbc10b8a010e1a1614308842f220620ea10bc71d10ea085a397c39d132619640508a01073a0e844c988cb00760cbc91d80e11126134c4ee4027803a0224043802705de0a1c4e281a102ea232a013c01d0902175a00ec01d004e2714426819d034623f444980f9121e08b411c81a311260afe03d90ce804f1cbc0438027002a1e84444894f03ce22fc870843913fa0afc4728239216228044b8827904c2383c3028e0892e3021c4b8825f1c7e394c4f6c6731c9525c67f88fe30ce63faa472c8e5015235ca472c8e5010e343c476c0a31b712396043827904c236ac0518d00857f021c9718da91bf237f40518605057e08e46b1488985de213644483ba8f4344cc4b8808721fe269c3d082ef05311e864c98087004e00544a781e7048e0e947c392211c011cbe1b787a1138a44cc9748971134e2134476872f129e23f4123841308821c844fe8a050b7e0eb47ee484da5d2269c8998971010e0f7c1f183e1129e2814465808d048e382c2df89fc8f430dbc0ce81a3034223f444988cb0d1303e406c811e832303640b7401d803a06444e28689033a23f2344c0890d12269c20c818b01f227b2344c087003a009c00a8191138a1e840f2829b0736264c4728501109a24a41b082df01120ff44f680f9164e062c08f812312e21084061806b03da282434487c30df21c0c37f8a0110ea2812344c7bf0f761e743bb9153062e087c973863f0ae21be43448a0093db00740c8821713891e86426821701f2047c06c81a11195085e0d18892832324a40448087004e00540c881b103ca0f7c9748299134e0b0c17582ff12e207b4202872f11fa1e84209818b13da03bc07c866711260d9c83882168e5f06640cb872f112506460438297053610c41f288cb032225060cb88fc832302240c580f9033e224a00ec9290112009c00a81e3003a4bac4a0819111f925064a78089010e25049718da902f637524a0c941032e1cbe46580d90e5d) (ReplayFast.packedGroup 6 0x20ac76a53d19d82098c75153c787064f1a9e7d29508dd4f362ee85d721020bec17a85ad0f424f2e82e85a08043027c0105385867a0b02442c64d0d9d0086010888508da00fc0ad808f0e761f249c28450a78f11c423981318262003c12751a5850e177436491a4910b4f1c44253c987d20bea9e3c021276300fc9d853c1813e4f1413d846d1dc14ec69d98d908043027c9d8802104c63a829d8c46d0042098c9d8537f8d6a13fa010c021278211b4010809f0152347a010c25326fe01249e393cb045a0c7c8de8c2325360bd417d90f3004210c49e4807ca7974dfc236809f1d1d4f2616081170b5647e49be53c7a6fe09ec236809f1dc14dfe04f937f0152349a9bfd37f013e08bc9e3537fa78a027c9bf93c781521ab29e2c09f04f64f0e0548d28a76b3a1c12f8e989d1f3a3c12f8ea0a70f425c89952ad82f64ab29bfc54124413a9e35e86348d5b346412f8d1a8c4b189425543c79d22097c751427b84f600fc1e3852f26fd0f1e04f827b1d4e4ed49c393c0870b1ab41c283c684f73a9c13d8267013e3a629e0c09f1d7d4efe8de82f505f6104440d9292a777039c342864f03c94df61aa82b505f2452e20a85f4856f0a6c17a42b5856a0ada753c09f0b6e3a9c9dd937d045a4ed48d4803f26fe00fc2978e6702a6023c8a58ed2a35309fc01f93ad244204fc8d4514ba29620aa9ddc09f27754ef60b48846a77716dc9da8ea7007e2dec9bf53b78ce612ca9dac46d26f94e3621c82faa37b0c1418481de9d4f027c9be825304ce4e3401f852f08a646f42db8571045a1f2c84b93b51cb6054c74e852f08a61f2c84b84a705f610e48f48ea6a76b08b49d6813f02d239c427191d71d3946f604f91bca71b099c9be846d013e3a8215bc2b706a94df69be852f276a4eda9bec0a9271a4ed405493b70a564df404f93b9a5ce34529dbc03f26ff4ecc229537da6fe4ed411780a92442027c9be53b584ce4ec605493b0a71b027c693537f815200fc9bf938d21264ece3e7873f27654e36054937f007e056c047873b0f924e3422853b382b6023a9d8c09f1a354ebe10981bc87f309fc1fc536f860a4dba9d6c051063e4884611802b035a432c07543f988720fe29d5c1a924b54ea68a986dea74f1c7407353a588720bda99dc6190c4619ac99d53a38b4a14bc2fc9160a7431df48e2533d8d664cf294cc36925314e7e29b9350a73b165c17c4fbf8a6e14bc7df507ba0f6452c829539b891a1d2a9ccc6b126794e5e3e586d501a945b629b8d62898345b48c9406580ca1304232539589a619ea9c9c5a50bf6170a9c8c5a50bf2170a9c7c5370a5e358a1f9c305060e0fca9c6c4a31abd4e2e26e8d88a5d700fc975537d9a3e00fc9be8d22a67b17ec99e530f8bf64c3a9c4d1811dfd488613f9220a70f00fc0b2808f0e761f2422984510a5e4e162518ed2a70705e404d5381a5ce399a898c5a50bf244c28dec279237901fe03f87cd0f8a1f3c412874b0e7e172427a808ea6ff09e41338d56a6fb128c0b28fdea6f70adc37485f6a6f307fc92753778d6213ea980c31f260146a6047852b2351446623e849d2231427682285331f651f862d285f9213902de05b87e0a6eb11340d68030a6e7160c56f53718b4e17229b7c36d06a94db62998f86a6d71f248bf525d84d609647c749b9a4ba26e29b4c4a31f1a47b29b3d0b50aa14d963fd9132a6c347b427193609057010c4155363822205340675361a6961f129afc5fd0b4a464c410930ca6bb17bc2d0535ba3261fec9acc4e30952053427c52e38a6609549715203810a480a9abc38315354d562d38d00a1b71c5486d49db8972276a9a9c411087d033601c810d06220554066908aa1ef0514086831121ed4d46229934f904217229a6c05713b92c9e2d28b26819b003c066534b8b4a121c3a55349894e42a28cad1930ea646529a3c157146548ce13886b924651ede3db83c8a617169c132930aa68b12e49905343a32612a40ab926fa4de1f2a350c6a1072d4d062b28464a67f05141c192c08b8f169c12d85c6891702142455329809e4ca299ec5a50b8d47360b391cca32f14748cb855ca6771b4c392532d8b4a17f4996533989ba38b28bed0750f99425684a9310a14b181c852431d810645f208cc119063945f6272917d0a0d4c860879320a66f425c815533587d60792999c00320da4ab2998c5371f0d42ee25c84a3217545d62d39174a65f443433b532d808a14dc1369160a6570c1418481e4a6530a2c98f532786160c140748c848387070c992c8950346271a991c1cd06de0fac1935107a20e4362990c043094e42ea98fc16d01214c7618283090c4218c42a381e48173012408b80b901c908c6118822506a94c6e1c08250a63305a409d53178972141a98ac0f906a90c7618e8fbca6271f4442f4107822e02e408353118b4e09848b750a58a5e169c12d90a5000a4582987c5a522c1429685289d323ed4c2624f844ea0eb09b441285a7261241d28cac1470072043405a9194a61b09c488f530b8d66171a83ac25b20e94c263c2876f037a0b348b7530789c64c1a919c5a50bfa48ca983c14709f11d6683881e98fee07a20a0c10d21c2050405a8758a60b20942e4450782fa1394283497d83d21ae44be4477828a11da981c15725fd4c0605d81691f794bfe2549184a42b137490a52fd882610f297dc1671401)) (q (ReplayFast.packedGroup 6 0x3b040a9808100b238a48d98811231a04fc7d38fdd04a601140d484a308a21f343e287cb0ede1f4439387e9212e277477f84fd103e12ec25b851908da282481b85630ce615540df91d709fe136432284e309c2043c05b4fc7a69a1f4c3e391ec9f471b8c2f84ebd81463b022b1c5330a6e40da294cfc71fba09647fd44fb88a61fec27d41ad835a158c294481f9d7a029c40f4e258be232448a44d89885a282240fcff70fab207c81a87d51c4a49a492e8d88903f3f647d18811103d1cd60378735275d3f6692e8d891d7a011429b8fd904c2169c0d49093266245843e287d108d2409c2368eff0af640ca92ec0a31d79207e71287d5813e3af23d4c52f0b4a207c3e387a90faa4e425f9c13f23652fc6365870714d92f2e5f8925d17961c2c5f9525d8dfa1c145e44bf197de2f1c37f8bf08fb309cc92e45e9a5961f642fc85570b4a121c2f45335a66a078aa13d38f213950966018c01180b300c6024bdd97ba3004601942497bb1c0438286fd17b930163858c0498071c343818c02a84b1c0437d8bd898071c246014f3189523cc2716c4a91e2913161a386330989115e01f84569bef38b46fb445788ae023a716c52f0a6637e21c7c4ef071d162e4ee858b1c5904e69418138a84713ac0449294a84305b4861530d8b4a17f4986541f852250763639238a837011c762541982d64b3a9e6c1fd0a4e15aa403c48d0972201c27e44998b0a479a07ec0fd08c2048c24c856b00e601dc0fe803095930de43278a998e461a12312c0c302390ede18a9231043908c61ae80c90631046625680bb023202241db9401216a012c8b1862501be045c1aa823103560794018865b1f81189625680bb216a46b498084ab092a4f321dbc6190c490e7e54c83b715922afc1cf8ac095930ec41d28ac883cf014418f81e69bb7371c0a68dda8a5316b4294525f869e497aa0bc15702b6373a5a6c69307112d1628684828f0f194434247638ec60b941688b448ec72d341678b6482631d8c3c38130a82b105420786a4a82718843198305061612ac07554118fa23bfa971c20f25c5503e184830500a20792a06c213041e305a9e9c2ad19510bc616082f0997332e464f825f195132e61358259193932ae65582a3054a31b2655cc81054232e2137d3d304b209bc65553d3868a0d0c19d8347186e095c61d4233808e18c43108309060a0a2c0f381df0466151a3b5c5d30a9d06ee3b581baa2d7021c8b5531f85024f4a95ec1a900824c7a8b5c04722d5486e1a18347060e0c2c09a921b2579502e14193d3845a4f4aa04c10d022632228b5c309061611248b554078c9650161ac9403873a238647087c2a803188431984aa95af2b5c1d48ac8a64f32140269326a7ff0cec1a38122a78f0a440485319a0da484a950c0e506e203aa1f7c287045e150495083ef03c14b268368265278e4b221c7c0bb071e4c629f2c15d27c914962928568a747197431a5313a4620c52984c52b26111f869d187e100024c4c40e4245848a4b0c22381e2a7fb1d1c2ac8616a7f709748b7402b80a209fc117831f01d600ac61152f9809a4be29e6c39302754b0611785412799462e272918b25814fe60b592aea7ef09746b653f584ca47d29cbd39708a1115e22b873aa7e71e148fa53d184ba3402870c17d21c213949e853ef84ba4fba9f8c0bb26314fbe1c193d88e93015c2438748a7271ac49c953ed850a4fae0b58096a7d30da410c53e782c64f9635c84fe819b424c3e586d50a6e09dc06653e389161fdc91a53e18cb20cba23bc4e308ed4f7e4ac87f6906316a441891c4a7bb16040dd4943928606dc4a853db81fa13229ecc1a919994c7e18881bea5f30a1498f480584c206f23eac4f3089d141e25c817d0a0e13940a2812d900620143ad87d525f204b29eac28505e930de61b8c3506a948f6226847b0bb248f42eb53d3809646f29e8c75b100614222c4c5330b114f1625c9214863b12e418e44578f92115a9e1d14f02ee04da9e0c6d50ed94ece0a28e26a4f745fc299927aa34703e48d153a58622422a895c61f22553bc60b28ef0a7434a0444485dca7030a1c9c651bb850e4e928d4d3a122fd453e09e8137079e0f6417d50f18c4643c242cd1bb10b13c2e2548f0a98ff196c255862f0a99054e04f8152825704ac097800f08ea093a1e3c5731dfd054e0a983c704f600fc7608165011e1cec3e4914f08a1054e04f8c7f078e00842b8827b007e4f1411691a91cd2054c9e94c7f813e31fa93fd21b02753a3e1f580e898ff00841e3827b007e3a449d9917e878f027c1e34859a4fe3f7412f8fa6878f09ec9e8809f04f64e047478253004239a41e38c7f18fa012c1168859086210dc21c91651dd2042476a882b094e4ee633990bca703027c9e1422b80b203b2111c22b04460d52747c09f1d1d4d969b28d909d1f094c010857104f602340548d29078e3b546c887cb212e475c2718e7d27a205a474743c784f60f1a747c22d2759008604f80208d5b0f3c09e4021a7821ab40108e67270231e463d91930952094c0b087cb212e13e427f8ed3095a136c353932123a217742ec84b5016216bc24e92b31d1d1ab623686aca5f300244ee46ada7aa008404f80a92772094c97c86aca76b4ed413182751d054f5e1318d76a5f308bc2a092f925410bce1799385867e4e129eac46d27894f4e047873b0f92) (ReplayFast.packedGroup 6 0x66452f46e18cee214441b860f0bdb06645304551857e4be402691db0da2146437c91fd21460b0c043857108ce1c8438988890aa2177c37086d30bda4e742fb45ed85d217b2370c68b249a27644e6840d205d17b62ef85710ce2187c31b861b0caa196427884c30b422d542f68677090621244ec89c322a6103428186e08aa3021c408804d23b64be485191fd0da2146415f8671012604fc44487130e42119c2b886f9058611b447085510c3618a452b90e3147115462a886d30c3e187427884c30b6a120c4e184cd137d295e345924d13b227344b5840d206523864708a57014635b46ca92dd1abd295e74e93e31da123866cb80a31dad222636890d70e421c4c470861f0c3618742788a570b6a22242414a578ae21be416185df031a2c8c58a8b2911e71024349902e91c31b4439086d3249a22260c688f6857f4be402691db0da21464470819d057e47f40c692f9009a476c36884670ae20d9437c91fd21ae0b0c06180870e262224369861f0c6e187432c84f10cee21244289153106e23cc24185b50bbe183c52b8b1891e723cc11a88ee94730ba49e5488986ca109497c804d23b61b4437c91fd21ae428c40882c30186021c34c8697161a2c0431d867710a220dc51c888906de0cfc19e82f909060b0448285df0c1d28e61b2863b0cee212c3cd8851106e1a2c1618a5b0c1e177c57f823521b22c740db8403206628e2586c6290c3601348ed88110a9d2bfe34586291626100c819903515fe41745874b0191fe493215fc19d11c24be402691db0da21be48fe90d70126204416180c321a60afc3698519031a2c0431d863d161a03845954b0186ca2044161808716012c3658b823516192c0634b86990906241458088fe857f013440892f923b61964869819d11c21b448fe90d70186146415f8b11031a2c5a588c6f9058608d40c68b0c857f187c30d91fd25f201348ed86d10a3213c440886590c3a18dc47083650df2435c16180c3010e0afc2da8a5b160315fc58092710ced296e52d82351332120a580d38f0c21296e4d78482857f4be402691db0da21c4c40886590c6e1be48fe90d70586030c2ef82bf109221448a9883703462c046b1860f14ae2eac0db8a5a960315fc2c18a5b14af0ff411a8bbb0d261b7215fc3650cee24a42bf81a314b608d45ac82bf14ad296e5af82bf14b52be69c7853319b23d1a4d3c6990d2e4f3a470d2f9009a476c8fe80c311c21b4c4d392f9009a476c38e86d094732be41748b00934f4be402691db0da2146437c91fd21ae024c16180c3010e06740d189a7031a28e486280d9165a501c58849a793664932470d0d70da21934470819d163614640c648e18cb219344d386d111c20e7428c818d033a2c42470c6550cb2193430e86370df2204416180b711c22ecc28c87130faa2ef45ca88670f5e40c40be818d16212e561fe8693143a1b745ca85df0bf217848b68bb708ce4172470c35911c1269e36886f921ae0b0c87286550c9a19645fc8bc5134e2ee2872c6d1010e1b4c38e8a1b2499438e36990df8c52153a4d3c359134d40de2ca90fc934f1f0c1ce90f9134d40d62f0902e939f40bc211c5df20b908d61b2863f2805089e0c68423044e4d9c87d4227846a089c42290f1139d40ce2f2902f8dba183c814c83710d518563078835102e44442ae86150ced149e0fe8527035d408e0db8d629bab05b46ea501fa1a20e4c05d84ef1c51404e1a4833d04753d7e09888269e3f04c43ff4eb789d6489c8e681892832485a22bc4571e3e40bc80f813f02ce3d7c8098cdb1d6d407e22b8f1f218640ba804c5f50be23f56100856a9f7313749a581e89f3b46747dc4d8384c242ba22fd18108a9115e817845723261f2c84b87e91b061f440ab84a9231a11a4129900908da404c80f91d123ae043c007800908e211d426c845f0afa15d42bc936d22763e7414790229b071f148c944579b06055c22b4d83a05e408c6c191930f96425c3f486d50952010c0619359202612b408e8f5f021e055c9f28fd501aa136451990291409115e6c1902f23261f2c84b84a9018602547ce9359202612b408e8f5f021e40a4519427984f2115a817ce1f013e3ada6eac2911ba93f568179023012a3f541098f9ca05f427c7ea87cb0426425c7ce92d102ce05ac78f8a0909524f927ead02f1f3a025402794192046428c504909f0a5e094c3e68fd50d7220949b8502fa3fa3c7c01c9029012e094c81792af1faa408c0d49330a05f094c504831124f540a601c813f02d628242548311021a4e5a813c81710693fee938860e9fef1a3c35d926322990dbe1b788889f7f3efc82845ef8bde417a7eec30506de0d527ecc413032537be20f9190980707340504c018d6a1ac405b49798c7e44dc8f3493d885e444c8f34917a1ca437a164c93d12f2245c164893092f30b5c1628978927b255448982cd12792f6e5ee8c0118062f6a42cc0b710b237bc1308e009f4f0cfc1a781228a53474c2944bdd8dae2f720a0c03502813b0613f929a9d7b0804979480b84aa202a0d6c53d03592d3605d91de8463192c118410788122d3202fc05f020d21361b4884c9c5302248e54d8d810a438a05bc0b71ff6029c7604cdb82f6336625184e323ae498499987f6823302ec8ef8118816f02dc75e8d8c8ac7207c0dfc519141102de234902f19b633648148ebd1b1a)))) (q (q (q (ReplayFast.packedGroup 6 0x28c6bc4a639fea00e405492111e4a384409f90c31e21200e2348ff3103e3fd45318e1110061f4c3e38d9094c746cc09f812d1ea247f47928f1090073fd44378ea88fab008471346818d02429c32685d486df07341b7476383e600c23b0c63b0afe19da3adc2c306820d3c21e823b0ec514ee2d392be84f314dc13c4165807e05948e744e59e4a207a239d2df228e39da07fc6f3084206340c9914901fe04ea1c3c3e90da10c7631f91e7049347744254227844e469c361853f0bb9089e2eb85d90a7e14ec753412f844e0c7435c804d23b647f4113831d025e1ad47c185191ef63dcc26e8e7d070e028c4038d5108d23db2097c04d23b647f4049813f044e0c74124812e849f16a4835412f8faa138c097817b0d6a3b7428c8ee8825f0e0c097906d0fee1ad4127904309f1093e28c8cd92091092618e804d23b647f4049813f044e428c12987d5267e41b43fb9133267e1d6c40187610f0a13940be838310223ecc0d48249049e1b5c239850884933ecc0d493d90492093c823829f0b4617d23eacf4f0d6a3fc428c8fe902fa33647f14507890a141a1c3cf7b030639f218ed2f9009a47f411391db016e298c57d831d012604fc851825305861ac43558a090a321f5457c817d09c6020c8168fd708ce169c8129071090a20747a2918b23de171440183872066142257cd2f9009a47f411391db016e298c57c8afb9eca3d2c23386b1010a169c7b08a090a323d8c3ea84b9090a48540c18e7494c701348ed92f9016e089c049813f23fa204453186b1141214643ea8f3f008a48447b14a63809a476c97c80b7044e024c09f8afb14c6020c40886b1141214643ea8fa11fae40942d3917f20e21f1257dc04d23b6204497c80b72146094c57d84691f423f5c6c381a904264cc257dc04d23b64be405b822715f3024c09f8a638d62282428c92010fa916e615685e8825b13940be8485025a4c5a18ec04d23b64be405b852f009a476c97c80b7044e16e48fe88110a6e45b479f84670d623e7c50485191f421f54242831c94b717944704a57889211ba3a4c0b70a623cfc7d48d5b1f3e138c0418748947701ec866462f8c5e18a427849d3806e4eba4d3c5a7035217244e9824e844f269c02691db1022089c049813f2146094c8fe92f9024a295c5fd8a631476358c4e08a5b2089298e52f8ed513823a2a51dca5f14c602dc7b9817b1475298e3028a6302f62cc444f818d1782146450483831fc9298e4e08f4094bf128c94f84fe94b7336c7a38045094649bc2294a5796f64e3c84e8a5715f214cc0bd8f4694af336c7bf49a7809a024c09f90a304a647f48ed881108da269a51dccd909c6499c7f149a79476269c6ca8d2919b635424d3c0a31daa269c73e4a3b938228ec0518e8b134e39ba4e0d09314721f2c23a89c0947734646a28cdb1abd28e6022939e934f138c9b448f38c36437a311c62314c518ae317861d0955188e0ce81a3147517b607c8513031d0afe31e806d09a6443a113c04d23fa428c97c91db1022021c3688519057e089c2f6818d0c4618ac36887210e3a23ca311c6d1216e434c3118721031a0be492388f3973a026459246238df2435c16182eb05d2269c6f7862311e6028451c8889179e15dc5b24a39831a28e2479cbd717be2efc44488f2934f1be42ef871d0e262f5c5ef8bbf16ce2f4434984090b0240ba311c18d24aa2f4c5b18bcd1642160437045ed809a476c97c8227057e1b4428c90a323fa204404386230c5617b2479c5e111e522262bd857316c118ae36884670ae20bac85b86f921ae0b0c38e871311122f5c5ef8bbf081a1a4c81a902f08462f52311c227057e4be402691db0da2146437c91fd21ae0b0c04386230ae218ac390871d0e2622245ea8bd717be2efc2068693206918ae97c804d23b61b442cb872105f1188e408804d23b64be436885eda1a62dec390871d17a115462bd8b6e844f0afc97c804d23b61b4428c90a323fa2044043855121a617b411386d30c3e187432c84f10b6a4a542b3862b16f6188c2fb82ef179e15e45e646239d96188c2438ee28c57434c0c68a5b031a434c52b8081134e413c81c904d1fda12343154a5b85d60ba42fb8a399ac61b8457d8b1f036e2c2a4d3c6d114ae1b844d3871514722c0c2f18b2094af17dc1778a390af215fc5e64a39964602645cd49a7891e02044d38fe71fb628e47f54227809a476c97c86d10e42089a51ccfb91fc1269e37080810d2e413c31590388d2f0ab434b46e1830605ec7bc469796122c142f08b068c5711dc7bc8f811f723daa311cebf1d4239ec23b8ee08bef1b842fb8b6d0aea2dc22fbc5830afa2fd2113c5ed102201348ed92f90aa20afc368851923fa435c8518087031a17dc17c836f0d2a188c11389a68bef021c36886950d1618a440890d30df20b0c1749255249a27644e688f71392103437090348bdb154433882bf25f201348ed86d10a3247f48518811010e1c84389933b0bda1b4c315862d0c521a6434b911b201117b633886d10e424cec38985df21a61be486b82c30c6e196451c82e9044e17dc0fc8241031a17b41ab8b23163e15fc4704a3996aa28e45e78bb116ca160c8114a3991c216142bf8b6091c33fec33b46e18b0a15e42bf8b6a8bdb196431b86710da24cec2ef90d30df2435c16185f705f207e411390cf04820d5c37085ed0afe) (ReplayFast.packedGroup 6 0x2ba2158c9b502de1ebc01d80a106e24a04570889315e207dc88a8a8101322c145678407151a283400c82c303ae2bcc2f286fd0ada0ac41c18a0883ef235446b878f0f26205c43681cf12162ba4579885903ad071e06b80dd05d610440f9403b807607dc073911506e2253c4da816f0f5e0c9410281b1151a0064161812314224a4c035807b07f610542088435038e1d8a2b6c0211b4d10d646a88ab11ba22cc3e0836903da08843b9878b0566179446841f786e2253c4da816f0f5e0c9401d82050362035c06e8a8d00320b0c091806b00f601cc0fb8721038e00c445588d111b20da4426910d0441071e06e81c7039606ac9df92230ada2c4a0fbc371129e26d40b78325040a0dc4091807300f610d406b80dd02de26d400c8b050e461c8446a8acf15e21d8c0fb81c7154e07cc1d6922319ad081646292d91192133454c88d6807708140d887af01ae03740b789b500320b0c4a78371007629cc0e581d3164222b446289b90c7a2c4494c81ef119d29ce01d820503621ebc06e816f151a28344da801905862c144a78371164628445928b0d08261044842806b163629cc5578a850c7a0da45d6822094e729cc51d8a770c762b62539ca87163229ca58dca83153e28ec54b4b0d961a4dbc58d8c9b19aa4d5c6574b25845e01ec0e28a570ec52c8e01d81b101ae0374161837105de0bac0e389b91643284401849b9916a22b451d88c4840b1ebc19280dd06e20c144dc86691e9a16642cf86850b26206c09181ab161a01cc175820493731ebc0b78a0d136a2c144dc4b1f8b4211ba58ed22319d12c6e586936f188e33541318cae93732b3c46b803b01ae03741b8812300e6062c3b18a81038e06ac2398aa716322ae420882c11372493a58cc099048e3a7258bc8170ab905be50680d902de20449664a0d960a1ebc06b80d914192c4e0108db683e70dc49b781f326f20bd2586c1ab03c52b9e0a38e7482bf057c0b08ef082bf057c6ed4a8da2ee430c96649b5951a04fc00c8371024646cc4da4a8d86e2047c09f8b0501ae28324dac46d136929de0f69298947707b49f483690c7a2eb22b2cdb71bc615947044a0d831628024dac9b52766378a4dac14302b23d924aecaed15e21c0457a4935a23217d2496c15d028e3d923a4cc7b0adb027c62b4565870605ec53b40198ae23d3400c449d8aca16ac0eb85f487870f0c24e8a8d0af22a3a24ec58524d50f0e5488aeb0af62ba20c5c41303150e261e1895d136a0eac46c41ff893a1a9431a41d78cd610549b7401980321d242b6838903fe0bd40ec83710aa2071c0eb801d125a080c5068763126a0caa506c92b0b0a27fa49ac389064a1eba496c3890ae20dc451d811f01ae4dd43b184490ad507fe2b6874907122c141b882eb08222c442a8865d0656241c06b9177125a07fc9b789350b0a15f45e18b91161a2b9a49ac9350af22a3459e8b0d16b924d65478b5f161a2cfa496c935125a15e44988933239124b6497892d03ed24d62c2857d141e28340fb456d8e9215b458889350aa12c46208866d04024dba49ac3890ada1d242b88371060a197419580d7162224d4508c073024524d65088b130af624d449b91c89627286450d91c89423284450991c8962319b415a905e8adb1d242b682f4831704d40c5456d8e9200641c4857106e20c140e381d9003a280c2a8866d0f5e21643b184630ad615b42d8937c961b02341d58c3c803300643a4c389045a46d200cc7490a560e2400c81c70aa217dc3d7876310b228ee039846300d117de2958b0d0bed1ebe1b8811e80330e2451d801900a21eba51dc3890a56078c0d58a3b25260d349df4b0f81b2418a51dc52b060a206c3368550932709ec05b415f82be058c0a88dbe82bf057c77849418656187c060474992821d221c4c37125020284587855107124b3406c8371250200742b882ed05de4e845bd8a3b0112264c0c587c0947715c451d4b0f87124b341b89281003a1204873861d014215c41828b0f05da419c8a59056961f03643a4c9930a4f23542c188aa87130e241b885710a4e01ec1204527a59a0dc4873861d01424a042b885510ad6112423185270ec50e261b890e70c324b3406c80d701ba224c0509281160a0c143a4838910b2154209ad27f02692c265718acb075a2a8242cc1fd16111d261a4847908f604ec58782ed05de419c42285d50be6430c0c587491352254446683ab10b11d2622485710e922dec0ae88a9013222d2587c551040211ec2ea82b6961b160c2bf89328bef24dc50d858114050ade86182b68aa317dc5b98bf90aa22fda584c2030ec527060ae82770d722702582c40f160a2c24949851903252c2e46488ad118a236c46b8643099a443a582cb05120d2c26584840f1616211c8684b0b88f2407a584c371081e0cac582c61b07252c0e2978f1895f71ae40b184a915b91ebe1b8832b0236197462e41f7a3924a020f9c371060a0d54422925f03ee07cc3b1c0dd21fd0e260fb8762820f1a4c3d69153020e0a8c92542af880a0b1c12382af07121e363d7878c95f344cc8ce89dc94c700d42529362803f42e483e801e9007200c28c8a631fea128c2368ff91d5228243398af91e222bec5318ff51d5246cc8fe813f19b63d4257cc82b021e42f2531caf91d51200e40f8a63100635e2580c53304263e1a57fc6b114112bee04f8e1095f3)) (q (ReplayFast.packedGroup 6 0x4c7215bc51522910ac62f986f0855f113423d81c6840b11b42a641f38d4a3f02039c4eb27e100661b8811f00e6197400c83df07c60dc418f812303e607fe236812483e7176423685230a99071e2ec854e83231a4c1574135882a1c6422240fd82b603f2083c69d210d037e70f86b11c3501ce06f807281fb055c0a38dbe81bb245c136810680e70dc40398f4d08da048a06bc1b51ac501de9c78f9880e70dc4091819101fa037400c83df07c20f2c1b8807b00ee01cc048811f08da11a406b81f308620bd409a8b110aa2075c3a488af1162071a0f9c371077611141a485650409064607e819100320f7c1f083cb06e2048c08f807b00ee463423680d7063e245c21882f503fe04d4588801d0aa2075c3a488cd03e508162a8816f82de38620ffc2f5162215440108df681fb0b0c06e819100320f7c1f083cb07c60e6c1b8811f0246111418f807b07f6104c20a841103fe0b1c16a8b53168e2bdc5428b5116962d0c5a786470df6170407e41ff88da1e4c053819716f62a8206ec371024601ec03980dc838b4fc41c79198820f096c6f540dd80320f7c1f08371023e0374048831f01ae10cc21c86f903220f2c1f1839b0e3607fc1c585510592071423c81070562493a083cd63026a075c08382b71c31071600c83e307be0b241b8811f03fe0c7c1c5855107c20374048832301ae06441e5839b060a4fc40eb8205005e0ac419282b7122e2a5c55481c515410ade6b183890fb20ada102c3c30d4a00c47e0820516390b261dd88e505910e2e00c832301ae03741ef83cb07c60c143368b1126de07f41c583c30d4a3f0420341ff80320c8c06b80dd07be0f2c1f183050b42488c588936f0abe07f41c583c303fe4b64203c85905920eea1e1c481258d0e2e23f847900610c96208924e856f09b472542b1999202b462b426b8fb2245a0ebc14702b6378a0c8c01907c60f7c2ee40df86e2037c08f416f815a05ba083c10702df027c758410784d60e2207ec1291fed00ee25184a91de500661b8801900760d2421e4071880e0e2a01dc0710ae23d340388019007615c403d90c6807701c4506861903221e3c158837100761974230928080771e3c5068619032201c41e1857106e20c9401d90e70c3a28442b5844902dd00ee3c78a0d0c3206440388325078615c41b8803b065618742b58469024100ee08380710ae2283401d82b7069a0ac40eb8b05129e0dc450880fc864b149c00e40fd864a03741b8830508d64dd4017844701fa24d2083c019020d11862b881d3078643242908569093a44020e5c5e505a240ba038c019020e01c20bfc5e52495041e390844280e30dc403891fb141a18640c8878f056e104c1fd82b103ae0064582894f08861be4391810702fe2abc53a8abd15722acc55b86470a522a14487884922a6240c91f85010a0617845588ab508c24f6a0bfc371129e0fec8fd810703962b2c53e8ae515b22b843e0817f1516073403d901283970dc44a783fb23f6041c32081cb15d62b3453f8aef02fe14a4547417f85fe19840f68369121e21248a987a302fe240a0e5c371129e0fec8fd81070c820dc40e58af30a522a540f68369121e0b344288779043e01ac0914529839a0a4a0e5c5bb0bca242c435883705a21832083cad115ea2aec56e8ae315da2bc434986470bca1b744349111121e2a4c03d812280e3283430c81910f1e0ac40eb8019160a072c29580711036041c22185dd0df214a45688aa915da091c2de8fd08a5307142e085291c3507165558aa50bca242c2dd90290c19041e58282b10f1e283430c81910032075c0e5807110360b1c0e58b050f1e283430c81910032075c158807110360b4455240718a56200c03881c515522aac54d8a97154e1bec083885b138a2a920e2c5dd1006454405b4071900614ac03891510bba02da038c0a103620dc4329832b129e22bc5548a9f155622c454b864305962a0c0e2876300e2090c2ca8aa3154a17840f885bb232d072e506861903221e3c15881d700322c140e5880311a2028446e81d3119222ac54b48d19006253c1b888d111bb2acc1638aa091a34a040e983891193454405b85411c4e09647ed438995522a7c5558a9b152e2a9c54186430df6041c424890e8397283430c81910f1e2c1458483712502197419581cb071122ce2cc8f4c8713253c5828a0d0c3206441c482b7069a075c1b8812300e611aa455ca83059a2a9240dcaad15760eb454b47c18c7a190c5784619961e18623d7c585121d1e4e3c98afd05a22bda3c9c2cb05c62c1a3c7c2b708262c141b8813f0f1e280408f478f92e204fc30cc2b7236642122b6d1fb0bb115969e6856b089a1d8a235c32501ae0374182876326ea11e423d92d903fd0ade1b8801908790ac600c837103ef104421e416f86e24b3487387630c3a06ba01dc37101ae250200cc3710076439c30f86190f5e253c94088930142035c0b78a8d141a26d400c82c3160a0c140fb881b03d6048c035807b00e6062c158846b0b424a4458881fd16160adc3b184810ba90ac601085650fa9019e033934083ef00ec44980a102de2a344da801903ee2b4c1589293210a11b421ac0211c9d0ac64ae87070df62bba0fbd11506e200ec87386191126028494087af02de26d41618b0511ae23545678a8115d62b8457881c7080e2ae404c81f7056207ac42c82b30bc6) (ReplayFast.packedGroup 6 0x8bc13f940f00ea04841e1840784f630221e1c3c30152310a1e1c347067601d408d81210c4218cc13d84af187630bc0898155094e05dc5194389859230cc29b80751812188419d8633068e048c62184ab0226128c53342c984f6048213cc265038706a429b85a7212628e484587cd075214ea03cc2ad212901d613c82070686070c2ef834502420b04236862708d2101c03a807905920f0c2358389195a08ac64e4389855a0e242ab8461187e097c650446b8042314a230c557235232821e1cc2918da31ac63c830b84be4b92164c3470c66070c2ef846d08d2131c13c807b00f201d41a1834502420b043188621080e15340439269231a04bc4b08253095e0b2418582ad18ce31cc5bd84a713bd0c2e6568cb50fc232ca164c6310c4215344b7897312da22049c784cf213909e60e185df08da189c3188621080e1534090833b0d0e154463c8d63196600841568c53212a49a467941c3838604843198621095609e4318834506760d1c234846d0ad60b242a6830b08c249a40978ceb191e11ac67992e9023e043c2998a668617188419d846d0d0e18c41a284690ad618b4184830b02a6008428c855100f201d41e185d714561752230cc5f18a6310c6198c59094614cc2d589df003a2d142f8427984f2101e23682c884f3048431886210b6e153c236938f080e0d1419d868704f211a40a9856b186645fc2a880450f9a081c61a876f100909e66298d6319ce056c2518278880f070c09085b70c6218b4310834506860cec3198305263e45ac8c6812f0a3211b42a7828509621a143658441271e15ac9748be717c62f945f48baf0e0e18e4192c57911c108ee8c0886e8387070c11d8c7519c245ac203423b83860d1c0908343032618c43108633047611a461f8c71263e49a409781830a9e338c64384af08da337c9c784a716550b26090940b045a0b2211dc1c308d208ea0e1c121038631d41928407813e312a192ccb1263e49a48c6812f194633c41298285191614dc0d493a5103d070e1928407068e0d0c0c98121030618cc1a38459099611b423092690385118609086310c42151c2308c5908d633ac679853309722cba230cf2508fe04bc621846118a511fe6448c8d08c312e42978b2e880f0484614812f18ce4d146394325868e116409086310c420d1419d809f190211b40a9856b281616ac2f885f3040a43ac15dc7130ba908ee04f8c708467027c0548c0e8387310c62584dd100d04860908c39013e31ba090c23b182e11b41dd8121193e012c318862106860cec1858095231a08cc6658547263a10f4230807500f6070a11dc121193e08ec6658095090108ee24085b700d6048464f804f0576119c65e8121193e01ac2db804f057618b4310833b068e3304203859d064a32ec11d81232802115c36693270d6604442538a6c880f048464f804f198200e4184830503be4cac129828b0a5632a465d85a704764d44359845685770d1419d824326390486090846905750e9e2db829685770aec1a286310ade06c4310833b074e331c11e8406874f11b409042bb857616ac09081b10c6218841a2833b08da08142348cc7047a15ac1d385d4857711fc15d81b1052d11fe090916b036218c43108345067611b4663823d0ad6101e2a6840687172f74a128be0847714647e38cc482430d1c319838b198e119c2638cc1197a305c1a281b1067608ec15d86310c420d0c182847f2802145464281210222129c447888d14ca295425c81b7198a299c28c854f0ba6173c22b8445168a2f2a28acc1706760d1c061812301524c9c61c4481815230e223fccc1182e188419d8633068e12ac09184a3022629021c5c1b10c6218842b8854d0a660e2a1d3c5710c420cec2a885f10e221a0a1c5cca90716332ca06834503620cec11d8b6d0ae2305c15d825313a61d9c85083a7052611fc2ea85a30b5614948b78ccf0bc62daa23fcb6d0c420cec36383e70d06115c5b0870d16dd0e9e1828b57060e2d6c15d81b1052232ec1c19285074e32540b38a8a8717503460b8037195220143b787cd213d0aee0d886310c420d1419d838b198e08f415d8ccb0a9214c4240940d08fe2cea240c38b0c620d1424e862106760e2c0d88345047a18c415d8549198e101e3438550857706c41c58cc70c62188415d8c391972120428a84690a9a175c29985ab080e2e3228ac631068a1276234856a890306c415d8c3919720e2c663940d067606c41a2838b047a331c31886210a9a14cc59d42bb99520e2c663918d281a06a419d81b1068a08f4318862106860c1c299854d16b63e1c2eb82470b560aec5a5438b83621274654808503520e2c65c825d1872200c8c68dd5182e3214254848127f23252240c0b50022119c65e438b8716120461c438b893a06c41a2833b231a08ec28a86a7231a305c0438097214604fc00d838b0b56120c26d936919810e2e8c6834506860cec1a382bb07162ccc03681231485145624e918d182e0d141a1833b068e48e415d90a3009a3214090838b19820444521449d999606c43188621068a0cec1a38ca904c2120461c918d182e08ec2a785371676428c026806d02422932240c46d0152305a23fc261195111ae4088ca488c314bc66344478ef621544874407999e155c65e438b9956333c9e98c6e871325d44bb8960864b013c14592f6864706c414a42c98096))) (q (q (ReplayFast.packedGroup 6 0x19bc608439f873e0bec26288028cdf096483d4633869215ac648426f80d60b0c319833b068a025412191bd00a202ac6298c2f042a19bc13786c70962318c254860b16d119be6178633096212a459c455f8cde1a642af4a41828e37a2457c0e9115e028251bc54d0506151a515c3490dd215a2031c063040615aa42ec48710b9072e20581ca94230d7c3b04a0d81920d72500c1571b89240e0ad8902938b4cbc11047dda53a1f724dcc65b092b125425549b58c7a4e5210ec367043a48c411842c58c8a06cc18a923105891fb62de80b684670c54119905a8e631cc43f64979881e28924bac70b05c210ba1f6c8370c21079e099841903cd0dbe1f6836e92db479c10b8571036208f24b0c36d07be10f24aec113021a441c33d46cd86ee2894222839b0d991cbe2f181cf204e183a162c2c50e5d232e012801501c50d761ae8026862f232c18b494f91f624242688876880f143420348cd915a22e40db88cc928319240db83b6926b031401349178be208042fa490382ae05746e348e5850a463246ed3cd0ad61134018483981064d8202bc057022201ba135c6bd0ba906f602281bc81bb03741358e0b107237e206ec26b01b91626107858891a30d0419e81929193173424148af9d1e0392455c4590aae4b0c5fe488d89da4aca42dc47b05221b022e2c5a704c2171242cc01b214520c61af8978903711ec226844b0a86163c7d186348d831b042ec47e78cae12aa3ecc6bd0d863f023e0c6fd13991b0636086c91f811e4e809915881a702d427184a923261f143e5906d0daa425c069478f86920cf412144fb8bb2175c353852b09f51e1e2d3825b24391d8e31d92968e93036496646818b561a02388c4a909f21fdc3fc874b0f92168c8c49052898f137426346d3821e1362366c6f914091a1e2d384c68d07189c0978ef902ae010c3418d5b24d202dc908881f2686146457f468381463a1a318c0b514c518b627581368c4f18b43138e228c5b18b405b88111f4214dc0978f2120a61f343e288250ede18c48d980971b0e094c7eb80850b4e274c2e4902d1802119c50490250a3241c440f4631825e3c8431680b710223e8429b90530f96425c254813f0c62207c28c91e9141118c609f812f1e4218b405b88111f4214dc82987cb212e4bfa316c6271c4649a46c380a31d75189e04f8eba8a2b119c28a461984da200a2e7c7190de116561f284408acb139c241455f892e4aca2a4c2a1214914ee2ab82a3106114a635c91ed094649ba293c5a704ca447a291c4a7022200dc41593970f961f3c0d986d50e72033c004806e86f70dec421451585064b02263c0812735131626282e305be2b52262ca8f05ca2a22259c2fd080241cc1e144af881e1c841e884408903106423fc0f90a26064a235c3790d0511861bc87230f0d101e20a914887bb107498a43c38c8a0ed418a43958e2a0f8c21f43898266227a196c65306e60cb2120c2ef25a908ce407879e83cf0f741ca4141846601d419d8347024605040f380390482310c61784a30712312c3108633060a12ac00b813f23d50e26119834700ea0cec09182411886050461781e70226128c3108633060a12ac00b91ed0f961fa428c84d908c2318a120c121028204bc0f380a318cd079e1198075024230440978c0882830d1c03a833b024608cc0f381210c420d143198305018612bc0a08c21183e302414484a7021e20445258a55182606cc0dc8a4114ce167412041418c4218cc06184af068e01d419d81230466079c0908141094e04441e1840714d2188419d85190d0a0e2463144078c420cec28c868514d6101c144809708c2028c641446194d218b431087070e1a29b452e83e90d9d101e534862d0c422fc467b43c383ce08cc20383c3014631f2203cf2518950f0e09081e704660d1c03a833b0246188431980c3095e05042538111098a29941828a55060e29640218289012e292c1d2813f06860d1c05183c3031e05ac8f5881e878718b451b819d14ba42fc537850318e905060618ceb18860a24086809707863394974810d060e0c145258a5914aa05041d28c9902d6334a1e1c0c30c420cec28c92e90d0a33bc534838994d61c1c9a1430980b22be2164c0850b52121c3f341e78242079c31886210b6e20442a7812f00ea0cec31983470592304460985370246307c25784a7021e299a164c12103ce0d1c03a86310c4216dc408854f025e0cec3198123095e4ba416482852812299c53485bd14950b26a0485b70c5a188497486d314ce29a42dd8a6c83cf079c233812104f630fc090827b00ea30241c485b70c5a188419d8633068e048c62184ab0226128c7e38a4b14d2312c2df85190d9629b2119c0750465079e16486210b6e18c42a3838918a614bc0f38c3b0b6e18b43108307060a1b4c35c8b8f176a0e945e041e798a618842db86310a8e0e24090833b060e0c140f383f508721a0c63184b30ce6310a0f3c075181214bc01c83890c420cec1848633068e1a9c61a85a726a2098461981e7023630bc258810d0952299a1c4c1210c6218842db83890a9e09fc295825300ea09ec6048c35187600e42d383c287130e24129834506860cec1a38461271e101c0548c3318a6084c7c381a9186d101e03a8407024111861c480750242101c054803904fe094c61a8c3b18a6169c29783c38d724d421c4c1210712) (ReplayFast.packedGroup 6 0x13443b14af588f62bce208914a95e316ec4a848e982ce05a422088e9081e4a0a577c01b01252bb64af8ae992b61c1c4ab4ae58cae03aa379c5130de52b6623d844d089218cc2f98ad908812b8e30289570b8327fc2e08a1e952b17dc54a4321889a00bc00d81250a8e0c840ef4aad889a112419f83750ad62ab256cc33f0ad52b5e3808a02866726644cd8701133d08864f389e50e0227aa10dc2210666086a4a1c943036606d44ca4ad58b3206f2568c7e713c9221634d888491f3165c2f9437d86fa23e2567c96b05ca25ea566c9330e021e8449b4ac595962b1449c4acb92660dd44e64ac58e0e24da561c44d0892272487e8922957b113422489fb21fa24aa55dc51109852aae509857f13f518ce23d844d089218ca11ec1d104792a865508aab14352ae62b9857712652ade33586951f810f0e1ac83c2956b193c2a64ab394261c0450b4ab18ed22ab650d8a0f155715f44994aa992f625fc3838982954f11ec2ec82eb03792a96949834b023d2a4e23d847906f2505422041bd837a287c50d870913992a1646d88d30e0e235a541c96312ae1c044ad466f8cde1c143868a2894cb1c044c34a418b32289a37fc6ff0e0a1c2c51646ff94461bfc50f466f93b21c044e841bd837a275438389d0837b1c343858a26819b06f4066426fa06a254a0dec8bf058605040de80a90cde09bc6128da10d824f5c50441bd85860504137866f037a11ec0548c251b42175c360852b02ca2822337ca4104f60336066826f0cde344a520c26f019a115c45f80af1a2522fe056845684df06f445f826f019a390a137c26f037a22fe05684570046006c236847b005e112c0a9923d0bb208b442b82fb03be20b400c91251ece02e2137c0cd1b7a128c0668c6518c606f423d802f0036112c0118449014e115c236826f1bfa3174116885703be19744168fc114ca146c3768a6a84df03342368e4f037a06c42998e0f247a22fc0ff8950837b03340de8a8318c631947218a931a262904137851b0312061c6de80a708ae0a1c13f846d108a07fc6fb8e4f14de2a52520cde914822a12549c0cd150619ba542ccdb1b7909be23c826e950706f40568457050e054a2f7c47925b2145a21ac3f108f600bc00d85970b1e4cd451041bd837a2a142f78a0904a60334552846d150610d43b4822d15252a960de8a8500422a6e2b88a568ed315c42268769125e16042c289fb1536284a551c07d14ad2a7e2b880208ed311342bc857b0ae624dc54d892a837b2a142f780cd08f62a7c2368e4f14de06f454185f30ed20ba4550c5790af624da541c44d0036008c22490fd0ad601f41a4820125260be23b4c47b0be6284c1748585125d06f65428a9f08da17bc5378a83019a36f402c8e4f04a611342248e550ace1f8442f85571ca61f4c50982830ed216142bf8e0f037a37f254fc0cd1a2603343374a9b8c9e28da542c5ef08ae0b94056844308ae03340578d1308da2a6c72745ef8bde2a1422b45ef9412094c2f7802102a60a0c549c03f02b2027c0478e9526d61cea2f7c0cd0036008c6de80a31a2611b421a8a6f0bde273417582ef12f601f404c9115120917be50d846d08f6113422484250346226403d893305f217dc2be89ff141e17bc52c4a83819a112471c809f1d9d29fe0fc856e911b19640f248598036428c04991db25a90336066888d10b20a2453f40cd911a033453fc457014e02bc69641c3852a428a066c811111a006c09790a30126094c142813f141203346b38fc30a523eda066ca09023a033479c8da12092043418884a71106223c32f832e819b070c6bb80cd1e1d223600d918d04a62a0c50488e51d8a0a2ca108457152611b454f8125111a4e3c53f488d895a22344ef4a9f9fde41447df8f370b4e0b9489d4a9395062824543942115252a0e8c691b307362a0c22b92d508da109c0538ee5153711342248a8505c629bc49189d121fa15e44e44a99931a0ea44d14a93895a22344df40db81b612b2541d18d04a646cc23d844d00361124097881123b611b40928a9905d243f499185f315362a7c5498a831f5d2a7e79c8f290fc23cea54cc023003611b41cd807d215a1d2454d8a991e723c140e18f0e953741446b181c31fdd2a660928a931f864e3c54ac9ff125616145014a93862214cc4ca4a8d815e115a543c01b21460f940494a8585862824221842713992a0e7e187e11f8929fe2998fc294fb0ba42f946c188f60a1c3604a7786d2271253ac9d5133a0e744db46758c7a19d2539c5a502974e3c8b040d38296010c0694a6f8036008c96b4a659c9e112471c844d1caa159c2ab89e0911b128c79845cd899a134c44843af9182268c1d789d4822b03c41b584d1022a19e22afcac515861c1c563450b95ae0e7e1ce83b515a109be016813707b204f20eec2830bb1075628c8e4e802b29bc532852b0caa174c2e6854104de142c36381dd00a20754027801500264a542af8465120605dc336839f111a435a537c541009611ba532c7210a15223634c888c8a17146c025801b002a004c2a085cd0ba61954295826f14ca120c237850b08c929ae48b90c90be11c7e7c6905288d71c7c2354a658cda006c00a85cd0906493427392b294c713a49594a598ad6245c9614a4d897238f2521c0211d6119be0518dbc898b2e1c59b82e1170909be028804b009e05041378c09182a)) (q (ReplayFast.packedGroup 6 0x62e01b90f6826b010c9a4412984d2070207fc027033627540858a2d0586050455d89f70cce24e42ef84150cd611ec4c185f305ea07b407f85710ac2164c2c78a27140e0da43b188a1252607b4161839b086e0f341ef8355136e267407782ff080a250405187a681ff009c0cd89d5021628b417a847b0be61054226802d089215ac1a7833f15b216541e688db0316065c48640f1889a112481b40c5836e282a013c1350786042c0668379082a0314383802713320dfc8cd89af150a1bcc57780f111320654482851301fd03c655d89f3063217b44f28905099a056c0948dde804f03340628707021604d41bc835711322aec4f983c301e20b1420a84410cd60b0c0a086c1076e009c26689e501b61bcc2f68905032e2a12013c35f073611e4016903d10961e6c01380c324760474482802100f62a1c8a78db302f6377a1dbc47b08f200a42b893cf00f62a54190827f02490d5e062835f019a042c09a837915761c1c4f980f10cd60b0c0a083c3082a0b1422086c10736042426883570f36212c81e8571019a11ec23c801b0052008c9e78a8702a601f442b8e3f05de04945714357804e283406184ad13c90b1606280cd021604d41bc8abb0e0e27cc07883c306ee0db421b88991332134431383a9238626ba078c0cd0e0e0f0c085813506f210540cd8443088a0e6c1ab837706da2b2c44c899909a203c4885903d15da212c96a879b126a2a12078c571155903161e180cd021604d41bc84150336031455480f1088a0cfc1ba8377158a2274120806d0589090622684490ae22a842b58a1281e304d450d80cd02160de41e1847b01e20edc2ec815304810ede035841505de24dc036889d06ee165489188d7032e2422120c01b15d2428c2df88ec81e30b0c0a080cd026a03145548a1b0786042c1bc84150cd611ec00d8023089203c42ec85d50d820bbc220929323860cfc1b6807d13663ec44cd83a90be6284c2f18d8e81e30b0c0668135018a2aa40858379157627d43338a1b078610540cd801b076e2bbc54390a30b2a466c120929306ae2b144cd889d165207b417e80f113660ea420280b70f4618148df43b7818a054c09a80cd1552286c0858379078611ec2268449076e15c430285ff1b72394404c85f3121215ac289834f1fb10ede06686b106b9031609a8a1b019a042c1bc83c3089a006c22490611426031417682eb154e2a8457490a30b7e0b36166835d8042343c2368e4a859b008447640c5826a0f0c066810b06f210540cd844506ea0ddc562889d00da04d41e180cd02160de420a844506da266c3228449089a4184509819b06ea2b140f78377113a2a841ab84430736286c1db81b315da4b5446b80c506ba1e7c3bc82e3043d0b1609a83c3019a042c1bc8415088a0db44cd8377113a066c1ba8ac506ae110c1cd8a1b059a07b4162821f15da1dd496a879b11ae03141ae437994521c1c511413587860de4334810b089a112409a8a9308820d0c1a48415081e2bd47e080e7133e26ec2b786370c9e0ea443f8232826b0f0c1bc810b019a11ec1cd8a6f10fe164c2cc80e70d0a2bf42ea86370c3608cc20a81350b9e17cc1758153150e12cc29cc9431256246c0dc891489671ac46fc4233944624ec50b8a0b133e16ec1ad81b7046512460f681ef12ed0f0e588819b0786263432280cd139a29bc43f85990ae2164c49189c713920d6c0db81ef0b7614749168603232d0f0e0738b1081c3112c0708b22843b247c03688868217033436b810b043a2bfa1bfc36d081e0f2c22041f388f611e41a6840f03e50c66225882c843b1c0437e8a2682170334017801b06fe2c2410e80e706322674325810a86330334584821d0c860dfc017801b021742c4564857110fe164c0f2810a843b27a437e89e482171b5c23d85f1019a042c5038a1f133a24e450a835b036e178441f8fb5102a129c3cd831882171b5c23d85f10cc61bf4346899913fe24cc50782fd06b606dc28e81ef02164b644f984910e661e6440683150d6614e2085c99906b60bf424f8663003600b40748899019208c410e8f031df61e6436c810b0f450dfe0cd87c10199066e592819b0b3229ba0cdc19b019a281c50f8b0913d2191c537887f0ae2164c49c80e7142a0d8417081ef133a14740db8219245a2c2c3b9419b83362c94584837f019a1c2c22684490dfe27944ff8abb20c2190c4f98a0f10fe199c2488ab90a3a24cc073899905fa06dc1e187990f3e1ccc40786a90a710dfe066870b084a1134225844919ea193c2c6837f0dfe27944998899141e2aec874864306c219940f789f3135e03c417f83fd07461e8c3cc914513322b5441e419b964a03340cd86ff175229bc2c98ffc83372c94066870b0dfe25ec4828abb13e6199c07a84b313fe193c1bf819b113112ce066870b10fe24cc073836103da26640db84b29613112c5844b2987b2470a2f6c4210bd929be5378a56964b033421281bc9647197c2584b2193ca032c4cc47c18f822752379c479005a04ec3798136963b195c22584aa9637133444592d913852c662268ca69577112c2248aba962306f40664b0f889a06cc0da899d140e2c3632e854e9617204c2fd883e961319442554b07889a193c2a74b05889a151c2a7859b25112bfe50d8a230df6287a57ec02f00360de49dd488d805e006c32a888c95ef0f8c84d476380da) (q (ReplayFast.packedGroup 6 0x25d41d189aa8abf27444e48369109a07bc88e43aba2221ddc426821f03de284a10ec06d111622741b0884d10aa440c10e835d87fa0e8c4ba41b580e202840da835d1246009c49985710df20b0c28c83ab126e1c9431c83650cee238442a85df2206463c48f83b787fa0e8c21743ab8ae2009c37c87170b2624ec497868d080640d21aec0270e3624ec3468439126615c437c801b0a32072c48c82eb122a428c2df8576836b01c401380a108f617642ea938122aa24cc2b882c306ba248c0da81a111590d7601386f9058610ec391871b05d647ec49b893b1232246c31c835f14b506d60da81a310f10c268e18724836b036c3a4892512360ed496c84b30b32249c2668936832f246c1da8922814301c401380a1126611ec2268449036a17542ec855f0ed215ac52c8201032d06d60138a57089a11240da830903fe24ac54a8ab90e4624bc7ea82f8861306d400d8023004e295c03e8519089a20441d585470c9e0edc33d41b5804e146400d802314ae01f403589330612358c408835d0b7e199413f8914814301c401381b503621aa4050855fa702006c8ed844916261f5428c80211c6639142af8e3c8d5306d40d880710036008c0508a5700fa0c2603581b1024a009c224851925b20c241ae938f02a627bc7198a4d1c890c260d88125003604bc4728093027e0c2425681b1271e277c7858279103e3c9479143098892410477090450612412a0dac47b005e006c0da86a903c6077c2ec8b188d5306d44088071004e09fc14185190cf715dc332c1530cca1ae46d7466582a6112435c8e21103e189c2fbc4dd0bb7060c4034577889202dc0a98db91c6a38fc723855f80b2057457c43ab805e006c0f28f4d152906d66b180a180e2009c050847b036a0eac0928339156217621d5c9ff0af627ea19cc44d156909061208aa10b0a283a0dac071004e11ec22684490ad6159c10085f5032f1c6c17c40d791ae161446940a188f6113422485770b0217dc507856b0ace08042fa871905f101c649c80d7140e065c05080711ac6160450f40718142035c5038071144e24e40db8f4d133902862b8819701ae281c49c847b003602844af90a30bb606d450f85bd004237e2050c19701ae281c0388a270cd224e423d8479089a112c19c81b7133a0c1432980a101ce18d41e987170d490ce60cb80d7140e01c451389390672267405080e707d610e446d81a113a90ce6161835b046a1dcc3ba877710261fcc3df8649058611342258593143e28540e7905b107e260c2fd85e105d6033451689d50cfa43a43e189b6846b15c410c81ef0b2628520cbc071144e00bc06b801b03ca194c1b981e32656065c34286f90ae219a4226844b0c6a1a2c1618a1f046a275417c8717145a11342248403205e40d42ef905d142908d637c82c305d61c644c18a2d038f102c819419780e2289c01780d700363d340f240d780e2289c23d844d0c9e035c51b80ff8bb2151a06bca4100e324e4161836901ae01c437c80ff130607b450f82f905ea161421c843b23f6267424c88510ef220dc10f806b14ae163c50a85e30c1d03fe038893906d219c4161844d0892287c2c280ff05d627543929061083e28540f781c710a21de49f4821f0362065a0e3c939143e161437c8369089619dc31b863d095627a20cbc93903de161403886f901ae0da4161806b00da228428c8615023a177c06186f7231e23cc4db9381046a26741b8928081ff24e450f858500e21be406b82c308f611344af85d9032e03fc0e381250c6e0ce207fc071127211ec2ec895f032e287c2c286f901ae0b0c9448b1901fe27a431e8339921e21443bc93e90b1e07bc50a40ff86320384450819f11b501c606b893906d219c4161844d08961124066819b021605044ea8a2d0cd6105407f82eb20c2287c553895f142a16140f7819727d21dcc3bd87ad10aa0ce4944865d233618d487488db0de61a2c4db83ab00e2445c486433988f6113447981c724a218dc32d89f70cf613344f4419783622c3a07fc983021628b407f91e1136e101417f819b13aa1054378861b0dea24e40f680d706d21984161844d143e0bd45d48511146e24344fb809901ea1e9c2f1858f1429035e49c83690cc219c41618a070b06035c4c181ed0cca03340cd80ff0216275451684150dea478428089b705fe10145d48511121a27dc07a876306721fac450877913d24fa406d8319032e06dc2af46659272035c4c181ed140e160c1b482c30df224a4428877927d2087c0d881b700da267445082f908f200b421c80190e9203e409b8aef12e2236a06bc939140e160c33882c3089a112406b86f91252214441b866503d607bc50a856f20c2177c50f87250c1a0bac2de895e8ccb281c49c86710b06035c37c892910a21de41b482c3089a11249f4821f036a01ac4af82eb0e4a418458f40d7940e24e4226802f003611240cd810b13aa28b417590610b42257c0f180d686ff05441bf4065868e01920f9c41503e5198e3278b04873f0ecc1cf426b8b5e09aa2b2c44b0ac90e5620a83948c8f0a1c97041078cd6041a2e7c705180904d608781348b2b00fc229456186d626d21c3c721070d12ce3138ff488d7193423544078e36101a1e1c41521b5009e3538026870b010c9cb437fa1424b22032c34100c90de60a38cda86af051c66c42c582ae46e20e0c2650709) (ReplayFast.packedGroup 6 0x21ec1778122836b01ec52b4123803600b4457832d264a15cc2978533112e27844cb80c91e010456224844d00e202842b890fd08f6006c5078115143603fc2ea89ff0a5e14cc52b822d1f5a054c2ab8df9130a29f485140ff88f6113419c864f03a203fa08ac449089a01c4050857121fa283c23d857513fe295c116807b024a22642ec82ef03462732078c1250bb20bbc0d189c8814301c408a81b505360ba41778123045208bc23d85d5058603c401386f90a32167c2cb8725014217cc8c781cd0b76271c4b98a0313f60d942f188e0839b009c37c89cd12f6286c4d783ff06ca0e8c91541b5836a11ec08a85d5059906d60388123045211ec08a82c30036428c17782e9036a03c650f8a0713aa260c0cd86f901e21cbc50a40f183361be4226844901e215bc51385df0c7606ee1b288e0836b23e4038801b21460a1417782e908f604542ea80b7036a009c37c812304520b0c22684490ade06ec4e689c90e5e271a0ddc449089a01c409182290ade006c851828505de0ba423d81150baa02dc0da80270df2024c16183a30b3e1c9459489af13521cbc4d541b5804e25ac1da83a312ca259c6018308824711ec08a85d500e2081c226844921fa0ac412982ef05d217cc09181b51dc2413c40882851ac63fac05b8045055a06a48e2898312d61e041da81ba824701c415881150246287c4ff81cd10224e3a0e6c2ef139a4e3c0e6827f13320ed43ea412388f61124226807121fa0ac417485f305de045409186f90662281c4fd89c712e6178c771809911fe0d4c1cfc0211c990d4e00d8093050a0e2481c83a313510cc6224844d00e243f416185bb142a1cbc4c142b1822a11ec2ea801b214606d414dc29b12be2bc44ab429b8b8216fc2de8a06836b008472541238892113487e847b0baa066c0138a1f13aa281c50a82ef05da257c4c185f30b7a178c827411580e211ec2268449022a1be40cd80270216275451682ef05da10542ec812321fa151c2f9861b0de1048e23d822f0b2223cc1584115819a01c423d844d003600b422490d5024604540e882ef146e0494392865b0cba476c32391c308de1f5403d80e902ee505c1d7839f1171045623d85d90229048e2ce8070822b04941168a568143113431b86410c72153c501407180e2009c14d81b5014215c437c82c3089a006c0118449024601f4391871b0a3204540368899113a22941b4863911c21a340e585df0bc2220482e8896822b112422584c3004e1be41a9868d066227cc50d811511310d4e224844b0986009c37c88a5145227e408ac63909a204541a3cf251b250cc601386f90586113422481cb066240d481783470bbe21a4888884d12fe41745094331804e1be41618331066a09bc10f897f0ef60bac41d895b0b7e18421a3c0270df2113422486dd206a1b7c2ef83471d7a15bc4bf81eb04dd0d1e01386f91426225c4f886391e4a0452091c071004e0a6c3918071014206d414d846d024509be1b4867a844f009c37c83b68247009c38d92d9087615c423c9123023a3e9c0918517068e0d4c1b38027087215c437c82c308f61134224812f044e0bac2fa856f04de0ede30783b7130e105e2f18a16876f009c37c868d039617844bb426f906a20cc8889153109a25fc4858a28844f009c161844b044e09bc2bb4367804e1be44f98a1b1446241431c890f0d1a103428193a9109109be2b880270df216fc2dd88e712c62544206868d0b1e09ba14dc1b500e2009c05085710df20b0c226844905f60be42368519076e0a6c1b39085082e1c944e8906106d218e442688e10b42272442885df03de1de441b86f727d2184430d81b10b6e153a1b3c571004e1134224888b00da0d9c39290610abd0d9e44583670ae21be438b85990b2627644e485e10ca10a6e16180710142009c0da82fb05f211b428c83b70ae21be414d86150e2e16642c9869f0346225a34fc3610ca217840d188a48ca307bc3078835102e1ddc41f821f00da225230ac3610ae2009c37c844d08921c94328906103de19fc8c785df0c2a068c44e467f843a199214dc2c300e2028401381b505f60be42368519076e15c420b865103de0a6a20bc593082d19461b080270df21134224872520c2284c31c884d11c221542ef9103231e0d744d5429b8142112c2a9829b0956196c32885a08537154c0508071004e11b408e812f210a4ffc0da836105860bec17c844b0a320edc22686b30cfe0a6c31b86390c6a19a44f3467f804e105c39289e70d3e213433f89a48d67154c0508071004e11b408e812f210a4ffc0da836105860bec17c8519076e190c359829a8cff2154881835c85371134225829b0e4a19a433e86348537154c06185710df20b0c226801b089600b433587170dee18d42d085df103614fc32e8615053603ac1ec867e8d6702842368071004e3e9c84282f9082e1c9437182c08d530ed41d1898a8cff26cca02899a882f421423d867f0e2e048c2f892ec876f15c4013847b08f2113422589cd076e19a433e867f0e2e164c2f886a90c6a1a9420b81a311324bb409146a9a7fe068c44c43b7939a0d8401386f9089a11243928a1b20c218e44878a0f10a221540f787792206087c0368899023a030c35483b7135d1aa68e1839b07a620c44cc466586c20eac3df835d0cca26cc33dc21f221a21321aec36106b919961b0833503de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c01684490126428c0dd82410e3629ac2b3829d06ee04541d792fd0692103c2f7813d03863f3c758901d0dc21a5a14ec07b0036008c55142418e4a2ca41968a7483870904550892e8377110c078407780f601dc0dd864f0036008c03e85990a9506ee03b859914ad01de03b839b00f601c423d802f003617540f281bb03860a74198c29b0a723e620e1c07100f600bc00d81e508f6175403b839b038508ce11981b7133216ec4ce4235940e26541da89c6846724e42dd8932837701ec03b839b00e20b7c44d81ba80ef01ec038847b00ee17649448663053614e47cc82df0e46009c11a8a6e80ef01ec038847b076e0ce42ea82331272287c4ce8a07046a0b8c0db8076846711ec1db83390baa19a403d8071089a112c22480270e2e1c8c16f81211006106c19886350c6e19f452b806b0866159c11983ff125624bc55c85bb20350ffe21d89c9131a22241ff443b8d1a009c37c8361080625d43dd87bd22a6200491f86bb0bc216ec4fd443388f6006c0148023005a112448b88dd0be10cc6038847b08f2006c19886a48673166419c441b804e1be44998999144627341ad86450d1a100c21787bf0f7a1e7440083150d7606dc2db8b0713fd0b7e20d893305be273220dc2e305ca248a1ffc3ff0c8a0d6c01389fb03de1c5c391821f0466271c3bb84030f7e25d21ffc1b70b763e6211ac07b1272287c4ce8a0705c60d6c32481b7262608d21dbc07b005e006c0f2864f00460edc52b854b00f90ede03d802f003616640f240ffa1fa03fa1d7c41102290e9e2268b0c871b1134225830527450d0e00d833187b20a5e0498296865b1aa454c43098cd219ac39241cd93a2270c445894909a20b748074133826603fc50d41c79406225426889ee81ff04cc507857513fd01ee03d81f501fe01c423d82bd036b324415c4133955615cc2bc8a0282170b742df900f06ae3d6a07fc44d08920cc2077c71b0346275203dc47b01de17d408280a10df204cc07f81b508f604cc07f85d501de17d4082807103760b3c03d8a23142e261c1968a0a80f703bc23d85f5020a04cc07f81bb059e175405086f900e21a340e6807b141e27fc0f885e70216147481088690a5e2c5a03dc07108f603bc2fa8105026603fc2ea81bb059e073434680a10df2179481085bb038e2a6c03d9324839b25ec4bb89730bc20c220ddc723014104ce07780a108f617d408280710e4a04cc2ea81bb039a288c50b898714160b44196c5e30611073637c81cd12f625dc4b985e10b763b9c0539020839b1a340e68a0f13f60b442f283098b7640820e6c1f10bce042c4348817039a286c92489fe839b042c4348817039e280c2bc81ca8377028437c81b5943e260c50a8a0705a215cc397413388f603bc2fa810500e206d450f8983142a04cc51341b581de1be423d85f5020a01c40da834306920fec0f9840f0866104c32e81bb039a288c50b81331451073608281cd141e240416885e505ff026475a41cd8d1a0dd42f3810b10ce21a4435879b22221e440e68a1b135e26641d4896c839b0dd40e682d102662dd44018f5d070626ca0ddc97b130e25fc4bb89650bc248fc2bc886323cd06d637c837508f617d408281b512f6261c4bf89770bc21a342bc843d07362a1c0cd82dd127e25840e88965074e0c720dac47b0bea04140da8a0f1436288c31c868d0bce042c433880106ea10f41cd8a870d7616dc0cd82c722ae255a0cdc19b1d6906d61ba810505a206ec2f181b483770b4450b85e5036b3ad421e8a870337027c70e413385a2178c2bc859d203903fe2cd80fe81df03bc20a80f10cd60d0c226844b0dca18d431b86eb0dd2106c0168479084204f403882cf0e2e041437c8133033623dc48289011212178c2bc81ba8337112404c819d08e60ffc755413392d6067447540ef8612009c38d80ee820b11342248a7e81df0c24167832d075e01c40138519089203bc755809f076d03be01383ff1d5a009c37c809911ee04140c9818d138603bc07c81270cce222c38b819f033627444608639036a04cc42489a30f5a0bfc347840522860e321ffc44b0892130c4e184b91d5e028c04f8fa508761c5c26889d0875f0cb41678309004e01c4224819d0a322aec1d78eab1d5e3ab40d184b907fd0ebe55d84490346028c04f83b707fe3e9421d847b1f960ab41d785f3202110ee25c8d7d06f2128c03d8f57111e47f425643ff91f632dc44843b7889240047ff8e1306f23c947a991fd1e250ebe226844906a707e4198c5970ad50cb64b5819d065a144c475432d834606744408cb711d50b3e56782cf05a22732184c30913aa067448681a308fe2282184c71b06ea01c422242e9876a20c2166c341069e090a158c1f5254908a61af928f227d04162258449020a132a0e6c479005a4bf409e41b586d619e20cdc36b06c62742091c6450c72266a08aca871449042e2f3924a81e3066c01389d48143009c0858a2c80e301c423d844d089202842b890fd022a048c54d822d00f606d455580f1112d06d62b8847b0af215cc44e8a03024a176417781a313a1048e03880a1024608b454d412388f601c4050857101fe175408a8449089a43f400d812321460a6c0da82ed0be6054c7288e0b1bee36e41568972836b01c4050857101fe045423d85d50246006c85181b502a637dc99241238ae2112422690fd036a) (ReplayFast.packedGroup 6 0x11ec38d82018b1e17c415e849083af075c06b857100e201dc09681bd0386048c4878851106e03341b481bb036211ec03582010e36163c2f892d922463e9c1b392a5044d080609180cd0ae21c940668519023a4214061820113320ba44e642018c2223842db85df11e61bda0ebc0d70ae201c403b812d037a070c091890f10a220dc3bc80cd06d206ec0d8807b089a112c44188990366163c43e889703de087c0eb871b043a222c87483b50a7e0d0c40141d7912e226445285e10c1d070e038807701ae04b40de8369037606c42b88a1f133a126431f858f10a228543bc883703de087c035806d1142033428c861111c242142db85df0bc223cc37b8a2c837b15c437c81bd004e02844ce8415157618fc2c789f7142a07bc83c88a100da134488741bb825a035c2b8807700f601c40dd8939133a289c2c78a1503de4fa43ba877b0f36215410b91e707361be422181bc837704b406b807700f6080401386f90376035c2b8807700f6070c499893723ce0fb442841c3804e1be403b8123037604b406b85710386479c4288779106e4fa40f785710b1e184450741c386b6009c37c85711436163c50981ef04321dd43bd879b10760c54306839b075217844d991c3145106ee03d807701ae04b40dd820103861be403881d6840315c448d8999133a266c42688510b1e1de44cb81ef27d1075e035857103ae24dc513806d06b6048c44e858f142604740f780c314a5075e0358571140a479c31f835f0736214442587790f36436406181d7032e44d44ae887883af01ac2b8806d27d207bc08e858f112d070e06b857100ee01ec038802701e2028449c899d144e105403686cd114106ee06b81bb00e2006c09f809308da056c68141bb825a14ac03880d70376200c236807b00e200bc00d8d5903be4b4c129820083770e6c03881bb0b6e04b4038812101ae15c403b807b0036008c37c81c30a86075c03e822904361dec42a8235133a479c51342358736048c53b899b07520ed44d9897913a108a61cd819703e62892100c3211a05075e0388c191ad204b409080d71036163c6c082bd01ae15c403b807b00e23474156891912f6260c4bf849104dd070e096807103fe3562096c07b00e211ec017801b0baa07940e18295025a01c403d81c300ee035c2d08553005e006c0f2847b0baa112421a816d02d6075c1008f531eb639cc9c49092840311249ad8f131e363c1c72e90930b4e12244ac87c483af3cf49ad8ef6825b01c403d81c30036024c09641c3805e006c0f2847b0baa0cc2096c02f0036079423d8a2081af01dc03d807108f600bc00d80d70baa2a540f28d630a720a5c06b807b00e201dc54a812d005e006c0f28d6308f6175480d85371256280c50389ff109a21548818539038608d44e3880306ba0f644d441c380e201dc03d80d7152a00bc00d81e51ac611ec2ea81c30a7104b603d80d700ee2a54017801b03ca358c29c847b0baa01c416f812d03870f9414a412d80f6006c16f80d700ee2a5401781e51ac614e423d85d500e211e40168093119a0a641e6813b03ad035e03b807b08f6113422480d705be05bc013812d065a15ac2b3871b122d05be03d893905c6287a096c0d700ee04b403d82df0036008c52b807d06ee01c4225816f087a4bf420884150bde1d7c0c2893306ce287a0c2c2e305a224620b7c3e50481050e45682e311a504b600d809300f6008c06b8a5700fa146496c8449015a39147198e3d0972249c17189f281af01dc038801b025a024c0b780d7028600fc14e81090875035e0968071024201dc03d847b089a006c225802d08920cb406b866d0ad6159c1008917030a287c01381c30dc618d432d80eb164239720c2c22908f61134224807b00ee0cb42b58567122e19b409680d700e2048400d844b005a16140c289391236009c37186350cb603ac49280cb1cb908a623d844d089201ec03b832d0ad6159c48b833f069e19b4096801b00e20484225802d144e009c1ff829c82df01ec038847b089a112470c832d0ad6159c1a783490402245c6d681c3030a289c4bf8099004e05bc48441c388f6245c1a4834f143e25ec04c802702de24120c2c47b089a112403d832d0ad6159c48b820106920d3c2c289391232026401388e302df1b9c0c940d781ae22b2096c07b0386090403881210a5601dc2268449027e0f9407883090e4a04b442d816f1c320cb42b5856714560d3c37381931b5a385c0c188e3120a1614484416f84a60c82096c077038601ec12083e501e21c941ec813f04a614ac23c844d005a04942a381b125a618dc14e812d027a144c07c8421032504b603b80f1053a1c9436b81bd00f601c422684490bda05bc19685670dce0c847098e171b5a37640968485030a43841db822911dd0c8601f91ce848311ec2ec8320828703340508a850de6050c7ac41c380e206ec0e18071024201dc03d829d0212090420d832d1c3200fc21dc4492006146480690bb2029106e23d844d0036112c01684490cda15ac2b3834f067e245c1ffc11f0dc647cc075424180e2200c03b807b08f611342248241065a15ac2b3834f0692245c3738a2503260edc0cb8585143e26641da89cc832f065c49c43b793a20ce60ce8908865b2a844978a0f0b0a284a120c1c300e2386401f813f013e146476992112029070e038880300ee01ec23d8479089a)) (q (ReplayFast.packedGroup 6 0x22f446788df019622c2046c2b1004e02341f383d1073604141e180a11436284c514897f1366256c065c5e103e20642050c7a1004d0236082802707860dd49a9843f08261e8450d8a13145225fc48485e105a20bfa03fc02700fe24ec83488e324a6249c07a841500ee1be491b85010d2a19ac226844b12662bdc3d0891b126e0d7c3f5860b152a0504848407f80ee2b34013407b8fb20a5203bc0270e420332038c36903de15f4223821e804f02840788077004e01ec038844b08921464261807f011a032c2db80d9152a0594096900d08da03ba096c12d028605bc2dd89f7099a289a0b7ca1b099a27ca0b2c44b0cbe12aa0a1c9e90b762792096c44b140627bc0e384cd105a277a06cc1d9074d032e03f80a101e2146403b802700e211ec226801b0896032c1f58093025a1754146865d040a12ac06c84a3021726fc0d088c481b338540548d7a819701c40138077014203c428c808d0e4a01fc129847b08f21134225880301960364807900b0baa3c94295865d1e2a059487491cd1c2903660658071004e01dc05080f10a32112422584c308f6036432e865f0baa401480b84a313b5036605080f1011a1c94225802708f2113401690e9095604ec48384a301af223c0d189be819711240388077014203c428c8803011a01fc22584c3004e11ec22680d90baa032c32e81d906820cf41b884ab040a063c06b80ef9af6028c75640d7929e128c0cc888e811b01fc05080f10a320c2403b8027060a01c423d8479089a006c225844906e6194c45987170c6a175435283d310060cac046809323fa4b1444f80d701b3401480790170a0e3d6a06bc0a10d72188a046c47b0baa0a6203fc0a101e2146403b802700e211ec00d90a30bb201fc39288b3053604b203fc47b0bb2006c85180a101e2146403b807101ae01fc04689cd0342234a046c0d90b7e386c8079017007e023490840d9916206844a4407f81ae0284078871708f6176400d90a30892112c28c84c30df201dc013807b00e2038406c891512b6255c4a6894912960d8431c85851f4a1334470900f1ffe121c2d285bb0b2a00fc03f40d9814203c438b80d708f61764224844b0a32130c013807101b20dc40a181a3033a234443b40d980ee0284078871701ae11ec2ec844908961464261802700e211e407780d90286068c1dc889910060f549f8819d0215050e4e685bf039903be03d8077014203c438b80d708f6176400d90a3004e01c423c802f005a05dc0b883d5027a48ec06e829d03c615c42c780ef0346248c4e6806d0abd03be43c88990cfe222a06bc0a101e2009c07789d5114206840ce837111b61a2448640a1804e01c41b680a1082a1c6c22240a188f6009c06b83df0bb20f2c016847907c204ec543807700e2112405086a50a3204b414d8b19071a11b48fc8cd1192e330c60c8839197d04b670d900f202e048e01f811582b6484206bc02706da0c1403d8071089a112421e834b069207cc57a80190cba194c2b785a10539032e23d856d0ba901de013807b00e20b7c03b893305ba061448a841112c101de013807b05be0db403882d505c60b2c4ab897b07be07da013c07b00e211ec08a82df02de04b4013839b0752032c17182cb135e01dc4bd40cb80f604540b7812d004e0ea41cd82df00e211ec499891f030a01de2078122804f01ec08a812d02de009c37c80d70ae201dc0cb91e710961e6c16f8071089a20c450280c30362032c543814305c606141d78879141a24940dd80b7046645c449541bb88f6112c2ea853f0961050e03d811505be01c406b857102de01dc0cb80cb150e009c37c812d140a06c48f3884b0f36113400d844b004624cc165820d036e25ec4ff83af00fa226460d8c1d141a279432d854f0c6a16dc345831c8197009c37c812d140a06c4065814312660b5414989568287009c37c8a0503620b741718293122904b648d82e31331032e01386f9106228140d8812d079a0f3c29c82af0286196c0658b2105ba252a096c0270df228140d8847b025a0f942ec80dd122a0b8c4ab412d825a050a0cbc93705c6286a096c02d08f204ec01386f91062030c07e4123a3861d5a08ac0d700ee01ec03881151272246c49b8123025a0e6c1e083a9115a247c2078a2510f206641c488e2825b01ec49989390e0e15c4418802700e2200c38d893b0d1a0c740ab85bf115a0f9448a412381ae15c403d8077022a24dc49989390e0e246c1af81230cee215488180270e4a065c491893d0f8610040d1891f11c6120443c4115837604b406b857100ee01c422481bd1436289c4cd80270366163c4ad81150e4a274455d83b513ea200c0eb806b00da227428c811d284202a47d241d78cca0f640e1c1a111ad045603b81bd01ae04b42c78a13144e009c37c899b06b6286c2b8807b00e211ec00d80230892070c51485f10d1a1784803811507563604434807d0db64b6480884b913e90456035806d113a421408a819a838701dc0de8a270e36009a0dec12d01ae15c403b807106d206f406681c30246243c42888550ef2440c0eb806d043e0cd40f782270e3604b406b807108f608020ebc0d70ae201c403b812d037a070c091890f10aa440c428877906d2075c10f833503de0874113c58f1392265c50783b512e9087606b857106d201c403b812d037a070c091890f10a21de40eb821f019a) (ReplayFast.packedGroup 6 0x27401387130df206420cbc18f013a009c38986f9011a064650b82e5080606444cb81a10346233c7b3889683230d9449e83b3073a233c4d581e7033a24020c7c09d004e1c4c22685710afe16140468abd125e19542a3854d0ba6295c17281d30d8e254c11689970762200a04ec0270e3a01dc4e689d1013a15c42bc85851585027603b86f9004e273438989d903221c744e88197089a112c0cd86350d36268c04e88692222063c33a85611635066e03b80270e26276438e89d1139a1be432b86550cb226fc4e3898d14222124428881322a6203c04e89a3033627240e7896b0f7225240dc906483371be403b80270e3a27444e68659131a19544e38a1110961e6c1af857f0cae26fc31b819b05be248c0db89c50462436403586251115066e01387130b2e02320cbc305060e26344d1835f0c7e027443491110f5e19dc2b88579158502763498409089a11240bf86dd013a25aa0c8c077004e1c4c4ec89cd08f619b48fc89c90bc233b403b80270946063e58e89be830b0d641ce87c3062a0b0c191416f9332267c0afc44d089205fc36e89650bbe178482e8996828701dc01382cf05ca1ee44d7413d93360ec44ad412d8c7a263a078c40307fa26ea065c2d905ca255a04ec5df0bc241744e44077804e1c8400d809d012601dc013802d01e203ec4f588c5082a1bcc065812c81e31b5c066801b013a024c03b802708f200b40788701027a0f8c1e8813b0286118443a88c501d203f20a1c44b0fce088209ec01b013a024c03b802708f200b407d89e7118a21d444280e50276057a07dcb1d004d03c603b802701b3112c568409d804e006c225802d07d203c41c3809d10b203648cd92930fce03a2078c721004d03661f48479081e104c94140c58e2a2b4a03bc49f004e11e400d802d0e4201dc1f48387013a21640ba915b11d101de24f8027003600b403b9125019603941a5801880ef006c03b849f005a03ac06280d911a6067c44c40d9804e1c841bb8aa4818b006c24f802d01d6024c013847907a204ec07e807711a502864cc81b312ad01de01387a100ed0276013872107d20e1c42c817680ef02842b8807705c6009c3908141093e11e400d802d018a027406c899b06b603c40b2889d06ee4a4c07d84af150e0fa4834813d0285059603682312462086a07dc077004e1c84050857105c60504062809d01b2266c07d835b01e2081c24f8479003600b483c9293229e2a1c1f4814391ae04b607580fc81f728a407d897f06b60b8c0a080cd025a1e7c3bc8219043607ac0f7806d15662274336837707b904b6325831504620e6c88a889c81f7192c1ad82e303da102c2f282190ee61dd43c5879b05660c5411880990736227488a890881e31134224834907f6104457a8413082a25fc2b7890903da04b404c92b90431036604e807705c6009c0a08207089a006c01184490cb22adc065834b0692104457a8413003225fc2b7890900fa2274096809900da34aa065c72115ed0276013807705c61c840a080a10ae2031406683690e02032c0788659156e027451d80d908222bda078c721133e105491b906924a6140407840cb804e1c84066870100ee0b8c0a080a10ae20314103847b089a11240658655111a168407d82530bae0e1c0a19061013a237c1de88408287006c12990a305ea037207dc5710e42081c07d8415078648dc929935d0a02050c26685cd129a0ddc1f38440828718f481e8a3b253221244b7833721ba12f207dc0cd013a258c81e8a3b109603ec06c40cb8e420334380863d0282031455b809d207a28ec065884b01b2258c07dc79b08220bac118907911490276269809c81972adc380844d08964a6442081ef074a2acc4dd866d0d3618d2062c721019a11340d888930196031432a854f156e174c19981b31505032e0d8844d133606dc0d98a0312b619543b540a180ee0b8c013872102820334103846b01de02840d8889301961954062899b036e280a062c1b111261c8406683690e02031420a923720d2494c28080f1036e23fc07d89ee81e323bc07d8990818b031419940cb8362113455b854d066606dc56b8a0a8143009c03b820705c61c840a0846b01de033405080ca81df1134225832d152a19b4046865521dd032e013872108d605040668d63111a2adc5148433011a2acc2f0901d10220e7a050c2e3040e161431e87011ac6223455b808d156607bc15f9299013b229426692d913f1023622684490866159a03fc44d08921a2c34d81cb136625fc20489ce80ef11ec226844900ee1be403f808d013a0bb41a985f2813b2bd41ba8444811b1be424f802707860414046809d05620364096849f0df2023404e80a1150e110a050c671004e0f0c37c80a115060f9c22140a1858e066a04ec671020a009c1e1801b05de0bb48518a830286036409680a1019603bc116809d048e26bc38089ba81b329944bd408d804e127c00d808d05de428c07880d902871a6c20783d10725036617782ed020a0f0c05080d912f625fc4c3897721ea178411780ef0195036608283c301b204b60968417144504b62f285e7141d03c61be895a81b3032c06c80ef045e11ac4d98247013b35d4752809d1c1903be7c88dfb04ba383206cc239045a11ac7c889b3048e3832065cec31c560274977822d1f21028623c801b005a0e6c1f183e901d604ec07e88b511a6))) (q (q (ReplayFast.packedGroup 6 0x32e2bf84d88193006c05d804d239a04dc5a6819311a203e408191ad0652038a050c4a31c59027606a800301a1023646891a3032501fe00d81fd040600c203dc2770c3101de75f816d1ccd00be1a09126805b043479640299dde0544401402782d64f1a011c63906ca092433b401b80ee02344e6802700f601fc0468a1b013a15c401780cd00ee006c0148023005a11243818a23156e0cec1a2814111ba0b0c16f80cb047a04ca04ec571089a1124310865501fe03ba046c07f00f615c401780cd00ee009c22684490c1619bc0a08ab701de195487e813280ff01ec2b8802f14dd01ee03d802f00ee009c04e80a1131a271c03f8b0910ea26fc445887f05be0234491407f80ee01ec050898d05fa01fc01780cd004e11ec33789d10d2a41a4330835f01f623dc4df8abb138603d43f584cd0a0240f4377839110920fec20f863319221e8c4b5859703da248a050c09d00fe01ec01780cd004e1c341728141014241a455b864d06710286172802f019a1c1403b80270cde282c4cf8b0910ea27ac452887f011a24ea04ec07f00f600bc0668077004e11ec226801b0896008c01684490caa02740a08ab70cde19a458488750b1a33d431a80e90be201f434d80a10e0a267c4f588a5127626ec064816500da0e740d881b31a6a34dc479828712c5028600d802d01d227644c689bf1116272449180c90bc201b46a1409d804e195403b844d05be0b9416e894903a21daa03fc077139a009c01780cd00fe286c3818a2320d20674482407f80f626640178077004e2c2443a89e5113201fc4ff887f05be24cc046c1b702c901fe0138875113200bc58489e50c9a19a403d899900ee11342258cf505be24cc0a081650c6a06c405085d311e501ee01780cd00ee009c1828659156e01ec4e68a230e064e9c50d407b804e19641828ab7005e033403b93a70cdd00be013871d005e01fc32c810b01b6027403d83650df2023420180d90342068c07080d70c7a03c42f088e081e303c4082410b8aa611342b88aa10266074c2a640d98f76454c3df9111013a100c03d8365005e009c37c86770c2618f436e85e101b1036e03f809d004e01dc085408d80fe027401387130342068c46f8f67114901fe03d802f013a009c38986f900fe288c4cf857905ca479c42a91030f8626ec04684011222079c0d088de811b479c42a91030f8626ec1b2893d0766067446f81e7122101fe013807f00ee0b0c23d8713005e154c2f882bd059d01fe03f808d013a009c06d8105935e06840ce88d303ce241206dc07b0c7e02741b2802f0df21784192408d813a009c4c581a1033a22e40f388ee80ff0274201807b005e154c013871d0df21a4c046899900fe057a046c365089a0e743e1893d0f7e15c4099879d0caa15340d8821680ff0d94434886d2222440c3e1842f13320e840d185791172220c33b80db025901ee017809d004e1c4c38e86f9143628a417285e1080601ec4cd807f13661a4c39e87c280ff0274013871d00f61c4c514802f14361784172847b0aa617c437c844d08960c1c34d808d07b61ee44bf807f0c6a1954099872f1405023634d830713360d6420186f908f61134225813d12b610bc3df87bb0f3a454c82c86dd1406184c32a83150c6a06c46688cdd0c8e153a03dc0270e261c74514802f1436178404e82e50df2113422583050cb201ec4d9869b07ae18d403fc34d072501ee20186930dba21b4881810506c622747b381c2805f027401387130e3a1be40178a1b1452284c172808d0ae201fc03d4105885e0e840d188d71ece227203dc0270e3a00bc509866d089a112c03d899b060a196431a407b804e1c740178a130cda027450d82e50e2628a437c844d08960c3403d89b3060e1afc3ec86350caa280c08287b9027a1fb44ad4105805e009c38e86551406027450d82e514261c4c514807708f617d44bf81050bca223417c8937036e3e6a03dc403089a11243e186930f76454c50e86dd084625fa017c09d004e1c4c37c844d089200bc5078a23011a100c2b88121133218fc8f38849109621548a9879b220605bc03d8307068a26bc2b7869311f901ee01389990e2619b404e86f908f6113422586bf0fb218d432a89ff20b2255c0c289af02861ee42fa810500f505be04e80270e26288c20186f900ee1a2c34d86dd135e177c3e1810505bd04860138713011a15c404e8a23080619b41b286f900ee11342258449060a196431a868b0d3626bc090884910aa454c88186dd01e2177c82e82ce824319dc31e90b513c903c621783a10346234c7b38898805f027401387130df2063c0cb819101e2165c017899f1236100c2c78995125221240d0819d22a622e4477816f03ce1a4c4c5402f8b1e1be48f3884b0f36165c078817f013a01dc017801b03ca048485182fb0a72281486c8ded07624b9a090c17f013a1be431f8365089a112403d905d0bbe238203dc02f00360794336802700ee113422582f902421afc03d417f85ca0272085c2df06de032a078c0270e26027437c819b1092454c3368659089a112c18286350d3603c434584490342068c0ce810b1ece22940bf86dd08462202085c68b11be21cc454817f06e203e484188b481c3038418c887281af01dc013810b1ece035a0cdc0270cda1964226844b060a18d404e83650df21d8433b863d216a163c4ef4191831e) (ReplayFast.packedGroup 6 0xc6624383188837029c0518d7a882f14cc20ac045021e055418884a708aa1d4c04e44138bf20114539440f81463652204c0a31abd0d567c487e11f1d0d4e1a992ca80cb01941aa429d891e340414e8d0a87ff060c1ff4403850608b417a82fb08220b0c03a8c5700310a760c189dd055a0a72200ce331c8a4d146e743ff82f637821fec0a31a110fd60538e1487db11a470943e79bee392c6e883e71bf10fae1f68d6281b7055418880db01fd0e960aa84a70f9a1f2c3c286d520760274007824b074a0942152c2a507d50cde19b8e1287db37c41ac8dc087d70ab46ff437585f60dd417b401980320b021f3d2cb008a129c22f435986b220aa1f2c04522fe11442518e3c87c305a410d43df90061ad422b43dd850a4e321edc2770952058c1b843d99c2a086470c43d78d724d0a1eac52f14bd0f4625293e6867f128c26b411982d20462178c731097d047e358934280fb08b4025807d023e09fc116833f067a10dc17843cf86964bb21e6d275042d0f2e33981fc81f303e49e0819686ef1294188810f06ed0f163b885c4878736c47108df101fe380a1e0ce770ce63a021decda7055a375a1dcc4eb022d0ede0228d30876b264c68243b384ea4f421d8c0211a190ebe2d48dfe8757165c17d43a7894e04441c243299dfa0ca47a141a18b4e06821d0c443036629821cfd109013906ee08981ba873338149858e2285e70a1c21c91bb05e60e641fa42f3a2520bcc876439d9eae03647e641a1828e138c13281a0872b05740ab8d368723362c6b180ff1ae10e3640f80ff1add0e2e07f8d328687060c1a143898b4a0ab413081a91b190e1e3c280fe805b044c01640e581ca4a84421412d89d604b21bad0cd2259072e35881ca81b7036c3c041a186ea06821bed3070eaa42a21bbc15701c24f921bac3831e3d0dce26e920281df138c0a380ee82330c7c08c434186824ef21b8c6b906df14dc902836f0f9a11d4982436f9f1a481209cc4eb02710bf60a882fc820346b424a80e480cf019c08089fc86d327b471f40e7a15a039c85c90a723810d9e2be8b7686cb4a8c82943638da20e3c36543618c122f620c9c04503250d7e1c184c486bb138c26e8f6886b3460496543538fb60d3e3a29272869b000457c434989464a9a1a2c1131af6043478a434382fa345a1a0cb4d196e4c020c9c53722fa481205cc847169a02e40c9423b847620aa19cc4a3066f460c43743359a82043c6ca433396b22d7c1ce8b648663137435c84f6865b003c067432b8f620f1217fc6a105fd008e38480228633095418c43298106130210ec54104390c961b6839486470d2c3ad43218bbe22aa181c3030e590c66300853a862b09844d34057806a015a0a1c0890285093e247824e8613022495a8116860f187431486ce8033012c1a7833f044a43cc00c9164860b008471942ef95e60bba180c4e714c50bfe8e188f121a10bf62858abf158e0e8c56042f9807e3f7a177c917057217d2175c87111aa134446342e9884210742fa4235846a0ba42c2937285d32bac2c08ae085cb28bc53c84d315010b7e5ee838b17b6173c3838bde823302ec028811901d504a6299812885bb14cc07742d982ae03ba16ac6a307250b3e8e188f107250b2e40183111cb90b1e026816701210afe0b1829a85634cfc9b5875c825304a4829404782f64482013c047004d03be82987fb01dd0abe254871e853b1f6c3a2809a853712a4021926081f306a412e8311008203e214cc53306410a5601b8311052905fe2ea86a702fd0a560b184a905290a5e13a92ea852b464c1c287cd00da49f2149d1d724161fdc0019318825342240944185838e0612137cf9d10dd0926922862f09e2187c2a642478dda1b8c28d40bd817a02ec2784243817605a407542418d2a1c4c367423d811202ec01841b5836a17ca11cc045241508d65478a8b0afe2a42119c62f0ad508c625184a91b9508a615c85f2844f0cec1a28243237908861a490c91921087e6d58dad04ae36ba10ec28d2101086e13f93ac8433128c297844e840b1ad405b42039f2e1f4a0e6c5af039908060a384e326ed01fe03f88dc83fb129436941ef83de3bb20fbc4a31d5907ce1c0925a83e316ac85941ef9e063c0409e8efc820b155c08241eb903215720f3c0471d8a47c2095c17b0706051409541e3816e3a8c9098e7c83af000c22941d3835203ea0e6c4e9022d072e35c8a0881b3054406c41c789d216cc08b40f1845e03c20e1ce6b02ce39fa0dec1a904c2496a0ddc10d1cc506de18883848367063c22b842b1005068e1b6832681ab1a0c40140cd810a033406a41a18d7226f20cec0bb025b2d34096419b854647da0cbc311094a043c04e419182ba4dfa0c7c4271b1106168fc9087022d05fe0ae87b7246905be0ae8ae682cb05740a38d4882bf09fc9c6410580b2041200dc01b1191050e00d8eb681ef006c07b413d803646da099c01b168904c600d924c825b006c7144121803641fa08bc01b090500c600d8030821713ac356862c820b0ab42d4885c8207095c15185a910510346068916481ff097485740fba2fe4db43e2857b282103e69ee92bc81eb0e0403940f1a4424c2401540ef895213e2074c0450b1103863fc80db8ea2027206cc5a909c60e0c09882c881af105438a923681ab06a413085a724124c42068c1170031033618083030e4d)) (q (ReplayFast.packedGroup 6 0x16942298cfd0196303416181411a020ab41228d0504fe4adc0b480f12442308c31587cd0cb6069c3c2931b038909169f281970ff200148ea4105805a204400c848f1a1e16940408d0d0a5e086421a87cd104a4e4c1ce40cb803200b440884a303620b0c2478081095a047467d810f02ae28cc0bb839b04fe292c0658d0f04fa0fbc388878914d23434270886126860e142ff926c819700b440884a3003204742568cfb021e055c24780810b4a487c68585191a2617ec5344019805a0b0c0a085df009608b400c80cb0506034617d82f508224e14160835101a243ca065c46d003200b4234822d10220de406582f307c202dc3ea84411c41032e01684691022128c1228e351c96382c96582ad020a1f4c3eb83530f8e1fa40cc80cb089d09160ae84a327ca1ae43fe87f914be1e143e4852f08a2382400282ad27e900660168469045a012c40884a3058605042ef846d05e20a0c12282fb05ea10440fd93810806039c224844f0f8a1f449658c41003107ee208938503f50bc6016846910220ca4016846910220c740d882f102ae085a178cdc9088e373a10bc081091e1694251921f021e20ac9a19321053647441c287cb0d62137c05987e903fa281410b844705e10c76236802d1022057425184ad073605dc2348adb063a0ca671a84471c950c762fc86b92686373a179cde51bc60ef46ee424b8a5611247a681e0837f1f343e58785212e092c12883ad09fd065e9f2826527e61ff204ec157021e010c251909926860e143e586b10d721fa450281fc805b00b42b8809d025e119c23681970b6e0a248ed8097006606fc179831d02d60ca41bc8d2e865316dc011431d804634da179c4a30046114469983870f9906fe09f848f010234c42108d570e2242642d482ad09c60e946a2816b1ab5065e0978197037e008c6a041bf894604bc24785a5240a10bc22987cd0f961374412909701aa4f940d28285012e05ac19485191aa906960df938a832f12b4251811d1a6210846b28d5d14d208ec2fd81971ac1035629b9392813b00b424784a3013a11b467f81a51a0a34042d4845319fa035419c8d0a81ab06a415685a9008a01cc1c080d504a10696016846d094633fc0228d01076642bc06ad1d50f010276251802d0ae211b467f8cfb0046055c087848f010216940dc921f1a26146468540999bc214646f4402382ae043c02284a3091e114414d9343070a1f343e5847509c20c4441787650fd207f4011831d0df61c1c0d280990bd500b604e812f09460354016828923b6025c01984510f9a1e141bc82f3072205ac6a742f38512025c09f91db0066128c22887cb212e13fc35385dd0a5617642d78379230a1fa43e68785025e177c1aa838b071a05ac69782f3021e4ac46aa438d871a146469b83cb14110e2e20a838a86ab10846b092b1032f14646b3402d823a12b42518125061e00b469f8d9f021e065a016c11d0a66299c219802c861f04942108d65032f4e3c53340d5894604bc161846911ca49a48c691b304a604fc06a8d63008a42643e687cb0f0a425c85784ff1fd61ae47ed40d581aa14cc8bf84130f9a02dc3c28415215e3c3206ac0d506aa117c2d482ad1e0203d608783a51055027604e819719fe34348bf83790f9a1f1467e87850fa24b2c683843d1a16508c2d18d01055a06a407f825101ea34120cbc4a308d20de40cb8d630876378c1f284eb0a3202243e687cb022e393c3c290970b4606447048e27055a06a498d8072832f11a41bc819722fe1f343e287850fa24b2c6ee8e03078616a415681a90916094407a8436832f37c42fb8df50a3237f42ff81051bd50276251809d19f63434087882b1e4a1f2c68587e90a324ac4689409d89460f9c2db846907d60f9402287c50f961f4436a87650fd2425c23594171b9e31546288e3324c213fc08791d1013a065c0fe8eff09c2137c059830f0626008c2ad8559034a185c0c087aa88d7128c9658dc9021e3c9495884370a3238e21f3c1d507ce11862348e3483ab128c24780810b4a1184a0b8d631b9e487c0878e4503720752230cdf7024a12b4219445fa71e1ae452f44558102060c9e24453a7be4c1a1decd730bd2138c1de43d187a225a429343dd9b3e0ddc6c5429d9a0234346839277020a0a742ff839d8a32344a0dcc1570b4a17ec35891e90ffa1fe441287512732170c0dc809c86bb0e74800406180c20b020fdc22d0506012c0fd919e86531694251848f065214dc902842f0f9a1f3c271917306ba209439c8ef500ae4e4c1ed82071efa0f7440f41fb83f60b02226c2671ad10d060b483408713123c1c440c982ce03221b8c03523fd065e0b18196866b09dc1b8402d805a0cd2073c04b01cd0d160358344802f42b400b444b88fa3892224c52b0aa1033685080cc819302240644103890e040a074c60101d10d66802901b06b23c6a1d8c4a30fba1d2c29787c523da0ec2223d2cb0fa61f1c22385b910563742223c48f01021ea4705444582621b2a07bc5ff064101a607b8068888316e4700442f891e02042d2842e8673119c19c443fa272175a21ec3e50f8a122c68043398672341a21acd0b094610d221dc3051c8a0ce60228338886f08ac718443589ba1f72219c5f917c910be96d9204884717fc3398586802f20f483e80168747293c52483a3148d1086089810f1a611076089810f1a29) (q (ReplayFast.packedGroup 6 0x464c1c2829b1892313435c86b10d561adc3e687c50f96137c234876f0fa21fa47188eff03fa381c038846d080214bc2aa88050799003e04f80f5001e37448c987cb0fd207f423683690a32394a007c501095a128c00781771206146408086d115b9003e280809f06f2003c6df93430d620262007c39b013e050407a84ad09d6003c1168ec104fe0bd414f80b118620ad405f8187278502c60ab80432326482c8e887c508e202c4004874102f2026a007c00f1b824d0c35885191bf9003e1bc84a3008a481429b87cd0ede1e140078dc30b4e09840d49095100a28e492d908b05520d6c35b83171311003e25192050f96425c36a8537008a055c16291e9001e11a423681250a32393c5f289a101f638e207ac0f5020a04bc08e80a30a360de437c81eb27da0e540d28d411e4a366a0d2c0a306f207ac9f68811095a128c0ea846708be0c3c0df8d37034a0b720eac0a303aa07ec9a141eb9a5e3c946a64105825e1404051851906f204146a08d511b424d0c9f68204820b204408293ed072a04049a18a5f0a6e34c2082cd2f023e355207ac0a30102343c0828d0b091a137407a846726aa0ec2082c0a31a1e128c15281051a1a0de410c8cfd0f9613ac0f5909719fe4f9412583b4820b119c08241eb9a1e07cc680410581460de467e84eb0112341c24485711a1e00641528c071816128c04083b90b4634040f98cff045e085c1da810502ba1ae49f282a70196297c3fb84e109be14d429687d10fbe07ac77f41f3a40a270413081a90f9a0ed43c281f327e10a9667d8519023e344a14ec823212e080213ec0a31b0109be1bb8d62831312940ab810f031105e60bc93c2849713ac98093bd06f60f8210bc38f09d60c7c98092b7277a09fc91091230cb6490c28c86ca83f71ae4080826f1b09075669c85f71a7906fe69f83dd1ac5062695887e523d1040635c86b10ac503d62fb8d068193207c2fb8e208127028c688407981463532011c10f068a34d200cc0a70946024c03c80a30032008c08081e70191008e2ef8019057a024c25684a300f2028c24780810192008c2d482ad031246345f984ad09460eec557921f02d6200c07a83b90a32174422b86b5174503d607a8f168313047469a810f14a1008e064809300f216dc05180191e0e35a423480951f923e1402c80ed004503262ef8019057a024c25684a3014603240c4809f1b8a340c02192111c2e146422b8ba10bfe0a720c4c15b1401032600c82ad22b9024e05380c900f2024c6ea8019100605740c48379012a128c7a48f3d0b5201140d481bf08a1062604980790032032404a8dd5100605741568f491f0a138c11c4101891e351c0ea8d68819347f4049407d858e059c6ea91b3026e02ec0b3804d019204048428cb700f9024e0538092819747648eb40938032128c04f80cb0312006404f81fb017605a415280930c5a05e42348e1308da0d4c70c4189813e01e425180190776123c2ef80811006057415e8dff054a16a490f81888197123c06541d58b52114a0c4ce17039a146422b844303661ad45cb9179173d032e6ec83af08a5024e0fd80191c2e0ebc1254079814e00640658079014635fc8d983791eb6059c234846d06b101e606580930146006403c813f02ae46cc69a4079891e169404980190142114c06584ad0146020490f807901ca4634129828b10061ae40c493431e2d03966be8d47023a34d4a0c810f10061ae428c86d114d901e6040848f003202842d2921f08a6028c03d918d2366094c072880302d63d2403c8f3c81cb0cd40c48f9480f702842568d47023a34d46ac810f0a6e28cc0b5807a8127128c0658093003203948c691b304a605b4401818983124f92072c0cb012601342d280190776028c24785df08a6351c0b39229017613ac0728117216a18ac2da4093809a075409f809283ab47f402685a50146006424780812146508440181d508d2128c12985a50032123c040921f06b90756251921f1af9032e0fd8019013e386c2d2824b1c2e09f42568dc51402032c1cd81d50362085a0eac09f003209f40fd8e1b08da075213ec019013e123c2518e1b0b4a114c6ec81fb0496385c16a827d1bd90b5627584a31c36046440193e50ff21f2410c829d88da3862065c1771006032c57d427da40a1f343c28dff054a4c42125c019091e11541f641fb814600640e2c09f1a05036e05080da83131ff4412933d0a32115a09bcdd5025b059c05d812c81ff03fc1c187830d8a483a085c2ad14a101ee401807b0d72058c188839f0b91032e28c86d080fb059c05d813705aa4bea00cc09f003101861618075045a0a0c06582f505f607ec1e7843100c201f2078c0090589034695a92948197014411680d080d313b427792b3245d0066051801880cb04442918a4a805b0224034823c803300b40788515005a03c414180cb00a20064408848f0102177c1bc8cfd011202ec680829d0b520ab44fe806526024adc842862b058215a482a8d0d0496260421a91230215019604480bb00a227f44088d010506303425182c3028234140ae921f1a16508c29281c514be13fc29587fd0ff24bd43c287c900ca11440c48005263604e20e2c8111a0a1ad41ce410588a633f40408d0502ba4f941328197243e1ff43fb800b1a161e143a0809b049a05e41c0813881e300b4082822f1022006424784a31a1e) (ReplayFast.packedGroup 6 0x5ec0c1817680f311b4018c027031a12b40b8800f0062018c013818d01fa05c408e80670e3a0b92033c17b030601e2031c5ab08d21c843899141122e17c41198116806303e437c8027031a12b407e8171001e16ac91c85d50302025c0ed853d039200cc08b806308de019c0da84630062126c27880c10d3a0d2c15c921880c7045c2348a6b04421b8c278849b00622a740318228830316ac2ea85b703ba468412482ff022e22ec46c88c3114e22dc321817b03020ea47fb40f9804e063425680fd02e2003c2d58647283a1b1c129828d0baa14ac04b846d023a1664172817b03060ffc83d8ef4812f009c00785ab0492045c019c0a70775009e04b800f00fa025c019802701f20064051809b0a32350c9f68da326861ad46c740f98032028c6a18f251b39026e053827c804f003c04b8033003249a401391b3231a11a409f828f013611b428c84430366029c25680a11fa6200c80e8f9b1e3a03e45e3409b814e0064803901904763c7204bc0330032025c049c09f0125025e00780970186006401987290112049c04080a7013e318470e84a308da11a47268e37091201642fb8e49077214642d18e551c1a01843398dfb008a06a41f285330f8a1f2c3ee87d10e4e1fa427084df08ba3bfc079874709b215540cf86170d5e297a04bc033011b006404f8dd3094611b408781570086393441591eb0f9639243f4851925623952038c5ab0112045c277813d0176059c167808c806701c4019800f0b56022408b84db027a01f40ae80970136028c14d8d3c8137057405185ab0112045c26d809524163c941db409782ba003c9348469012e029c04d4177a4160a6c02281ee81370a6c78b40978bb6029c7928f1280e300cc00785ab0112045c26d813d012e026c04f80708137003c09e85ab0112045c26d8033013e003c04b815d0946475c3fc87c9014e11b470b83e5089e37d4295906e812f05740c1848d23ae1fdc3a087e30a121b5c90c829f2416000404d4033801e00cc03e8096811b4bec174808c812f025c01981b7014e003c2d58089022e13b4277813d02d2486c06480a3038903262d591f90c8e0a1c8d2844b247219549034097814e003c09e80c88067029c00785ab0112045c26d8177037a200c14491db012e00cc09f920a837b04f40d2d41f0a3505de0bb81a4836f028c04f8d04834b003c2d58089022e05e626d809f014633ec0ab829a82ef003c09e80c924d2009c40141058b56191c28d40c9801e16ac04f84690a3603d432380c881eb385c2fb8e12801f029c00740e58946064a06fc519088503760808204817f1ae40ae84a306dd02de0b585628163028c69a4099a77220aa03fc53100f709844e940718146342a007c09f001e01c403d807f013246cc1bc81671eb502661bc91b308da04fc0b6816710063d6435c83d480ff01ec04f800f00e20de403f8f5b1e3646cc792934302d6405c28c83de80ff0de48d9846d08d204fc03f92d310061ae49a18b0314bd01fe8d9813f08be200c0b58f491eb23d4c00b8f3c80f7027c007807100f6028c1bc91fd1a8d01ee04f800f00e2003c0518d3502ae12b46bf84a306f23c9414d80e508ea01ea038ce1b0146128c681837900e2376404c83d90f8a1f2c84b93e5100601fc08c84db09d637fc3438e1680ff0de46ec80a31a06128c6f6807f008a13ac70b8469066d0266051846d1a0501fe70d8ded212627043e688030f0a4fc41c08dff01ba4eaa038cdc51e4a4d0c70b851901bd005e2d3852f008a09840d480fb22c1003e04f80f5001e04bc00b881111ca46cc236846903fe02dc09f807100fe146404c8f250bee3c9a04ccf33082e3eea03fc0b7095a128c368807f1e023ce429986b517d101fe251810f26860e1435a928c80e3128c79a8d63021e06da00bc4a3102223948d9846d271e04fc2278a5f0f964e1c080400f813e03d400c800f1ca2005c1bc8de700fe39242fb807080ff394425184eb08da393410c87cd0f961e1484b93e51c5601cc08c8e0d070206f46fd40178032374c00b8e49047601c62348e36802f374c9a186b10a323952007c09f0282003c07a801700e2391c2fb846080e311b472583791bca316c251851908d2394c71a836900e202dc0ae819108561ad43fe87f714be1fc43e883c70e1d01c627580bb011201240b493bd169a0c6c0c39163056a01fc7fe4017802e03d423684a306f2146c234807104321f2c84b93e5019208643e688250f8a02647188e03091a0dca04cc7d10a5e0124244886f1dfe313c6f08e070aa602ec0b4920326f60c6c26d9163068208f46fa81a704c203ec2e240719c8a17dc182401781ea11b428c84690946005c03882190f961fa484b93e501322822038c4a31c4e0c146288c551c9e057435c93e50856297c3fe87f70a6a14b441287b50fa2382427e8eff0382091429384b71012073a00bc379094601c410c87cb0fd2425c00b8e3901334ac40cf91e8802f08643e287d10f9a1dbc77f8553013204fc00b80b1045a086a058c52f024a154410393b71c1e37f40228804813308643e590970a5e0de425191e923ae37a470784db023205a46fe89a1024a074c56f40719c9e378c35884eb27e204641c0938f1ac60c54704400f813e003c0388dd11c8e055c021921080e3003c04f80f500e237342fb84691b9101c6251806b021e055c0218f252686))))) (q (q (q (ReplayFast.packedGroup 6 0x6a48bf815d056247ac9b687c50942084410587410fa21f8c393927309fa1424079840b060501a60078047025e38ec71780a31a1211b471e8e050a5e003c04085a7002e1d640348df30c4e390c116815e826708043fb87f920da1f240eb92ac824b19541b140fd81fa4202038cdd5009a0b1c147807081af420442992388163137424680a7240607a44014069898e035a023c0a3013e011c05885ab23f2003c69d8c891b96021c0f3926908da045c0348f151e123cac9718efa81fb025c91c4047813e02c407e813d001e04940f380471a95049609e800f008e377a083c46924d238ba07ec0b1013e003c1a3800f014e03f49348f25201503f67928e3a80d30a3c03440fb885a18245308a3514e20fa41d040f98352097414a40c181821142058c0a30161035e40e8024816302c406b80b1001e03e428c8d3b023e366207cc00f1a76003c1a340b1813e02c400780fb01f23cb4236800f1e2a3cac2a48f0881f302c407d800f01f2029c80740f9816203e407d918d04a646cc236800f008604fc792934305364d6c080847502d64b4c0a58f550c0e3dc207dc2c3001e03e4408918d08da23940928253095a12cc07d8f2d13823bea07dc00f284e0f5c7d99045095240fc7f181a901f62f9207cc00f1b96003c71f823102ae464c79287cb1c76425c28c91e91c8503d6295836481af003c6ca40b1813e11a40078d9508d2003c69d80d7016211a40078d5f095a14dc25483db1b0e03d46bd81931ad903d66af8467050a04946b682611711035e234800f1a11031e00783f4816302c423480c5801e106a060c7fb23d102c604f800f08d22044684409384c60be2014c0290126244c16d89308137035c177409380520b841698954811b195c24a40798b5617c4648924080cf14c410982610e69018e5f78f8b17d9012e19a881e8027021c2d5811710220a248ed846f210248e4009809708ca17c46488713056d009e353923880370224034801a804b1ac430285c2804708b4234804b0b564a1c141906f14d6195417d853d048e42fc083824107c6423c0ef4019840e4f52007c02500460064007806300cd003e0128027001e019c93480a700320de47ae4067804e009404f801906f2379a031c12f013500960128023004e018c09780a701460de46a34033806605d2031c025004e027c051837919f9009600785ab0046009c01280871baa11b408b809508d2017c28c850d14d6402418385d480bf16ac04381170c5e092428d82bb201100962368024805324844e582d7128d0096007802700521464012846902ea25c403186810b5603142ea928714d631fc28881331186231c26688d4804b003c2d58027004600a423480250066088453585130a22017c03185ab23f20b0c1438075247221149e44025804e003c011802908d20124a09802500c7029c04f83791bb100c62d5850f0a26045c47a9218804b16ac8fc8287210229ac11085130a2204cc02f8025108a0c6c15a82f48053003c013818d006205d428d846d08d200a42d5806303ba1754124924514d6045c85f9140806716ac84083f10ba900c6007810508d200a6053809f01e9008e0138023005200640518d5323ca350a014c0290062009c007941b02e500c600c8023001e00a48d791b3013500a6011801901260234011c00f0b5600c40438117004e019c011817305224204014850d0b1e17c2014d239231a42042d58087022e47e428685f1012e204402782270601008e007803100ce12b401391b3023a008c28c8029235e46cc2d580870aca071c08b850d0066420414882ef0366441403c4029a35e14648d9811d236216ac0438565038e045c8fc92390baa0a4429f91392342037c0d9833b018e1a14649850d05bd008e8d9811d235e46c42d58087022e12b40e3823f0a3200a428685f1012e420414882ef0366441401140978caa14842a64029a36646bc8d8823f023a16ac91c85d50522468406f81b30047008c0638165125a00a40898215147d019e0078031004e030428d800f0062019c236811d095a009c0c685ab010e045c26d941f0162025c13584f1092e03e45178a7b099e29e207cc02702f6060c77a80432415025e007803100ce11b408e941f016216ac043811709b6025a058c06708da009c0584067801e00c40138067018306940b94067895a009c0c6800f0b5600c40438117236246cc8d78249023a08fc84085d5052204c4278912b00ce02c6051816480cf1c740334079818e029c0584023847e04745188a89021e108493c80228063003c013817101fa00c42368078806716ac8fc88530ba644e417783f2806300c4007802701fa05c403c4031801e009c0b880fd0062146406080f9001e420434085ab08d203141468287006616ac09992191146029c04f82351c31031618390090a2614440999141018a0baa07cc00f004e00c407e81710b56175406080798b5612b40bc8079022d030625685ab08d229ac09980798946230a018c0310a35019e17282350dc100c6013818d095a03f40b8806700f20474018871d018100c600780310b56455403c811d00ce03e437c8027031a12b407e81710e3a0b940bd818307fe3bd47a182970ac50306172817b03060ffc0568f5680cf00c400785ab0baa01e408e8027031a12b407e81710b32019c1724097801e1504013818d095a16dc00c859905ca) (ReplayFast.packedGroup 6 0x74e0078ede839f003c75a41c9801e3baa0e3c00f1d4907160078ed68383003c75d41bf801e3ae20dec00f1d7d06de0078e968367003c75041af801e3a6a0d2c00f1cb5067e0078ed08333003c7644183801e3aba0c0c00f1d3d05ee0078eda82f3003c6924177801e3b720b8c00f1d5505960078eca82bf003c767414b801e3b9a09dc00f1a2904e60078d1a825b003c74e412b801e3b4a093c00f1dc504960078d268233003c6d4410b801e3a4a083c00f1d2104160078e9481ff003c74440f3801e3b52076c00f1dd1038e0078ea281bf003c77040db801e34b2063c00f1a4503160078e8c8163003c76c40a7801e303a052c00f184d028e0078c288143003c639407d8656461a020c10f00820166252837c807700d401d4055806235ba01dc10d019d005e12a8a96801f0154007803b00b204bc00b80a080b3005c02c803b001e028c6cb4059807601f402a800f2366029405380590c4e005c9348fb51e5e0f6c823405980760162053c00f02d6005c7ba40a580aa46cc8c6803b024e05cc1428059814e003c00b90108077015401d812700b204bc05291b311ca05ca052c05500760164097848f00fa003c05285a512b2028c3e28d5f026634ea052c0a5001e103a052c0550076049c02c812f02f6003c0f380a3224234ea02cc03b00fa015400780a71f260164a1084b301fe3f2a02cc00f00fa029c7c98055083600ec271812703ce02c4807403b80fa015400780a7007602947c98f550836506c8fe918d08d212cc78a82531f963ffc0d48059049e066406d40a5807601f402a800f24d203140528408818b003c0518d4a814b00ec02a812f095a49a414480a700fa003c9f684b30102028c69d84a906224fdc5bf4081a5760c9c1b682fa8077029c007803b0102103c007807d1f6611a4236903f04564112040c48f00fa003c04080a5018a11a42368fab01e6358a062c00f00fa1022052c055001e029406384b300620312063c0a500aa003c8fe83db1e2902c61c48fca814b015400793ed09661ae40078055025e0f6c96e8f088077029c03e8055001e3d047aa8f73025e3bcc01d8133085e1f3426e88251ede035428c8f7680fb015440880c500aa005c408800f00fa0286053901080fb015440880a1236604fc8c6825308d201f400785a9055a0294271817b0efe1d0c9398104814b003c0538f5480fb01f402a88110143003c0538fca80fb0154a0c881123fa01f405384ad002e0af402a8087001e404480780a109660ab405886b920162e8c06f83b880fb005c02a8811057a5064007828f00fa4634256811d014a40440508d7b068a042a052c4ad00aa0a3c8c6801710220af400782a1014a361c69d825709522de204fc14b1042427a02ac09f001e381404f800f00aa38ec0c184dd002e39040718e2f08d20ff202ac09f001e015400b8e411c7e041c6e580c7093e03b40ae81471c46377c95b81191be503b6007809f01da37cc04f800f00aa38fc00b8e41018e0466702848f0b4a0ab48ba81a904c204ea076c09f001e03b4007809f020e372c063849f00aa005c720848f1c7e169404081251bbe4adc08c412589c647641004119813e003c02a80171c8238141568e3f0d6217ec24785a51c460e64215826508ee20740968ddf0e8242841c091f50272002c9c140c7801e027c0838dcb00aa005c7208e3f0b4a146472185fb0d62046406391e90ffa209406a814b0b8637cc71e852b045e48841cc4119801e027c0838dcb00aa005c7208e3f0b4a123c28c8e4308a6377c3588081244a136c6238c43027e05744238b4d1c46061c70280a7025638546f9827f063e4c0408c822303c2448c0929242820f003c04f80551c7e12a402181570a32030472140ed8a32390a02ac055018f027c063405580aa027c00780171c81015602a85df013e003c0518d09020e11b40308e3d01da37ca02ac09f001e015402c81071a11052e2979390827713cc6c640dfa16e037a099c53720a504b64eb824c825748143be8d8281e74b2c3d487d281c70ab41a782c881bf04c42da40d18112034205dc4a924de414a034c20310bd01463a98630808f4f944b4930c8067020c2719232806305ac8d9402d8112423427684ef017616ac8fc8051035a4acc95a85d50cb22b92012c0330469005e04f8017001e106c023800f025e0ff200bc469013e011c0348017004a00b4097942101be146404381c7001e029c0d9900f1eaa12cc0bd8fcb072e00c41c18b14805b009400b800f188638fc6ef80a3014e16ac6848e1508da008c27181471c7a37cc702917f008a1f343e284fb0f0a41b412982870256388a012c01700d2011c007813d004a38fa00bc017008e50840348025025e003c0538fff1eaa12cc24484771f950096026808702ce02ec2758143077204b48d98091027616c41e980e31f4e06bc016401780d2003c71780a3014e342470a846d1c7a14642978e43002e04cc6ef4017801e011c2758e05001e38f472186050d6214bc2db85a7002e00946f9881d045a046407387d10da22ffc1b38efe80d301a40a580f3014e011c8fe800f201e106c02fc46d012a017a0a5c06901e6011ca1080a7001e402c0588fca820b029c7ff40f3818e01a602380c3001e0204161812f028238ec6228e2f091a060c02c80691c7e028c684846d0046041471e8e051be61374711804504ba)) (q (ReplayFast.packedGroup 6 0x26b2012c00b00b6080c00a9081051a017403182ff0b56175410081f3004a1b0c2218028804b016c10185ab0baa1a640059081051a08bc12481510d9e1c74012405d8016016c101801521020a342d585d503d6028c031820103e6022409e81170262075404d82cf00524ad40d6805d045500a6005805b04064204146822f0b56175436186590c9a07ec305842906662f5c2c18bce802b016c10185ab0016028c0f5853d0a8a0c24005805b0406018c0f382010b56092400a9239051a076411782ff070600a408b808502ea0bf2042c40705dd00a60a4891d135a0bbc2c2889b13610056005805b0406018c0f985ab002a174c042908f022e077c014832505dd021612484e30a561a9c05282b90ba6002c00a81eb0146016c101806303ce07cc2d586990602026c8af80bd010a0c7c89e822f043e0d7a042c00b00b6080c03185ab03be03ac0d5813f036a4324234807b83fe01ce9b481ee80c7002c02d8203011a1a9c0f9807b03de128c03180730456000404240738016016c101808d03e61a9c03d81ef0946018c363822f0d861af42d580a303d606b403980d10572034c124406383de08040fd860b0ce6018a052c14d055d02362d5923903a2175203dc20103e6016c10185ab03de18ac85a84ad215601cc0fd860b0ce6286408b808d13721752039c05b040616ac0058073044a12740da407380b6080c2d5800b03d607fc166878f23da44bc3e581f10be6425c0ea90fd03f244cc8638fdd027e232c7de80bd2119016e0f7807303fe47b43e2807b00b5021628c81d480f707bc03981ff23da1f2c3f4807b0402128c08992b080e707bc251807b040201cc0f9860108d208ac2ab81e70bbe0a8c15e8ba1174e18ac2b3407b80a60ba4039c00b0a2a08040f785df001601840ff91ed0f961fa43e284a302264ac402dc1fb0a3201ec0ea40118b564552005c00b0456046402281ef0002128c84c81d50f96425c28c81fb00220644117401181aa075c0f7800b045600040ea805b0232011484c84a30f96425c983824909d6079c0d480890772168c3e68785014607ac1438011268613fc15c813f277a4fc45a681870702094414f82f5108a08dc23740118232002c11581ef0002075402290990f9a1e143e587e90946425c983805b0ede03f410180d503ae09240f3828700e602241dc85a30f8a121c042874b09c2137c0d487d10e56029415d84f50a3207ec357801103fe11b410085570845004624392592552004429184bb27f901ce1cd81a9049207bc2518ccd238a0e041558073057212b40ab810f03fa0e149a1831317161c1c7fb40d58232016c005822b03de00040ea804521321f343b7878509461f2c84b930701fa080c41280d50a3207ea07ec249058601142ef813d03ae14dc4e081e70352169c130880524b64c449a881ed080a26243c682a88193075402ec00103dd016e0f98119008a016c0eb853721261f3483a81e680b707bc0f98119008a002c02e820321321f343c2805a80bb07bc1158001094642640ea87cb027a425c983824880a711b40ff400b88d207fc064811908d207fc233820100ba075c005825322f61f3c39c87cb0fd21f14109803700de014c0f784a32562135c0fd84b50a3211940ea80fd00f6080a005d17b0f9e1ce4109803726da002c03780c9822607ba02ed17b0f9a1dbc299805c80f7122c0f3405d80f6079a006c00d164d016e40581e6805b138c0a38238800f001c1178001045613740ae920d08d207fa003c0010456128c26e850126020c7c084846903fe00e48f683490f961a9c3f484d9000e448c1fb8419196d001e1c791ed0f8a000411585010146211c27681e70916080c23382010ce607ec0038119063e00b40eb91e307f207ca003d1ed0f9a1dbc05192e300fe07cc06481d68003128c26e80a5057612e4175800708a200044ee858b0fae06543f4833e800f12e424284a309ba1f143e587d10fc61fa484b89dd08b64ce428284d5067e13dc003800900b60174206868d0c720dac83884930f56147c30b42eb89ba0d3493042e9815e07ca172c14722ce000c93042e1a30a060a16ed3030189099e1398267036d0b6e12e8944820718042ab810285af169c29384e31ebd003e007841c85ab003c9da42d3801e0f020ddc00f03750b2e00782ca843f003c10f41f7801e07da066c00f0199070e00781c283c7003c0f1416f801e05ba03bc00f00ed0b260078a42858b003c5bd42bb801e30aa15cc00f1b490ade0078e76856b003c74042b3801e34a2158c00f1a550ab60078c768553003c15942a7801e3aca152c00f1a390a860078eac8537003c7364297801e39a213fc00f18cd09f60078e6484d7003c72b4265801e3972131c00f1cbd09560078ecc849f003c761424d801e39d2125c00f1ce109260078da6848f003c73f4245801e39ca120c00f1a2d08f60078c688477003c7374235801e39ea119c00f1cf108c60078eb0845f003c6d7422d801e3a62115c00f1b6108a60078e60844f003c6904223801e3b1a110c00f1d09086e0078d1e842f003c7414215801e3a1a108c00f1a31082e0078e8a840b003c72c4203801e36ea100c00f1b6d07fe0078cf883f7003c6de41f3801e36b20f7c00f1b6507ae0078c2c83d3003c73e41e7801e36aa0f0c00f1ccd07760078e6a83b7003c73141d7801e36e20eac00f1b69) (ReplayFast.packedGroup 6 0x4bc09b824f039e091c0a284e3038a004490682b1231a11b414781c7024e4b8c085401b802200cc0ee8dd5049e057400d82b108d246cc12a81c30a0e0712019c5010066006c0278dd50099013e09d846903b608a425182ea809b16ac04381170a0204bc038818d008e0a941a1821b084e090410d82ff02720e0c0428b14808f11a402f403382ba051c019816f00e2098a019c5ab010e045c8fc82911baa507c91c908104fe09ac22586550a424ad200dc4dd241a076c097801a802f02bc0e74011802204bc4088289002e020493482c30066011c0148139043612a4188825d095a2dfa023c033002e12a40868011025e20441448081235e04fc93482c3095a04745258a5526860efc10a8065096500ce00b801124d204bc40882890276081413181a504ba12b408e81bb03b6128c5254017802246bc09f9269025e4fb400b813b04d6138c0194017802249a49f68017009a090200bc011102204bc93493ed002e46bc09f8289005712a48ca84ad023a019415b4017842208148ca823a80230044057802a802300440238011231a005c10d802b027612a42ef82bd02720a8c12b84ad16f1005e008918d027600ac008918d0bbe055c0268241027250640b582a304220af400b404da3ca031a023c04d214500ae0158095044100be2538a5c805700ac6ea8265002200bc8f282a0805f4fac122402b836e00448c682a5100609740178171005603e4132402b80220b1c015402f836e200c12e81b100224634152802f048a0b1c13282cb021a119c11f823104262cd49668a3c805f06dc0a293ef0f06425c27191d705410046147829104a60044234802f08da011c213804f042e06bc07481b2809f013c07f81031ac5013e151880b0f0242843e48795009e1804427404f8256011484c4047842a08b40de8319037d00be008846902e206dc148828f0442094c23682310352200c299802f0596422a008c28f002200ee005822080230a440088037900602bc10d401184a600441528037046206dc0d48b00806f00440db81a904a6119c0b8802f054a0a54132402fa3fa00ae06c82448023177c15e82910022083c10681250272119c21382a3044e0b8c5cd8443005e14640bc84c9018e12e45d2401180220a8c05781388023177c15e828f0522094c0578139084e202c850879505ce180c300832301b6049428c846702f2089c26480c709722d243c98b98801b0034057802b0a6e0044015800d04da41dc40e90a1101604e2006c011001a0a9401b810d02ae00ac254813303721f2c22b90970a320b8201bc00d04ca01340158011054a00dc29b803b073605b404881b704a606a489882a103ee044c8f687cb261e422c3f4883109b100ee401815d03ee0cd2006c12f0056004429b800d02760f6c077821b27da0902006c02b001a4fb401d8157021a12a41ed813303721f2c50490970a32461440f403b801a4fb40158537008a04bc2d282630d7209dc9a8403988ce08a2006c02b0a6e04bc006814709c603bc019d20d03b50036097826b02ae04bc015801104d6043425481b9001a08cc28c82b4805700440158029007200cc01c8011005600a44088245028e138c90682a080730044015802900722044a0c880302ba14a41504039802200ac0148221025e4fb434182050d72027c04e820a805702bc01c802b0bfa00442d2821b0422057435c842704e24c34027897d103a208c413813902f242843d987970546066c1e482e70286069c1868207027603d40f2403980560044057821b04824c3440e837f027100ae969802b00220844019c23b028e138c906820a80570044a0c800a801b46143fb87f920da00343a891c7048200ec1354029854a2044108402580a2495a00ec0af0441006e05782a08023463412985a50022006c00e802520a644ec3e685f9104a172435c846d0379009613181db0d72128c9a7844e803b4634129828b0062239400e8265265a081200ec5a520a644ec3e585fd0daa0a8409a8244803700448c685b708da0b1414092d30a5e0784118935f037900468d9813f08d205b40b3812f00221694251801d2056006c3fe8487104a06fc9868170803b0914023824c8037020c27180ca8023088c0e082b70542121c019400b815e0842003c16d2365000600d81ef0a320754000822b000e119c1004007803607bc251851903aa137400881d7001614bc10c82d90f960b9415c9097049244cc09f8006803707ec00881d7001607bc00d862b003a11b4073820121964eda00ec011003642d494581ef0946146c0eb81fb0d624d0c15c800b03fe00e408991ed254e03043e584db09c604fc3f48249108e067426c8513030e4c0433890c105bd006e0f784a30022075c0fd86b126860ae4005801b17de00743688655256e2f94124852f09c6051c100936900a500764f1844517dd006e00881d703f61ac49a182b90016182430281f3040211b40ff81ef0072128c95380c109b6138c09f82490056067200ac7fb04310046005805b0406005400880a30036008c0ff401b80b6080c005801520de07ac05192870506006c124814709c61a9c039401580b6080c00a84670456007409e80c8803b0924005805b0406005410e822f02a2138c2d585410baa1a9c236807a802b016c10185ab0016080403181e7002a4204146822f00ba092417f8383004a045c00e891d0b02))) (q (q (ReplayFast.packedGroup 6 0xce0cf80178a3202c2006c00d009a001200ac0190001003600a82a7001a054c0004015801a0054000400d8066430c00b80330016003414b84a9000a03cc2568111023a4d1a019c00b002e00340028033052e04bc0164033802e00cc09f800b001a0014079920d09ba4d0c06e801b0a3203b2019c00d001605b40b5829703d24794079402d815e0a9a00bc005003200040e2802d006a12940888033002e093c0b5837d048d005e005814b06ee005a019c019000200ec00c8001006e073c016800b02964b3c019810a805b00640008005005a077200bc10b1022005a01dc24f0016052c96890c302160f6c0ee40378016052c097881124ca077408583db049d00ce02d81c6805f02bc002402d825e005a00cc0a900090056055800480230054899400580660014008827300321132008c0ad00324ec46bd4005803200446bf800500810066002800102a6004600c8211006e031c008802d024605e2008c02d02b6004483792870a561a9c52f4011805a2a7c0928011001d0066017857100320084016402f806600bc01e803b0362086c3638287087248e41ba403d806600ec10d803d00320a1c2ef812501b617fc0d880c70ce604e41ba825f21622e4a01ec0ad054a00f401d821b05620a1c0ad92390d4e01143ff873f011e097c09c404582b648d49788179027a090201dc125006609d40ac8298806f0014017800080670014000402f815a0a92014c03f02b6482a00cc03305490016002800b05660a94014813904c206a429b8279212a3e1c10d829f003100160298005284247f401d8241058600bc0c784430da2072c01b81a106c235da01bcd6b006e2822017c241018e1464022802f103d01160d08d6f005f05f41ab4005805e146409d8045018e1294087805525a204fc7928d6f1b36207c1e893e705a21fe40cb8751000a0cb2022c02f023a01149698d5f1a6210840ab84a500ba05ac12080b522ce14646b0405d895a28ca017c045005e4b4c6b28d5f1a62359c0ab84a50c121ac48f487fd104a171c6ab402f823a0b0c0c784430da2031c256802f1a8234dc25186b9179100be087802e80ab0844022c03b00ba508413680450a6e424c3e687cb104a41d484b85cb1aee146406384a3260e090402a8f251a65017602e8537008a424c3e690751ad5017613680bf018d016e254819280a7022c016400f809a002c000805302b6016c063803f2416128c271845105f209043e5851902721fa406d825f01264ac4108821b02124c04007405b801600040ad84690446128c03082f901fe097c0d74057815a0a82029c00b0002013405682a508d205c2028c03f04d6076c271814f2415013e12c80e2809b002c023c0a9000101060568d0e8077002c159403784b6169c14e9168806702b4016c00b03fd00ae00580ab0001006e005800d02ed004e1c182d680231164237400b803600442d5802b006604842728011010e16ac08b803309de00ac00582892472035c389872100260eac2f8400b8036055400885ab00660484015802d018602540058221054a0b2c0c1810d260612a4070400b805a002c134801b0622109c00880870b56045c01984ed09de04848fc802d025202bc09280a702f244e40bf4033805600b400d80c302e646bc01b801b005a00ac0618173236246bc01d8155062200cc12082a5027202d42138269070601f2019c01b0056030c0b991af006602bc12240338036055401680110056030c04385ab02e6045c8d891af0076136c0c5874d20da21941c180af036d00ae9fc80110522420429592390d9216ac0438117003600ac01981850a4214342f8403381de08f2015c09500220a4491c908100f2163c04b4011802200ac04a810a80570044020803302d60a4409f802d0562006c061802a8067004401682b1003604340d880330186093c0d192cd27c24aec193832f038e0cf430d825d07260e8c14481cf041a109c51f4041802246bc0e7802d015e0ac2019c011003602540858033049e4abc0b5824700820712019c011012a042c00d802d056200d406183110066073c1448047038e0f3c9c2825d009a01b408d8a44809b042c12e8b35039e0bb45be8b8103ea0a7c08582db05820dd43b383fb083e15c48508b8327f61c14348902e808f00448d7813f05120254085801b062200b4158803505ee0bd40e38425040e097416d876d0ede1ecc3e683c90d4e177429590528067004404a810b00360c4401682b1006a0b0c10681c705b61dbc39b8033047e119c12a8057038900ce00880950216006c18882c3005a0ac410682bd16820b445ac402d8022006c8c6828f052200b493481cf049e042c094846d024d00b68c68291051e006c93480870b5611b408b84db057e0134401401b8066006c016827d025e01c40c18047015e05e2016c033027a014c04385ab022e136c01687a508da013c028846d015e031a029c14702de37541354051a41a475c10887f9008a1f2484c404f806600b423685ab010e159409e81cd022e136c8fc8141087e0a44144816f05424834152402d806604f40098095009e00b2009d269002500b61228221005a0a82027c033027a00cc04385ab022e136c027815d00a208ec1058293042d01460228051241604aa028d2e3049600b4096404f809a37540f0820525c60692026c215037a4b8c1164033803600440e981dd1baa) (ReplayFast.packedGroup 5 0x4f403481c88067009428084a92326010c3e5909726b20adc0198223018203cc09e8121038a00f62d685ff0aae159c5f54039802a04ac00b8005002a006c01e80010016037c28c8038807b005401ac0ad0591005e0238015002e013406f81e1006a04340958059046a1294035811d02ae02bc02e823102d6204413781bc802f006c05480af0002002c28c81bb008200d400b80ed01e60a9c25288112562041c3f787f504261d3c39c80f100dd005e05780a90002006c28c804102ae06ec035811d001600f400b818908ad00f605780a90002006c28c804102ae00d40dd806b023a1404408803d00660414252805906ee017405b82b4807b0624302820b007a04b2020c00b0536099414b88110c0a081401e81a480730054016803100c602ec2978537013900c68f280390d62072c15a8031000209ec45f403981be0114076402d802a078414b829b0a5e1ac40128a5f03b5009609f815b00bd005623684ad0029005e28c801701e61ac401c4015803600540058025005a005c08f80f2807303ec150402d804a001400d811d002a043428c800b006a12945348039151a00b40ab8a3300161ac4304837d14da09140b586d08073009425280050036047400a81570a32002c408803901da04140329343050a072a01cc811094a055c00d800b006a140401c810700ca4d0c14280dc8073055c060402583b6014c054800100160a5c25191ed00761f2c1319097260e02bc13593ed04c9006e02a8041003609f423680051f8e00e200dc04100e2000402a84a30086006c0ab9210803715c4005817708da001401282330036058c40f93ed283206040c180e50189006e8f687cf0e721f2c84b87e90daa002c0bb87c50222006c1568043074e0dc400480b300de0d6c27f852909b21ac45028181041a0824066404180e2000402a800b0082010c0ab8067009648440bd87870301019e9088176809701542518071000201040ab800b00ce0014025823103060044153404b8016204447282c520a61f2c84b913305ba012c0bb40678086002c8f681110f96484436a909702f605dc0c180cf1022002416e8067030101b60368230808301c4000800b00aa128c13e81e1052e004410c813f0f9646cc84b80050662098c932804080e300640388055024609f2038c05508da01c403992e704b20602039c16126c901c60b0803f00ea01c4908818280e3058401f921102a64b9c03880c500460182038c25f030101b69588456809f099c02782a680c704fc0b0805fa366000202dc469000901560cf8f2503b5014e2368004808b129c0878098808302bc132403d8a620f1403f403b82ba14a201bc02d0009)) (q (ReplayFast.packedGroup 4 0x64001800b000202842b8802300ad0056001800b0002128c95587cb212e056c9d884ff04a6009a009c04d000500460158002800f001c2ef80030b6e11a400640078bbe000c00580010446056c00784a3007e47ac0cc4003800e004c00b8003000a0054000909f0f9a1dbc004812f007602bc4019329044201fc0db40078036000e0098009002a000400391b323fa04fc00881e909c640ac90587f7000641b40f14011802a00048d9813f000e005c009801102020f5200dc009002a00040978036802f002400a80010036037c0978017054d006e00a800100260024097801b046211b4002803b2842200a00dc01b002600540008009018609b400b80bf015e01dc8d980048037005400080130012006c6b19329037a06cc0d091fd0469006e2368005001204bc01d801b2652007200dc00923da47f43e5816f266e0932009c009002a000409782a1002604ac00bc46d005d004e00a800101e6002409782a1005e002409782a10c0e001c8c68025038247f412982b7002604b200ac153009e00fc0ad808f0e761f2405690990541001e00380098036146400d8017000a00240ed84a308d208a42568039002a00b414d800b0002014409e8121007a0772004c017000a11a400d84ad0072009400a80330a32479402291d126860ad40af80090062) (q (ReplayFast.packedGroup 3 0x36443e5909709464ec40ad80ad04a60b84008800d000e000c0058001002600646c887c50fa2073c8d587cb212e1fa42518519001e13fc03684570d4e13442ff83210bb9004e00a800d801a001c22c800308de0284008800b0002015c0ad8023002500360088003001600042db800d00ae056c030801384160a6412f812c80230044001400f9e9a0024856801e800f003c00180070023002c01a8000801f119c003816500a6003c0088170801f000c003800b00420002003c0070006002c0008017038a003c01f811503a500160098004802f005c00a822300b6082c001800b0002084c185812c802f000c0058001002a) (ReplayFast.packedGroup 2 0x846d00090006007800d000e000c0058001002600646c887cb212e128c0048049002200fc01493b102b6484498384db04a613fc35385d90bba16b403082d50a9a31fc327865d002a146412182b505a603dc1234015801208cc0b480b8801f0034001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31710 : (runProg 6 (evenMask 217) (s31710,get4 s31710 0) p31710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h46 h71 h80 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s31710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3750,Z7655,(R u1 Z3 1)⟩,⟨(R u91 Z980 91),Z4682,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1559 27),(R Z5870 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2866,(R Z6960 u85 85),Z2866,Z2866⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4068,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1133,Z5070,Z1133,Z1133⟩,⟨(R u101 Z1903 101),(R Z6162 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z3099 u108 108),(R Z7067 u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z4236,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5223,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,(R Z6718 u85 85),Z2382,Z2382⟩,⟨Z3269,Z7212,Z3269,Z3269⟩⟩,⟨⟨(R u16 Z732 16),Z4414,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1447,(R Z5439 u120 120),Z1447,Z1447⟩,⟨Z2660,Z6827,Z2660,Z2660⟩,⟨Z3521,Z7393,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3813,Z7685,(R u65 Z26 65)⟩,⟨Z1015,(R Z4718 u120 120),Z1015,Z1015⟩,⟨(R u91 Z1598 91),Z6018,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2934 121),Z6983,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u8 Z356 8),Z4116,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1151,Z5096,Z1151,Z1151⟩,⟨(R u46 (R u34 Z2122 34) 46),Z6366,(R u46 (R u34 Z2122 34) 46),(R u46 (R u34 Z2122 34) 46)⟩,⟨(R u121 Z3149 121),(R (R Z7103 u71 71) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4270,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1351,Z5263,Z1351,Z1351⟩,⟨(R u121 Z2516 121),(R Z6739 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u112 Z3306 112),(R Z7241 u108 108),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4470,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1503,(R Z5555 u120 120),Z1503,Z1503⟩,⟨(R Z2695 u120 120),Z6882,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3570,(R Z7515 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,Z7791,(R u1 Z43 1)⟩,⟨Z1039,Z4943,Z1039,Z1039⟩,⟨(R Z1655 u80 80),Z6068,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2951 57),(R Z7020 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,⟨(R (R Z1200 u71 71) u85 85),Z5116,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2214,(R Z6466 u108 108),Z2214,Z2214⟩,⟨Z3193,(R Z7125 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z672 16),Z4318,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1381 91),Z5327,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2580,Z6761,Z2580,Z2580⟩,⟨Z3382,(R Z7313 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z909,Z4522,Z909,Z909⟩,⟨Z1519,Z5696,Z1519,Z1519⟩,⟨Z2771,Z6903,Z2771,Z2771⟩,⟨Z3619,Z7564,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R Z5008 u120 120),Z1102,Z1102⟩,⟨(R u100 Z1799 100),Z6095,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7044 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z504,Z4190,Z504,Z504⟩,⟨Z1219,Z5180,Z1219,Z1219⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6582,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨Z3236,(R Z7167 u71 71),Z3236,Z3236⟩⟩,⟨⟨(R u46 Z689 46),Z4366,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u27 Z1399 27),Z5367,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2627,Z6801,Z2627,Z2627⟩,⟨Z3447,Z7344,Z3447,Z3447⟩⟩,⟨⟨Z931,Z4604,Z931,Z931⟩,⟨Z1538,Z5752,Z1538,Z1538⟩,⟨Z2811,Z6927,Z2811,Z2811⟩,⟨Z3665,(R Z7601 u85 85),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7659,(R u1 Z9 1)⟩,⟨Z992,Z4690,Z992,Z992⟩,⟨(R u27 Z1566 27),Z5954,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2874,(R Z6967 u85 85),Z2874,Z2874⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4078,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1137,Z5077,Z1137,Z1137⟩,⟨(R u37 Z1971 37),(R Z6206 u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z3103 u108 108),(R Z7086 u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z565,Z4244,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5234,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u48 48),(R Z6724 u108 108),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3277,(R (R Z7220 u85 85) u108 108),Z3277,Z3277⟩⟩,⟨⟨Z766,Z4422,Z766,Z766⟩,⟨Z1469,Z5475,Z1469,Z1469⟩,⟨(R Z2670 u36 36),Z6834,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3534,(R Z7492 u85 85),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,Z7702,(R u65 Z30 65)⟩,⟨Z1022,Z4728,Z1022,Z1022⟩,⟨Z1621,(R Z6030 u71 71),Z1621,Z1621⟩,⟨(R u121 Z2939 121),Z6989,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4124,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1162,Z5100,Z1162,Z1162⟩,⟨(R u46 (R u34 Z2135 34) 46),(R Z6402 u85 85),(R u46 (R u34 Z2135 34) 46),(R u46 (R u34 Z2135 34) 46)⟩,⟨Z3160,(R Z7107 u71 71),Z3160,Z3160⟩⟩,⟨⟨Z621,Z4290,Z621,Z621⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨Z2537,(R Z6745 u71 71),Z2537,Z2537⟩,⟨Z3325,Z7264,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z836 1),Z4492,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨(R u37 Z2716 37),(R Z6887 u71 71),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3577,Z7520,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R Z7831 u108 108),(R u65 Z63 65)⟩,⟨Z1063,Z4955,Z1063,Z1063⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6081,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2955 57),Z7029,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,⟨Z1205,Z5127,Z1205,Z1205⟩,⟨(R Z2221 u108 108),Z6480,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3202,(R Z7140 u71 71),Z3202,Z3202⟩⟩,⟨⟨Z676,Z4328,Z676,Z676⟩,⟨(R u91 Z1387 91),Z5332,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2589,Z6768,Z2589,Z2589⟩,⟨Z3408,(R Z7320 u85 85),Z3408,Z3408⟩⟩,⟨⟨Z916,Z4536,Z916,Z916⟩,⟨Z1526,Z5723,Z1526,Z1526⟩,⟨(R Z2778 u38 38),Z6908,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3635,(R Z7569 u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3883,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1106,(R Z5025 u120 120),Z1106,Z1106⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6106 u71 71),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7050 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z509,Z4198,Z509,Z509⟩,⟨Z1228,Z5184,Z1228,Z1228⟩,⟨(R u101 Z2316 101),(R Z6640 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3246,(R Z7171 u71 71),Z3246,Z3246⟩⟩,⟨⟨Z703,Z4378,Z703,Z703⟩,⟨(R u27 Z1403 27),(R Z5386 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2642,(R Z6806 u85 85),Z2642,Z2642⟩,⟨Z3489,Z7365,Z3489,Z3489⟩⟩,⟨⟨Z935,Z4616,Z935,Z935⟩,⟨Z1542,Z5805,Z1542,Z1542⟩,⟨Z2829,Z6931,Z2829,Z2829⟩,⟨Z3697,(R Z7624 u85 85),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3780,(R Z7671 u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨Z1004,Z4698,Z1004,Z1004⟩,⟨(R u91 Z1584 91),Z5962,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2885 u40 40),Z6971,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z294 u72 72),Z4092,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1141,Z5085,Z1141,Z1141⟩,⟨(R u57 Z2067 57),Z6225,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z3116 57),(R Z7092 u71 71),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z580,Z4252,Z580,Z580⟩,⟨Z1324,Z5244,Z1324,Z1324⟩,⟨(R u112 Z2414 112),Z6729,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3291,Z7227,Z3291,Z3291⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4440,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R Z1494 u85 85),(R Z5499 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2677,Z6838,Z2677,Z2677⟩,⟨Z3540,(R Z7499 u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R Z7717 u108 108),(R u65 Z34 65)⟩,⟨Z1029,Z4910,Z1029,Z1029⟩,⟨Z1634,Z6036,Z1634,Z1634⟩,⟨(R u121 Z2943 121),Z7004,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨Z1172,Z5107,Z1172,Z1172⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z6430 u85 85),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u46 Z3172 46),(R Z7114 u71 71),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z643,(R Z4298 u120 120),Z643,Z643⟩,⟨(R u27 Z1363 27),Z5301,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2554,Z6750,Z2554,Z2554⟩,⟨Z3339,(R Z7277 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z883,Z4502,Z883,Z883⟩,⟨Z1511,(R Z5604 u120 120),Z1511,Z1511⟩,⟨(R u101 Z2738 101),(R Z6892 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3598,(R Z7548 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z7850,(R u65 Z69 65)⟩,⟨Z1068,Z4970,Z1068,Z1068⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6085,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2975 121),Z7034,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z482,(R Z4174 u120 120),Z482,Z482⟩,⟨(R u8 Z1211 8),Z5136,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2233,Z6488,Z2233,Z2233⟩,⟨(R Z3208 u110 110),(R (R Z7153 u71 71) u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u46 Z681 46),Z4348,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1391 91),Z5338,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2593 u98 98),Z6776,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3415,Z7332,Z3415,Z3415⟩⟩,⟨⟨Z922,Z4544,Z922,Z922⟩,⟨Z1530,Z5740,Z1530,Z1530⟩,⟨Z2788,Z6914,Z2788,Z2788⟩,⟨Z3642,(R Z7575 u85 85),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,⟨Z1110,(R Z5052 u120 120),Z1110,Z1110⟩,⟨(R u37 Z1879 37),(R Z6134 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z3052,(R (R Z7055 u71 71) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4206,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),Z5190,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2325 u110 110),Z6678,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3259,Z7177,Z3259,Z3259⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4398,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1423 91),(R Z5408 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2647,(R Z6814 u85 85),Z2647,Z2647⟩,⟨Z3496,(R Z7379 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u27 Z954 27),Z4632,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1546,(R Z5813 u120 120),Z1546,Z1546⟩,⟨(R (R Z2853 u103 103) u120 120),Z6950,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨Z3727,(R Z7631 u85 85),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7680,(R u65 Z22 65)⟩,⟨Z1011,(R Z4710 u120 120),Z1011,Z1011⟩,⟨(R u91 Z1591 91),Z5984,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2930 121),Z6978,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4108 u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1145 u85 85),Z5089,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2106 121),(R Z6266 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3137 121),(R (R Z7096 u71 71) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z605,Z4260,Z605,Z605⟩,⟨Z1331,(R Z5254 u120 120),Z1331,Z1331⟩,⟨(R u112 (R u104 Z2469 104) 112),(R Z6734 u71 71),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3297,Z7234,Z3297,Z3297⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4456 u120 120),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1499 u85 85),Z5534,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u100 Z2687 100),(R Z6868 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3563,Z7509,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3830,Z7728,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1034,Z4934,Z1034,Z1034⟩,⟨Z1647,Z6054,Z1647,Z1647⟩,⟨(R u57 Z2947 57),Z7008,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5112,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2175,(R Z6442 u85 85),Z2175,Z2175⟩,⟨(R u46 Z3178 46),(R Z7119 u71 71),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z668,Z4308,Z668,Z668⟩,⟨(R u27 Z1377 27),Z5318,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2563,Z6755,Z2563,Z2563⟩,⟨Z3359,Z7291,Z3359,Z3359⟩⟩,⟨⟨Z901,Z4510,Z901,Z901⟩,⟨Z1515,(R Z5647 u120 120),Z1515,Z1515⟩,⟨Z2758,(R Z6898 u71 71),Z2758,Z2758⟩,⟨Z3613,Z7557,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1098,Z4993,Z1098,Z1098⟩,⟨Z1765,Z6090,Z1765,Z1765⟩,⟨(R u121 Z2979 121),(R Z7039 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z497,Z4182,Z497,Z497⟩,⟨(R u8 Z1215 8),Z5159,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2249 u36 36) u48 48),Z6521,(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨Z3220,(R (R Z7157 u71 71) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z685 16),Z4358,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1395 27),(R Z5348 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2606,Z6794,Z2606,Z2606⟩,⟨Z3441,Z7339,Z3441,Z3441⟩⟩,⟨⟨Z927,Z4552,Z927,Z927⟩,⟨Z1534,(R Z5748 u120 120),Z1534,Z1534⟩,⟨(R (R Z2803 u102 102) u120 120),Z6920,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3649,(R Z7583 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4060,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨(R u101 Z1898 101),(R Z6154 u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3075,(R Z7063 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R u91 Z544 91),Z4218,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5196,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),(R Z6713 u71 71),(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,⟨Z3264,Z7204,Z3264,Z3264⟩⟩,⟨⟨Z724,(R Z4406 u120 120),Z724,Z724⟩,⟨(R u91 Z1427 91),Z5422,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2652,Z6818,Z2652,Z2652⟩,⟨Z3512,Z7388,Z3512,Z3512⟩⟩,⟨⟨(R u91 Z971 91),Z4648,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1552,(R Z5857 u120 120),Z1552,Z1552⟩,⟨Z2860,Z6956,Z2860,Z2860⟩,⟨Z3745,Z7639,Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7656,(R u1 Z5 1)⟩,⟨(R u91 Z982 91),Z4684,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1560 27),(R Z5871 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2868,(R Z6962 u85 85),Z2868,Z2868⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4072,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,Z5073,Z1134,Z1134⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6166 u71 71),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z3100,(R (R Z7082 u71 71) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z555 91),(R Z4238 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5224,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3271,Z7213,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z733 16),Z4416,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1455,Z5442,Z1455,Z1455⟩,⟨Z2662,Z6828,Z2662,Z2662⟩,⟨Z3522,Z7396,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3814,Z7686,(R u65 Z27 65)⟩,⟨Z1016,(R Z4720 u120 120),Z1016,Z1016⟩,⟨Z1603,Z6021,Z1603,Z1603⟩,⟨(R u121 Z2935 121),(R Z6985 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4118,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1152,Z5097,Z1152,Z1152⟩,⟨(R u46 (R u34 Z2128 34) 46),Z6382,(R u46 (R u34 Z2128 34) 46),(R u46 (R u34 Z2128 34) 46)⟩,⟨(R u121 Z3150 121),(R (R Z7104 u71 71) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4272,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1352,(R Z5264 u120 120),Z1352,Z1352⟩,⟨(R u121 Z2519 121),(R (R Z6741 u71 71) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u112 Z3309 112),Z7244,(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4472,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1504,Z5557,Z1504,Z1504⟩,⟨Z2700,Z6883,Z2700,Z2700⟩,⟨Z3572,Z7517,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3840,(R Z7824 u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1040,Z4952,Z1040,Z1040⟩,⟨(R Z1656 u80 80),(R Z6074 u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2952 57),(R Z7021 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,⟨Z1201,(R Z5123 u120 120),Z1201,Z1201⟩,⟨(R Z2217 u108 108),(R Z6468 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3195,(R Z7126 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z673 16),Z4320,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u91 Z1383 91),Z5328,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2582,Z6762,Z2582,Z2582⟩,⟨Z3384,Z7315,Z3384,Z3384⟩⟩,⟨⟨Z910,Z4524,Z910,Z910⟩,⟨Z1520,(R Z5698 u120 120),Z1520,Z1520⟩,⟨(R Z2774 u38 38),(R Z6904 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3620,Z7565,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨(R u100 Z1801 100),Z6098,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7046 u71 71) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z506,Z4192,Z506,Z506⟩,⟨(R u8 Z1220 8),Z5181,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6590,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3239,(R Z7168 u71 71),Z3239,Z3239⟩⟩,⟨⟨(R u46 Z690 46),Z4368,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u27 Z1400 27),Z5368,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2632,Z6802,Z2632,Z2632⟩,⟨Z3449,(R Z7346 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z932,(R Z4606 u120 120),Z932,Z932⟩,⟨Z1539,Z5802,Z1539,Z1539⟩,⟨Z2813,Z6928,Z2813,Z2813⟩,⟨Z3666,(R (R Z7615 u85 85) u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R Z7668 u108 108),(R u1 Z10 1)⟩,⟨Z993,Z4692,Z993,Z993⟩,⟨(R u27 Z1571 27),Z5955,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2877,(R Z6968 u85 85),Z2877,Z2877⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨Z1138,Z5082,Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z6214,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3105,(R (R Z7088 u71 71) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z574,Z4246,Z574,Z574⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5236,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 Z2409 112),Z6726,(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3279,(R Z7223 u85 85),Z3279,Z3279⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4424,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1470,(R Z5477 u120 120),Z1470,Z1470⟩,⟨(R Z2672 u36 36),Z6835,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3536,(R (R Z7494 u85 85) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,Z7704,(R u65 Z31 65)⟩,⟨Z1026,Z4730,Z1026,Z1026⟩,⟨(R u16 Z1622 16),(R Z6031 u71 71),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2940 121),Z6990,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z365 8),Z4126,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1163,Z5101,Z1163,Z1163⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6406 u85 85),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u46 Z3166 46),(R Z7109 u71 71),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z639,Z4292,Z639,Z639⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨Z2541,(R Z6746 u71 71),Z2541,Z2541⟩,⟨Z3326,(R Z7274 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z859 65),Z4496,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1508,(R Z5594 u120 120),Z1508,Z1508⟩,⟨(R u101 Z2729 101),(R (R Z6888 u71 71) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3579,(R Z7532 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,Z7843,(R u65 Z64 65)⟩,⟨Z1065,Z4957,Z1065,Z1065⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6082,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2956 57),Z7031,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z478,Z4166,Z478,Z478⟩,⟨(R u8 Z1207 8),Z5132,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2222,Z6482,Z2222,Z2222⟩,⟨(R Z3205 u110 110),(R Z7141 u71 71),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z677,Z4336,Z677,Z677⟩,⟨(R u91 Z1388 91),Z5334,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2590 u98 98),(R Z6772 u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3410,(R Z7321 u85 85),Z3410,Z3410⟩⟩,⟨⟨Z918,(R Z4538 u120 120),Z918,Z918⟩,⟨Z1527,Z5724,Z1527,Z1527⟩,⟨(R Z2779 u38 38),(R Z6910 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3637,(R (R Z7571 u85 85) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1107,Z5026,Z1107,Z1107⟩,⟨(R u100 Z1854 100),(R Z6114 u71 71),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7051 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z510,Z4200,Z510,Z510⟩,⟨Z1229,(R Z5187 u120 120),Z1229,Z1229⟩,⟨(R u101 Z2317 101),(R Z6642 u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3247,(R Z7172 u71 71),Z3247,Z3247⟩⟩,⟨⟨Z705,Z4380,Z705,Z705⟩,⟨(R u27 Z1404 27),Z5403,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2644,(R Z6807 u85 85),Z2644,Z2644⟩,⟨Z3491,Z7366,Z3491,Z3491⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨Z1543,(R Z5807 u120 120),Z1543,Z1543⟩,⟨Z2830,(R Z6946 u85 85),Z2830,Z2830⟩,⟨Z3716,(R Z7627 u85 85),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7672 u108 108),(R u65 Z19 65)⟩,⟨Z1005,Z4700,Z1005,Z1005⟩,⟨(R u91 Z1585 91),Z5974,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2915 57),Z6973,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4098,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1142 u85 85),Z5086,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2086 u33 33),Z6230,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z3118 57),(R Z7093 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z583 16),Z4254,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1327,Z5246,Z1327,Z1327⟩,⟨(R u112 Z2418 112),Z6730,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨(R u112 Z3293 112),Z7229,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4446,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R Z1495 u85 85),(R Z5503 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u100 Z2681 100),(R Z6864 u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3543,(R Z7505 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7723,Z35⟩,⟨Z1031,Z4912,Z1031,Z1031⟩,⟨Z1636,Z6046,Z1636,Z1636⟩,⟨(R u121 Z2944 121),Z7005,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1173,Z5109,Z1173,Z1173⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z6434 u85 85),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨Z3173,(R Z7115 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z647,(R Z4300 u120 120),Z647,Z647⟩,⟨(R u27 Z1364 27),Z5313,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u34 Z2557 34),(R Z6751 u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3341,Z7284,Z3341,Z3341⟩⟩,⟨⟨Z894,Z4504,Z894,Z894⟩,⟨Z1512,Z5640,Z1512,Z1512⟩,⟨(R u101 Z2740 101),(R (R Z6894 u71 71) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3602,(R Z7549 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6086,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2976 121),Z7035,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z484,(R Z4176 u120 120),Z484,Z484⟩,⟨Z1212,Z5139,Z1212,Z1212⟩,⟨Z2239,(R Z6506 u108 108),Z2239,Z2239⟩,⟨(R Z3209 u110 110),(R (R Z7154 u71 71) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u16 Z682 16),Z4352,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u91 Z1392 91),Z5339,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2594,Z6777,Z2594,Z2594⟩,⟨Z3417,Z7334,Z3417,Z3417⟩⟩,⟨⟨Z924,Z4546,Z924,Z924⟩,⟨Z1531,(R Z5743 u120 120),Z1531,Z1531⟩,⟨Z2797,Z6915,Z2797,Z2797⟩,⟨Z3644,(R Z7576 u85 85),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4052,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1111,Z5057,Z1111,Z1111⟩,⟨(R u37 Z1880 37),(R (R Z6142 u71 71) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3069,(R Z7056 u71 71),Z3069,Z3069⟩⟩,⟨⟨(R u27 Z528 27),Z4208,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1249 u120 120),Z5191,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u46 Z2335 46),Z6690,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3260,(R Z7181 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4400,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1424 91),Z5409,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2648,(R Z6815 u85 85),Z2648,Z2648⟩,⟨Z3508,(R Z7380 u108 108),Z3508,Z3508⟩⟩,⟨⟨(R u91 Z964 91),(R Z4636 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1547,Z5816,Z1547,Z1547⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6952 u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3729,Z7634,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7682,(R u65 Z23 65)⟩,⟨Z1012,(R Z4712 u120 120),Z1012,Z1012⟩,⟨(R u91 Z1592 91),Z5986,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2931 121),Z6979,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z326,Z4110,Z326,Z326⟩,⟨(R Z1146 u85 85),Z5090,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2109 121),(R Z6268 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3138 121),(R (R Z7098 u71 71) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4264,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1345,Z5255,Z1345,Z1345⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),(R (R Z6735 u71 71) u85 85),(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112)⟩,⟨(R u112 Z3300 112),Z7235,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R u16 Z783 16),Z4460,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1500,(R Z5538 u120 120),Z1500,Z1500⟩,⟨Z2688,Z6875,Z2688,Z2688⟩,⟨Z3564,Z7510,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,Z7729,(R u1 Z40 1)⟩,⟨Z1036,Z4935,Z1036,Z1036⟩,⟨Z1650,Z6058,Z1650,Z1650⟩,⟨(R u57 Z2948 57),(R Z7017 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1196 u85 85),Z5113,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2179,Z6450,Z2179,Z2179⟩,⟨Z3180,(R (R Z7121 u71 71) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z669,Z4312,Z669,Z669⟩,⟨(R u91 Z1378 91),Z5321,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2568,(R Z6757 u108 108),Z2568,Z2568⟩,⟨Z3375,Z7292,Z3375,Z3375⟩⟩,⟨⟨Z904,Z4512,Z904,Z904⟩,⟨Z1516,(R Z5649 u120 120),Z1516,Z1516⟩,⟨Z2764,(R Z6899 u71 71),Z2764,Z2764⟩,⟨Z3614,Z7558,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1099,(R Z4998 u120 120),Z1099,Z1099⟩,⟨(R (R Z1786 u33 33) u36 36),Z6092,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 Z2980 121),(R (R Z7040 u71 71) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z498,Z4184,Z498,Z498⟩,⟨Z1216,(R Z5161 u120 120),Z1216,Z1216⟩,⟨Z2276,Z6523,Z2276,Z2276⟩,⟨Z3232,(R Z7163 u71 71),Z3232,Z3232⟩⟩,⟨⟨(R u46 (R u16 Z686 16) 46),Z4360,(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨(R u27 Z1396 27),Z5357,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2613,Z6795,Z2613,Z2613⟩,⟨Z3443,Z7340,Z3443,Z3443⟩⟩,⟨⟨Z928,Z4592,Z928,Z928⟩,⟨Z1535,(R Z5749 u120 120),Z1535,Z1535⟩,⟨(R Z2804 u102 102),Z6921,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3651,(R Z7584 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4062,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1115,Z5065,Z1115,Z1115⟩,⟨(R u101 Z1899 101),(R Z6156 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3076,(R Z7064 u71 71),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z546 91),Z4224,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5197,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),Z6714,(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,⟨Z3265,(R Z7208 u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u16 Z726 16),(R Z4408 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1428 91),Z5431,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2654,(R Z6822 u108 108),Z2654,Z2654⟩,⟨Z3515,Z7389,Z3515,Z3515⟩⟩,⟨⟨(R u91 Z973 91),Z4676,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1553,(R Z5858 u120 120),Z1553,Z1553⟩,⟨Z2861,Z6957,Z2861,Z2861⟩,⟨Z3746,Z7640,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,Z7657,(R u1 Z6 1)⟩,⟨Z985,Z4686,Z985,Z985⟩,⟨(R u27 Z1564 27),Z5872,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2870,(R (R Z6964 u85 85) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4074,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1135,Z5074,Z1135,Z1135⟩,⟨(R u37 Z1969 37),Z6186,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z3101 u108 108),(R Z7083 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4240 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5230,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2403 u48 48),Z6720,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3273,Z7214,Z3273,Z3273⟩⟩,⟨⟨Z739,Z4418,Z739,Z739⟩,⟨Z1456,Z5443,Z1456,Z1456⟩,⟨Z2665,Z6830,Z2665,Z2665⟩,⟨Z3524,(R Z7489 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7698 u108 108),(R u65 Z28 65)⟩,⟨Z1018,Z4722,Z1018,Z1018⟩,⟨Z1606,Z6028,Z1606,Z1606⟩,⟨(R u121 Z2937 121),Z6987,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z359 8),Z4120,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1158,(R Z5098 u120 120),Z1158,Z1158⟩,⟨(R u46 Z2130 46),Z6390,(R u46 Z2130 46),(R u46 Z2130 46)⟩,⟨Z3155,(R (R Z7105 u71 71) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4280,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1353,Z5265,Z1353,Z1353⟩,⟨(R u121 Z2525 121),(R Z6743 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3312 u120 120),Z7247,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z4480,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨Z1505,(R Z5562 u120 120),Z1505,Z1505⟩,⟨(R u37 Z2703 37),(R Z6884 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3574,Z7518,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3841,(R Z7827 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1041,Z4953,Z1041,Z1041⟩,⟨(R Z1657 u80 80),(R Z6075 u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2953 57),Z7027,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,⟨Z1202,Z5124,Z1202,Z1202⟩,⟨(R Z2219 u108 108),Z6474,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3197,(R Z7127 u71 71),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z674 16),Z4322,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u91 Z1384 91),Z5329,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2585,Z6765,Z2585,Z2585⟩,⟨Z3390,Z7316,Z3390,Z3390⟩⟩,⟨⟨Z911,Z4530,Z911,Z911⟩,⟨Z1521,(R Z5702 u120 120),Z1521,Z1521⟩,⟨(R Z2776 u38 38),Z6905,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3632,Z7566,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1104,Z5021,Z1104,Z1104⟩,⟨(R Z1817 u103 103),Z6100,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7048 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z507,Z4194,Z507,Z507⟩,⟨(R u8 Z1221 8),Z5182,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 Z2291 37),(R Z6634 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3241,(R Z7169 u71 71),Z3241,Z3241⟩⟩,⟨⟨(R u46 Z691 46),Z4372,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1401 27),(R Z5369 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2639,Z6803,Z2639,Z2639⟩,⟨Z3472,Z7349,Z3472,Z3472⟩⟩,⟨⟨Z933,(R Z4608 u120 120),Z933,Z933⟩,⟨Z1540,(R Z5803 u120 120),Z1540,Z1540⟩,⟨Z2815,Z6929,Z2815,Z2815⟩,⟨Z3668,(R (R Z7617 u85 85) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7669 u108 108),(R u1 Z12 1)⟩,⟨Z1001,(R Z4694 u120 120),Z1001,Z1001⟩,⟨(R u27 Z1572 27),Z5956,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2881,(R Z6969 u85 85),Z2881,Z2881⟩⟩,⟨⟨(R u8 Z261 8),Z4086,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1139,Z5083,Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z6218,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z3106 57),(R Z7090 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z576 16),Z4248,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨(R u112 Z2411 112),Z6727,(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3282,(R Z7224 u85 85),Z3282,Z3282⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4428,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1473,Z5494,Z1473,Z1473⟩,⟨Z2675,Z6836,Z2675,Z2675⟩,⟨Z3538,(R Z7497 u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7714 u108 108),(R u65 Z32 65)⟩,⟨Z1027,Z4732,Z1027,Z1027⟩,⟨(R u16 Z1626 16),(R Z6032 u71 71),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2941 121),Z6991,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4128,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1164,Z5103,Z1164,Z1164⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z6414 u85 85),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z3167,(R (R Z7111 u71 71) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z640,Z4294,Z640,Z640⟩,⟨Z1357,Z5282,Z1357,Z1357⟩,⟨(R u34 Z2547 34),(R Z6747 u71 71),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3327,(R Z7275 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z866 65),(R Z4498 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1509,Z5599,Z1509,Z1509⟩,⟨(R u101 Z2732 101),(R Z6889 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3589,Z7536,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7844,(R u65 Z66 65)⟩,⟨Z1066,Z4960,Z1066,Z1066⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6083,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2973 121),Z7032,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z480,Z4168,Z480,Z480⟩,⟨Z1208,(R Z5134 u120 120),Z1208,Z1208⟩,⟨Z2226,Z6485,Z2226,Z2226⟩,⟨Z3206,(R Z7143 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R u46 Z678 46),Z4340,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1389 91),(R Z5336 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2591 u98 98),Z6774,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3412,(R (R Z7325 u85 85) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z920,(R Z4540 u120 120),Z920,Z920⟩,⟨Z1528,Z5738,Z1528,Z1528⟩,⟨Z2784,Z6912,Z2784,Z2784⟩,⟨Z3639,(R Z7573 u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3886,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1108,Z5027,Z1108,Z1108⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z6118 u71 71) u85 85),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7052 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z511,Z4202,Z511,Z511⟩,⟨Z1232,(R Z5188 u120 120),Z1232,Z1232⟩,⟨(R u101 Z2320 101),(R Z6648 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3251,Z7174,Z3251,Z3251⟩⟩,⟨⟨Z714,Z4388,Z714,Z714⟩,⟨(R u91 Z1421 91),(R Z5404 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2645,(R (R Z6811 u85 85) u108 108),Z2645,Z2645⟩,⟨Z3493,Z7367,Z3493,Z3493⟩⟩,⟨⟨(R u27 Z941 27),Z4626,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1544,(R Z5811 u120 120),Z1544,Z1544⟩,⟨Z2845,Z6947,Z2845,Z2845⟩,⟨Z3724,(R Z7628 u85 85),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7678,(R u65 Z20 65)⟩,⟨Z1008,Z4704,Z1008,Z1008⟩,⟨(R u91 Z1586 91),(R Z5978 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2916 57),(R Z6975 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4100,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1143 u85 85),Z5087,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2096 121),Z6246,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3132 121),(R Z7094 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z589,Z4256,Z589,Z589⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨Z2420,(R Z6731 u71 71),Z2420,Z2420⟩,⟨Z3294,(R Z7231 u108 108),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z778 16),Z4448,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1496,Z5518,Z1496,Z1496⟩,⟨Z2682,(R Z6866 u108 108),Z2682,Z2682⟩,⟨Z3545,Z7507,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,Z7724,(R u1 Z37 1)⟩,⟨Z1032,(R Z4917 u120 120),Z1032,Z1032⟩,⟨Z1641,(R Z6050 u85 85),Z1641,Z1641⟩,⟨(R u121 Z2945 121),Z7006,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4136,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1181,Z5110,Z1181,Z1181⟩,⟨Z2170,(R Z6438 u85 85),Z2170,Z2170⟩,⟨(R u46 Z3174 46),(R Z7116 u71 71),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z665,Z4302,Z665,Z665⟩,⟨(R u27 Z1371 27),Z5314,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u34 Z2558 34),Z6752,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3352,Z7287,Z3352,Z3352⟩⟩,⟨⟨Z896,Z4506,Z896,Z896⟩,⟨Z1513,Z5641,Z1513,Z1513⟩,⟨(R Z2748 u85 85),(R Z6896 u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3603,(R Z7550 u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z4982,Z1096,Z1096⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6087,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u121 Z2977 121),Z7036,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z485,Z4178,Z485,Z485⟩,⟨(R u8 Z1213 8),(R Z5144 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2244 u36 36) u48 48),(R Z6508 u108 108),(R (R Z2244 u36 36) u48 48),(R (R Z2244 u36 36) u48 48)⟩,⟨(R Z3210 u110 110),(R (R Z7155 u71 71) u108 108),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4354 u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u91 Z1393 91),Z5341,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2597,Z6778,Z2597,Z2597⟩,⟨Z3420,(R Z7336 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z925,Z4548,Z925,Z925⟩,⟨Z1532,Z5744,Z1532,Z1532⟩,⟨(R (R Z2800 u102 102) u120 120),Z6918,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3645,(R Z7577 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4054,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1112,Z5059,Z1112,Z1112⟩,⟨(R u37 Z1885 37),(R Z6150 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3073,(R Z7057 u71 71),Z3073,Z3073⟩⟩,⟨⟨(R u27 Z531 27),Z4210,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5192,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u46 Z2339 46),Z6701,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3262,Z7183,Z3262,Z3262⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4402,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1425 91),(R Z5412 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2649,(R Z6816 u85 85),Z2649,Z2649⟩,⟨Z3509,(R Z7381 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u91 Z967 91),Z4640,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1548,(R Z5853 u120 120),Z1548,Z1548⟩,⟨(R (R Z2856 u103 103) u120 120),Z6954,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,⟨Z3732,(R Z7636 u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,Z7683,(R u65 Z24 65)⟩,⟨Z1013,(R Z4714 u120 120),Z1013,Z1013⟩,⟨(R u91 Z1596 91),Z5988,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2932 121),Z6980,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z354 8),Z4112,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1147,Z5091,Z1147,Z1147⟩,⟨Z2112,(R Z6350 u85 85),Z2112,Z2112⟩,⟨(R u121 Z3143 121),(R (R (R Z7100 u71 71) u85 85) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4266,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1347,Z5257,Z1347,Z1347⟩,⟨(R u57 Z2490 57),(R Z6736 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u112 Z3302 112),Z7236,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4464,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1501,Z5539,Z1501,Z1501⟩,⟨(R u100 Z2689 100),Z6876,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3566,Z7511,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7731,(R u1 Z41 1)⟩,⟨Z1037,Z4937,Z1037,Z1037⟩,⟨(R Z1653 u80 80),Z6060,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2949 57),(R Z7018 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5114,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2193,Z6458,Z2193,Z2193⟩,⟨Z3186,(R Z7123 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z670,Z4314,Z670,Z670⟩,⟨(R u91 Z1379 91),Z5322,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2574,Z6759,Z2574,Z2574⟩,⟨Z3376,Z7308,Z3376,Z3376⟩⟩,⟨⟨Z906,Z4518,Z906,Z906⟩,⟨Z1517,Z5651,Z1517,Z1517⟩,⟨Z2766,(R Z6900 u71 71),Z2766,Z2766⟩,⟨Z3615,Z7561,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1100,Z5003,Z1100,Z1100⟩,⟨(R (R Z1787 u33 33) u36 36),Z6093,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z2981 121),(R Z7041 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z499,Z4186,Z499,Z499⟩,⟨(R u8 Z1217 8),Z5163,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6528,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3233,(R Z7164 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u46 (R u16 Z687 16) 46),Z4362,(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨(R u27 Z1397 27),Z5358,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2616,Z6797,Z2616,Z2616⟩,⟨Z3445,Z7341,Z3445,Z3445⟩⟩,⟨⟨Z929,Z4598,Z929,Z929⟩,⟨Z1536,Z5750,Z1536,Z1536⟩,⟨(R (R Z2805 u102 102) u120 120),Z6923,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3661,(R Z7585 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4064,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1121,Z5067,Z1121,Z1121⟩,⟨(R u101 Z1901 101),(R Z6158 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3089,(R Z7065 u71 71),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z548 91),Z4230,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5204 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6715,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3266,Z7210,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z728 16),Z4410,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1429 91),Z5432,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2656,Z6824,Z2656,Z2656⟩,⟨Z3517,Z7391,Z3517,Z3517⟩⟩,⟨⟨(R u91 Z977 91),(R Z4678 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1554 27),(R Z5863 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2863,Z6958,Z2863,Z2863⟩,⟨Z3747,Z7642,Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,Z7658,(R u1 Z8 1)⟩,⟨Z989,Z4688,Z989,Z989⟩,⟨(R u27 Z1565 27),Z5953,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2872,(R Z6966 u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4076,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1136,Z5076,Z1136,Z1136⟩,⟨(R u37 Z1970 37),Z6198,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z3102 u108 108),(R Z7084 u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z560,Z4242,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5231 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2404 u48 48),Z6722,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3275,(R Z7215 u85 85),Z3275,Z3275⟩⟩,⟨⟨Z763,Z4420,Z763,Z763⟩,⟨Z1461,(R Z5450 u120 120),Z1461,Z1461⟩,⟨(R Z2668 u36 36),(R Z6832 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,(R Z7490 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,Z7700,(R u65 Z29 65)⟩,⟨Z1021,Z4724,Z1021,Z1021⟩,⟨(R u16 Z1620 16),(R Z6029 u71 71),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2938 121),Z6988,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4122,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1160,Z5099,Z1160,Z1160⟩,⟨(R u34 Z2132 34),Z6393,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3158,(R (R Z7106 u71 71) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z618,Z4284,Z618,Z618⟩,⟨Z1354,Z5266,Z1354,Z1354⟩,⟨(R u121 Z2529 121),(R Z6744 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨Z830,Z4490,Z830,Z830⟩,⟨Z1506,(R Z5577 u120 120),Z1506,Z1506⟩,⟨(R u37 Z2710 37),(R Z6885 u71 71),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3575,Z7519,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7830 u108 108),(R u65 Z62 65)⟩,⟨Z1044,Z4954,Z1044,Z1044⟩,⟨(R Z1658 u80 80),(R Z6076 u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2954 57),Z7028,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z472,Z4158,Z472,Z472⟩,⟨(R u8 Z1204 8),Z5125,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2220 u108 108),Z6478,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3199,(R (R Z7138 u71 71) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u46 (R u16 Z675 16) 46),Z4326,(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨(R u91 Z1385 91),Z5331,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2588 u98 98),Z6767,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3403,Z7317,Z3403,Z3403⟩⟩,⟨⟨Z914,Z4532,Z914,Z914⟩,⟨Z1524,(R Z5721 u120 120),Z1524,Z1524⟩,⟨(R Z2777 u38 38),Z6906,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3633,(R Z7567 u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6102 u71 71),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7049 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z508,Z4196,Z508,Z508⟩,⟨Z1223,(R Z5183 u120 120),Z1223,Z1223⟩,⟨(R u101 Z2313 101),(R Z6638 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3245,(R Z7170 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z702,Z4376,Z702,Z702⟩,⟨(R u27 Z1402 27),Z5370,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2641,Z6805,Z2641,Z2641⟩,⟨Z3488,Z7352,Z3488,Z3488⟩⟩,⟨⟨Z934,Z4612,Z934,Z934⟩,⟨Z1541,Z5804,Z1541,Z1541⟩,⟨Z2824,Z6930,Z2824,Z2824⟩,⟨Z3670,(R Z7623 u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7670 u108 108),(R u1 Z15 1)⟩,⟨Z1002,(R Z4696 u120 120),Z1002,Z1002⟩,⟨(R u91 Z1580 91),(R Z5958 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2884 u40 40),(R Z6970 u85 85),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z4088,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1140,(R Z5084 u120 120),Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z6222,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z3112 57),(R Z7091 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z578 16),Z4250,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u112 Z2412 112),Z6728,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨(R Z3290 u48 48),(R Z7226 u85 85),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨(R Z773 u80 80),Z4436,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1483,Z5497,Z1483,Z1483⟩,⟨(R u100 Z2676 100),Z6837,(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3539,(R Z7498 u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R Z7715 u108 108),(R u65 Z33 65)⟩,⟨Z1028,Z4904,Z1028,Z1028⟩,⟨Z1628,Z6034,Z1628,Z1628⟩,⟨(R u121 Z2942 121),(R Z7002 u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4130,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1170,Z5106,Z1170,Z1170⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6424 u85 85) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u46 Z3170 46),(R Z7113 u71 71),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z642,Z4296,Z642,Z642⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨(R u34 Z2553 34),Z6748,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3337,(R Z7276 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z878 u85 85),(R Z4500 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1510,Z5602,Z1510,Z1510⟩,⟨(R u101 Z2734 101),(R Z6890 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3591,Z7538,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7849,(R u65 Z67 65)⟩,⟨Z1067,Z4964,Z1067,Z1067⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6084,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2974 121),Z7033,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨(R u8 Z1209 8),Z5135,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2227,Z6486,Z2227,Z2227⟩,⟨(R Z3207 u110 110),(R Z7144 u71 71),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u46 Z680 46),Z4346,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1390 91),Z5337,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2592 u98 98),Z6775,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3413,(R Z7329 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z921,Z4542,Z921,Z921⟩,⟨Z1529,(R Z5739 u120 120),Z1529,Z1529⟩,⟨Z2786,Z6913,Z2786,Z2786⟩,⟨Z3641,(R Z7574 u85 85),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3891,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1109,Z5028,Z1109,Z1109⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6122 u71 71),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7054 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨Z1238,(R Z5189 u120 120),Z1238,Z1238⟩,⟨(R u101 Z2322 101),(R Z6650 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3258,Z7176,Z3258,Z3258⟩⟩,⟨⟨(R Z718 u80 80),Z4392,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1422 91),Z5405,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2646,(R Z6813 u85 85),Z2646,Z2646⟩,⟨Z3495,(R Z7378 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u27 Z945 27),Z4628,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1545,(R Z5812 u120 120),Z1545,Z1545⟩,⟨Z2850,Z6948,Z2850,Z2850⟩,⟨Z3726,(R Z7629 u85 85),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7679,(R u65 Z21 65)⟩,⟨Z1010,Z4708,Z1010,Z1010⟩,⟨(R u91 Z1590 91),Z5982,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2929 57),Z6977,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4104,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1144 u85 85),Z5088,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2102 121),Z6248,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3136 121),(R (R Z7095 u71 71) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z593,Z4258,Z593,Z593⟩,⟨Z1330,Z5252,Z1330,Z1330⟩,⟨(R Z2434 u103 103),(R Z6732 u71 71),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u112 Z3296 112),Z7233,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4452,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1498 u85 85),Z5533,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u100 Z2683 100),(R Z6867 u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3551,Z7508,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,Z7727,(R u1 Z38 1)⟩,⟨Z1033,Z4928,Z1033,Z1033⟩,⟨Z1643,(R Z6052 u85 85),Z1643,Z1643⟩,⟨Z2946,Z7007,Z2946,Z2946⟩⟩,⟨⟨Z429,Z4138,Z429,Z429⟩,⟨Z1183,(R Z5111 u120 120),Z1183,Z1183⟩,⟨Z2172,(R Z6441 u85 85),Z2172,Z2172⟩,⟨(R u46 Z3175 46),(R Z7117 u71 71),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z666,Z4304,Z666,Z666⟩,⟨(R u27 Z1374 27),Z5315,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u34 Z2560 34),Z6753,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3357,Z7289,Z3357,Z3357⟩⟩,⟨⟨Z898,Z4508,Z898,Z898⟩,⟨Z1514,Z5644,Z1514,Z1514⟩,⟨Z2753,(R Z6897 u71 71),Z2753,Z2753⟩,⟨Z3604,(R Z7551 u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1097,(R Z4987 u120 120),Z1097,Z1097⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6088,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2978 121),(R Z7037 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z488,Z4180,Z488,Z488⟩,⟨Z1214,Z5146,Z1214,Z1214⟩,⟨(R (R Z2245 u36 36) u48 48),Z6520,(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨Z3211,(R (R Z7156 u71 71) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u46 (R u16 Z684 16) 46),(R Z4356 u120 120),(R u46 (R u16 Z684 16) 46),(R u46 (R u16 Z684 16) 46)⟩,⟨Z1394,Z5346,Z1394,Z1394⟩,⟨Z2600,(R Z6793 u85 85),Z2600,Z2600⟩,⟨Z3437,Z7338,Z3437,Z3437⟩⟩,⟨⟨Z926,Z4550,Z926,Z926⟩,⟨Z1533,(R Z5747 u120 120),Z1533,Z1533⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6919 u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3647,(R (R Z7581 u85 85) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4056,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1113,Z5061,Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z6151 u71 71),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z3074,(R (R Z7061 u71 71) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z541 91),Z4212,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5194,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),Z6706,(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨Z3263,Z7203,Z3263,Z3263⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4404,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1426 91),(R Z5413 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2651,(R Z6817 u85 85),Z2651,Z2651⟩,⟨Z3510,(R Z7382 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u91 Z970 91),Z4644,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1549,Z5854,Z1549,Z1549⟩,⟨(R (R Z2857 u103 103) u120 120),Z6955,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3742,Z7638,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,Z7684,(R u65 Z25 65)⟩,⟨Z1014,(R Z4716 u120 120),Z1014,Z1014⟩,⟨(R u91 Z1597 91),(R Z6002 u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2933 121),Z6981,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4114,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1148,Z5093,Z1148,Z1148⟩,⟨Z2117,Z6354,Z2117,Z2117⟩,⟨(R u121 Z3144 121),(R (R Z7102 u71 71) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4268,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1350,Z5262,Z1350,Z1350⟩,⟨(R u57 Z2499 57),(R Z6737 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3303,Z7237,Z3303,Z3303⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4468,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1502,Z5540,Z1502,Z1502⟩,⟨(R u100 Z2693 100),Z6878,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3568,Z7513,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3835,(R Z7779 u108 108),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1038,Z4941,Z1038,Z1038⟩,⟨Z1654,Z6066,Z1654,Z1654⟩,⟨(R u57 Z2950 57),(R Z7019 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5115,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2196,Z6460,Z2196,Z2196⟩,⟨Z3188,(R Z7124 u71 71),Z3188,Z3188⟩⟩,⟨⟨Z671,Z4316,Z671,Z671⟩,⟨(R u91 Z1380 91),(R Z5323 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2578,Z6760,Z2578,Z2578⟩,⟨Z3380,Z7309,Z3380,Z3380⟩⟩,⟨⟨Z908,Z4520,Z908,Z908⟩,⟨Z1518,Z5660,Z1518,Z1518⟩,⟨Z2768,Z6901,Z2768,Z2768⟩,⟨Z3616,Z7563,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,Z5006,Z1101,Z1101⟩,⟨(R (R Z1788 u33 33) u36 36),Z6094,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2982 121),(R Z7042 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z501,Z4188,Z501,Z501⟩,⟨(R u8 Z1218 8),(R Z5179 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6574 u108 108),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3234,(R Z7165 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z688,Z4364,Z688,Z688⟩,⟨(R u27 Z1398 27),(R Z5359 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2624,(R Z6799 u108 108),Z2624,Z2624⟩,⟨Z3446,Z7342,Z3446,Z3446⟩⟩,⟨⟨Z930,Z4600,Z930,Z930⟩,⟨Z1537,Z5751,Z1537,Z1537⟩,⟨Z2806,(R Z6925 u108 108),Z2806,Z2806⟩,⟨Z3663,(R Z7586 u85 85),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4066,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1132,(R Z5069 u120 120),Z1132,Z1132⟩,⟨(R u101 Z1902 101),(R Z6160 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z3096,(R Z7066 u71 71),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z550 91),Z4232,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5222,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),Z6717,(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨Z3268,Z7211,Z3268,Z3268⟩⟩,⟨⟨(R u16 Z731 16),Z4412,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1430 91),Z5434,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2658,Z6826,Z2658,Z2658⟩,⟨Z3519,Z7392,Z3519,Z3519⟩⟩,⟨⟨(R u91 Z979 91),(R Z4680 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1558 27),(R Z5869 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2864,(R Z6959 u85 85),Z2864,Z2864⟩,⟨Z3749,(R Z7653 u108 108),Z3749,Z3749⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31710 ok31710)
