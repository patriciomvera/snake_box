import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002305) (lf 990869989521211404) (lf 57349)) (node (lf 6912548903) (lf 107213927350316) (lf 103365904662576) (lf 6912548903)) (node (lf 141300197695665) (lf 117658214072406) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079461) (lf 806234502379896840) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 40134925950983) (lf 3178801) (lf 1153030364848504844) (lf 40134925950983)) (node (lf 61026184060943) (lf 7516782659) (lf 8191345268403510935620) (lf 61026184060943)) (node (lf 1679557) (lf 8265006128515753967656) (lf 1679557) (lf 1679557)) (node (lf 13429788191944845590572) (lf 1112511163684077588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190661) (lf 3309929) (lf 8191345238716696985614) (lf 99516071190661)) (node (lf 134702322458773) (lf 1144050654123114616) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 1008900882047959084) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 990899678147739716) (lf 1728691) (lf 1728691))) (node (node (lf 4228112399) (lf 102265051504698) (lf 107762474844186) (lf 4228112399)) (node (lf 68723839311925) (lf 837761900137103400) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034775) (lf 1026926275673751616) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852565098911132447113276) (lf 8707529810309797806088) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204359) (lf 3252619) (lf 1153002877057400844) (lf 1204359)) (node (lf 2751782921) (lf 954870335466537012) (lf 122058944790596) (lf 2751782921)) (node (lf 55531042054213) (lf 6346436652957855711262) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 1152996279987888136) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 3391803) (lf 8117234003248553295886) (lf 1138699)) (node (lf 26941189365801) (lf 1117009268907638868) (lf 8781713137456840015942) (lf 26941189365801)) (node (lf 1695887) (lf 963862686750916648) (lf 1695887) (lf 1695887)) (node (lf 69826572574767) (lf 792723697793630244) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671546515) (lf 3539315) (lf 7305649324896429572116) (lf 10671546515)) (node (lf 2023615) (lf 9150296712871999160344) (lf 2023615) (lf 2023615)) (node (lf 16711852185) (lf 1116988373153153070) (lf 16711852185) (lf 16711852185)) (node (lf 16712114357) (lf 1153057307581481030) (lf 16712114357) (lf 16712114357))) (node (node (lf 4362330137) (lf 136349911965816) (lf 9445615755937240875034) (lf 4362330137)) (node (lf 139100906021021) (lf 94568469561388) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862875) (lf 1117015860944044104) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131196) (lf 8191093033839028895752) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483134469) (lf 3260685) (lf 1153011673150554124) (lf 2483134469)) (node (lf 828759099802173604) (lf 1026922978950807610) (lf 130857722298476) (lf 828759099802173604)) (node (lf 98531217821732469624815622) (lf 8412526032412612132894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121000009) (lf 122057803939852) (lf 8121000009) (lf 8121000009))) (node (node (lf 11745222791) (lf 3342661) (lf 8191093037137563779086) (lf 11745222791)) (node (lf 106114751783085) (lf 123154631360608) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 9372062974519473537064) (lf 14295916691) (lf 14295916691)) (node (lf 140203773255855) (lf 13288128563) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393353) (lf 3408255) (lf 8707655917696434176020) (lf 12416393353)) (node (lf 12953526453) (lf 8264952076524132401176) (lf 12953526453) (lf 12953526453)) (node (lf 6107586587) (lf 1035926877187407924) (lf 6107586587) (lf 6107586587)) (node (lf 2039929) (lf 693629111150673928) (lf 2039929) (lf 2039929))) (node (node (lf 29139809902627) (lf 1116979578335592478) (lf 96768029491236) (lf 29139809902627)) (node (lf 4362592315) (lf 864790094971142196) (lf 4362592315) (lf 4362592315)) (node (lf 8657838175) (lf 1008922872280514644) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106334) (lf 8191147077034557440008) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3195163) (lf 1071953475719790604) (lf 4764803079)) (node (lf 11068532865974057410596) (lf 107215269527616) (lf 8707854091473201627184) (lf 11068532865974057410596)) (node (lf 12175328519692063621130) (lf 774711499716657192) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8255299691) (lf 999897533097164814) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161191059) (lf 3359063) (lf 8707655914397899292686) (lf 14161191059)) (node (lf 1466531) (lf 1144039659006836836) (lf 1466531) (lf 1466531)) (node (lf 14832804051) (lf 8412580083304722071596) (lf 14832804051) (lf 14832804051)) (node (lf 8657969201) (lf 1112496871911751728) (lf 8657969201) (lf 8657969201))) (node (node (lf 8043618172539944263818) (lf 1008913529116033048) (lf 9445624759837960749076) (lf 8043618172539944263818)) (node (lf 11585104751532957909018) (lf 1143997876692451352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1567305453124927572) (lf 1008911876090298432) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17114816699) (lf 6936615357632695353352) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413531813) (lf 92366493474856) (lf 8117450188125295378468) (lf 99517413531813)) (node (lf 17114325167) (lf 105563586166848) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 1117018059967430756) (lf 15369789603) (lf 15369789603)) (node (lf 70926889590897) (lf 8191345235418162102280) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 286727) (lf 141304224751841) (lf 1152999578522468364) (lf 286727)) (node (lf 11745435815) (lf 107214061240366) (lf 122057602613296) (lf 11745435815)) (node (lf 1153027620231151792) (lf 1135030261869674592) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1099008066820260004) (lf 16577003528) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9740205152082650513412) (lf 3375413) (lf 1153042459476590604) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 138547794247752) (lf 8707863109667572662340) (lf 131403519221927)) (node (lf 15906480325) (lf 9298023796645367906344) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 1153002877057654804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 8781713106670514438158) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 711654513232298008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038151) (lf 1116987273641852972) (lf 14967038151) (lf 14967038151)) (node (lf 8121131109) (lf 1062957276212330564) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076311) (lf 10470121544) (lf 130852219371546) (lf 122606218076311)) (node (lf 11658900736126696767532) (lf 963862689703706664) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 53332690001951) (lf 1144019866925006912) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 6493947543058389352456) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335435) (lf 3514795) (lf 990876586591076364) (lf 1335435)) (node (lf 31339370061833) (lf 1026919680415924276) (lf 120959567364166) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 8264898036627138740254) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121016421) (lf 98415820259340) (lf 8121016421) (lf 8121016421))) (node (node (lf 1171595) (lf 3309885) (lf 9445399576558056931342) (lf 1171595)) (node (lf 62125695688745) (lf 1144030866671910996) (lf 8781650099156684619868) (lf 62125695688745)) (node (lf 16040845519) (lf 9298167911833444024360) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324271) (lf 999889283538378788) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 96766955749396) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 6420241640352802766872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 9150593962542034059310) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547861) (lf 1112518865097424988) (lf 16443547861) (lf 16443547861))) (node (node (lf 158333969612824) (lf 138551552606332) (lf 8781541976481743814682) (lf 158333969612824)) (node (lf 106115557073053) (lf 1026915283510263852) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612375) (lf 125351842578504) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872510601273245884) (lf 96766150443016) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630814725) (lf 3211535) (lf 13288128524) (lf 4630814725)) (node (lf 828759099802157192) (lf 105562444988480) (lf 8707709976285125509168) (lf 828759099802157192)) (node (lf 1035941177349128326) (lf 86868935376926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098281) (lf 140754065293324) (lf 8121098281) (lf 8121098281))) (node (node (lf 11879440521) (lf 3293511) (lf 96766553096206) (lf 11879440521)) (node (lf 106114751766697) (lf 1135030260728823904) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043744303020015894674) (lf 783720897994670124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144045712696787118) (lf 14764925020) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10404368998033136959498) (lf 116561319460875) (lf 8117414150532183326740) (lf 10404368998033136959498)) (node (lf 12953526441) (lf 864774698855563288) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 1008905280094470196) (lf 16846135515) (lf 16846135515)) (node (lf 17249018041) (lf 846751500762972168) (lf 17249018041) (lf 17249018041))) (node (node (lf 55528894341157) (lf 810740301231980584) (lf 122056797306916) (lf 55528894341157)) (node (lf 4228341807) (lf 864793393506025530) (lf 4228341807) (lf 4228341807)) (node (lf 1843423) (lf 1008923971792142422) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 8781496930589865377800) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3211553) (lf 990895278289027084) (lf 4764917767)) (node (lf 130304812916909) (lf 1135014321366990912) (lf 8781713125362212110384) (lf 130304812916909)) (node (lf 1925325) (lf 8486276985408123666472) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 1153019920428040206) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801155093) (lf 3539287) (lf 8781496933888400261134) (lf 46732801155093)) (node (lf 64325255864341) (lf 1117019160754192486) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832804037) (lf 9298023798844391161900) (lf 14832804037) (lf 14832804037)) (node (lf 2023669) (lf 999895880608145456) (lf 2023669) (lf 2023669))) (node (node (lf 121506572230805) (lf 107212585173016) (lf 9445723839029763080212) (lf 121506572230805)) (node (lf 1126004373065261234) (lf 864778000343236638) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103053766869) (lf 1116998268757803072) (lf 139103053766869) (lf 139103053766869)) (node (lf 2072701) (lf 8190993954647226564616) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130181) (lf 1134999474403246120) (lf 8117459195324550135844) (lf 125905424130181)) (node (lf 4362592305) (lf 116558702215240) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 1144040757645934694) (lf 1876069) (lf 1876069)) (node (lf 70926889525313) (lf 8707863076682223829000) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 548883) (lf 1157564759124410592) (lf 792714901499052044) (lf 548883)) (node (lf 15503515811) (lf 107214061568046) (lf 107764756545596) (lf 15503515811)) (node (lf 565315) (lf 126454307094630) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 891787497708085256) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10268778631) (lf 3506485) (lf 1071986461069115404) (lf 10268778631)) (node (lf 131404458745999) (lf 139646433034307) (lf 9445795923012080205892) (lf 131404458745999)) (node (lf 7449731143) (lf 1026913080728682536) (lf 7449731143) (lf 7449731143)) (node (lf 1067481769849749676) (lf 792718200235491354) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957683957892) (lf 3244399) (lf 6493947549655459119124) (lf 7822230220957683957892)) (node (lf 1515687) (lf 1008892088639291416) (lf 1515687) (lf 1515687)) (node (lf 15101255893) (lf 9372080991117006307372) (lf 15101255893) (lf 15101255893)) (node (lf 8389566549) (lf 1153029268759904324) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606218043535) (lf 123155772432480) (lf 8117360110635189665818) (lf 122606218043535)) (node (lf 106115557187757) (lf 92369446633512) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 1035944469373550664) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 8707556831907562078216) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597603) (lf 3211529) (lf 11006148620) (lf 1597603)) (node (lf 97318121824421) (lf 1135006071473012788) (lf 140750776959046) (lf 97318121824421)) (node (lf 1026932878448541828) (lf 8264916051025648255006) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584145481) (lf 1466380) (lf 7584145481) (lf 7584145481))) (node (node (lf 147337511018506) (lf 3440961) (lf 7305604285601620901902) (lf 147337511018506)) (node (lf 62126769446957) (lf 117657073221718) (lf 8781713150650979549278) (lf 62126769446957)) (node (lf 1843405) (lf 9150611973642008690728) (lf 1843405) (lf 1843405)) (node (lf 110620845065368920025317422) (lf 1062939679999754276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677893641) (lf 3375485) (lf 122055723565076) (lf 1677893641)) (node (lf 3825639449) (lf 774702706307989528) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 9372080992216517935150) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 1062971569863491678) (lf 991351) (lf 991351))) (node (node (lf 1335331) (lf 810734803673841694) (lf 8781641055673546145818) (lf 1335331)) (node (lf 139100905971885) (lf 1144008873822109740) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 1117019159478976584) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634616894) (lf 120955406614536) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074183301) (lf 3326223) (lf 15972810764) (lf 11074183301)) (node (lf 59926672416805) (lf 963875882702389312) (lf 8707746005082144538672) (lf 59926672416805)) (node (lf 40136939708425) (lf 1008893185466564638) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605658701864) (lf 806229005224329230) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 11812323464) (lf 3195211) (lf 120955809267726) (lf 11812323464)) (node (lf 864788446912544936) (lf 1035953267949748324) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327672045637) (lf 6862999537914772619308) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084202605) (lf 15838666860) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 102815008792731) (lf 774702708119928856) (lf 8191237155624174780436) (lf 102815008792731)) (node (lf 16711622825) (lf 83570400493592) (lf 16711622825) (lf 16711622825)) (node (lf 14967070875) (lf 8265006138411358617658) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 999873890375270408) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414891845003001860) (lf 107213658587176) (lf 6936768495413189017636) (lf 88255274414891845003001860)) (node (lf 12953575611) (lf 1116994972639232058) (lf 12953575611) (lf 12953575611)) (node (lf 17248821469) (lf 1117015860944175200) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841377) (lf 8707745983091911983112) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10134610055) (lf 3391779) (lf 999906875724562444) (lf 10134610055)) (node (lf 129754989985965) (lf 123154631229512) (lf 9445615774628938547260) (lf 129754989985965)) (node (lf 1925327) (lf 9371720700947792756776) (lf 1925327) (lf 1925327)) (node (lf 68726792478821) (lf 1112485874916261908) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10182981059645083369476) (lf 3293533) (lf 8707745986390446866446) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 136348770959472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295802005) (lf 1035922479140896812) (lf 14295802005) (lf 14295802005)) (node (lf 2007219) (lf 1112510066856788028) (lf 2007219) (lf 2007219))) (node (node (lf 120956816408724) (lf 1143997877564981272) (lf 8781713109969049321492) (lf 120956816408724)) (node (lf 1548349) (lf 1008893188419354654) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 954868681635692608) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 5682263782215928414216) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6641602578041397330052) (lf 878300894926897196) (lf 8191345250811324891172) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 10469900360) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 9372081032898448162936) (lf 7315693605) (lf 7315693605)) (node (lf 70926620958785) (lf 9445795890026731372552) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204357) (lf 1157564758855778496) (lf 990873288056143884) (lf 1204357)) (node (lf 8486285992611741450374) (lf 864790093830291508) (lf 130854501072956) (lf 8486285992611741450374)) (node (lf 1630403) (lf 139648446742640) (lf 1630403) (lf 1630403)) (node (lf 127008828350631) (lf 999873890375589896) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11342520453) (lf 3424567) (lf 81373390077966) (lf 11342520453)) (node (lf 1071961176731410574) (lf 1008922877850550356) (lf 9445723866517553774662) (lf 1071961176731410574)) (node (lf 7449731087) (lf 1144006672785145896) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 1071955127940530202) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 3482023) (lf 8781343814799604269076) (lf 5838675991)) (node (lf 1466535) (lf 6346391613663047041048) (lf 1466535) (lf 1466535)) (node (lf 15101255833) (lf 1008901980485648430) (lf 15101255833) (lf 15101255833)) (node (lf 7852433461) (lf 999907980940656710) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581552459926) (lf 126456924700774) (lf 8117450182627737239578) (lf 999903581552459926)) (node (lf 103916399665309) (lf 783720903631814700) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424664121374) (lf 1144031961552699464) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 6936714436824497684488) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3326217) (lf 891802890870751244) (lf 1409359877)) (node (lf 97318121808009) (lf 878307492936286266) (lf 140752253354076) (lf 97318121808009)) (node (lf 56630687899719) (lf 7084333437505344225310) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912811049) (lf 135802839924748) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593097067773902854) (lf 3195205) (lf 6493992582353198022670) (lf 9961593097067773902854)) (node (lf 11216124835161333678124) (lf 1144031962425442390) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5704933395) (lf 1116985074618597416) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485287) (lf 12013928496) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10268893321) (lf 3506557) (lf 7231916391796985692180) (lf 10268893321)) (node (lf 8120705081) (lf 783709905562746904) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 864790089333997620) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 1153043562411065438) (lf 2040055) (lf 2040055))) (node (node (lf 15235063971) (lf 963857191004717086) (lf 9445732849527552720922) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 95667981516846) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9371950412022486253726) (lf 139646433361992) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887615) (lf 140746616209416) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3375385) (lf 891809487940616204) (lf 1105927)) (node (lf 33538124849165) (lf 1026926277485690944) (lf 8191246178216592326704) (lf 33538124849165)) (node (lf 745551) (lf 1035914783230836766) (lf 745551) (lf 745551)) (node (lf 7449976939) (lf 882803942785318926) (lf 7449976939) (lf 7449976939))) (node (node (lf 1812127763) (lf 3342675) (lf 140747018862606) (lf 1812127763)) (node (lf 417827) (lf 1117018061242564708) (lf 417827) (lf 417827)) (node (lf 12544308438262509879364) (lf 7084387488397454164012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926084202545) (lf 17181335680) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 120409073901723) (lf 83572212432920) (lf 8117459186528457113620) (lf 120409073901723)) (node (lf 67624193466427) (lf 9298167903037351002136) (lf 67624193466427) (lf 67624193466427)) (node (lf 1810525) (lf 1008908578629353530) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 5460875831733246869512) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517145063587) (lf 1026913083346157608) (lf 8191147092427720228900) (lf 99517145063587)) (node (lf 12819325103) (lf 963875883843240000) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 9372063005305799114848) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 8191246156226359771144) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 990900775847247884) (lf 13356032135)) (node (lf 26941189316623) (lf 126453166161992) (lf 8191246189211708604484) (lf 26941189316623)) (node (lf 1925339) (lf 810740296735686696) (lf 1925339) (lf 1925339)) (node (lf 68726792429613) (lf 990890334245060628) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626131) (lf 3277151) (lf 8191246159524894654478) (lf 99516339626131)) (node (lf 101716973625493) (lf 139647305891952) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 954857686519414828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056403) (lf 891820486345408580) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 107213659275304) (lf 8117306067439661121562) (lf 1302559)) (node (lf 33539064504365) (lf 1134993977985957918) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 1008911877164236864) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68726792364093) (lf 7231790284410349322248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8412526040113556504708) (lf 1008900883859898412) (lf 8781650068370359042084) (lf 8412526040113556504708)) (node (lf 141300197744829) (lf 1026937273742819412) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681093) (lf 135798812934152) (lf 130307497681093) (lf 130307497681093)) (node (lf 116061638510494949099438144) (lf 792711602964119564) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))))) (node (node (node (node (node (lf 155653) (lf 141304358969569) (lf 999877188910170124) (lf 155653)) (node (lf 3154436131) (lf 1116999921515298860) (lf 107763951239216) (lf 3154436131)) (node (lf 869299194305118384) (lf 1144031963566293078) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497435301) (lf 9127223304) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 40134926082057) (lf 3211569) (lf 999920069864292364) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 13087146056) (lf 8707854102468317904964) (lf 11142328850567662002214)) (node (lf 1810637) (lf 8486367057400671240232) (lf 1810637) (lf 1810637)) (node (lf 13429788193594314358828) (lf 1062947928283119636) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 117110136316053) (lf 3178861) (lf 8781641049076476379150) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 1144050657881211000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248573974) (lf 9150593961442522431532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9224480056518695862450) (lf 999906875724562483) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375596047) (lf 107214867234874) (lf 108861986488346) (lf 6375596047)) (node (lf 68723839311917) (lf 864783497901375528) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701915) (lf 1035933474928508992) (lf 69825498701915) (lf 69825498701915)) (node (lf 114852675792886373586534460) (lf 8781316786604770230280) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335431) (lf 3318163) (lf 10334978060) (lf 1335431)) (node (lf 26940786647049) (lf 963869285632622644) (lf 129755526299716) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 6420223629252828135454) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720617126) (lf 1153019920025387016) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 3440955) (lf 8191020979543525720078) (lf 106507)) (node (lf 35737416622125) (lf 1135023663659057236) (lf 9445795924111591833670) (lf 35737416622125)) (node (lf 14966972615) (lf 8486511172588747358248) (lf 14966972615) (lf 14966972615)) (node (lf 62129856700463) (lf 891802890870874148) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429642899) (lf 3252619) (lf 8117306064141126238228) (lf 14429642899)) (node (lf 1368215) (lf 6346436649659320827928) (lf 1368215) (lf 1368215)) (node (lf 16711950489) (lf 1144009971320029230) (lf 16711950489) (lf 16711950489)) (node (lf 16980549861) (lf 999920075568562268) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509813785) (lf 136349911810115) (lf 8117459189826991996954) (lf 6509813785)) (node (lf 106115557138605) (lf 954857689472204844) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 1135030259721961544) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345000124) (lf 8707601867903835865096) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 11811553292) (lf 4630618117)) (node (lf 792726454291169416) (lf 102263910432826) (lf 140753327095916) (lf 792726454291169416)) (node (lf 98531217821735768159698950) (lf 864777994706092062) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120999977) (lf 129754385448972) (lf 8120999977) (lf 8120999977))) (node (node (lf 11745353871) (lf 3162439) (lf 8707601871202370748430) (lf 11745353871)) (node (lf 11879702701) (lf 123158389456992) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 9372080988917983051816) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696983758) (lf 13289021510) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 828746454143238280) (lf 3441023) (lf 8781442893991406600212) (lf 828746454143238280)) (node (lf 12416622761) (lf 810731503327019032) (lf 12416622761) (lf 12416622761)) (node (lf 8255135771) (lf 98963563282484) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515448) (lf 738665108095467528) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29140078370853) (lf 1134993976845107230) (lf 107763145932836) (lf 29140078370853)) (node (lf 4362592303) (lf 98966516072500) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 9298167936022699835476) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099734106302) (lf 8707655911099364409352) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3277083) (lf 1153018270220419084) (lf 1543626759)) (node (lf 11068532865974057410572) (lf 1116998270033264704) (lf 8781641067768174051376) (lf 11068532865974057410572)) (node (lf 1695949) (lf 7822194198753371848744) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 1062947927880466446) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161240211) (lf 3408215) (lf 8781442890692871716878) (lf 14161240211)) (node (lf 1466515) (lf 1144039662764933220) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 8486367059599694495788) (lf 14295916741) (lf 14295916741)) (node (lf 1007733) (lf 891809487940640816) (lf 1007733) (lf 1007733))) (node (node (lf 8043618171440365453450) (lf 1026904287253135384) (lf 8191345242015231868948) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 9298275989428408090648) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489067610) (lf 1026926274868215872) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250171) (lf 7231763262812585050120) (lf 16846250171) (lf 16846250171))) (node (node (lf 95119098552453) (lf 107213658914856) (lf 8191237164420267802660) (lf 95119098552453)) (node (lf 17114325151) (lf 1116998271174115392) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 1135032458745348196) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590881) (lf 8707854069482969071624) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 548871) (lf 141304224751809) (lf 693635708220506124) (lf 548871)) (node (lf 11342766215) (lf 963865987097739310) (lf 129754184122416) (lf 11342766215)) (node (lf 1153027620231119024) (lf 1144037461124431968) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1062975421309026468) (lf 792708304630841352) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 1062971565098647564) (lf 79791760605869319544422404)) (node (lf 131404458762415) (lf 138551552344136) (lf 8781650085962545086532) (lf 131404458762415)) (node (lf 15906611405) (lf 9371810772940340330536) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590573) (lf 1153019920830693396) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 9445795893325266255886) (lf 7822122132367603810436)) (node (lf 93696104730989123072213014) (lf 756690509506084888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 1135001672419770412) (lf 14967038103) (lf 14967038103)) (node (lf 8121131093) (lf 1071964475467087940) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 13087506504) (lf 140747824168986) (lf 105014032031887)) (node (lf 11658900734477227950124) (lf 1008898685977493544) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 69825498701855) (lf 9298276011418640646208) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 7231817306008113594376) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3547567) (lf 999883785980035084) (lf 1597579)) (node (lf 3825606697) (lf 1035926879670681652) (lf 122059079008326) (lf 3825606697)) (node (lf 125908377182341) (lf 756691606333358110) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040457) (lf 98416222961676) (lf 6913040457) (lf 6913040457))) (node (node (lf 1269899) (lf 3350935) (lf 6051225688587089690638) (lf 1269899)) (node (lf 62126769446959) (lf 1008923973604081750) (lf 9445732885811436437596) (lf 62126769446959)) (node (lf 14966972559) (lf 9371954888128416448552) (lf 14966972559) (lf 14966972559)) (node (lf 69826438291503) (lf 999897534573559844) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1253401) (lf 3539321) (lf 107762072190996) (lf 1253401)) (node (lf 1515577) (lf 7084324427007554584600) (lf 1515577) (lf 1515577)) (node (lf 136353804877976) (lf 9371954891426951331886) (lf 136353804877976) (lf 136353804877976)) (node (lf 16443547829) (lf 1071977669606621276) (lf 16443547829) (lf 16443547829))) (node (node (lf 158336117096472) (lf 139648446849150) (lf 9445624763136495632410) (lf 158336117096472)) (node (lf 139101174472877) (lf 94568469889068) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699612319) (lf 1117018059967332424) (lf 140202699612319) (lf 140202699612319)) (node (lf 2089087) (lf 103363220307976) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 14764703756) (lf 10000343173)) (node (lf 1417261) (lf 107215269199936) (lf 7305793455477668479024) (lf 1417261)) (node (lf 1035945575395639430) (lf 1116979577060130846) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7583899689) (lf 666610813599121422) (lf 7583899689) (lf 7583899689))) (node (node (lf 1171593) (lf 3342663) (lf 103363622961166) (lf 1171593)) (node (lf 11879686313) (lf 1135030264486920288) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 8264925065921484406828) (lf 1744981) (lf 1744981)) (node (lf 1144045712428351662) (lf 14898937907) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404369013426501148682) (lf 125353654517827) (lf 8781496937186935144468) (lf 10404369013426501148682)) (node (lf 12953526425) (lf 9298023787849274884120) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 9298167918430513791028) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284664) (lf 882780298318807048) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88253503491431971867082756) (lf 864783496760524840) (lf 129753378816036) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 102265050955834) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 1026943867859796064) (lf 17248821471) (lf 17248821471)) (node (lf 2105473) (lf 7305793433487435923464) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3244321) (lf 1062952873400696844) (lf 10134560903)) (node (lf 130304812884133) (lf 1144021520621748288) (lf 7305793462074738245692) (lf 130304812884133)) (node (lf 1679499) (lf 774711502401011752) (lf 1679499) (lf 1679499)) (node (lf 16846282987) (lf 9932529684) (lf 16846282987) (lf 16846282987))) (node (node (lf 10182836929063844724740) (lf 3178845) (lf 7305793436785970806798) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1117019164512288870) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482325) (lf 9371810775139363586092) (lf 16443482325) (lf 16443482325)) (node (lf 2056437) (lf 1112518862144634928) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 1116976279800709144) (lf 8707863083279293595668) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 86871888166942) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218709) (lf 1135012667535720512) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607261) (lf 8707502788712033533960) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 99517413499013) (lf 1135014319756378152) (lf 8707755005684329529380) (lf 99517413499013)) (node (lf 4362575921) (lf 123155772080200) (lf 4362575921) (lf 4362575921)) (node (lf 7315693667) (lf 1135043453861691504) (lf 7315693667) (lf 7315693667)) (node (lf 70926889394241) (lf 8781650052977196253192) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124410560) (lf 846758097832804364) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 1116999921649516590) (lf 108864268189756) (lf 11745419399)) (node (lf 581699) (lf 1117019161895043174) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 990866690986631176) (lf 1892455) (lf 1892455))) (node (node (lf 11342520455) (lf 3522869) (lf 1153051255569743884) (lf 11342520455)) (node (lf 855780697969049742) (lf 139651063988296) (lf 8191345269503022563398) (lf 855780697969049742)) (node (lf 5302181903) (lf 1035920280117641256) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413930401964) (lf 882803943590625306) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7231817312605183361044) (lf 7822230220957885309060)) (node (lf 1515671) (lf 85772108431384) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 8264952088618760306734) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 1153029265337278532) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365592719) (lf 123158389817440) (lf 8191147086930162090010) (lf 122608365592719)) (node (lf 106115557187741) (lf 1116985077034582056) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 116555749425224) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653501) (lf 8781343808202534502408) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 792723697592205324) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1135014320561684532) (lf 122060555403356) (lf 92919941079177)) (node (lf 1026937276495052932) (lf 8412490003615593103390) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584145449) (lf 2023436) (lf 7584145449) (lf 7584145449))) (node (node (lf 1206988890263601156) (lf 3522881) (lf 8707556835206096961550) (lf 1206988890263601156)) (node (lf 62126769446953) (lf 117660831318102) (lf 9445795937305731367006) (lf 62126769446953)) (node (lf 15034073292) (lf 1035920280788975656) (lf 15034073292) (lf 15034073292)) (node (lf 110621361578709332567638062) (lf 1153011673150677028) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3825410069) (lf 3391869) (lf 129752305074196) (lf 3825410069)) (node (lf 8120639541) (lf 6641611576436974796824) (lf 8120639541) (lf 8120639541)) (node (lf 6376104027) (lf 7084387492795500675124) (lf 6376104027) (lf 6376104027)) (node (lf 1040503) (lf 1112518865231642718) (lf 1040503) (lf 1040503))) (node (node (lf 6644080675) (lf 864777999202385950) (lf 9445723842328297963546) (lf 6644080675)) (node (lf 139100905971869) (lf 810743600907714606) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161194654) (lf 1144040757645852744) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711701987074490430) (lf 122054918258696) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 17180917772) (lf 13221666949)) (node (lf 33538393350157) (lf 963877535526600768) (lf 8781532981377116962864) (lf 33538393350157)) (node (lf 4899528713) (lf 9150593953745941037086) (lf 4899528713) (lf 4899528713)) (node (lf 13282160192310947151912) (lf 9529876494) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1204243) (lf 3244363) (lf 122055320911886) (lf 1204243)) (node (lf 1466419) (lf 1035953271707844708) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 7084360466799689891884) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946225) (lf 16577822828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120407060603027) (lf 810731505138958360) (lf 8707745989688981749780) (lf 120407060603027)) (node (lf 16711622809) (lf 1143997876692123672) (lf 16711622809) (lf 16711622809)) (node (lf 14698569883) (lf 9298023806540972556346) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 1062924286097981448) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044026257412) (lf 954855489308098600) (lf 7231916400593078714404) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 1135009371148746810) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1135030259722092640) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841345) (lf 8781532959386884407304) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 1062957271447273484) (lf 11208351879)) (node (lf 129754989961380) (lf 123158389325896) (lf 8117459208518689669180) (lf 129754989961380)) (node (lf 1695883) (lf 783718698971414568) (lf 1695883) (lf 1695883)) (node (lf 68727060930661) (lf 882786895388893204) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10182981059645284720644) (lf 3342685) (lf 8781532962685419290638) (lf 10182981059645284720644)) (node (lf 93091568007182266614972436) (lf 136352529055856) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416725) (lf 94565516771372) (lf 16443416725) (lf 16443416725)) (node (lf 2056439) (lf 999902477677985843) (lf 2056439) (lf 2056439))) (node (node (lf 120958896808090) (lf 1144021517937393688) (lf 9445795896623801139220) (lf 120958896808090)) (node (lf 35738222026805) (lf 1026907586928869406) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 9371900858127027437632) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 6051198663690790535176) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8412526040113757855906) (lf 878304193461829676) (lf 8707854084876131860516) (lf 8412526040113757855906)) (node (lf 8657575985) (lf 136349911810120) (lf 8657575985) (lf 8657575985)) (node (lf 7852564549) (lf 135800021213210) (lf 7852564549) (lf 7852564549)) (node (lf 70926084087873) (lf 9445804897225986129928) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1335429) (lf 1157563659344150720) (lf 999880487445102604) (lf 1335429)) (node (lf 1384489) (lf 878307492533633076) (lf 140750105870396) (lf 1384489)) (node (lf 1728707) (lf 1135043456009207928) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 999897532694511624) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 92919001325701) (lf 3506487) (lf 6493920524759159963662) (lf 92919001325701)) (node (lf 8781505959783715618958) (lf 1026937272601968724) (lf 8707863110767084290118) (lf 8781505959783715618958)) (node (lf 1695943) (lf 8486457129393218813992) (lf 1695943) (lf 1695943)) (node (lf 69826572574827) (lf 1112519960179884058) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5838725143) (lf 3359091) (lf 90169885884436) (lf 5838725143)) (node (lf 1466519) (lf 6641539518842936737816) (lf 1466519) (lf 1466519)) (node (lf 16711868569) (lf 1026916379263565870) (lf 16711868569) (lf 16711868569)) (node (lf 16980582645) (lf 1112518863621029958) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552459918) (lf 10470121584) (lf 8191237158922709663770) (lf 999903581552459918)) (node (lf 139100906021045) (lf 810742501396086828) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424395685918) (lf 1026943867054456904) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664395965) (lf 7231862342004387381256) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3178765) (lf 990882084149297164) (lf 2483101701)) (node (lf 101716168319113) (lf 102263910105146) (lf 129757271130206) (lf 101716168319113)) (node (lf 98531217821735768226848834) (lf 8486285987109820284958) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121098341) (lf 108863664209932) (lf 8121098341) (lf 8121098341))) (node (node (lf 9961593105863866925062) (lf 3227973) (lf 7231862345302922264590) (lf 9961593105863866925062)) (node (lf 11216124835161333678120) (lf 1144031966183538774) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102157552558725185994768402) (lf 1134999473396514856) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773485231) (lf 12616958003) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 101715094446217) (lf 3539325) (lf 7305703368091958116372) (lf 101715094446217)) (node (lf 3825541145) (lf 9150368770466037219352) (lf 3825541145) (lf 3825541145)) (node (lf 6376087635) (lf 8265006135112823734324) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 1153057309192093790) (lf 2089207) (lf 2089207))) (node (node (lf 15235080355) (lf 1008893187278503966) (lf 8781713113267584204826) (lf 15235080355)) (node (lf 9298023808194401697948) (lf 1116988375569465390) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 1135043453861691464) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 7231916385199915925512) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 990888681219162124) (lf 1006706695)) (node (lf 59927477723173) (lf 1026927930309902400) (lf 8707755012281399296048) (lf 59927477723173)) (node (lf 876623) (lf 1144001175227334686) (lf 876623) (lf 876623)) (node (lf 7315742819) (lf 891790796242968590) (lf 7315742819) (lf 7315742819))) (node (node (lf 5570256915) (lf 3375445) (lf 7231916388498450808846) (lf 5570256915)) (node (lf 417811) (lf 1117018065000661092) (lf 417811) (lf 417811)) (node (lf 12544308438262509879316) (lf 9297996777246626889772) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8657969261) (lf 17180917879) (lf 8657969261) (lf 8657969261))) (node (node (lf 120409073868947) (lf 954846693215076376) (lf 8191246162823429537812) (lf 120409073868947)) (node (lf 67624059232283) (lf 1035911484695953432) (lf 67624059232283) (lf 67624059232283)) (node (lf 68725987057755) (lf 9298167921729048674362) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 6051171642093026263048) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499043) (lf 1026927928699289640) (lf 8707655926492527198244) (lf 99517413499043)) (node (lf 12819325087) (lf 1008911880117026880) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 9372081019704308629600) (lf 7181475939) (lf 7181475939)) (node (lf 70927023743073) (lf 8707754990291166740488) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 999907975236206604) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 126456924258376) (lf 8707755023276515573828) (lf 61026184060967)) (node (lf 1794187) (lf 8486313014205142695976) (lf 1794187) (lf 1794187)) (node (lf 13429788193594314408036) (lf 1112510064172433428) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321931657349) (lf 3318163) (lf 8707754993589701623822) (lf 86321931657349)) (node (lf 103915996881045) (lf 139651063988336) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8265105209906579554348) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1112497972765573188) (lf 2056371) (lf 2056371))) (node (node (lf 2080595983) (lf 94568470110252) (lf 8191093043734633545754) (lf 2080595983)) (node (lf 68723570860085) (lf 1144001177240715294) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 9150593972437638709312) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658419772) (lf 7305577260705321746440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526040113757855876) (lf 1026915282369413164) (lf 9445732855025110859812) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 116558702444628) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 806222407751811080) (lf 130307497681061) (lf 130307497681061)) (node (lf 116061638501487749844697152) (lf 846754799297871884) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))))) (node (node (node (node (node (lf 286725) (lf 141304358969537) (lf 1062927584632881164) (lf 286725)) (node (lf 6912598055) (lf 1135014320024813612) (lf 108863462883376) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 1026943870812586080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134705543946405) (lf 12013600776) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9740061028098481635332) (lf 3244337) (lf 1062970465587003404) (lf 9740061028098481635332)) (node (lf 91277957943850287122137102) (lf 136348770959432) (lf 8781641078763290329156) (lf 91277957943850287122137102)) (node (lf 1941709) (lf 864783494948585512) (lf 1941709) (lf 1941709)) (node (lf 139104127639781) (lf 1112518860265586708) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516339626117) (lf 3195245) (lf 8707863079980758712334) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1144052853146370172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038163) (lf 9371954890327439704108) (lf 14967038163) (lf 14967038163)) (node (lf 2007157) (lf 999906881429028932) (lf 2007157) (lf 2007157))) (node (node (lf 6375858207) (lf 105563586388032) (lf 122056126218266) (lf 6375858207)) (node (lf 68723570810925) (lf 92369446305832) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034719) (lf 1116998268758130752) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224768189) (lf 9445399573259522048008) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1597575) (lf 3416479) (lf 792718200033984524) (lf 1597575)) (node (lf 3288670245) (lf 1008905281906409524) (lf 130855037943876) (lf 3288670245)) (node (lf 11953940559313576148996) (lf 7084306415907579953182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 1152996279988445192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 122891) (lf 3473723) (lf 8707529813608332689422) (lf 122891)) (node (lf 62125695688749) (lf 1135023667417153620) (lf 9445804931310846591046) (lf 62125695688749)) (node (lf 16040714439) (lf 1008898683024703528) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 990882084149420068) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 3375481) (lf 8191093040436098662420) (lf 14429708439)) (node (lf 2023591) (lf 8264898033328603856920) (lf 2023591) (lf 2023591)) (node (lf 136354475983060) (lf 8486511175887282241582) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980549845) (lf 1112511168515915868) (lf 16980549845) (lf 16980549845))) (node (node (lf 6510092319) (lf 136352529350776) (lf 8191246166121964421146) (lf 6510092319)) (node (lf 106115557138589) (lf 963864888726962220) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862863) (lf 1144037459110920264) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513899808129212) (lf 8781388844198808289288) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483200005) (lf 3326221) (lf 12616957964) (lf 2483200005)) (node (lf 828755251310133384) (lf 107214866874426) (lf 140753461313646) (lf 828755251310133384)) (node (lf 1035945575865442498) (lf 864777997390446622) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6778593321) (lf 130853897093132) (lf 6778593321) (lf 6778593321))) (node (node (lf 13892837519) (lf 3211591) (lf 8781388847497343172622) (lf 13892837519)) (node (lf 106114751783081) (lf 1117015862219309152) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 6641611587432091074604) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 14764703795) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269787) (lf 3539327) (lf 7231970434992514236436) (lf 1269787)) (node (lf 12416622745) (lf 864774696171208728) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 1144013269854912564) (lf 14967087323) (lf 14967087323)) (node (lf 17249018101) (lf 9126903816) (lf 17249018101) (lf 17249018101))) (node (node (lf 24741763391493) (lf 1144001176099864606) (lf 108862657576996) (lf 24741763391493)) (node (lf 4362592287) (lf 98966516400180) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 1035944470044786772) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099733975230) (lf 8781442887394336833544) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3326235) (lf 882808885621522444) (lf 2617368583)) (node (lf 103915728511141) (lf 1116999922857476160) (lf 8707863098672456384560) (lf 103915728511141)) (node (lf 1679555) (lf 8264916056523206393896) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 1112518859862933518) (lf 15906726115) (lf 15906726115))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7231970431693979353102) (lf 7748434236364146507923)) (node (lf 1482805) (lf 126453166243942) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 864785693971841068) (lf 14295916693) (lf 14295916693)) (node (lf 1007699) (lf 990888681219186736) (lf 1007699) (lf 1007699))) (node (node (lf 8043618172539877081226) (lf 1035911486507892760) (lf 8707854076080038838292) (lf 8043618172539877081226)) (node (lf 138001394393243) (lf 756691609286148126) (lf 138001394393243) (lf 138001394393243)) (node (lf 1567320846287716436) (lf 1035933474257174592) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16846119099) (lf 7305550239107557474312) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905692598437) (lf 1116985075893731368) (lf 8707745998485074772004) (lf 125905692598437)) (node (lf 9371810785588751483038) (lf 1135012669683630144) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 1117019159479058534) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590849) (lf 8781641045777941495816) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 155659) (lf 141304224555201) (lf 738671705165299724) (lf 155659)) (node (lf 15503532199) (lf 1026916381881040942) (lf 130853695766576) (lf 15503532199)) (node (lf 1153027620096901296) (lf 125354795466852) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1099004218327990436) (lf 882803942382665736) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9740205152083657170950) (lf 3424565) (lf 1071978764487606284) (lf 9740205152083657170950)) (node (lf 131403519221903) (lf 139646433034251) (lf 9445732872617296904260) (lf 131403519221903)) (node (lf 1695823) (lf 954855485617012776) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 738675004706947098) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957885309074) (lf 3162479) (lf 9445804900524521013262) (lf 7822230220957885309074)) (node (lf 1515699) (lf 864776900563173400) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 1144008871808729132) (lf 14430036119) (lf 14430036119)) (node (lf 8121131061) (lf 1112519962998456388) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218076303) (lf 116558702665812) (lf 7231916395095520575514) (lf 122606218076303)) (node (lf 11658900736126696718380) (lf 1026913084487008296) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 69825364451415) (lf 9372062987713613070400) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224719085) (lf 8117261021547782684680) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1062934181702746124) (lf 1335443)) (node (lf 3288670217) (lf 98965375549492) (lf 129755660517446) (lf 3288670217)) (node (lf 1026937276964839618) (lf 7084324430306089467934) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040425) (lf 98416625664012) (lf 6913040425) (lf 6913040425))) (node (node (lf 147335430619140) (lf 3375425) (lf 6493947546356924235790) (lf 147335430619140)) (node (lf 35737416605737) (lf 1026938372113596502) (lf 8781713149551467921500) (lf 35737416605737)) (node (lf 16040714383) (lf 8486529186987256873000) (lf 16040714383) (lf 16040714383)) (node (lf 61029808201775) (lf 1062939679261089828) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1677910037) (lf 3187075) (lf 108861583835156) (lf 1677910037)) (node (lf 4362543157) (lf 8264916047727113371672) (lf 4362543157) (lf 4362543157)) (node (lf 136354475983000) (lf 1035923579323858990) (lf 136354475983000) (lf 136354475983000)) (node (lf 16443416757) (lf 1071977665580089436) (lf 16443416757) (lf 16443416757))) (node (node (lf 158336117375006) (lf 139651064234110) (lf 8191345245313766752282) (lf 158336117375006)) (node (lf 139101174472861) (lf 1116987276057837612) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699579551) (lf 1144039658134208584) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023726687) (lf 107761266884616) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11074084997) (lf 3260687) (lf 14898937868) (lf 11074084997)) (node (lf 33538393350181) (lf 954868683447631936) (lf 8117450194722365145136) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 1144001175227007006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8120770601) (lf 806225706689396750) (lf 8120770601) (lf 8120770601))) (node (node (lf 1450127) (lf 3375433) (lf 107761669537806) (lf 1450127)) (node (lf 12953460909) (lf 1144037459983581280) (lf 12953460909) (lf 12953460909)) (node (lf 51132995625029) (lf 783720900679024684) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372022478413690945710) (lf 16577708126) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404369013426299748362) (lf 107212853936152) (lf 7305793440084505690132) (lf 10404369013426299748362)) (node (lf 16711688377) (lf 9371810764144247308312) (lf 16711688377) (lf 16711688377)) (node (lf 14967070931) (lf 1035926877858742324) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 891787497707765768) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044227608610) (lf 878307491728326696) (lf 130852890460196) (lf 88255274414894044227608610)) (node (lf 8523341883) (lf 1008908581582143546) (lf 8523341883) (lf 8523341883)) (node (lf 17248821471) (lf 9298185957018279116896) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841401) (lf 8117450172732132589576) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208302727) (lf 3277089) (lf 891820483057057804) (lf 11208302727)) (node (lf 103365905588388) (lf 116557561364552) (lf 8117450201319434911804) (lf 103365905588388)) (node (lf 1695939) (lf 9150359772062875484200) (lf 1695939) (lf 1695939)) (node (lf 1126030764565946594) (lf 12013699092) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10182981044251920580612) (lf 3195229) (lf 8117450176030667472910) (lf 10182981044251920580612)) (node (lf 93089501971846011145191444) (lf 1135033563021803622) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832803989) (lf 1008900880974020652) (lf 14832803989) (lf 14832803989)) (node (lf 2007267) (lf 882808893070671932) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730837) (lf 1134990678310223896) (lf 8781650059574266019860) (lf 121508719730837)) (node (lf 1126003273486450842) (lf 954849992890810398) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890928797) (lf 1144019866924679232) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727732019293) (lf 8781289765007005958152) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125906229502117) (lf 1144006673658003496) (lf 8781541981979301953572) (lf 125906229502117)) (node (lf 70922862567473) (lf 125354795368520) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778806341) (lf 1144050653250650224) (lf 6778806341) (lf 6778806341)) (node (lf 70926621089889) (lf 9445732839631948070920) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1106053) (lf 9482770506747171569856) (lf 882786895388639244) (lf 1106053)) (node (lf 15503581351) (lf 1135002772938129454) (lf 122058407919676) (lf 15503581351)) (node (lf 680003) (lf 136349911810160) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 990890333439754248) (lf 7449927751) (lf 7449927751))) (node (node (lf 92919001325703) (lf 3359031) (lf 1153052355081388044) (lf 92919001325703)) (node (lf 1071961176731410598) (lf 963886877818667092) (lf 8707854103567829532742) (lf 1071961176731410598)) (node (lf 7449862223) (lf 92366493515816) (lf 7449862223) (lf 7449862223)) (node (lf 9298226494919463764140) (lf 999883785980239898) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3309935) (lf 8117261028144852451348) (lf 1237015)) (node (lf 2023609) (lf 1116978479696379928) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 810743597954924590) (lf 14430150809) (lf 14430150809)) (node (lf 7852564565) (lf 1153057307447263300) (lf 7852564565) (lf 7852564565))) (node (node (lf 855771350710796430) (lf 125354795688036) (lf 8707655920994969059354) (lf 855771350710796430)) (node (lf 139101174472891) (lf 1134999475544096808) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 1144030862041055304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224522429) (lf 90169080578056) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3260681) (lf 846766893925957644) (lf 1089541)) (node (lf 97318121824393) (lf 1144013270727770164) (lf 129757136912476) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 774706004842872862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121016393) (lf 103366105989132) (lf 8121016393) (lf 8121016393))) (node (node (lf 1171471) (lf 3547567) (lf 9445426598155821203470) (lf 1171471)) (node (lf 11215908654132681343016) (lf 1135024763170685014) (lf 9445804944504986124382) (lf 11215908654132681343016)) (node (lf 1728595) (lf 9150620980841263448104) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332299202606) (lf 1153019921904435236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 130851816718356) (lf 10330428896601853558792)) (node (lf 4362543145) (lf 8264925054926368129048) (lf 4362543145) (lf 4362543145)) (node (lf 6241869907) (lf 8264979113515059462196) (lf 6241869907) (lf 6241869907)) (node (lf 974951) (lf 1071978769118249054) (lf 974951) (lf 974951))) (node (node (lf 10699552943005363372067) (lf 86870747316254) (lf 8707863086577828479002) (lf 10699552943005363372067)) (node (lf 139100905906333) (lf 864786796436258862) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918371161129118) (lf 136347495825480) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985951) (lf 129751499767816) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 846773490995822604) (lf 13221798021)) (node (lf 59927477755949) (lf 1008911878976176192) (lf 9445615768031868780592) (lf 59927477755949)) (node (lf 4899512329) (lf 9371954882630858309662) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605658472488) (lf 9530433550) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1543675923) (lf 3260747) (lf 129751902421006) (lf 1543675923)) (node (lf 434227) (lf 125353654616164) (lf 434227) (lf 434227)) (node (lf 64327672045589) (lf 810742498443296812) (lf 64327672045589) (lf 64327672045589)) (node (lf 8657969263) (lf 15972810803) (lf 8657969263) (lf 8657969263))) (node (node (lf 102815008776339) (lf 864774700667502616) (lf 8781532965983954173972) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 1008889886931681304) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846119067) (lf 1144016568389795898) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 1071931485486940168) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044227608580) (lf 963862688562855976) (lf 7305703376888051138596) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 105563585839168) (lf 12953575583) (lf 12953575583)) (node (lf 2105569) (lf 1144037459111051360) (lf 2105569) (lf 2105569)) (node (lf 70927023808625) (lf 9445615746041636225032) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 1071964470836232204) (lf 13355835527)) (node (lf 1062952877965025444) (lf 125353654517832) (lf 8781541995173441486908) (lf 1062952877965025444)) (node (lf 1794243) (lf 8264925063722461151272) (lf 1794243) (lf 1794243)) (node (lf 62129722662957) (lf 882786898811584532) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86321931657363) (lf 3162463) (lf 9445615749340171108366) (lf 86321931657363)) (node (lf 103916265447589) (lf 138547794247792) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 1116987273641525292) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 1071960077420576828) (lf 2023603) (lf 2023603))) (node (node (lf 990895282651873428) (lf 86871888715806) (lf 9445804903823055896596) (lf 990895282651873428)) (node (lf 35738222026797) (lf 86871888494622) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 963875880890449984) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889361469) (lf 81372987424776) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8412490009117514285188) (lf 878307491996762156) (lf 8781641061171104284708) (lf 8412490009117514285188)) (node (lf 96718788228421268288241712) (lf 138548935098440) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 107764152983620) (lf 6778560549) (lf 6778560549)) (node (lf 116061638510497148659695712) (lf 666610811518697484) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1062930883167813644) (lf 1597573)) (node (lf 26940786663433) (lf 98965375221812) (lf 108864805060676) (lf 26940786663433)) (node (lf 1859779) (lf 1144050655263965304) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846534) (lf 1071955126732570632) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11342651529) (lf 3522871) (lf 7231790287708884205582) (lf 11342651529)) (node (lf 1071961176664227982) (lf 116557561593940) (lf 8781650087062056714310) (lf 1071961176664227982)) (node (lf 1827023) (lf 954855487496159272) (lf 1827023) (lf 1827023)) (node (lf 62129856929839) (lf 11006271524) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268893331) (lf 3391859) (lf 6493992585651732906004) (lf 10268893331)) (node (lf 1564839) (lf 711652308840333336) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 1035923578652524590) (lf 16711950549) (lf 16711950549)) (node (lf 16712114405) (lf 1112519963132674118) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581552427150) (lf 13087506544) (lf 8707745992987516633114) (lf 999903581552427150)) (node (lf 103916399599773) (lf 837764099160358956) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658223678075989245982) (lf 1035951066443415624) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 139104127525053) (lf 7305649318299359805448) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3195149) (lf 999889283538255884) (lf 4630585349)) (node (lf 101716705222793) (lf 954870335869190202) (lf 130856782774366) (lf 101716705222793)) (node (lf 98530627489893313900199942) (lf 783713204097630238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584129097) (lf 120958292295692) (lf 7584129097) (lf 7584129097))) (node (node (lf 9961593105864873598986) (lf 3260741) (lf 7305649321597894688782) (lf 9961593105864873598986)) (node (lf 11216124835161333661736) (lf 1026943869671735392) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430150867) (lf 1144006672785473576) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452495) (lf 12617932860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268876937) (lf 3359103) (lf 8117360107336654782484) (lf 10268876937)) (node (lf 8120639529) (lf 9297942723055982067736) (lf 8120639529) (lf 8120639529)) (node (lf 8255168603) (lf 864790092018352180) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 1153057310265835630) (lf 2023655) (lf 2023655))) (node (node (lf 1017911383462019235) (lf 1035914785042776094) (lf 9445795899922336022554) (lf 1017911383462019235)) (node (lf 9298023808194401632412) (lf 1144009973333737518) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329693) (lf 1144050653250650184) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824415) (lf 7305703361494888349704) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1543577607) (lf 3522841) (lf 999895880608120844) (lf 1543577607)) (node (lf 59926403915789) (lf 1035935129564659776) (lf 8781541988576371720240) (lf 59926403915789)) (node (lf 647179) (lf 6420241649148895789096) (lf 647179) (lf 647179)) (node (lf 8255283307) (lf 891811142040076302) (lf 8255283307) (lf 8255283307))) (node (node (lf 10134659219) (lf 3391829) (lf 7305703364793423233038) (lf 10134659219)) (node (lf 1482931) (lf 1135032459752079460) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 864785691287486508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584194609) (lf 17181892736) (lf 7584194609) (lf 7584194609))) (node (node (lf 6862900449933387776138) (lf 963853892469833752) (lf 8707754996888236507156) (lf 6862900449933387776138)) (node (lf 11585104751533025091634) (lf 1116976278525575192) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725718605909) (lf 954868679756546112) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816747) (lf 78074452492296) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565667) (lf 1035935127954047016) (lf 8781442902787499622436) (lf 125905692565667)) (node (lf 17114325179) (lf 1026926278626541632) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 1035953266137808996) (lf 15504023779) (lf 15504023779)) (node (lf 70927023743041) (lf 8781541966586139164680) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1122313) (lf 3440943) (lf 1062958370958917644) (lf 1122313)) (node (lf 34637904994319) (lf 7516782603) (lf 8781541999571487998020) (lf 34637904994319)) (node (lf 1925259) (lf 810740299420041256) (lf 1925259) (lf 1925259)) (node (lf 13429734148749317144620) (lf 999880487445356564) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339658901) (lf 3342687) (lf 8781541969884674048014) (lf 99516339658901)) (node (lf 134702859460773) (lf 1135043454868357240) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 9371909854331165917228) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1859795) (lf 990899676335603763) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 107213927710764) (lf 8781388854094412939290) (lf 6375596059)) (node (lf 68723570860077) (lf 774711505353801768) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 9298167925027583557696) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658288700) (lf 8117233999950018412552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368103) (lf 1035935128222482476) (lf 8781713118765142343716) (lf 1368103)) (node (lf 141300197728441) (lf 1117009266290393172) (lf 141300197728441) (lf 141300197728441)) (node (lf 125909316706469) (lf 666607519627640840) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002361) (lf 882783596853706764) (lf 141304359002361) (lf 141304359002361)))))) (node (node (node (node (node (lf 155655) (lf 141304358772929) (lf 1071934784021839884) (lf 155655)) (node (lf 11342766243) (lf 1144021519279570988) (lf 120958090969136) (lf 11342766243)) (node (lf 1153027620231151800) (lf 123155772211296) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260036) (lf 9127780360) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9740205143286557491204) (lf 3309873) (lf 1071977664975962124) (lf 9740205143286557491204)) (node (lf 11142328850567594819598) (lf 136352529055816) (lf 9445723865418042146884) (lf 11142328850567594819598)) (node (lf 14832738501) (lf 9150449844055423057960) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639725) (lf 1071955127537877012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 3244397) (lf 8781650056275731136526) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 1144052856904466556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 1035922479812231212) (lf 14430134471) (lf 14430134471)) (node (lf 8389599349) (lf 999906877402497092) (lf 8389599349) (lf 8389599349))) (node (node (lf 52228882915343) (lf 107215269888064) (lf 129752707727386) (lf 52228882915343)) (node (lf 11658630518499585720364) (lf 954855490448949288) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 69825498701911) (lf 1135012667536048192) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 84671522357256) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1204363) (lf 3449251) (lf 882790193923571724) (lf 1204363)) (node (lf 2751766537) (lf 1008905279020490804) (lf 140750642741316) (lf 2751766537)) (node (lf 97926681115941660810297348) (lf 756691603649003550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584145509) (lf 1153057303420731400) (lf 7584145509) (lf 7584145509))) (node (node (lf 221195) (lf 3522875) (lf 8781316789903305113614) (lf 221195)) (node (lf 35737416622121) (lf 1144030862913814612) (lf 8707863122861712195676) (lf 35737416622121)) (node (lf 13893165199) (lf 9150593959243499175976) (lf 13893165199) (lf 13893165199)) (node (lf 61030076833839) (lf 990882085961695268) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429642887) (lf 3408249) (lf 8707601874500905631764) (lf 14429642887)) (node (lf 2023575) (lf 756688307798474776) (lf 2023575) (lf 2023575)) (node (lf 123159665344664) (lf 1008901981559586862) (lf 123159665344664) (lf 123159665344664)) (node (lf 16980549813) (lf 1062970470351863900) (lf 16980549813) (lf 16980549813))) (node (node (lf 6510092313) (lf 138548935221372) (lf 8707755000186771390490) (lf 6510092313)) (node (lf 139101174472885) (lf 1008900885000749100) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 1035953265466703944) (lf 140202833862815) (lf 140202833862815)) (node (lf 9335178535360133824700) (lf 9445471630853560107016) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 13153894412) (lf 4630683653)) (node (lf 828759099802173576) (lf 1116999922454822970) (lf 7231970450385677025328) (lf 828759099802173576)) (node (lf 963883583311200390) (lf 1008893184392626206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098313) (lf 140749501890572) (lf 8121098313) (lf 8121098313))) (node (node (lf 7600842271574514024582) (lf 3227975) (lf 9445471634152094990350) (lf 7600842271574514024582)) (node (lf 12953460911) (lf 1117015865977405536) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 7084333445201925619756) (lf 14698569875) (lf 14698569875)) (node (lf 1076488969238724782) (lf 14765416540) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10404224882845061103626) (lf 3309953) (lf 7305757411287486660628) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 8265006119719660945432) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 963869283820683316) (lf 14832853203) (lf 14832853203)) (node (lf 16712114361) (lf 792708304429219848) (lf 16712114361) (lf 16712114361))) (node (node (lf 55528894308389) (lf 878296496611885096) (lf 120957285662756) (lf 55528894308389)) (node (lf 8523358271) (lf 1135006072613863476) (lf 8523358271) (lf 8523358271)) (node (lf 15101321437) (lf 1117009263874408532) (lf 15101321437) (lf 15101321437)) (node (lf 9445881518900173848766) (lf 8117414143935113560072) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764852231) (lf 3178785) (lf 891816085010481164) (lf 4764852231)) (node (lf 130304007577765) (lf 1135012668542779456) (lf 8781650074967428808752) (lf 130304007577765)) (node (lf 1794253) (lf 8412490009113151242280) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 1071955127135223822) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3490135) (lf 7305757407988951777294) (lf 1220629)) (node (lf 33538930286613) (lf 126456924340326) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 9150449846254446313516) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395718072385586) (lf 990888683031461936) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186389) (lf 83572212760600) (lf 8781641052375011262484) (lf 103914386186389)) (node (lf 855787295844221082) (lf 810734804814692382) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846489067604) (lf 105560633049152) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 9372081034554964132026) (lf 8117206978352254140424) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229469349) (lf 1116999921246863400) (lf 9445615761434799013924) (lf 125906229469349)) (node (lf 1581121) (lf 1144019868938387520) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1135033558256975974) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889525345) (lf 9445723832432693313544) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 286739) (lf 141303956119745) (lf 9932275724) (lf 286739)) (node (lf 11745419427) (lf 95666840666158) (lf 140749300564016) (lf 11745419427)) (node (lf 1597507) (lf 1135032460892930148) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1112496869227397128) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740205152083657170948) (lf 3473717) (lf 1153043558988234764) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 139647305891912) (lf 8781713136357328388164) (lf 131403384938639)) (node (lf 6375989319) (lf 1008898681950765096) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413930598572) (lf 10335182874) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 3211631) (lf 84672327663636) (lf 7822230218758660702340)) (node (lf 1564857) (lf 85772108103704) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 9372062976718496792620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 1153029265336860723) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592731) (lf 116561320050772) (lf 7305703371390492999706) (lf 122608365592731)) (node (lf 106115557187765) (lf 1035920283741765672) (lf 106115557187765) (lf 106115557187765)) (node (lf 52232909938719) (lf 9372081002112122585152) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719037) (lf 8191047997842755108872) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1153006175592333324) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 107214464221236) (lf 130855172161606) (lf 89462576903014139050622984)) (node (lf 954875284410613892) (lf 7895981169550786134046) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121098343) (lf 135800021008396) (lf 8121098343) (lf 8121098343))) (node (node (lf 1206988890263601156) (lf 3408193) (lf 7231817309306648477710) (lf 1206988890263601156)) (node (lf 62125695672361) (lf 1035945571368353878) (lf 9445795936206219739228) (lf 62125695672361)) (node (lf 1843407) (lf 1026913081534218280) (lf 1843407) (lf 1843407)) (node (lf 110621361578709332567834702) (lf 1062947929356861476) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1677910025) (lf 3219847) (lf 120956211920916) (lf 1677910025)) (node (lf 3825639465) (lf 8412490000317058220056) (lf 3825639465) (lf 3825639465)) (node (lf 136354475966616) (lf 1116988373153480750) (lf 136354475966616) (lf 136354475966616)) (node (lf 9298276040562678857908) (lf 1153042462899437660) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 158336117375000) (lf 756691608145297438) (lf 8707854079378573721626) (lf 158336117375000)) (node (lf 103915996946589) (lf 1135001674567352364) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 126451354222664) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634747966) (lf 108860778528776) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 15838576652) (lf 13221568645)) (node (lf 26941055082509) (lf 954870336271843392) (lf 8191237171017337569328) (lf 26941055082509)) (node (lf 4899528773) (lf 963857189192777758) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605658701896) (lf 666610818162524174) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1450121) (lf 3162443) (lf 108861181181966) (lf 1450121)) (node (lf 12953460905) (lf 1144037463741677664) (lf 12953460905) (lf 12953460905)) (node (lf 46734814781461) (lf 9150368781461153497132) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211053) (lf 15839158380) (lf 7584211053) (lf 7584211053))) (node (node (lf 87421711769747) (lf 711652313336627224) (lf 8117450179329202356244) (lf 87421711769747)) (node (lf 12416524441) (lf 1008889885857742872) (lf 12416524441) (lf 12416524441)) (node (lf 16846151899) (lf 864793387868880954) (lf 16846151899) (lf 16846151899)) (node (lf 8389615723) (lf 990866690986311688) (lf 8389615723) (lf 8389615723))) (node (node (lf 88255274378863047984037892) (lf 92368305455144) (lf 140748495257636) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 102265051283514) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 1035951067114553440) (lf 1843421) (lf 1843421)) (node (lf 70927023841393) (lf 8191237149027105013768) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355786375) (lf 3326241) (lf 990899676335603724) (lf 13355786375)) (node (lf 129754184655012) (lf 117657073008712) (lf 8781532987974186729532) (lf 129754184655012)) (node (lf 1794255) (lf 9297933724652820332584) (lf 1794255) (lf 1794255)) (node (lf 1941613) (lf 792714901700608020) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720658) (lf 3277149) (lf 8191237152325639897102) (lf 10182981059645284720658)) (node (lf 93091568025198314593337380) (lf 1144040762276560998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416773) (lf 1026915279751938092) (lf 16443416773) (lf 16443416773)) (node (lf 2007251) (lf 990895284127760444) (lf 2007251) (lf 2007251))) (node (node (lf 103364630364308) (lf 1135014318682636312) (lf 9445732846229017837588) (lf 103364630364308)) (node (lf 1126004372998078618) (lf 963857192145567774) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 8265096213702441074752) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558109) (lf 9445372551661757775880) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 125906229436549) (lf 1144021519011135528) (lf 9445624768634053771300) (lf 125906229436549)) (node (lf 8657575997) (lf 126454307012680) (lf 8657575997) (lf 8657575997)) (node (lf 7315693637) (lf 1144052852273938544) (lf 7315693637) (lf 7315693637)) (node (lf 70926621089857) (lf 8781713103371979554824) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1138821) (lf 1157564759124213952) (lf 891794094777597964) (lf 1138821)) (node (lf 15503515783) (lf 878304193998700596) (lf 129754989428796) (lf 15503515783)) (node (lf 1614019) (lf 138548935098480) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 1112510063367127048) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268778629) (lf 3408183) (lf 6051198666989325418510) (lf 10268778629)) (node (lf 1071953480082833550) (lf 1008922874092453972) (lf 8781641079862801956934) (lf 1071953480082833550)) (node (lf 6375989263) (lf 1116985074618269736) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413527748780) (lf 999897533902471194) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2080579607) (lf 3342703) (lf 8191048004439824875540) (lf 2080579607)) (node (lf 1564851) (lf 6198817661073102192664) (lf 1564851) (lf 1564851)) (node (lf 16711950551) (lf 864786790799114286) (lf 16711950551) (lf 16711950551)) (node (lf 7852564533) (lf 999907975236206643) (lf 7852564533) (lf 7852564533))) (node (node (lf 999886538786652302) (lf 125357413072996) (lf 8781442897289941483546) (lf 999886538786652302)) (node (lf 103916399665325) (lf 1144006674798854184) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664186910) (lf 117655261069384) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104664527069) (lf 6493992579054663139336) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3293449) (lf 882795691481792524) (lf 872488965)) (node (lf 101716705222821) (lf 1144021519816441908) (lf 130856648556636) (lf 101716705222821)) (node (lf 1630279) (lf 9371720695450234617886) (lf 1630279) (lf 1630279)) (node (lf 8121016361) (lf 107764152565772) (lf 8121016361) (lf 8121016361))) (node (node (lf 9961448981879698046982) (lf 3178821) (lf 90169483231246) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 1135024766928781398) (lf 9445804952201567518828) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 9371981909726180720680) (lf 5839167571) (lf 5839167571)) (node (lf 110621361574202983892762670) (lf 11811577904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10268893333) (lf 3441021) (lf 140747421515796) (lf 10268893333)) (node (lf 4362543129) (lf 8486285983811285401624) (lf 4362543129) (lf 4362543129)) (node (lf 8255152219) (lf 9297996781644673400884) (lf 8255152219) (lf 8255152219)) (node (lf 974935) (lf 1071978765091717214) (lf 974935) (lf 974935))) (node (node (lf 11208532131) (lf 954849991749959710) (lf 8781650062872800903194) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 95667981189166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371954918370892693662) (lf 138546787516488) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887647) (lf 130851011411976) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 882795696851320965) (lf 3277077) (lf 882802288551657484) (lf 882795696851320965)) (node (lf 59926672416781) (lf 1008913531800387648) (lf 8117459201921619902512) (lf 59926672416781)) (node (lf 1477220814650114056) (lf 1026907583976079390) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1925227) (lf 846775145766289422) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3342667) (lf 130851414065166) (lf 1812111379)) (node (lf 483379) (lf 125357412712548) (lf 483379) (lf 483379)) (node (lf 64327135043605) (lf 9297969755648862617644) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584210993) (lf 17180917811) (lf 7584210993) (lf 7584210993))) (node (node (lf 120407194820755) (lf 878307490654584856) (lf 9445615752638705991700) (lf 120407194820755)) (node (lf 1531963) (lf 9150593950447406153752) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 963872582355566650) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1152996279987568648) (lf 16980599019) (lf 16980599019))) (node (node (lf 95119098552483) (lf 1008898684836642856) (lf 8117360116132747804708) (lf 95119098552483)) (node (lf 17114341567) (lf 954868684588482624) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 9298276029010826690656) (lf 1859683) (lf 1859683)) (node (lf 70927023808609) (lf 8117459179931387346952) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 1153029265336860684) (lf 13355901063)) (node (lf 1433647) (lf 125357412614216) (lf 8117459212916736180292) (lf 1433647)) (node (lf 1925315) (lf 783718701655769128) (lf 1925315) (lf 1925315)) (node (lf 68727060930605) (lf 891794094777851924) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190675) (lf 3211615) (lf 8117459183229922230286) (lf 99516071190675)) (node (lf 103916265447573) (lf 138551552344176) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 1144008871808401452) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056419) (lf 891820490371940420) (lf 2056419) (lf 2056419))) (node (node (lf 120958896808084) (lf 92369446854696) (lf 6493992588950267789338) (lf 120958896808084)) (node (lf 68723839311931) (lf 1116979579476443166) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 8412724209487914467392) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 6493920521460625080328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8412526037914533249156) (lf 107213927022636) (lf 8707863092075386617892) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 139648446742600) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162274341) (lf 98415417589768) (lf 59930162274341) (lf 59930162274341)) (node (lf 116061638510497148122693696) (lf 9529573388) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 1071938082556772364) (lf 1138823)) (node (lf 3288670247) (lf 954862086377865268) (lf 120959433146436) (lf 3288670247)) (node (lf 1613893) (lf 1144052854287220860) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1112519958971924488) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 756688309476966532) (lf 3359035) (lf 7305577264003856629774) (lf 756688309476966532)) (node (lf 1450033) (lf 116561319690324) (lf 9445732873716808532038) (lf 1450033)) (node (lf 1958095) (lf 8486466136592473571368) (lf 1958095) (lf 1958095)) (node (lf 69826572574823) (lf 12013830180) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671562903) (lf 3506547) (lf 7231862348601457147924) (lf 10671562903)) (node (lf 1564823) (lf 711652311524687896) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 95665028399150) (lf 15101239449) (lf 15101239449)) (node (lf 16712114389) (lf 1153030364848906310) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 136349911810059) (lf 8781532969282489057306) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 864785696924631084) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025195735) (lf 123152819290184) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131228) (lf 8117306057544056471560) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 1062939679260966924) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 963872584167505978) (lf 140752387571806) (lf 6789194545579406164104)) (node (lf 98531217785703672605851654) (lf 8264952079822667284510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584129065) (lf 135804450734092) (lf 7584129065) (lf 7584129065))) (node (node (lf 10671480967) (lf 3293509) (lf 8117306060842591354894) (lf 10671480967)) (node (lf 97318524526761) (lf 1026943873429831776) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 9298275998224501112872) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 13154803780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393365) (lf 3383707) (lf 8191147083631627206676) (lf 12416393365)) (node (lf 8120639513) (lf 9371729699350954491928) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 9298023803242437673012) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 666607512983797768) (lf 2023639) (lf 2023639))) (node (node (lf 1351717) (lf 86870747643934) (lf 9445804907121590779930) (lf 1351717)) (node (lf 1564735) (lf 837768497206870068) (lf 1564735) (lf 1564735)) (node (lf 6510338141) (lf 1144052852273938504) (lf 6510338141) (lf 6510338141)) (node (lf 140203773386943) (lf 8117360100739585015816) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617319431) (lf 3162395) (lf 1062946276330831884) (lf 2617319431)) (node (lf 59927477723149) (lf 105562445316160) (lf 8191345257408394657840) (lf 59927477723149)) (node (lf 876635) (lf 7084324435803647606824) (lf 876635) (lf 876635)) (node (lf 7449960547) (lf 990890333842407438) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403094675) (lf 3490133) (lf 8191147080333092323342) (lf 10403094675)) (node (lf 1532083) (lf 1135032463510175844) (lf 1532083) (lf 1532083)) (node (lf 12544308438262509764628) (lf 8265006130714777223212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926084186161) (lf 882803945067020336) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 8043492070650799079562) (lf 1008889888743620632) (lf 8781541973183208931348) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 1134990677303492632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 963875879145504832) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 6493893499862860808200) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 92368305782824) (lf 8707709969688055742500) (lf 125906229436579)) (node (lf 12819226783) (lf 1035933477881299008) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 9150621013826612281444) (lf 15772459235) (lf 15772459235)) (node (lf 70927023611969) (lf 9445624753240890982408) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 40133852209159) (lf 3457327) (lf 1071965570347876364) (lf 40133852209159)) (node (lf 61027123601455) (lf 9329049672) (lf 9445624786226239815748) (lf 61027123601455)) (node (lf 8634058124478226382986) (lf 864783492264230952) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788193594314407980) (lf 999897533499818004) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117108525703317) (lf 3514795) (lf 9445624756539425865742) (lf 117108525703317)) (node (lf 134702859460757) (lf 1135043458626453624) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672278) (lf 8412724198492798189612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 990899682174271556) (lf 1859763) (lf 1859763))) (node (node (lf 2080563215) (lf 107214464581684) (lf 96767358402586) (lf 2080563215)) (node (lf 35738221977645) (lf 783718704608559144) (lf 35738221977645) (lf 35738221977645)) (node (lf 1826911) (lf 9371954901322555981888) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 8191020976244990836744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154452519) (lf 94567329038380) (lf 9445804912619148918820) (lf 3154452519)) (node (lf 141300197728433) (lf 1008923974744932438) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079493) (lf 693629112828510216) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002337) (lf 891790796242665484) (lf 141304359002337) (lf 141304359002337)))))))
set_option maxRecDepth 524288 in
private def p36840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c00b809f0b72144c5288aab0fe62ac22dcc7390e960d1c1a98313061e11ac05580a90056009c00b810f0a4e10bc2dc8a25152e257c53880e9022e020c7bc8959137516e639c874b06a6149c1a3834d06260c3c05580a90b72184450c89530fbe045c51a933f1361184600b846b005610bc01387390e960d1c1a9810f069a0c4c18780ab015218445268955149203a408b808312ca26ca4acc959033d184600b846b005610bc01387390e960d1c1a9810f06260c3c05580a90fe61f7c51f81170c2226dc99f8aa68c2302ac054811701d2184454789c5010625960cf8f7912b3142451d46118eaa1f142d689be8b73009c00b810f08f611ac05580a9267215cc08b85b90c2203a44ac8a6713861f7c0cf85ad160925663f5855f12b22922308caa30fd629322dcca310fd6286214cc9e50e3a1c8414c8a290c8a287214cc0290e42005c38e81f70e3e1c6c4f2847b08d6009c00f85b90a2e146c04f8573021e0a64308895b9536191453646118c22071c4b18add14ea03a42af895981063df2308c61112c619144ac461181d2448c7b9855f01062a222dcc71b13ca2ad42dc8aab0fce2ac22dcc71d155a071c38f8a9500521c8400b81f7004e007c291810f12ba027c53780e901063dca195c34d06a60cac289851d14a225740d38aaa865716e41a9834d0656256c54a8a4d0a2e069c54b45b9868e0d4c1a689531432288c28b81a714490cae0138017068e0d4c087834d13ca007c1958a3f01d216e428b809f1bfa020c5248a710fe629fa2dcc313061e02ac0548a51034206544dc432b869a0c4418789e5015216e43088a51137a0cac0ff8a0b053a1afc55887dd157118464f2834d0c2229243258a5e8c23005c00f8353013e145c4f285b9147e03a40138347021e0c4c188830f0e7211cc05580a9005629e437b8621262a067c0d38a71155e26ea2dcc611004e005c1a38353021e0c4c18780ab015216e40cf896494f3145c51f8a79034e2b343ee8ac094f30c3c18680ab06de005c00f8353013e145c1a387470e72279401487c30f8a1afc28287030bba07dc14c87f31486283c0ff832a947f0d4c1a6895512ba145c4a8c95f0fe6259a308c2010c220cac4a889bd861e0c340558a3f06de1d843ad8ab90fa62ad24b2c01f002e25944de80e9013e29e4557c083269116e60138017068e0d4c087846b0056007c2dc8965155e03a4284809f085e29e49a9c0831ef228ee2278f7a8b730804308832b12a20c4c187830d08f611cc05580a9147e0dbc3b081950b712546187830d0156145c31c8a7114761f7c1b78761151d18461a6863914910cae38c82d506a61d1c1a6832b08d600ac00b83c106e60c2c44a882d11120bc417780e9037e070c0e3895d12a2258c28b842f26721a2c30849e593ca277c39c935313ae17249aa89cb069a1d2c375871b263227a43e789eca6ab1ce43f487dd13d227b438d87550e960c3c3e253538e721fcc3f389cb13d20d349a8c71b0e95047608e87c4a69f0eb40b9534d8df60ca29a5c7550e05047623d8473015602a40158029003e005c2d8811d03294d1e3958308a6871cec4aa93430fd20b449a3896ca69302ac0548f591efe061c7b8429988d6005c015843112be2a5c55e8a2514e210840e38298a68f1d543cf82690f454d1653187f315894d0e4aa87e90fba25b44b8875507c21f129a0c43922bd4cfe2d6819ea5870b7c961533d85be1cec3b08702860b0b74182430985ba0c2299dc2fb03ed4ce64af896d0fd6255299bc13d013d4cd68e0920b04ba410a999c25f24014cc61e4932f8ea20d7616b835ca5871d84961532d927e23827cdc7550f850a660418f9a852f0a5c18e8298a65706dc10c5329917a215e4898856a64f152c0af47a985be0da4379832886070b7418147a58f521bac3d2532585be1d6c1b653238dee1822990c2df06cd182e39e82110bca187a206c60b0dda1842204c40d061e102298fcd7f1baa1fbc6ec531d9b0a37ac3e98deca6371ca43035319900e0f5c3e25317869e091a200c40107f60ca298ac509088d4c4e98185ef120322fc329882390462402483c9071177248c45d45038e6e140a142c28510fb0c2c43e89291131112620c844890ff246443f53118f6e173436484790b5d092610686228487090c1888248823b047c08e85b108f600ca987c2150bba187a986c041049e4c2e0579309856e4c1e41e892f11054bae22992eaa60b1b749805303882217bc01e8424904302bc41f882111761092980c5ef0cf94bfe42092fd922623ba97dc7230e054be601d822701114bde331847ea5eb22fc43bc8fb10ed4bce2a68702a5e3198c34852ef850202ea976c55108fd4b3602092cd015f028c05752eb80c2022205dc0a501754ba602482250bea073a973c34b08154b9627f86e711c64b8e49a891c918724b446152e18da619f296fc30b111224fc44a52dd8a66166296dc13103554b6603380ba81f70f8c3aa80faa5af20ec96ac92d108d4b4e496885ea5a321844978848a59f242447d8842a59b073c965c83f10eb248c43a52c98abe1c443be52c7896e13fa07dc73b0b4e1ffc3e240f581ea03ec01952c58e7a083419452c387ba0dba960c4ad018d4afe95f8de50c7e32d295fc6270c5a32e295ec6270c5636d295dc20d0c3d4ae6196837307e934be15882a31a5d078e0eb81e30065) (ReplayFast.packedGroup 6 0x18c45744a3b876a05ca4e7c7dd0fde04744ef8b00850b047414289df139d0a1608e8349050a1c8c4e48a6715e229e451d4a67823a0d241428723139229e451d8a6694f311f423980a90056007c39d875507ae1f147cd8a6f0d8e083498a896494df08241628292850b0a1408e83ab002e0e9c01481f9069229bc167824094e31ce49a84a6f88fa11cc18e8325041208343638f9b14764d445788a6796021f6c5624a238a1216c250fc34f013a050a4ffc4e10e0527e61ea840a850b047414289df8e72275e1a8935093ab0f8436349cf939e2b045118af0939f4d144ea87ed14a90a1608e89d7050a2b143ed89cf16010a1608e8a3b13aa1fb41428a5493af04745608af10fe228ec1428a5e93ab1fbc3f88ac093a70c741878246939f2bc414293448e971ce41a8874a93931ce43a5428586920f5c1678404823b047414287ed13bd0a1614289d7023926be014801714620c241d181f4911726443f189a6850b0a1408e80ab14ce222c2e7817091270f744ff488b815602a42e481970a32147c07380fd027a222c385870d143d222e537801708d600ac2178731015627e44e989cf13aa27244d784b702360bc441288e3258e1404229844f02fa3e2a178c2d50156222c46e82f109b60dc42ac8172905720ac4494a6f867a0ccc4e44a6d85aa0bc2533c11d149b29e44bb4a438e761d543e04a19926a23722b6c56d02e1277e4fc89de93db15bc4f64a0f85ba0e9c1a08727060d0a1614289f9023927b6055934e850b0a1408e89ed0faa277a4fcc649143127a639e8964939702ac01380170216043c1d98172867f17240cb428593f2047439d89e90eaa0a142e2856f14164c6452689850fde0cfa142c11d13f227a42e48284867f06844b342858eaa1cec98c87c50f820efc1ee83e307c21a64526833f050a25543f78966867f272c3f789de850b045c19f87310156299c391879f0d160b4453687ef1486283c16b81ff054e0a148bf8187241129b63248a5e94cf19243218ad4949b26cc3f789be946b1cec2e49318945728ac3f287e114bd28ae57a87ef14cd28962058311052527a608e8a250fc219244f44a2593be047450cc64d14fd282e05580a90b4e065a4ffc0ab05be1d841b749f9823a286453689ff141627e4526875514560eac3d287a30e4e0b3451a49ff823a1fb43eb8af9023a282c512811d0fda29b450c80ab13fe0eac5378175133529b608e8a6d14562896512811c94db04745368a0b94161f843f68ac894db047450c8a6d075a29c453cc649133529c608e8a1914da0eb44bb4a6d8496275c3f687e30fae29b2537c027002e1d543d187250e4e043a536c47d08d62be457a87a50eaa1a44528c7230f45275e4eb8649158128ee51d8a4d959a1f545604a3b8fda1f5c57c4a19823a286451d4a3f834626ca51dc7410a5d286608e84ed09d22862416c0ab05be20b251ac029002e09b434581f694630b741a08306943302ac50c816f14621fb44cd4a31815605bc4c84a258fda288e3f88a5e943328642b8879d12ee288c4c887f1130a0eac4bd4a2394460e9c5128a2b94aa1fbc5604a258fe22612511c24b0052005c0f88643081a265250cca1913ae1f8c4f44a1d8656249a50cc64914172bd43f18ac0833713b44ad4197832e0c7c0cd49e5889e11547d749bd907a26e64978868936f181c4d8c6f70f3d22ce57e8a630fd22bc214cc82b1165047608e8299150925c61eb840a8533047414c89e492db173c2ba495b8b9e15ca470c5dd0c0d20b61e883668533192c578411d823a0a644f2819f09f611cc015801f088e287431c8a2b0b72191451445b98e721c744b283110e95067e39c8721068e1d2a08ec29909f61ce44f2847308d600ac013801f002e0b940cf874b0e3a1c7c21a811d0a46043c04f844712b620b44b185b914e920b6322863f14fd047639c819f0e961c7438f871b13ca26c408e8aa30fce2a7208ec9e505321ce40cf874b0e0a1c7438d871f00520b9400b81f7136225c4375811d15ba1f9c56a411d88d611ec2b984fb0e7219144168a890fa22a3c1eb811c905b071c19782e5004e005c087882d12da1f9c4b3482d85aa1cdc08c80e905e6448c44485bd105a23824b8c97113632af43228a7092e325c43f58add0c8a2a2242dc93510b525c6235847b0ae600ac00b8435149a295452c8a67038e157c8f084211491246e416891b0dcd238647092c692bb4cb442c49598656216a4a8c311061e1f0c37b861e833f0d4c1a6829909f61ce44f2819f0a3a25444ac863908e6007c0158447062225724b2c5dd0c4125763258ae50c4217743228ad492b329240d38a7092a325444aa419f853213ec00f801706a6027c3a3834d13ca0b940548027021e149c0cf89550b9203442e789670fba4d0c4b848af915e0cae49a888a833f005c235802b085e067c1958a4c92a71d843e2432b86260c3c05580a9034206544db419f823213ec239801f0056111c189830f065e1cdc05580a90e3203a49a98a49065617240cf89b5078a225619782d5044e088496f82f28c2320b444a830a86570464189830f0e6e02ac05481351eb23dc442c882d11c24b1c2bf8187033e26d214cc73913ca11cc235802b004e007c00b82990e960d4c1a3832b0a3a145c087842f152a288c4ae844714de027c2dcc0e926a50cae39c82990e960cac1a9834d13ca)) (q (ReplayFast.packedGroup 6 0x4aee22a9302889b1064226444588321112557c0a92581031e05480c68f831cec3e0436f85be0dba1b6c2df06d91f2639d87c88f871cec3e1415f8156057a264c41b099110be20b842e8f8f1cec3e340e585c60392183c2dd060d188639e86208c4b1cf4312461d8e7a1872489c73d2575187e39e861e8c471cf4311444b8832112a223c419088d179e20e85e6885b105c2164435882e10d2219c417086510c620b8430837b0b840de450f8e7e143a37ac6f5155d04763e5811c91f3244c47c539d917220c29c5c4a508fd15262a4938a959b121c5664a238946288a48ac8fb12290a3614686c6a737013c243841709d210ba9ccc05103e901ae035806d06511ace32c86b2a72f241c33e539589964e5241cc8ab10714e5627d812b0a4d4e4e20b848709d2015421753918ef2158a9c7c06114a94b8e2e5881883f70c2c37392e3112d07ce0fd801b03e54e3639187a6a717151c381485f90be24b49c4c86703594e1e13b82b4913b0c2c45a889c90c324bc4305385805a043a4dcc349080523b64dc88eca707105c240842ea703095c822537f845a0232778c831107b24bc41e4eef9dde3bc4194537d83ca090a9bdc41b08fd4de612b9216a6ef17242595375899614ba9b9c41700aa10c2938d26d0ee249c29b8c03726a923be477891311794dbe3af87c4a6db00dc11680af260e0af254bc037152d4dae65f8ca90fae330a9b4d30705714d9e3dc82910d914d861ea936103390dae16f83db06d54d962e18562a6c70b7c1b553618626100a9afc7032632107423f535d80fa03429adc31105294d661f582b8a6a300549a85357897a1c0a9aac22d25d5247648e86e6a6a7008c0fa5351804607c29a7c0430bde2082574c7bd0e05023e40b8ae90d910236047800101194d2618f8402a68b210443681aea68703c442ac92310a9239649488e486d30b7c1b4533f90be24b44334ac58f6e2b12437c8ab10dd4ce623f93198cd619a4381530d87d606b2484c043121202ba46ec271173d216e42d88dc9213210c47d890926014c2e095810a9ee31bb437b87a69bfb1edc3644b058eb60da2580c41d0e052bf61a5840295f316f42b14af586921012537c2f9021d117622e845914dd2ba613b83e7057113d620b84f495cb0954129907c908b22ac4224acd89d215d2436c91310d92b2649788ec958b172c2da4ac18156037c9934ab9806e02ba55ac73f0e7616ba558c5ef0bea47f2557c3190dfe187a553c73b0e92254254ec23b013d24064808424952f02b441d883d125a24bc42f88310292001c0444a55806e0222524c97501ae2922431c91310c528fe28485ae8f1f013c04f47858f0a1e3c3814a2b844a4c32512c7490a5927164e280ae942b1de412f867f259e02c24f6c2e305c200ca4e2d2cf0cfd270e12b89bb806e08b498549b38256069c04f821b0579221e47d88869303010c4f644f580a6121c27a842e92eb028c01f80ac816700fc05992cf0cf916de47d89088b6716dc23785b292e311c423c85b092a71cec1ee89528f8b1cec3e2495f86a2091a4aac2dd01fa0d14183436785be0d9a459ca2b1165211e423892d105d235e46b846086cf0f6c1b34833924620ca445c88b134124fe4c0837d12f5203614982150d851a862658572867f0cfc3508aab101a2552350caab0d42257c19f847d08e617345128aa712e21b22350c95f01520cfc49f8297142a2aac2e68af5154e102c1eb8b050d4248324afc93f015602a40cb89c2867f0cfc5554905925e2412142c7cb05090cfe19f8a3f12be28fc907897508f611cc2da8a97137626cc3ef89c4947f175455549759556282c49f89750ffe17344e1ca97138525d65558a0b12bf24fc4aa8a9d13852556142920e81ff03fc0b8482982e225d2413c82914aa209c4af4829947e20a44aa4a3f834e28fa49fc93f155711ac23984b2927f2a7449f4aa786920d2c00b801f0152027c068493f954e483c19f893f136626fc3e787e1138a27041eb834d0815289605483d314492a9e19f893f154e26cc2e68a96954f0cfc40785cd152e26fc4e0864713690d7e16b835e867f02ac054833e95470c4c1878194927f175490787e90fa624fc5058af8927f175490787e9153a26fa456c8ad127b24fc49e48af915e0fd254ec5c9152f02ac0548a97232605ec86f4a97815602a40be818321592a5629f818702912a2618f840a94df035c0a44a67935602ba531c849117324bc45c4a49829228b6969883a93db02b421189ab908a22ac4604965918e248c425488d925222324a7c0e914d9227e49f889e905306944a748278342069c4dd4825911a0d7441388a285e308343104285850a25944d58a5f05e2147428f8af112ce1f6457c80fb034226fa178c965050a0bc42b7899a85e302ac4f6817113da259414289ab14be039c54e80ab02e6272c1b883b30a4614645168af114fe2ac4196871914da1cc43ec84b705e2224457c8825105203ec47188df137e273c22784dc93db25944cd49d7859e10224d5c9ed133525ae1e98a6e92cb04744b2834912d60f5c167840a92d704744b2828513be27b44d087d5135525964b2896b0239273e08d84b70a0125ae4ef8a630c8e29224b2c285023a1fbc4e7873b13ae299c1068a67150a1cec239802b003e282c4e08965088e14640d0896a92cb259431e8ad894f30ed43484a67950a) (q (ReplayFast.packedGroup 6 0x533e42494cd91724aeaa65c50d088d4c2e01e8423010e132c98554c98b7e06b2a63c1ed060953162ca84fb088d4ce62529338a9870a0405e54bba976108aa60c06f297f106448652ef89324bbaa5ec4d327e252ee47793dca9730a0496c884b118e4c52a5bc7710b86159aa5ac8bd1182215c41c94b381da001c043476181ae51da1eec76107ba1f0aa58c05b008e511c9ce93f0a95f0f6c0b153f1808e4fc2a56c0790c3e1112a55c1830b7e51a2a54c5550aa6529e2fc85ff0e055296030803908a6511ca51c82f2943230c98a549fa7ba517c42888f2a93b2454427549b82f64af2a4cc08505ca086c0f85497842217940de52e18b8a15ca0a0c65925c104e60a08139065152563918608a927125444b5491868a0c1a994d3290845523e2108a5aa91b00b406981f705ca03aa147c28f05220ca2a45c19103260ca29eec5bf27b952260b480df02c5521e23f81630ec60da2a42c831290720f4963548182f2031aa27c0ad107e20cca27547f83be00caa3ec88905dd51ee45386e6a8f30c3c0cc547782fa14fc0a44a6f8ba215ca50cd403288d233e09f8a6e8a8701c403983288a8315042a184db11be233a27fc4b709fe136c50c88e2a8eb099c0fa54738a7205ec0a4933f03554f0629c817b27820522a38c02303ed51be09f8137065151b60288304a71710649c5546b82f202e2a34d45f28cf06aca32c86d10994cde0259336a8c701e4194545f892e517a22ec17b08ba02e2a30c0d701d9517e0c180b8a8bb037ca2dc04b09da04f408554598a0a1322a2bc44f28955156033849328a705eca28c0b925ae02b2976c66301564bb2a27c22725d5513602d8086a897010c2f79449a85602b2a23c131010d259621f896501714e2e331938aa88b26ac9d0544390ae2102a20c24f015d50fe9f592d8a87b0d24120543b892e061c05e54398156037c084943783b200caa1ac1090e5a042aa19c343060950c62488615087550be021824f0bea50b6057942b93561092a14c667284f19943815425887e09dc30986c6a847211446b54218a921c0c333847ea83f226447b541d882e122423f53d189224f42a0dc5070991506610d8088a82f1154a06541189125042a0ac0e10991504e01681f4a823180c9b95399a7320c1aa07c43f0227259496c410d82260064086540d806e089c9e9939d14a9502e3c38702a813154c381537b8f2e1e1c2a4937b0e05501e1ec88aaa80b093c9ffd3ff26e1500e77880aca803198c1338690a7ff3bc455c53fd89a625429fdc44f27e54fe696b92d8a7ef20f405753f589161e4434653f38bea10929f8c4d308454fbe424883d01614fb63b4868c886b01543018434a7d74b5c05753e9903620649f3c7550f914f961ee87610f914f8e2ee861ea62b124498a487590ea20fc05753af89324eba431c86308c14f8627184ef0e054f7e29c814ca7bb14cc2b053db91824f6642280aca7af20ec05653d18bea113c9e853d5918622da9e9c5f508aa10929e8c4250c2a22dc461843ea79f20cc97553cd918a20f405653cb8e4a1e8a9e4c8c3105d4eee02393baa78f1edc2d753c58eca0daa9e1d2d501714f06431884d01714efe06b8148a77b1dc436f8682a77717bc9d052ed89524bb29dcc7290c114ede0378032a76b1dc436f867ea767142422253b191d615829d7c05b25dd4eb631e863f01114eae27d8442a75314cc46b53a7836e00ca9d2c539029525164538944a74700fc057460588be158a2fec5fd0c0a1c0a9d0c4d308514e7e38e93678bba18229a7d2d30a7205240088896a62b185421f53138c261eac357531181be057a963c03701594af602d80b8a573095c55c4dfd894a111a582c05b01752a562538075018d29262da89cf8ec20f741b449af85024b624c0c187123a08f600380b8846b08d411e8328890f121c9874901882224024a8c0a31301251e0538a488167028c05948218086208249ac255270124ce208934e925f0d044d7492d88aa4c4a494c4a92621248e2569366924312a46fe491f8e6e273a48ec0a71529246639d8950921b128c98a44238822108a213c411084d10a62088428884b1044212436185ae0d8227ec73709f913fe39b84fe91ff1cdc96347438e621d0a280c7370a011ec639987b08f671ccc3d947af8e661eba221c4130885051e0538146829b029c0a6414b814e052a21dc413087511062098440887f104c21f48fb8c524af20a4c0a7029102f605280bc85db0b5417642ef85aa0bba179c2d505e502de05280b68173029405c443d882610f245ac3c1257102b605180ac8163028c05848ab85be2c12453c8b5114d217645a885c90e324a4438486591562192428c8ab10a12266497889890e724bc43948e791fe239a46fc8ff11bd21ee48c887a91eb24d448e41b5926a06d246cc9351265228649a88a091ab23ec4a348a991f622a2009c9230025231e49188c6912f24b444b481d925a2072469c92d1219234649688f48dcf248437348cf923e1b9a25dc8d90975118646a84609137234c230489991a2118244bc8cf08c10c2e44d830a90e32264185481f912e0c2a0dac8710369004e40f8012903b20740095327815602a40cb52d98926029496c530f809e10c2178c73d05e13e6e39d8f9aa60702ac99352c18e7a4c3a124c73d04910586055816082bb02ac0ae41638156058a0b2c0ab02c9) (ReplayFast.packedGroup 6 0xc12a12c493284958b622c80b884e711f4235834303c209cc182872b0e4e1a32083c72d020e28c2b15c7930d2558a64198084ac4f09a434956258f3a1a4a4c6c98d0abe269ab11c2b9260e02bab10c4ed0a4d587e15e93070161587638e874aa7934f242ca561b90a223f2b0cc3a9081153be05e94ef0571585e0209440ac2b1e6c38155ab8106068c6b0405d80ba56aab09c05d0109584603a8032ac1f143430d8328ab07125cac1560da9de0ada11fc323047d2a760268a9cac17128c9d9560980ce4c52b03c12b035d581623b803282ff018c0bf80b8aa0f541c043560387ce06b29a9c01526a55806011860b089157fe24d95fd80de1122afdc5dd0c394f2647e88510171022e9e4808aabf314e40bd814aa947018422994a325d557de14095f5a61202c2af9c343060557c617d81f0abdf4bfc05855ed8c0217ec381464f8e82067c32a864f2bd7086c2f481f2aa17119ca8555e98ef219644e255e785ae0f2c44e55e58306336aaf1c1812579578625680750c2e1122aebc4932bad4dce2409372a84b019c96a88c3284a02eaaefc539029157762df85332721576e0218422abb3120421654c58a66234496a85bf28be060c02c94c4abaf230c96a8067087a02e427d9554abab120c2e784b2a81b115402d940caba7018421f55d184ae02baae7c8bf0b6e19eaae6c5632b974f6447955c98dfa1bb4ae4848109f1572637e86ed0bba10c427c55c781c61322ae2c4852b87173425955c1aa9e02baadfca2d015956f603a94beab77553c05854f9891653e2adcc11b11fd137e2af871109bd56de1998742a8c701dca31546d821a037c390834728da042aadac09d069e56ce50f8323048d56c624d849d0a1d2bd61678af4ab5f04f429755ad80c2114404355ab80be1842ad4c7ed19c9006e016801b021d4e16028938503f1569e2848524ab4b12dc26d55a387aa567aad0c075094e111a5eecbd517ae10845ee559f8696101a48cc9190b5d51c600a9470943b2874179559d859a1022acdc83f11764f4e02493d2ab3301440879597805a07daacac40906a9564e0bd92bd08b20522ac8c4930879563e5868bc101d22f5aac1c187257955ce12c80aea18705b4086506b8e161d0a67ac56b0e4a1e7a5cfcb9f217617bc8614b9f8bea17c48784b9b973a2e6c1b98b9e992f55cc64b862f192533be133952899b7016ca83808899b333cc677863b19e9335e12993332415334e669958320d5334e66993332085334e8ef905e99a333446748cd706e6336a668ccd119b20dec6694cd186ee0e04668558d8b1213fa82ac10320a9562e01e8086ab13010c05755878f2a15daac2c225195d560e12b91deab0322dc2114981a5a64b5424b8980a7ef089417581d4923b50ec48e884900064fdaabfc05b00ce3d32abed39d25d551260219448aaf7048c0195249908202ba82ac72d0611096e12d9054a3a3097c12e91d0a3bf477c924825923b5477e129824f23bd41ae81a906b049a40faab1c8d91281366e6cd8c8f0c7e367aaafd5632abd40d612b825104aa40d2abcc47908ce1a32abbc82b127555d644f8930aae719243198db0996b18c4323864b196955c60218a6794ce108aab7c47908de55b639e873b0d8555ae033805b1f7955a602d808884b7096c819556780ee1122ab2c051021120862088820a5a311d423d831b00f627b248ed43b25a22472a71c051021a042c16e94e2aac7558cab2864b0c7a32c2ab2d563197219146f055638c8e19343208caeaac301ac04f555faabe55846d486431b69558631f86491b55557e64a8c970c763242aaec83b015d556e20c94c1121a01d40685559893e12ca9e1c05b278620eaaabc2570da619faaaac1790b61554e11e8148aaa325d4aa7d2ff0ac115f6033843e8aef15dc233857caa9b095c058436b8eb60daaaa5c7ad0b31245e4228916887b019c21e55498a724efa09dc13b05ef0bdc08455479086213c057800101715516030843caa87010c0565541813e146c223495985e6256409a4697833e07c2347c68f08d21a5aa9fc209048154f62a88160aa771d5c3ac847eaa73005401181f8aa6f09dc02c80c6a9eb01042f894f4aa6b1d543ff879eaa670e9420355318e9a1ebaa97c711066e0e044a7552d89024c3aa95c3b312a90dae0a8836aaa53198c34955278eaa1f12a92c48509652be62998af8a9cb02940c3853f29ca02e2a91c5452a4312a423f551f8082547612e80aeaa37000405655198be24b32a7fc41329fd194e30a865310462322a8bc3e30f9154562649426a9f31744a7c55138cae1da43495511899250a24b8c9710b5e0f8c3e1550f825e13faa86c6630d1952bea579310aa1711e434854478072511aa84c4e109d650a29e3c4a9278d541e9e1882ea84f1a5c3488757284d5416009883eaa0705e42da550182f602e2a7fd3150cb25342a7ec7b70b6553ee0308a19806e2862a7cc7910ae553de25585b0a9eb19f4a79d2cf015d53c629c8898a9df4b544404a9d82762a72a76c497030602f299cc419267153ae96a94d2a9d3008404f54e78aa20672a72c85111ad298e01e849308a24af45318424a98f1caca6354e381ba0ca2a40c27729015386a0f8594a6c71d6c9b154df8256043aa6ec8390111536e9ea8424a9b3001c04254d78bba1c0aa6ac0490bee10a2a69c067092602e2a68c8c71135)))) (q (q (ReplayFast.packedGroup 6 0x64e255819307c2031a083c3a5020d3bce1a290549d971c9ca954e1988e21a4a009c0131c313b063ce868e80273bcc02180cf0026092c13580af108621dc0e5c2d91d6e4ba474e40139de6072c3ce848b0d26033c20880430cc63b5400980671d963b02b34c79d0916589a009c0131d6d597e2089504ac4b17d473bc0431ced517624596249de7517475dcebb00863bcaa2ed45d1d6d4e669cc81f29de7094c057884311523bcaa2ec0cf1c313c5e22793149dd305a4a2e4ee3823e06720e5c1cb1d893b2e0e58e951d893a8e0c185c10f5a166a74ac49b2ba939f636986b09cef5104127884310ee59a2486c5330b29072e4868ed509321044052965f0395004e05282db05b2004a0e5ca2d1cfa3a5473b8e1908220294aa1884310762104a82887725fa016403393371e2e086c067849b1d963ba4751824f039539f670c8411014a5304a8280671d8139de9a18e1908220294b388e7d29823b8c73b5671921a3b5424c8411014a597e29995430b7e060c41d92d511a2225c9efc0bd0d521662771c0672a09386620880a51c06016ca8240138026212c9774e1184ba59a217bc13f05ed2436aa1884125fa210c454887710760294208950500b6019c02c8a2d2686127c7088e19121a3b8c751cea329822b447544ee39de6033c737933704723bcc7718ecb1d213bce129965e9d97037c055813d009a1064a60803303b2043c26593dd1d95386602182d905aa17d412c81d29c23550c41d80a50822541402d806700b2127c779890d9c2210644868ad11c313bceaa1883b014a1044a82806700b228b49a1849f2ce204f4760804b019e027c24f84192bfe530430d8ad100963a5477980df02ce04ec9ef56719cee53045688e7cacdf1214a1cc26b0d214f7ea1c8240945b550c51682db05ae4f7aa82c2db05b2010ca82954293ab2754361566d8096106405580df2c0200cab35c5dd12254d0e02182db05aa25d42699342abe30144af85445808651144ba566985b20b5402081d2a6874d0c41f566788222542b32c2db05aa598e09880ea958305a456041cb85b20b5402081caacbf0b5c16a965eacc31b7433e565f87d60e1a970c54525c159762a5816b0af5596e2df96598a665542b2bc44f289152e603394b8acab1274aea53ab8c264eac2d8565393564e8ab28c139013d592e30a8900ac93126c223564581ee00caa98c05b28bd53fe2998562a61705a498554dd923624c43be549388aa51a612b89329603106c58053c988aa4f22a03c62d2ba54f261168a5925754f1602c930a839f021400481cea76717a49b95313894614249d993130b654e9e2888444a68300dc9b88ef12ba14c962098533091e225a76dc6c70d8a0f8c3358ed78b4e1f12570c45329fd2b762f4842c95b34f2c3464ad58a661592568c497298910d62448434957b013c217415982b24f1221ec45108792ab60c184970b7e14cc9e44a9b8a12149a53ac49701712966a6e88c0948314cca494a2988a64c52506c6590d9e19f24fdc18328d125161cf94068ea7128c254861c8d970f343a9835d128a1eba362c6cb08e21b124ecc0df02b9265620c8079274d258e30684890c111b0628585b08d771aec360847e92971d443be492f8e2e29b22b6c0ab0ad922c62c495b88e5b1cb40819490915b1cb4081892e91270e140e482ee8d9b1d4c1ae406380c62aaa34ac07d0489018e2ea806284e722b43d841c184ae4352031c47d002e007c23980270152018c08e828515ba070457087d30f9a1f4452c8ad9157a25ac1a4819f0a46147428b8a0d145227244b18a751536043c55684470dda03a41788ad10d9a1aac9a041c180c604740e0834907ae102c031811d059e0706031828515ba29643f48ad481434b3c05840638d2a27ec4a580ab014202a476b8edb20a643648c58273239e01044498a29015e20ec4ca829f05960b3416189d914b2283419781c1264a07fc1e183f51162018cb2449959126265451482730d2a27eca98826f06e20ea41ce83b50cde29645208add07821c4c3a8877b2aea0d72449c69513f6224cb22953091271a544fd82cb2c95209644f932e84e71a544fd882504ca486c44982732c97276456a8649033e2b62449c029002e28a40fb932505922962412c1bf0d2a27eca98837104d6224c520964b145226541d483b514b22b741e0832d0e261d4441282eeac9f227c444564b8d2a27ecb22c3af132954c6907921b08120fac52c469588fa11ac01480170496414cb2591cf03f25914907825304ae486c92195310d29591612580170052592c8e781f5043607e405490d920a659147dc819f15b22b543239484ac97414c125847d08d609743489242aa630ecc4ca532586e6592a449c89315c24c9456e874d04e209bc1b88391072e06fc52c8a29078e0cfc196871305de2224415893d127654c43bd86d315a959363938304ac970e04520932515b9592643880d91039591e07e816eab6f1c34adb56458052005c11c81f4ac871d441af43d987b20dbab20c3d90d9158fe22a9448a7874f0c963532581560e7c99248d991b2249aa8ec0432a3a26aca6a52cba596074ab1ec3e12a4d58ee29c8149145a02c2a42c03700b65214044563986861cac0f38308ac6f114caeb56358bd25122b19c63f289158b6b16814880c7018c0328870904f4c9c4135631868e0c1ab17c3470e42) (q (ReplayFast.packedGroup 6 0x1964368867aae431964367867aaa0f016ca83571f8a8a575ab8ec25f21955c6e55c8ef1289950b62f4942cae331ce439d8818921319643678908ae2f010ca79560f894a206c40b87490f72518c223960f08915c56a3194be816f09dc0bc80b6ae2704fc279852e93ff13ac4ff57118906174caac56a182fa5a0a9b2c77126c951dea3b817d2d41299e02185730996299a399c7330e6a1abab87c54b02d615e2a3fc2fb28fd066e241819a8af705a42bd570d89064b829e2c02127895c2e24a94e0ae130b941c354ff8b7e53fa70cc5511c315c1e0b68576ae0b086cb81c2e503e5561e0b69586ad6319643679300aceb010c2f7967481bb0374b58570187a20e5445545418aba1502b7fc39702115bf63b889c4adf711449c748cf80a2233ab7cc22d294556feadf9476adef2114b0b56f584ae5bce2f796f1889e2082b77c3f3035d5bb620e81b900655bae16e810ea9fb172ca7e46618cc214f444b56e9842a188ab73c54b02c95b9609296e3897a143a984d3092ba15b8609e90c2adbf04f4276852eadbb093c8f556db86820ca2b6cc25d23815b5e12791ca8d43125435056d584e233caabec03d257608b4abe56d389e60c0408756d189f605e448656cf8a725b362698560ad970be408656c984aa1de434156c7823223fab62c8011f355b0e39c852c911f21fc44756c18cb22902a66d4cd10615afe32c8491112d5af632c8491113156e647395b8a5cb134426692e4a96b00f409893f109a652d2b5dc3d70f8d5ae604380890256086cacc56af89ca5aba861c4ed21855ade45b92baad6b1d8c1b656b382fa14fc2cc56b181be0662b57c0e1272d3ace0bc81a11d65579eaf388e8a7a720c445c93d2ad5b0ec408656ab8372179a759ceb315295aa628293c68fef0fcc3d687f6ad4f196433f56a58cb23edab51c2f92b315a860d580d329bd5a7e2db8682ad3b000caef430383c20d0c1d78302a5c71edc97153f380924fcab4dc31d03315a6611d823306515a5e0b38162ad2b047c194535984aa4d62b49c6151b5d3b96afd8dae82430484772569182fa4c32b47c16d0ae9594e026823b2ca55a3601681f0a1870bec861568b85222a52226c4a70899241636f83f3120a4ef2b43c1af11da159ab42c877039f20cc0e7568387e617040d6566581be059c08553b18a6616fc26993b08af7152c2bd565385f207c2a70c17d0a7e1652431c0a70a7e218c3b04905857a241444154898f5a3622a3fc0df02ce5592a11c4d327b950862a58160a83314cc2df94e08d43029c35054138aa2508a9a1c3d508053b961ed815503313b061f982bc9d7716fcaee88ed26193ade75485750f361522754c5790aee13ac2a44ea18a96522274ec5c31d230fbc0d64e8f83de51fa746c01928253a2602c941926a539de0b282e301c650a2737c177284605ca735d2ff015d394e29c85629c330634557802102c9384e23384790d25113639e873f00ea11320c8c1912399382e29c85331f1d064612c9218826f594c9f8412980e2064428580dd026e04a26ffc73d089937ce2459420945b122c34684790ae521d62318e188d4314fc44b42db85f64e140f9812b0436023216cc131288e001c07542d3907e20cc41d88c3091e501c9c741cb846e0bd20a6c53f02fa052a040c2e305be058a009d6650026092c02180af108621dc0408ebb049609ac14f81ca8103033475b40138026020472941478086093c43a92e881033b9475d84852d06010c74485e901021e7475b8e7703a2051c30085fb015a20ec41f92d3117610a4265814d0f3a12141698df30a92256a0a6c4cb05b60b5c0a6853112b5051e0218e8d028e02b40be883f1d5222ec2e385450d4210a20e8c79d090a05ac2a5962481033a242f48081289211540e88a2d019637fa0e8c0cb1c25020674485e92d0602040219543107e22ec21484cb1d8a4d0c0e88e8f2d0e39aa0e8ce890bd239dc74e408185b20b54021841101463a44737954301be059ca829449108620fc43b88bb0852132c04081d12d0a3a82040c0590436020499b8e0a9d133b0474456258b9e15e2744ce8908aa032c7014e8f82ce39aa744ce8f2c4a3b9416d82d9008610440519543108620ec41f8841110e235440e88bb10da0164211842509963b149a184a10d1e1da43c98e890dc2170c1f981ad0ff605e432180c71d6709dc15d4e899d123accb44c0df02ce5a12b43c0df2d0b014417d8110ac4b589477254098aaa5022747ce8f145a3b12772d6831d6d39be73793431dc93a467488a2d1dc95a0e00980cd1ca55a062838702acff007401881f0828f0b6c16b80432b7e051a17ac2f503e5508e06f81648d531aa4a11567d8e560c12b3dc6eb0dee1832b3cc73f024a0ca2b3bc7932a4d59d62278424ace7185436a87ad1bd159c6391860caccb004c72955e985f607caad5c1a12b55579612f95e8a7ef01149fb495986622562a72c49729c94d3e053934eab8b125caf2554180de5502a7ac25d29e94f4602493d0942b028c50a55a78072599221ec4930879224e3878892aa7f1724ad3533384be02c266bc37119ad474612b91d0996b095c9994c97996a325a09dc04b02754b4618c92d0aa670d04a99552b86a254fa9fdc04927f54ff620893fc836b0b640da44bb882a12ea9d0c047274115f6249857ca8b31274ae253978a9a516282ad3970849) (ReplayFast.packedGroup 6 0x1a02179c33101d20bcabcdc4850d255e5e301952caf2b306460a87d7180d2e6e5cd9795177e0dd45e0579586fe0de45e44dd9af2a5e5c6bd87dd1bb15e6612c9200af2f1f6c3f98d8caf2b1fbc3f687d51afd5e4e02882fb03f1179e33285e68b4b16942d0847eaf23122c3c89528af1f367c624858b1b712b162548ac4addf170cb774123898a048c0724a7580b629d2bc6c075094e1122bc4c2670c194ba600492e885c30b8416e805103ed584605482e105c61064b0855238cc6122ca91577786320c34bbb978904ce091abc5c2251c015e2617082dd0c0607da74fceb9049e3a7a716ce2902f638b2bc3c88d12855e1613583b8af071f244084ebdaa0a094c75e57818d16183abbfc3eb13e92c3658681a317b55df696b9542ab270b7c17196e6a9cf0114ac94e2d82f20b7c1718e291c5a060c0b285511c81020618b831b05be0b8c0ae94e701015dee3f481acaef353ac41d577785c20b7430181f8aee70b3cb9b4e9385be0b8c0bc817b03063a4cbb98f04aa0b0c6418b830d063654129dbc2e105c610649db577589da5baabb9c55102c95dc65f2837b17915dae0b5976aadd7012c09e96eaaedf1c4c4a5576d81ae4f02bb5c54b01015da62998fccad2f037c1b29696aeab178c30f54a188aa512a82ad0552d620004a508902ae830924afd860b03e92a6e06f817291932a6c464467f8d9e19fa9ead3d5145125c60c680c68a0b11c42e2850512e14c2e985883ea9ef15440c694f6ae731da42b34a2d8ba21e442458a2d2a121a32514c06114514f160be87610a7e4f12b98c35702c95c8e22894faae370634a0956b981be5a5ab38c53926c92b86030849115c1596601d82272945592e3b897228117114c030822701164c5247ec8fd0ec155ce20b804f13d95386020957291fb538443288fcac2b132cb2c55dfabf6373aadcd1c304ba411a4a8c5f112a1564e17581d2a597010401f911e9d0b0bac96580ae9223243c48888b9118e109400093149d073a1474183289c5f38bc7168328aa0b38cc7188328a8b7107423284770d2659c434853c590c223dc2cc534d8bea592a985c8bb0851472e349868f0cca1832768c73f0a513ab60b6945a95372454357495184ba196436780b28f171e54b8745f38f16585217cc6f326990b662fa89aa8297325c6da8daf0c6e325209bc0cf2e820b644a8814b05f2512c09b42f98296010c057883b25aa512c17c973928be3fa4b8f973085f3010c057883f11761094419883b1186512c02d95690c5a15f474a8a1922b9052ea258a9b02960be47da435b95a23fa217cd44b008602bc41f88bb084a20cc41d88c325aa55c420880a300b65c6ca8295b906b6517c9168043015e20fc45d84250bd220ccab884cb00b65ae417c82dd289648ec76982da86b705cc756414b9536512c7da805101ce010c057883f117610942f985ed0bd220cc41d88c325aa55c4265944b0822028c02d95692d724c2c316857d2a0a485c0a591a728be46d42e793c48297156496992d52936564c0bd84590972052c26d835b11b63b4448d4a9b808602bc41f88bb27e620cc41d88c325aa55c4a258a9b1f453dae02d94469d5b2e841658e8997e218fc5c242db8aa25d24a5f818f28c50b6606782d9239609944a8944b00863ab405795711076132c96a92d305b63a24baa84832e72173caef42dba8963a247c042d9819e472c13289512896010c7b580af2ae220fc265883310aa22ec21285e905b60b648525767a9ce058abb2c3af021d04de89981372469536ea6d9608aec75c7cbb0c83b2a855ce603397319d2a3f6aaefd45f08ba3fa47c885452e713a2602180ad107e20cc41d88c325aa51242f4944b00b65214744862d0afa286402d915d28be52fc8b542378a8a288a118c23704620ca24a8c0cf23965d04a2589511f6908f60bd823d2bbd254602180ad107e20cc41d88c325aa51242f4841112a2092ca2580a300b6513474495052b7248b4a2f94bf24753ab6a25804308220beca2480ad12a217a441d883f099654e441996892e623e44a2a89811fb652fc7f44a9b89963ab4021805b289a517c09595b923ee2a6c8f5575f89da561a8e5d44b2e82033c8e5575d8906152cbadc4ed12d95d662fa91f2a3973ed4a25940d239559260379648aeaf58d434757559f024ff47f157538a6e158aba8c06f013e1d2c297574f893612cab8fc49d0b8e5c7aadcc0432ad20cec02d8493087a574ca6992d90e6e046410083cf0616517cadc5515a84e0384a8a574d84d21a3c3cc94269cd7010c735974b8eea2be2ba4c5c914455d1e6cf87e91ac1541e24b9506aa2b542ca8a574582f6577aba1c13d28fd5d06a2590d4aa97126429f81872a95164e3d68592ae7f060ca69573d80de4cda145c3d70d910a26144828aadd70b8cb75573b82ce4c42b27d64f06bd5ce60b58574ae6f0b7417081f0ae6b05e4a69428b85160ca2b99c5c90b612a6e2e48a9aa78b1424a5f852701fa4f12985c0df26155b6e16e96daae63099416d42d982620b62b82c5cb278d0b66046970505b15cbe4de80ac919f037c467572d87fe0b42b8bc455089e3f7a82ac6590bde1b3c82a41cb84ca072a8e6c25d239926ae9d189ab27413a6eb8b86829d333a6474d8328ae57125c44b5729917a215c079569fad3e210a230c46125fa1592b93c6f90f3d5c96391879eae47))) (q (ReplayFast.packedGroup 6 0x1c0a6d5c73b07ae5b6a6d3c3d30e7a0854b6d4cb18296325c6f286391971304e416819491f72fcc5c98639182522ae25286c908f2506c98c430591f622ac6d8863b1b5d0be62f4830505f105be0bb96e702dd32ae3e68caa995b2e045ca837d16f9324e18386ef01c9300e1a2962f2cfa0b3caaf4bff97fe300c6ee86471bbd300e31a86311bc12ffe6d58da70c5e36a2455c63d0c823792416d76702b905561088154860b190c31d89e285f3279c579863f15b504861a283d10242613c1824159b05a4afc6f08cb11bbd055610b964482430f4441683452b3e300c5ff81591156273c1b482f902aa009409085cb1022146c648c49d0b5d0b0610982c10f5232cc3158c948f5318b43228dae8583084c6578da90c723772109c213058218cc3258da68583084c64886311959084e313863f0c7a324a0aac213105a0d141e8836905f2100c6018bff2642055437583070202265416e86f304621d8c37b89cf0f52591410c846d0d921872109c34507a20da417c86eb060e0b7420186f304621d8c37b88ab0f5220b416082132732591420b8465304f1a4c30353118cee485a601d84f12a92ffec2883d117fe4c449904bff88de11d4c134b6f96de2dec5ff859118152dee2c5858918052dbe5b88b6f0b0e2deac28c34507a20c1cc27c6eb06d161365d38baf0abe2e8ac1ac4490a1d04861e887a9033a04842018073019200cc02881428f5306dc3d4564582025912105c20b306908fe1a78a1f013a08fac25d5d7105d258e4b1842eb09319ac23f58478aa2113caeb58458ee22be2c13c467304d610e02d8aacaaab029496a8897017214c4aaa584190a254c297cc45525f1541e0c19506b07f4b5ca2f583d80864fae9f5945eb077550c1699448a78f124cac8940f09f611e49e358398a9660aaa15c03d28562ae29a2d345258d60de0c194c2b00f0784c0347098e121d0ac1ac207006560ce10b8e8ea9bf16fc9ee81af0996537a97bc75d0f8107562699550839b02a425692f6800b075400281ccb06360c48eb822d1f3d60c611282271f7d19b630386eb0cd94c8e37593228bc317840de4d4b9a960dcc6be582f8dfa1bdc2ab4cb18c6632c2c15c419305560b6c16982f195e18a4659582f8c8618dc6ee582d8c9218bc31d8cacb057126c23f582988723f72c13d32106d2037c2aa9486b04b016c9e4c03d2791608e0bc98218aa2607ea09973b14914f3601b93cd0af9607636486c3042a1882a62c4972989606e568883b258d60664c097608d9b227c3664a238aa2288aa7dc45329f5605e2e39815893a12cac09c4a12ba92f0e58780e91785604622a94b4b01f134cb2d580d8b7e5542c05c0d72b7d4b8627592e085230a445575809a7a655a298dc72909f21bf498d435f8ea21decaba835eb00f0d0cb26477f8efe1b8c3c1580587aa06729f3c3e127cd5f063fe8a429bb71f746ed4d33870a0df46994cfd894212ca67dc46f08e21d9a61bc7d90fba32e2618cc2f19f630c42c88d04985f33f46178587186d33f62c4858b19f934de1ba838306fe34da98ed7c3263a5f046c4580386220c8c0298142b00304c4a2657e9809e01bc04f4f99845a08947cc4cd799ae5fa2be1c7ab2f855dde02a9776aedf0decbb75799849e5e6282ac44f20a9516e20b945aae271d1cb8956d380a25b4ab6cc2572db152be06f94ae85e71c6417946cd879a1b32965c0432595521e0559486952f029c54b54b3807252caa46c01929195ffe3ae847eae8f5d1c6d157fd88aa04dabfdc5d52ab15fe622a8a54afef113c09b56218b9e5882b14c223006e585c966883f001258a2a8dc9bd2a85022e01d808aa98b5314556883b2a355fd626593d8a81f019c3db84a90d921b0c13b8613281d5fce24b80a525aa225c005945eafe30fccbf7c6e11acd5fb632c84951cf95afe20996bea69f12640bd934f107602b400097eb80064f02bf4ccb5242d5f9e41d883f118622ec2be862708495f9621288ef0ac55f8e36189d526dd5f8628895a0afbf0fcc90d55578cb2555a515c6d7050228aabeec4710d195f6e3708ec0afb31754a9257d788a25092368c25d0da21964b7e44f1afae22da029c05309e1530e24c94c2a6ff11549bf57d791863c5abeac7710ef2486abe9d15d0dbe44eab6ec2572db95b5e12b96d6afa3424c83186d32129495692a92910dc2494292ac6dd0db64952be7d5d710755f3636786150cb2124435857cb87c21f0a8efc7231362183a8e8d1d123bd5f26127825723e55f1e2f789aaaf8b5f0498e8df1af8237c2be1d7c5263a5f04be157c58faa1f743e78d8a9be31fa46f857c18fde1f64be057c38faa1f346c357c18fca37babdfc7dd26395ef63ea87dd19cd5eee6728d0b0fa63432985c043261602babdcc25d04ae474a9edc04327b610a281bd2230be240dabdbc5ef0bea40fab06d60d01755ed6033949e89e313c49c157b38a9605a42ba53d9a7ba527c479800127b15a5e2aa9696a61f04c44fd45df809e4c3c21787290bbe1822bd8ce6f2a795ebeb3d868caf5b010c20880a30a724f5ab47c5c72d1d4f5e44b93d6af57005403c93e308615ea60c685b4af4f1e4ca9453b584ae02c442188410b6e4bf49da97a588be4d929dcc5cd2ab12af698793b915795e8e2289570af4324ec3bd579f84221794310579d82f6534a302c0b1108621042db92fd0c0a) (q (ReplayFast.packedGroup 6 0x12142064239868a026c04a93472c721484291851b195a1cb41d283a70aee0e8c1c783710472067c3e587b10e9a0f34180864b170d1d365fd8c071832305c5e7874d18011ec65d18ba7175e2e945ce8bb10e9b1d34964858718090f364298b8b172e2e045ca8b89079a1d4433b877f0b0e1ec2429c2af249a504432592610cee2fd2396c3d7100a102a11cc0952c720d149a381ef028610cc04d85210a46146c0658cad07460e941d3812b05ca08e424f84b308d21b246d386c28867126caa042398aee17a41f3823910a622b482d84330e5922b602393a109a65ca2429c57720224064c268b87055e2fec603855f182d1cb683c9001135e421a219c5e91092212c45c88c7274241e4800908707ef019c78b42398bd2010caa1883b107e210496a88bb10da10a40d781a902f22dec2d9823909a6440492f92a9135e4a4a11cd13f2146456c4d7916c82b3095c90341018ebe4bca04ac1010a4204040818ef301360e8c1a2809507ee050c0b1823902b107d6831877120bd058e0268162812f4b5442940958202040c77984cb012a1cb404d83a3068a04ac50f85150286147c04b81f51b5610cc82588ad227a459473d82572db60f542d98c3122c522b617281548867026c1d181010206287c77983450286025c0fa9353115a3a34b76851f0a2a132c39683a5071e04ac2198c132b422daa219cdab074a0b942d98433129605545b78e8122d65b6c9da83f922dd252e6d585b3074a2dbc82644338b6610cc5b7815520b910ce2d98b6f227d0406658894b01360bec1d283a7181e040409085232abd04064a5810101360bec2198bef0e5a40dc3968bef0136252c17d97b69b6310846e14cb197de02548254b7396e64a0a60fd33504a240c25b9c5f123c1252e1a28143012e287c04d83a312960fe45b987390e42307cb6d494b833e557a46cc8d9129530161e687b097df2fbc5b9809b05f63014607c09d059e090a602cbef2abd055601f815497df026c656809b181e0d140a182fb0a36148c04a872d07460e941d380d117de0f541eb83f90b6625546188c0497df02a407b87210e72026c1c783a7068a0b7420596db100a01cc67e846508ce11a45f74cad87fe067a60fc1f50611303e390873901360e8c1a2813d0612013404e81f52db60fe40cf4c05b09a2e9c5d78bb10fa24aaa5fccc6b0c7631b25f7cdb1037659125c3cb951716157c5c34bcbaf924214128903a974311f4b0249a188f611d4019498bab72488a4aad6d7266902562e7809482b35b6c39e8158812b026c1d283a7068a15dc081814301360e941d385771de60e8c026809502c708cc0fa409581360e941d385771de6013408183a30a2a1384290816308de11ec23a854b01ca02544c5416381360e941d385770206148427085151de60e8c1c7857912aa058c50f8e8c92ab11ac231804d01360e8c072895513174d4cb76844716d52556232846b012b013404a94368f63558c3d848ab8246039426085248e5b026c1d383a30d1d06e67a38227206505564ba944301e504866078bf90abe301204dc34502aa026c18e840281370554090872d068a0b746d58cb11bbe0c841ea8955183e591c04d87212c5e067c28d8307101e202c09e8bef048e06e4a63898b195a192c6f28baa8373091c3d48b8d0bc606e49cc8271090a1a323d4cb7704261ea45c8409b92aa307cb238155013622aa4c5cb8517962edc5d082a12401026e1a28241262e026c04a81e703b226244c58641134a2684019498b932e018c01949899312262c01948ab92aa591c60f8ddf064232c439683452abe1cacb3e8dab05ba079c47d89e90bba22aa938cde1302926364c689909bcb305c1be8bce981b48049c092168e171c2c3888c1a97db190c64c433d867a41aa5c6c621115722ac30f4b77971a2fb43258c0c93b318f43228b9092ab377c1ea815502421cb44aa846908f2058476580fd081229bc0bb495593b203f44aa872b0e422dce50f955e96d718840ac4a0f96d62ddc3208b7293b332c40908ddf07aa0584237815d00420d144ec83070e561c843768a0f1b560554364840910221464223862517ff0c145ff4de188c6119c2da4ddf868a05542014cb182aa0d141e9840299270f540cc4c1f868a03dc64949a798061f843e68c1883eb06dc0fa493f933625ec23e846b127e1a4c98889a698231ce439d881098133024938921698131dd43b992829807305c60d87d5183d2656bca89950fce1f3c605499598361fb460443fb84be488a180cbe917ea157c5f541558602148c5558c03068a0c04390830702021ce416e819f080206dc1fd8231059a07d4090851b0a462554405880501ee30442ee899502aa325e20b860698230b1c1668231265601cc6098bef179632b431c864b18212f2e5fa8bcb06fa2e82180c345059e0c04183872b2abd0c0664b82c7059a0b3c601872d01fa23ec18080f702020b7439e805311c207d40db979f0c1636ac4554c97859a0d1464b8307141e1cac3474c97859e03f4aaf8a4d132a052e658814b192e18d43268cb2932b300c2fd810101ee0b1c6ef8de1132a187a526ca4d1341378630d8663094a36ac3644ddf859a5d044f4831d2b3e2e3e24f97d891f72e3c47d4ddd8d26384ca884c1387aa304a5f7c5b316de485249fc93f134d2e3e5f786350c9a2e3a5f7cb850c6e2fba6d8c4c90ece) (ReplayFast.packedGroup 6 0x12149784b6b8b765d3a55ec0790c361122526d4252ab9211e02d9569108e4bba285c50b032928fe240952d0bba2af24d3c6cf29e9268e052972a878b0b541e292df132926861a689c8933f0f5c9b7499b87be5a524cac71307020bba4c8c4b701d21372372c6e30dca136a409c3e710265f1490d498d8e4258c21b3c15106cd0c2639083470611049e093957a92f703f41d28721292125de164961892c7046409a495d823212dc074850112ba04d24a5c3a126c51df63888a6d112220ac46f893b09b61b943be493fa5ee290c34948fb8216043c17d817291b31a643e586d50f5a290c6dc8de90c6a18e46f6874b197922ae1228ebe8f5309143d448a5af121a3243dc5e92615214e22895d2860b04c406b9472848b38c4122849d093621ec22a8304848b09142e48853114a549472148a5848a172443d8eb9019a5494bfe488b819a04da182c03d0e163ae418b831b05be0b8c1828f19019a0184b91819d1cc2505c73f94551d563a5c02892d102c90c16c1d8ec2848b21ec01e88531d720c5c18d80cd033a09147218e291c5a39042bb84552b8a31243248c4a848b3ae406697fd090a15dc22a94490e163ae418c830d0bd20c14aaf86f52802091243fcad1107521ee3858e0490a71c2c70294a11c611ec632c849911ad1ea603d8ebe8e17033c75c407b9d72033c03d4707a5aa526a2b6c56d030605f472f95931ca115b67308f2302f6564c74b442b893a4dda03dceb90e0e01ea0efc5cb147d01ee20b86fb0de20b7c240805300f601549c997772706077c2ea879f085627b43d8856d05961c2c49f442b86360c5c20b848100f601540ef85c9033a1bec9c997770de217543cf93830a3a132c02982df05c60164385816f08551c2e16f82dd04ca5dcc1dc442b86320c5c186831b05be0b743a682cf05960ee45cd8e571dde527c90a41df86320c6cba781df096501ee18d830d00a6050c24084170dfe0c6418b870105be0b8c12287b10e165d3c259862108de56c424e8527033a13a40b281710f5201ec21589ec8e1713d418c830d048a1ec4385805309021bfc37d86f1062e16ec2e785d50b9227243e2814b2abe188437a860909364e2c33185310d920b0c34987692b9a397c70a8e791e46016c98747b180a61204239801701565754259938302e21474526470b806e010470041df80f6077a383c0cd1d7113d62408319062e0c3418d80cd1c521c1cc0b84f51c8238ac0678df7033a54c47169593109238bc430853f277d1c1e71e8481019e03346fb8e2900b61c1c24d84b300a638ac09885c929563902383ce2d1c5237dc2408e3b29a62134436870700a638aa383c05b02624b6ca5585bb302a3902351c7ad278916a6be197c51b1d15de378830d2fb22722260c0372df10f262df890c84c300dc13080ae867b2ae4967814085070a0424c960c84c33bc4b7d41df88e627b20e2c3b518c903de033849305025832072c3f318bd026e116978a812b0f3c08b861081230d1404d83a707460254395809102860bec0298260819316a49b74091838a03dc04a809b07460e941c783a701920ffc1e481e7012203940ef833f12ee25ec157899a81cb079c17d87cb0e560dc40178475098203944c789a51352260c4bc870b067a157c46c41df81360f2404a81e701ee0e943838095079202440ef81ef0066026c06483f9068a0e9c1c783a5012a03dc0e283ff07920bec0f781df03ce1cac16e88ab01c61a8c37b828301960a5cbfd881108ce1edc2bb46a39156038c1fc87030aaa058406586a3033a33eca2c85af0c0e14549c1474d8e9a2e4c5f9864b18291d363a68b850c8e2e423a6c64d0c922fc2351c0e30e0615543da8577833a0582150d20304ae411a141c72b05ba535c15040c9868a026c1e482fb0506145404a81ef03be214c0e280f70e560e941d38091019226842608e8f074a2932260c41b082e11942bc84f881cb264c4c88e8e81930e3c1d188ad03de077c17d872b074a0e9c16e84c101ca15dc20580c90d4605840ce94c10e0e0a842ee87030e9a1ef4ba0474d99f616ba383c73d11f51a8e260854b0aa215540ab84f926de17f45b789951e7515de19083d52842058427c85550bf90a0e1a2809b07920bec0e280f7012a1cac1d2838f074e0b7404885250e7e1a8c1ea83d70aee0a0c09184c52a7a05842aa95b129ae60d2141c1ef03be1cac16e82828aef15dc4c6888b24710a0e7478ba113420a0a351c0cf08150f2604a8345027a4d1a150c2dd2db601ac10c42838ece2c020e2c095038a079c60742638aa25ae2130c40d090a472a0e2c0f701360e943a6809b074a07145bf8bb701360e9407b864d177507163d885d50a3e03dc04d83a5071e0e9c1a281c508160f5c1308c151722269c150920e84c30a9490789a718061f3c60e41c586e20a7c4a581c518362e543268bf4838b19dc3838bfd1346267c5e88b930e161d441e4933103fe2294453887f10f624ec141826104c61e04351869d038a15749eb47078fc219245c093312aea1c1a4a5cc15172219345f847b181ee026c1d183a516fa1ec45d548ad87a60b1c2054853812a04f4b1c47078ea219dc3bd870b0e0e2ff23d8c64917591d366d388fa879b258c3064301a096481c12791c684730f5c3e240f78136025411c810301ee146c1d382fb0e561ce41d182dd00a60c046ee840c8603))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc2918da507a60f541e88d23189a35540ff85210a360dac6ca8d9911621cdcaf341fd83fa0b9e08f89a083fb070c1a681fd013a0b3c4e9840283fb202c6df82e70e261f2c6dc85231b4a146c2908d991b2a12dc2af84db11be24e43c1976f0cee07f46aa41c38a42047c0e1823f901626820e1c0e7069a36fc0e1832f1932027416795b283872fdc073830b05d606fc1a2823f19320e4c0e183a919ed0e4e4469200868b0b3c1668c99038633da185cdb90a4636943f38d950abe1c641a282ef105624ec1cc976f1aaa19dc1e88393061633da1ccc77f2aee0bba1b3c82b11d10d161b8838506f633dc6aa83d106170b3457e42e786e20e141bd8cf71aaa0b241e88afc83fb0e4467b411f8e42351438f8d950e3636fc3a28747023e0b9c6b681fd06e20dec6aa83d1080d0b9e3908d45023e2d4c198871f1b2a03a416a871d1b5a1c6c6df81a1070254bc444889110564cb446f83990a2e36942af87eb0ef9047e2918da5023e313417381a51ad90b9e38f8d950e42351408f8c4d0e3636fc3a285231b4a157c28d8d990e0a0dacac68bf71162238c450832b11ce16242d9873705aa1c746d683671a460f3c1738893061633dc0ff897719310b9e17384df2429047e3a287470e3a36b43908d450e3e365438d8dbf068a047c6b683d5081613641978e2e89b3224c67b8b8517ed047e38f8d95068a047c38d8dbf0e42351438e8dad065a0e044ca892f038e039c50f8c98868b047c28d8d99096e1c6c6df85231b4a157c3a3871d1b5a1c14378873911122244415889f11be24ec26c8bf7068a15bc6918215133636cc3168c98868b1d143908d450e3636fc1ea83db1ada35541a2976e8adf1d1438e8dad0e42351438d8dbf0ade35b41c083450bde1dfa2b7d5a306e2137e1c98e5083fb0d9c69187211a8a0b5438e8dad1b7e1c445a980e9066229b4444889110564cb446f893b03fa0e6428b8da50abe137c37285ef0f010e665a9871109962a345488d990a4e1cdc25b811911fe1404ad285bb0bb6123c299941f0b3107f699687211a8a0cc416a86ed1c52068c6d98da50a2e366439b891f012a10dc0fe862086d7045c08d8b530a3636621b3c3d3069a268438e836719320b1420543679b5a18fc6dc434586a6148c5388da50fd636fa14ccdbd06ce35145fb8299068a0e746aa83b51b7e35b43f283c12b6e20944924345853235b41a28dbc86cf2fdc14c8d6d1b7a0ebc1a2cdb9102618ec1a287231b590d16324863b0c5e32646d68db303ca1a2c9b3429997ee36f46b68103053236fc1b8856f068a3b2c6a283731aaa1d6c1b38dad0c7636e21b3c68b27190d166de8d6d053236fc5a983451aaa0dcc6a28e5706d50a661b8838106ee2fdc6a28d5505322d4c1a2c37103420c0e1b38c4c85330d1407e94c7126e2fb46d641039b7a0a646a28709068a040c67b839906e2531c6d68bf701fa0c0c5f64399820633dc14c8d450e120d146de83991cae0ec44538c988733040c67b8dbd053235146b68da50fe2205490d83af17ed040e3848dbd053235140818925113e35b46d287f1124e22d46df881524362fdc1cc8d5507824cba493c3831b7e22d67658bf68e1336943848d6c820735b46d281030e13069c5a941039b4a040c1b5cc990c9236e2081cd6d06721fc48358d95020658e43848dac853336f46d28d6d0fe256dc6b68da517ee24ac14c8dbd034e2d4c1b587f10672249c71d81a507ea22d46918c4d077e355408f8e80924f36f419c870d06d6249c1958a6d01ce069c5a9829f2b6a32641598db89d030544061819486d70dc41c0837317ee36fc6aa836b034a31324a5c15107b6252a72bc3b1300d39469988d54926f0784af948a7a98e190c6d6488d869a100c6dc83d30552348a1ffc3ff0f960dc44058db91b7e1c4c7288cf70cee229c6918bf7072635543a8877b126e223417781bf038654ac64c4e5187522fda453c71306e219dc5fb83931aaa4cc43a888a72f4138ee1e183f49c5f0b3c64c4e2d8e3e2682281c7370616239c28145438a86031a714c735040a025210ac73d042a0ca204bd79d012e518270ac6c3042a1b22700c4890c061a426cecd9f191e18cc6ce4de587e60aea6efd79f0c4210740194dddac36166227bc1692eb9139e27384f726bd370e241975a9b57059c8d34da78f22122c1338a2d0d26384c300942909c253e267dc455089e3d44aff907a99630facb0f4cad893a126c93c4c1fa4060a049124955983e25548274c0d981a335c12a9042983f255460f4c4b809e4e0a537c48314dd30c632c922e983b1cfcb61499b8412266a60dc22518d5304e135868e981f010cae84c059ba2374c3f28d789807185cafe4c01889e55c243dc4cb10f52ff6112934c919318544648a2897f73aa475b84e10be52fd6228813697df1cfc39e844497a34e749bf4bcfaba24b5c9774bb7849e58a25d8c313061e06725d7c6850d1211fa5d6c3b919a248025d3d76502152e965ce8692974709acbc94ba1889e50ba5cec7890f322c025cdc6930d221da42f497e497271a34125942c8bb71c3c3a785db0dcd2e2656488992a26158a4d1c53313452b762658adc934f19644d3490b84ae0504481890b25aa211497780012ba12e1e2cc82770f561b225c2c3a9080d2e0624e854d08fd2dee26195ec949b010c52646b5892e0a043d686b496df) (ReplayFast.packedGroup 6 0x1a2cba787230bd257ec0a5823f05d23f34942927719fa10ac514861508a643b494088cb1b663674428858b14e90ba61748cfd096610ac24683931ece3f5c7f2844f29b50e4e22a8d9d079e135c21385db116e13e425e92d511860e4c94990f7078e29d21c9ca292a8a440c954858914e90ba68a78f7d09665d3c24f8455084a45649ea916684e70404028804d0c061a2413982e90a660e4c80a8f7909665d3c1c2849f014612348a691550826114c5148615118a36bc6d9869b11310e4e13982e9022604040f78051009a07a401a8603037e1a2434587230bd233f4259974f070a127c0a5823f0726113c22a8f7a872710946ce83cf116e134496a88c30bb613e425e83c707263dec7ac96091f050e4e53a8392878f16242c58d988727427c51490a685d3014402680350c061a242f482e909665d3c215849f22b63dfc8b6844f06cf4f5421242e988564542139c11300a2013400e80170c061a14344872309aa13e425f847f04e60ba41b38cfd0856127c65690711f9e43bc945861527990d9e2f493a1116e230c67e974f0856127c9fe907b211a582480142e984e61a240f483850b7e3672139c0170d0a007434480510e46180c08984d509f212fc23f84b5097a04040f781e9037e1a2c2f4838502960e4c3bf8521085608fc1b386e309b2192c318843d18f6320c65b8c9f05d21fcc15883c70b0e09cc1fa44d989b218e46c181a716b5136665e8cb3194210e42c38cad288a33ea1b3c6770d7a10f465e8cb3190a31f4650832d0872161c177836709f91356089810103de01440f481bf0d121a2c391838502961b941c9870909aa1dfc26c87048eff1dfc6e7863919491dfe325863119451c26384864b0c62326a384cdc50c723272382c6770d7a1c1464e46778c9618c421e8c7b190632dc19687f3056219da382c6bd172231f40748b2706a629c43c981768d7b18e46f48d4d0d7a360a372cd9d0bb6135426c83cf879e350c6798c951b72359c35ec32f055a1f7c35e43cf879e18cc6788d411b663594157832f0dc90f3e6308c7918fe0f3c64c832d0dcb1fcc35ec37f0cef0f1c45782ee8bb7364464686331b25152600a80190a0e1324237844689b3136411f84df82ee1d3226cc793075a26843a644b78e7a007400b85fb0d0a1a243a9847f2a761534af643a5874a111a1ffc54f2bd9044e34485cf03d2044c0a583858966126c24f95fa86d70dac1ff8d050faa340a089c5cf30261e1c3c8810103de014402681e9003a00d400b80190bf6180c34286890d161c8c2f4873914e20c3418883530a9257b44ff852708fe4e5c28386210f2229c418889a10f3a127c0898393070a486c90a84df11b2113c93a4385887a192c31c8d4d06fe0e1221ec43d0c6232141bf8c7c887b320c1bf8c7a87270e4c635863118d10e4e32586391a0d044e3c889a114e20c4424f83530a4e13ec1c98113093e123406882d109b232b42e0927e82271e4453883530a4e13ec4d09449022609dc16880d0822712dc08988d90daa5a4c83d4113a01242047ab8113087916ce5e18be88adf1ce40a544dfa436485446c926e89bb486c129920e89b309dc26c88c5119622e4428842509ba2c147e78fd52ce63f4a26ed0ef21ea59cc87944d9a8625514ac88f6c896f407c7aa907f200e5644465883930010ffe3ed87ed1a1d0dae6848d0d0fae34020bac04d048a0ffc702410183d217ec08081750ffe20043fe84b706d64fa225bc1750ffe1a24aac417582021d5439d81e90bf61a1434487230f8a0c5c0ba95ec8203007400b86850d12169408084a92a490406342868903d217ec391810102961ff4538830f1f35040639d801d002e1bd43a9810108fd05d63aa81752f82290c3e4836b86d6052a0bac051003a005c26c84b70f261e443fe814b0d7a11fc2a981750e9912de3aa84b7063a0c3c3108a710295136e18e862113a9136600b8015094a111c261938a896f549c00e80170e761f0c080952087ff01f414f8701061a0c64123973700a20ffc7158e37045a12dc75e945d0f2613e471e8e4709a61b8464e44b79c6e38ac3808c6b0dae1b847228e472f2213e471e84d318c50ffe75f942b1d7a39b4a2e94451d8d0f3e64a8c61056231fa1d2c73f0eb22dea1ccc10f174e58ba1c9cd9b13d236721c2cd8113d2360a1bec60d04ce181a1b5c31d0f72187a1a2c063068a18f431d8a84868b29fc3208af085071b4c12b828305020004984430bb07e25d2181c57127950b9e38e86068387154425597a8823f12dc4b1885b09b9041e08f89a103862d4c5fb8107074a351419883fe820f203c6d281c316a6068c62683d51b72202c6df8107069a100c1668cf70cee485c43a9524820f0dc41a682e7101636fc0838d4506f60e146aa8cf707a20b34201410785ce36e44058dbf06e20d34b17810708060f446aa837d0605041e1678c99058e348c1b8962f131a0b746dc811f0e722a4c54782770c7e18cc6d68db30bba2fdc08380f930662e32181ccf703da07846d6863f193107f61d28a308387070c6a2897b17ed070e2918da5038607f464c832f0616202c1ff8dbf0e261f2c197851b0a4236646ca84b70abe136c3be88db06f62fdc9968d5511620c0a185c30b03fa326419781c30a4636941a68521080e146c6ca83711b321c64536889111be56945fb855f075a36fa185c1fd1932)) (q (ReplayFast.packedGroup 6 0x1064840846509960e5c7ab80cb095e402226fc5bb096512be033949f0856423a1cbc4cb096a057c20c9081007a114421188c1107212bc817839702be02e423a801d005e04ac09890212d72059cb7f44af82be10648408097211212d401e84cb08a2108c4608839117a4bf442b88b711864b4c7248e4708ee11d429c867727ba15842b29021211e1da42798b01072e068c9d283570ece1ef426f43978832057c8408061096a1144ac5409782be106484084b5089e11d405c841d0836057c7248e470be60e5c23285cf0ae6132c25a816d2042011c0b5902f0752106484084af1eae032c8048a731496069c04b44af808e04c49949460872f02e420e841b02be392472385f308ea1194b12415f8f02057a0ffc475003a00bcb5c8167072e04420afc753017207fc257822f049612d4ac4884125fa119420e8e271c463fb40af93dd1fce05ac2e78bfa82bf02e40ff84af045e1d4c7f68e231c4e057c0bc824b096a5624420886d003a00bc265877f1fce134c2df8f850e0a06aa3bfc465083a106c2f9965c8ea702e40ff84af045e162412584b52b1220fc45d88330086007401784512e4656b4ab884250256132c5d382d322dd1c160958ba6895f12bc25a824b099630042c444af8b1207fc12584b52b1220fc4198705095e1d4c23a846512da02e423a84650efd1e0606581fe8eff0ed44ad47538b1207fc25a91692e46032c7f344af8ab205c44c784d3019603342578f848e0b007401780b9174e12d412595890b12010c41f8833025656b409e8fb88cef5b3ca3081a32a9108be0c6815e83ff162412584b52b1220fc45d80b903fe08bc13593fb218d08be0ff824b096a562441f88bb2cea442a0ffc24b096a562441d92d5008602e4a2a94d302f2462c0afc47502bd02e60ff80b9045e107420c861d0596177e20e84170e0a277431f864915a6177c57541ffa0a602e42c4824b08ca105c23680cd019e12cc33b85890172414c16180cd08ee11b4363841d08320bc43108311063a101c067829f089e274452581ff14111c26033983c8cef3f5487a867700c220ec96a85c928be4a32382c41d082e18bc319862713ce177c4ed46e58c5e1b8e31989e68d7b11dc23686c715d60afc34dc64913b91a5e20383110c41177e38e837c817308bc2c4921b049611dc20e841708da106490784090bbe41dc1f580b91eae00f436b822d26aa42544e6883705e2221c9c386c68173032c804846508da12cc2dd842b0172423a2efc409241e162490d824b08ca11b41f585df0196292c259844f0b76483c90d841721ea02e42e4928c8bbf1024907921b07d6261c23a8465082e0074236802f01a2292c25985bb0cee210c42085df115221b497e930d035e05e4041981308563f9c0bb8e6f1fda0d5cb8494de8cef2ae4ac48fd48bbf0fac012846d10862104443886d056a520498645879de24e3a117c5890496161c90780cd2b3a0b2c16180cf14c2278c50885df03fe3d5c2288a8283ff16241259589107e22ec41d92d503fe0f0c19a920f0cee38947108f6f092605fc308887927f608ba33bc24b2b1220fc45d8451026e13f49fd8267218d177e20b907721ea3f5455c883b25aa534ca9881a5251a172456145db8c9658ca2d9d48f149d167e56b89db0c922b6a1b9c37313ea0de450d437386ea0dcc4f84589883248c22c3c29f243610241f58a608adf0abc4fa44d588ee11b426a44fda90a4f34316944889bf28a484a44d988ee11941348ba489ab55b479e44b7845a211a25ac417244d12be9b8920e887b1c8c3034113801e002496992d502250fd625580a90a9e61220f5c22708aa60220edc1db03d600ca1d2c31315110e4ebb8837307022f4a0b2c4690bbd057e017815f073a0592174c663093e1b2205cc48f00ce060c05c8273a8ca4c320f7c48504ce1a4a0bad61d0d2d044e0bd962c8203044c02881e9003a005c00a85fb0d0a1a24139810102ea07bc186831914e2052c3a989e908fe167c22341ef83de1e240f4827302020ba400c95ed096e052c28e939683df07a4028811304e604040ba801d002e1a2439187a3093a54ea080c1e904e6044c028810102eb1e4c40484de820305d40268603020207bc7a58e3708a60e9483641ef809a11542278df7074a3d32080c175020201342fd868503de11542278e05074a3f6439183cf0c3a3f7c46c8fdc83df05d4080804d0bf6180c342872307260f3c30e81ef08a63f547e788d91fa507be0f79278872709cc2dd8113006a005c30186850d121da41d2982b1dfe14c4ae641ef8e460f3c30e927f11b249f20bac6030d0a1a2c39185e9072610f40f781751c6d07be344801d002e09cc257953b0d0a11fc0f482e9022604040f780510bf60e94af683cf0c3a154c0b883f4887b0404028804d006a180c34285e9202a3cfc7158425074a22dc80b83cf118628a480f439384e616ec08980350c061da4b1a843d1e0a0e4c77f443d83d20ba413985bb022604040f78051003a00d400b85fb0c061a143448769074a0f3c30e814b0a3a148c257847f2a7614c4af695cd0aa6453c0b885b287eb052c28e85231786176a1e7c49f078f38544f486c2874b005c00a86850d1260ac24d83a4872714ccae642e98e7a15ba139c1010d0a09cc1748385893e1b0a174c689070909ce1398113020207bc028804d03d200d430181bf0d12) (q (ReplayFast.packedGroup 6 0x2bda17cc2f90b3d205620e841700620074206860705fa07c2371c40b115a0f5435e86e314211ee63dc81ff082e25f41508417059e26744bc86330c7e19244cc8997134a202e38e88e08f7307fc20b82cd24aa2672150c2a124451d1e39284f88dcb29a404b8419045e29842dc87e714ba295c21c851714a50d9e1b38a8a8dc7031c2efcc1f219912be1f783f3248d1016207840513d5103e4f1834914c110163f089e686eb102c532428d863a0c4420541ff83fe0a3404b8477083a105c23684190dc6101437086d51dbe494c207837506220d343a3862116021b0c52e87550fd22bb2207c417051a025c20286e11dbe1b8c0ff841d0832177c117840f173a1ee434d82f105f212bc52d469b95d618ec56945df851a105c04b84050dc21b5492986bd03fe107420c85df06220d24310869b15d51af623b841d08da106426d45df851a102a202c1ff051a107420c8ae705e21884188831d06ea0be4257840b14c107fe35e8825102a025c37186bd104a1b94309828d08ee105c236880b0dc218bc76f85df14ca2b6c4ea86c70692101410481ff03ca0902405c6bd104a2bcc31a8a828dc711dc236956d0dc51b96372880b15e520961ba8825069a298431989cc8d7b025c41a8739033e0afc1ba88250e8e1af4423885b0c661fa44ed868b13d5216e4f186391505211e313862d13c520d625788158c52189c57944af87ce0a3404b8815095d20961a88374895f105c20d8af3045e2b6c370840f0d163b7c77084ae902b0f9c04b841b0e821fbc3f887d9045e2b5c5618afb0d161cec3aa945b2bda0c5c2e487c490271cec3aa8b008f0f0cb44ca478381d2447a2efc4170832494c30a924a859341b430a9074858b1c74306428d853e0a343d48419083a187423b8465058a1a4434682c90bbe2b5c314862d15e6277c4f145df8c4e177c31789df15b50b2623b8465053e0a343d482c50d221a3420e84190c3a2b9c56985df0c76277c57542c588ee119404b828d05921a4c37187830f720b12371c419083a187420b8efb0f0e3c32162c097051a0b24a2d82c502eb00c400e817486fb58740f842c5812e0a3420c841d0c3a204c2078815058a18bc58142c5882e1f5437182c506fa284a40acaeb0faa2bba371c7d50dc5204e04b828d0832107430e841715e62b9c57d87d914c20df450882c510150df635592248593106420e861d082e0df4345871d045e0b242ef8af315ce202e31b89e2851b0a3423684772ada119420e84170832067c15f837506220d443a3862116021af4361875511491af6232841d082e106cb3f860d284d0dd623b846514e2272438e868c857f0c3437889c8851b11b423b956d0f06119420b86bd0c261b1c14686c3139e202c319862f0c4e2b6c4f38a47057e25aca948a0306ea2992405c46d0d7a184c3c184770d86273c14686c72ada119420b8af3148a18a431b8ad713c60afc4b59529140229841bac7b906ea3bb235ec41d08321af45798ae705e2278c3268a828d7b1e0c14f87a908da11dcab6841d08321af4178862105f2385440989e70c96202a35ec46d08ee55b423286c30d7a54a43dc92f09027025c3f0864913b61ee44f5480b950e19244e847b988ee119420e802b08da4dec3aa8a508f07025c23b841708da1e0c3dc956d1e191ee620b84191df61cf43c3c6150daa2b9a3c1c29f0f5213623c0c755081d1dfe0bc9450845f08bc57b8af30fca29823a9c705158e2b2c3f08ac28e0b1c1457b87ed15fd1c163f387e315e516265398a8b0fce2a0a26ac755081e2bec3ec8af2881f103c3ee87ef160512d625a87dd0fd22c1a25acafb0fa62bda207ca6b0faa29921b3c08312dd08be1178a690fc22992117c7ef0fd22bfa04bc417012e489a0afc63313f9025e0af822f1eae00f420790931c92391c20c97170b12025c23b8465083611b4348869328b617a4af68755078e0d9c84a44afa8b61d54af6422f82be12bc907804308325c5c2c4809708ee119411786910d2617a421288c1108a20e4ac4935509ba389c7118b9c845f057c257920f081e16247f8822d045e0982257c41902be5c5c4458589053e09142578061008610640af9717012e11dc232841b0d221a4ca2d85e9084a22dc461931509aa57b43aa83cf248912be0af8fb8881f057c20c9053096a5c5ca254397830651420afc4192462033c829815f012e12d41cb8ed91dba07fa1cbc09720a6483c117844f13ed08be12b924283ff11dc2328ba482bf1374907809724361024bbf40b9869222b204bc3970172007401781ff012e2e9c09584ae812f057c04b90890b7e423c25a8419210202e41b8840f2042134c4a4898f076a0ebc1d4839d02e22a945108a4f147a0514117855b0e2606941e0900929a60d7c2498849113222e433893a0895f057c04b908903fe0e5c25a8419210202e400e802f174e04f47ab803d08a256b441888b90846157c018801d004a00bc4c483b5151507fe1cb84b502be025c8448419210212bc0ff908f0b92258454c84d3204204f47ab845114e507fe257839702be025c8448419210212d405c87052012032c7ab803d08a256b4a5e8835204221b40ff902f02fa06aa382c15f012e422420c908100ce52aa257c397096a057c04b90890832420405c801d005e04ac5d3902109a604c454c8f570196172480497b5211d0e5e0af80972112) (ReplayFast.packedGroup 6 0x2b5a1e0c69b0c4e18bc56d433386662874adb435d8ea20f041bb835c83ff07fc0188a68840300c41008b06858b11dc232841d082e0b1438e81e5304d151e37587c2858b107420b82c4880f151c2034405808a10120bac5bb02e91e0601e95ac8ecf106c5c0456d82f215b2396c2692c551c16198894e8dcb1214ba74383870634ca371c7dd1be10e3e2a2838e8d9b010c21246bd894a300a330c49b089117161a6872c846f171411b460f893e549211fc71b047d16262528abc8a830f5cb6240318ed200c2282d7192c1d1366249940e89ab1c442a0447587ce5efa207c44f2fcd101e37c8504880b096474243d1807e5bf2169c45305a50e3e241968e865f00e4b3142cf892a1982117c4132d7907f623c8e76839309349fb41c7806207fc53482c7012e00c4565870515ee11dc23684190d8e16e456f81070c7e27aa083c41d08320bc2018c031039208040ff8097020e0f5c0e38a8715e607f420583490c9610120fec031038e07240fe82cf13cd07f601881c715e6192c54341c7812e1f8454181c70c9a278a0e3c1c9012e1f8454182cf012e1f840e482010062041c1eb81ff08161934207410796061f8457d4031806214740e4820102be10640e3822f020e1a5c5548a372c3a16e428b852313de2bbc55d8973065e0f420e3c1c9006226843758a348063072471680970b1207241a68201071e1cb439c83d7080e057c14f824509b200c423a860f04ca5874af881c70e3a07f435e899c88eb057c04b839b0fce135454c41c983fe025c0e48a570fce29820e4c1c903fe11d450d8a4b03fe145c529851d149e057c2108a5b2c3a1b944e68523065e255c041895c88eb067c0e4438f95f61f9c567433583ca1032100c0970f56080437187d50f9e2bfa100c7ab012e080419a851d071e08bc23a8a33096b057c20c85170a462adc545896f08420cc456f961d0b7227ac1e88aec845f147416e822e88eb025c3e783350a3a0e3c0af8419145e145c2918ab3150625a41cd83312c3a16e44f18ae707a3020c21c895c871f2a943e78a9e866b0cd43e787d115850cd657b87db159508be39c847708ea007401785230e422c043b383d1071e54cc085898c840307fc04b8a690f9e29820ffc22f03fe1064100961d0b7227ac576863315ed08060ff8a8b15be057c2108aa50e3e1d2c42341ff812e07fc117851d0402025c3f4815f07362a0a100c0970fd2107420d84192c3a1c742dc8523096a2a7c4f1896915ce145c99e8711066a1cd41008ab3148a046416b83c106ee1844444894f033e28ba34bca9315c61084554439d873a273a117c09707ce08ba33ac3e31dad13562108abe87372b5c2108a9e82eb05d453587db14c10df60ba8a5686cf1c6c173c2bf102507fe0ff8af70fe62b2a0ffc7e90fd62b0a0fcc7270eb60e6c3d041c9845e025a0bac1750fe61f7456741c7806200741be81f882eb2bec3ef8ac282bf057c23695d482bf1b340af81ff012e00c400e81c702ea29a43d283b3076a07240f881f90e4658743cf878114c107260af817514d207fc3d283b513ea0ecc50d841723be072452d417582be07fc04b841702ea103452d8b730ee2488a0bac175012e1da41734175812e07fc20b8c09033e057c53081ff082e00c400e925504ca05d40fc41c7838e025c0ff841724461dc490f41c78d9a057c0ff8097006200740e383670f4a0ecc1da867503f21c8c26a879e8ceb07fc3d283b5012e105c4c58a030fde28021b3c1c7012e0b9e0af822e838f1b3433a869705ce071c1d7962e838f0b9c0e381ff0c1e2b7c20e841905e22a2c3158aec838f28cc0ff860f15be1c5c20b89eb038e47841b380970a46170c5654367882e106c4b787830a261c7c27c8ab701ce04641b389588f0725bc20b801d005e2a941cc87828c1f107420b860e85cf07fc20e841705ce06fc56f819f14661c5c3dc8acb0a3a2a94291896f05e6224446f851713222ada3dcc0970fe62bda34bc031003a1a5c0ba819f03f11a5e33a8a0503fe1a5a307c71d0c1d1a5e20b898a8ceb1b340ff80970f4a1c6c40a86750fba2b5c3ee83b3145e1f741d983b50062007438d881503f228040e4c4170392470a33ac6cd03fe1e941d983b50062007438d881503f21e7c3aa8417140e28dc3dc8ae30cea1a5a40ac41d192d1ee638d81ff0f3e1d5457d46cd82be07fc04b89870f7220544d286cd0fd61f7c4d489ad104b1c6c3aa879e8d9b20544d286cd033e25fa366c993102a26943dc815f130e07fc20b801d083600bc172832d104a2534084883513521e9438d837109f21e7ca9a898f0eb626b438c894f13061b34444483585ca20544d287b902be261c0ff8097083a105c20d87690fa630244d683bb24464cf43b8871f229e03a44c74825902a148c4d2481582be261c04b87ef13391ee60af8987012e173c4c987f313391b8e5798afb0f9a2bda35ec7e713250a2e1e9828a8d2f07248f2459f803a00bc084851f0221057e2cf959d0dc6167c0ff841d082e10643dc82c7104a20544e386970c3a057a34bc477083a11b420c86bd0d2e1b1a412c4171402205682383fb87f648423dcc59f08111b8e4eb859f83fe025c20b802508da1ee41d483ad104a49542cf83490dc5167e0ff8097102a167c41a484793d62a2c3228ade906b105c9114825882e0b3c40a92230b3f1b6c5008ad70cf2)))) (q (q (ReplayFast.packedGroup 6 0x2666245854b0399265e2e08e9083934bd40e4459f862e167a4cac46f133e1b2243dc48b0d1a21ec2b9476b8b861dac2b149938c5a11024c8c5e927d9263e26784d711e91ca6335872893170fcc2e181ac931300fc9f54987889e4ff24c1c3f30b8635e24bfc5bf0b3125ee135897a92fb0fcc15c9481035925ee17d938492f31be437584f892d325a44214973acf625ca4bbc0b501a125cec1785570dde18324acc959044a3d0a4b8c24105cd1116222868c92df037c0b3811092db02ac06f803292d702aca54847e92d3221cbed4963891e13ec494908a92c3089c8ed44778dc211da4aecf99240121e6028810f153621e24adc75b0579256611681b892af00f452c8424929f0c744f489d4929b095c7d449499f52094c7d54939a7f225d249bc4e3085d24be15080b09257094c90847f984a6486231bc6370ff108ae11583f10579249e00c959690b7199c42d47f58cca5aaa314c7710fea18a4bd2867a842308446ef491fa0024e6c7fe48ff8f564b72473d05b2736415a46fc24b1711236e2f486cc91b30f8c14848bda31a44e47dd8ee9249922d69d586c680070bac001459389f6164a453d2fd114d22c64d981a8915f037c08748a7ae721a321afc3cb02fa0d7a452c663124108fe116823e914320bc3c048938cd22fea446c22d1119224698c847e911b08947b9488b8a6211fa43cd6cb29c519ae254866a90b7153c23f4847895625c241ac26b2bd119ae2a7866b08fd1e36347878d284d20568128ac12021204e204875b1ac1203e3c88c11145918d633286348eb71d6c90783ef240120262a284ab08fd201ea8485728f2f1e5c970400f801e539a402d5dd2401200606f94af0b711ffe254956f15691ee609895068f430064a74478387e635e23adc3eb2fbd1d4e1548cc68e5312a4ab692f308fd029e05394f08733012c09e80e107311c36132972c8d7718742ab41db8d92030c6f0401d803a076a1fac01d07e91a6e00e8bae824f0074093420b803a082a34bc01d2c89073600e81cc8c93007497645a5803a169231cc01d2a4518d600e8df28c67007435d4631803a27b230ec01d2a7516e600e948688ff007423f40f5803a03d20f1c01d03c500ce00e80328b67008cb29446d8be20894236456f8eca0db22a3c04917f907ae01d81ea896b522c2a1447787da0af2236c683000a0e0415e44658d7e4f9a222c3b12c99107610689e888334e6c8774417882e309461c82a91889105e20b8c23055630aa20bc2a7056630f21e0cb0d034a0684588439b8156155499c43738e524d5a079d6492bfe54b4625966b0a2a5fa2077c539128d000e079800301dd0d9e03384932782000ca2a42178686079cb3e4211803a084410b803286670c742c487c885f3052c960955e85e300749b797ff0f890b9eaaf89e902950b162ea8dca853b06642a1423f844a3e92100c4812ff507fe9f7979c838f0164a28415f8b564dba083c49b0902111cbd58444806308b411391d880571b749b6401d803a00c40af401d803a00ac0ff80318baa0d9a015c367006214740154097875205da018c10707ae007404b880700622a940e38a332a6626a20e3c8070062007425a802a812f041c04b8805005505d636e86cf24c5025e1eb801d012e1d4c2e289a1038e151a083c01d04020d9c407802a804b0c4c9a4401d803a0a74012841d08320f0417882f8804b107420b843c803b08fc1738477003a00942368419058a025c0ba85230a3a145c083839b0b725874361809f06660dcc4e6895714c2294c52e80830d3e60a21b9c7dd15ce18e44f1433393de18e457742c588ca20242d9429d88ee11b420c836700561ce438d88090ade025c28e861d10262e741628311061e0d1c1a68351073616e434586c306660dcc90082d1019a0a72162c367058a00aa199c33314c2278c1568a0086670ccc4f787dd139918761b3802b10120afa2d9c46d096515be16f875b0add167e1868245053e100a2b7c7390e362c021bfc3ab2b390dce1b98a3906fe285a173c71b0ffa0b9a1cdc1070b660e6c3ee869686670acc2b7402b8666041c015863515e618c4575441b861a0c5c3c143758502010ca1f433386ce0ccc08385d50c910cce1ba873b08ee119420b841b0eaa18741b387ff06661c942b58cf50f46167c27c433386ce1ffc04b833306ea041c1cd87ef0e190cce3dc83328c3b107420d861c86670dd43868a6506660f5c400830d0f050dd608386350f4218cc122829f062e0c34579881506ea1c8c20e841705660ac44f3869b14052056232846d0ffe12ca3dcc1070c6b107420c864d0c6a191c3dc89e28f43041c1b387a10baa07fa3dcc2f115cd1e86403864980622bdc3238afe8c671c8c409436788da0d9a083c46d020e0d9e23284b2820f2a0c1b38107150e107420c862f05e229ea083c36706a2041c54582c5901229c2083c367020e2a0c53d8769058a189c53b4367950627443248a8706ce2a2c0188803005618cc53d43678c922a1c5418809012e0d9c54987dd047e292a324c9d10c922a0a3c1c245053e102a386caa1150e108456d469b83ca5e022cfca790b3d187616e87270e050dfe1bf89f286fb1ce4768417582ea0df2199c725102500ae20e8419005618720c8c19120a100be3868332805711dc00e802b004a11b401784191c2a377c36143c187822bcc1e08ae70c52) (q (ReplayFast.packedGroup 6 0x47da63cd7932cd657c2634c25d23912a0e9cf852e8a9b15345414c638aa211fa626ccf301062cc25fecad11f652fa6a4e80ba946b550c0bd8bfc87db0fb45f44263a97e01e400a802109462fbc131816706c60bdc51a48018a9605a4400498f931e207a61cc179144525b6028896c878b0f141974c3782f6519ca4d473f86465a6a225c73f089530ae0418ca493631bb44d84c25907a2184b4e80ac8ecb0164a3540ef82f603ba3b1c7630ec92bce24485ff15e524de9f08549126d308e265824b2b752bcea14896a8b97097c57945258a12172c2924c1f8a665fca3b2c76508fd2c46588973a84e716fc1394c118aa25ec2139c18304e660da5d2cba521ed303642897348ee71dcc3ba9260981314e4aa79542980b094c9bc42eba9824132075c2eb01d5300e12b930a98031dd49514ba5a52a57444218915174a4a525c2c257170a02ba5fed2d729852fee2c4824095cb2b9490b825720cd24d649a8cd7209d2fce2fa94448a8f113c2a34bed84a64da40584be984a600fcb1148df91be21225e9c281245d2f1eae793a097871eb460c4bbf8f4a5a5c3cf4bb5850248da5d7d4c124b52e9656b92968247111cb008122973b575cac04b8d8dba17bc5674b8596a6210a503c2ff140d2c1e583978297035de40584b7f80de37f239ed3ad0d01112e39e844a96f71b3caf24b778b7e2bca5adc58b16e92d4e48a8ad6969b095c9d14a53ad32294a593c98110764cca588d4af1dc651fa236c6dd08d92c362f7930a960714bc581852c95a710445699836960f206c1eb8810960712f40934aed8dba2bb256ac49713cd19c63388ad493cf00dc4f3446d84aa11b24f9c4a513e52c068af80df23512bfe2f88a0c95f75684b688a9488cb206c232881895ef1e142824af3abde4e42578cccd054e3392577c131164d2bb62f8958495d7060c75d4ae78a6616fcadd41fb84fa07ea571c0372b9924360988bb6898b586c486402d805a13121fec5f10bde478a1fcc3fd07f2291a56fc257044a54622e8c5d12ebd2b6e3ca83a910352b5e36986590502126448582830c5a1ac2569c8510f612b3e02182572d3e5742542c7cb15090e4e1c98ddb1af92b2e2f4963e900f1264a4d448b89161e7413496691c26201a383c4990e0d2b1e29c9184958703a46b74abfaa365a8255ec0432b992aee45683d326b52ade97b87c10ebe11fa559c4090eb635e2554d51b13d92a166ea96bb14862a1450b4aa59baa5aec6bc4aa18eea573254fcb4d0106322a54cd5832c36552a54bc62d1b9d1f666428c37197916466ea8c510b2237223ebcd090fb233921c1cdd907061f5c3f887df1bd91f5e1c18dd91b121f5c6c247478e8e14ba549c71b14712a466cf8d610fba3692547cd671b6a1f646dc499b982a266c5f04a8d8c2a34b2545cdb51b721f346db4a899ace1fac6db4a87815611fa542c7c70f820c3c37589c888c7118cbee4a838b965aa23b5c46f2fc514de29b876a932b11e44ca439989ca0e62407c5d1101d232624888c8898b006426242fd8c020bf2509c7e714250e4e3f4839294031cec50041df8946077a1b9c73f06e529ee242869085271eac1494a798146597a3cbc48b0f2d1c1638c87048feb175437245fb8bf61fd253bc4ed2e0d19de023867694e719bc60648fb80a223ea536c73725c913f622984fc947f094c65843c5865a0f1235ac6d90d691ec605287b088eb28fcaff42938fb211d211cc239052527665bb89d91d1129ae272941494d31bb437b87a2820736846b087d902052996671862d18bd2986833927324d64ff48a34927924e559252ed21314ba481225fc73b0ebe1c0c26184bf0a5529761299048898b13140934a5b9b4a368c3e68da0824f049c287429385160a4a17ec2fd0e5f1e643974a5994ae43bc0bd919a94af060c0be90ae94a712940378a050b125942527c06f140a28d2525cd791a020ab465243ff8a9a0ffa17ac34905e928b63f38a2c948f12942c48a4597de28d251ed36b0fa21f8c6604a39833e1d2c0f94a379baa374c3e98d78946b518ca65832894670a1430e4a3180325a32517c455285527f62c489fc8247048c0194a2d8fda1fcc6c54a219b761fb46db4a1d894a0f7cb454a1b94362f845c882a71771286e50d82ab05522e0a50dcb7f05662ed250bcc05142e375c3f78d7c942f1fa43f387e11af5284e3f987db1b1d0e4e3e787e71afd0dde1c98bbf178e0ddc5e04a11a6d632ac6534a0987c60bc2503c4f302190a460c58290940b1cfc6ff43819b0a19046c0437b86f6352c6ad437b940a0e041bd8d50940b34d41bb8d3a8527385414986c887bf0f8c1ef86c894031c949a546e397e22f543f78bf28707376498f8dd10fb235e21bcca0119a20e0c69f83791aa516a6be185a9263a1b8c3f08d8c9407368c3f08da094030f9c69b8cd093fb59e4a318dfc839317d40e449f78f321c0a4fac13100b652aa4f9c9cf2c820da24f8c7eb190927be30b940887131dd474e83ef02f25cc41c449ed8306265a43fc87f015927ae29c8a9693cf016c1cb49e3844a5f6a4eec0093079276e99f898a839307249d049d790d2219c43092d52aa527461f38504939b012c4b649ada38a26b482448efa74223bcb6649c784a639aa4d9c26d0d1d26b612c9212935359ec4a787c5078d2696105824085eb09ac17a499d8a7257024cdc7d91831) (ReplayFast.packedGroup 6 0xc2c0048405259a074c2ed80e91d3619f40d5865b0cba1704a6e40658bde25d4421883b288a4f6c2db888725aa475c7528ea723e2135c26782572cc21b7424b830b29da196c32e822b02fe01940fd49dda3b260648bb48bf83065a0a338ca0515bd0efe12e89dd15bd072605b8f45208e12940e4901d2982422c1a395d52109072680785ef2bfe185cb2484a5081a033c17594c10a0e0efc338825115da420c72093a10392089436e88bf242a2414443908f057a17541f38aba95db12941df85ef0b1202d40c186dd15da315c5d882408ce3350482d43bfa07a0d1c81d42eb894a5752118c183283102de11882eb077e3eb47da8fa9181e20ec96a86710b9252fc74a8059016e3ec46ff8f850ee22e32338cf751f523a547d98c0f10824bf441d84111f62134ca22867113450efe17583bf2c92530427d84a524425314712ce95243d3516252924f298a3a5492643bf85d608c41df91332982129474a9235068e48ea502c009061519dea60964909f6129493294c51d2a49821dfd649298213ec2528677077e3a5489794c522610efe12b97c7181e20ec96a8843110e16dc12b96490a1a5304252806f140a013474a92331d8a3b247638497061617bc36e93050456294c0bf80651806196c32e83bf131d19deb2494c109f6129433b8d45298a44fa6a2c4d31a8919de74a920685d73d1433b9047094a0bac1a3900e9a83417480885ef0a6616fc47746779d2a412a1a3cad1276108c60678fad1c4a37cc067829f1a823dd426984a517de033c6ff897527b220ec41f8841288a3fa4969885525fa17a4a5f842b0cee01dc7c887bf04620b6ca3883472abd38960678e21894a57547d84dff8bde51126f9c0cf1e8937c620889a3116e4eea6f6c7690b5129a63b496268ad31bdc3aa981c886b1e742b4843504d9253e24f84850cc60f1e1e3894f05e126a62fa903285330a6454787dd0faa35a226dc49f0cc6368c4d48b6f04d2136a4eac49f0cc61b0c4ea967689b729a4c0e84db2a4d15beb5a856f08fd377e2498413014a225c6edc65728491bbe3779726816f02dcc0a4dd9abae11e4beb4dd78e462382251c483094537164b5824b16dd136624f87b70b9a136250ac0ab1a661a6a33dc7710db619ea39ec0370ef21cf450a43d18db60f422cac1830b2936ce055854b08fd200605e883a83f307e44004c0d82f630946064dada362515494b4be3890a198c5b783b50d192dc624f86631b4a26a41358cf68c8f2f8c5f0864717a92c2639185dd0c190f061e08b0916e22da235dc6bb08fd36961e3894f2a4d368e24f84850cc607bc4d4868c9b3b125c4f38fdc92e34a749ec92968aef013c2bb40bd892e4b5446880bd0b3209dc3d582e88aef02ac24f9797019e366418683190aee4edc4b8472d8cc6127cab684850e5a09a4ba6876b19ee1c8ca6b4d9b83c634ca6ccc663093e55b44b5952c9b2b534c94b4d9184ae49026c7c4cb189536368438d8b17024a5a6c5d2ad04ae421a6bdd1bb251e60649584b71834e2dc24c2c17b030646da3c5c4830f1524d605581731309237614f893511b91efe3df8469093e12c41ef8de09003120c24f880095d741345759044981b21a44c5466ba36a0d9c94d4365ace223b44c541f9893e152cbb581f906ca19aa4d2c2ed2f0e1eca035c06b134a027a560c0ab307116e62a895d68af74ee405bc4690b9a1edc49080b724e1139e1f987712d0d0d962e38ab483f3120c24f80ab0a9605a406f8ac11d4252bc2dc819d06ca3b8c19384e71af604342bd85d303f119ae2e38483093e02ac33544d989b24f1c23c88cb181a16d26bec03b00724032335c66b1af7152c05584e72f6535bebb19266928f11644a34d5b899623ea69dd16d1a7647e26aac49b00de59b26a9d111303244fa6a8d1913032497a6a6c17929a648126a5c53315a5351682193d92411131624c8183098a60da631c49d18c535061228e0c9a7f550c4ba8f789a77000c90a4d37816228369678a0c9a6b060c5c04d338aa61554af6950a8bfb17f49b94d23a94a41f2524c5511492504a683d4672579029e05388492a0113c603384f09a0b2e149274d03801e00fc7bc4b118cb239f257bd7ad1f112aeeb8c8af68c53170c31441db895a076a3fbc16716211b4602086d0858f0b1c55d46f98b821fda1cdc6f9073524462278910926b0a7c49a476b88f21daa67dc4852f4d33be2428cee99ef1214a944cf5890a5002678c4852715338e2a995c6805b009c01641cd890a0732324c4850c91334605480ab14b118a636d862892d712244b547f78db21fda1cdc6f3073512d625584b48cef134c33b4ccd8dae151a663c61d0f3d330652187c10ebe15ca65bc46709652b766e796e91a4d0d86346974d279503aea3d8360801f3eec5c28fd080070964a708843107e21dc42a800315ba003c02080ea896f00f422a84b68893126c22493a7002a4e0a53fca7f156e36e2658c3230c3e559a656c2451c6d31ce68f8c730566345a3c5c5d30f1532ae14089af293a5f32651c18302f640aa4b3c967156e2d82650c6cf1ea5327ec1b949d0d69326e1409042950b1eb454244a38946151423f4c8b99164132488c5ef122132662f49702992f191451f4c8da2da51149544773a4021dcc9074c8b8f5a414a641c13b134909567fc82551ff5096e81a825a98fb53048b54c7ba982))) (q (ReplayFast.packedGroup 6 0x16ec808901b203240840c1853309b50d1e2dd860e816f0194242842b00ca121424f8663016e20b4aea860f2fb216ec1a380cf114e16ec0328663093e55b42428975108620ec420888710da18a492f8f2325564a4c1f996490d7a06b428b851102f61b848d683bf015611fca0482fd23e2093c4f14629a5aa16ec242849f0cc6060ca7680bd04ee14c4174847f0156282c4144347808e121424f8663068e001c3148485093e198c7f08975030656fc41d8f8d017a02ac445482d816e01940fd84850cc6183c2dd882d114f134ca2289750bd2229c420482d80ce0c2c9194347868e18a60ea8531150e382a1a3c30b1fc102de05b81fb068e18a426980b500ca034430785bb093e5f642428663105a4b5446885f7211e417483d86e107e6592428b85111b8e364c6b8864d0516102c1a48c9c905b134c45b88eb274226442b34629816a0194068860f0b76127cbec905b20f2420c84481832c92125c27d88fd205202ac678853109b702f4202c867117d0d1e24f80cf1ea23d341a38f4e8397127c33184db1b46369467a40b780ca183c03285d503f6019c05b849f0cc6072c22794248397219c45b84052106416c45f9088816f033c7a880b71e9d01960e5922300ca072c8954459ac6e20ea032c82d00ca00e40e586292caa02b442092fd10764b5402d8353243a1b042bd84672e9205e49e18459243e4d949134839b0963daa416c83900ca00e431481cb00b6415c098822d010a20c4417886125aa1174813965520de23b441648398c5212a40e5806500b638e471b85c90f7a41bc476976d1072409c22f86570aa20624416813911d64d9483b48ed839618a40328459092641b428486c108ce5d24b82817920ee170c9b288ed25b520e63de906f0262172471b8e39007212a402d976d204e15440c4882d120620bc7b580850c8a10ac33d8469027241da416c5c925aa0d4c95e8c3920d91ef625495d48c53072c89581cb0c524884032873180b60c2a314c06503960bae24f95d520e227d483741cb839644cc032889305d6072c03284551ed652c441790852e3e3a5483e42eb839644cc0e5806505d601f405a8455026e0342175c03d0c52422a0e5c065294202d40328a0505d611542e484a9007a609495d81eb202222dc460900d1bb220e43989017289a142409581cb2636149a0e5d4bf00ee008428485c909520a7c122842b08ce11a43df9749148e16bc55181cb0f7a05dc4f9882c8d831724ba742eb80ca1154175418983121b02576c4a908a21e046ec882e940b28148988065299e54c2273c5c309cd281603281fb140a604491948a1afae2282502c065294201940fd89f5209523bec129042916b114483c489380b6115450c47319d2a405a364c07d12ed19c674a907a8c5311543dc42eba99a3daa032c06505d63eb2200c9030cf50a26b7a8fae82731edc25486c91c2a0a24200874925c50196175922300ca0bac0679047093e07ec3148ef71df6492c8a6927712ea4ed441d927f25aa23442ea97fb08ce11a42fb813924f118a60fd80670ce218a412b80b110764b542bd921f276a489a314c5c900ce124c24f9139249a25d401f8367108620ec4209451231a16dc46a92d511864bf40bc85510af616c42da920f09f61eac31484428ce3019c32e82571702060c910465da2720c2c927454d88121e945f244d7955a52ac9ca949e87fb0c2c91042eb80ca0bac1fe84d7225904e63df87b70a9a2b14b828e152cf204e43a48747102117de24b81830b7e14cc5c394ec89af515c89943fd80ca0bac1fe922d03f637fc91444cfa52622fc94c43fd85d6515c4ba883b0086515424f83fd0b9211b44c39847235d11b6227976287fb019c185923a86a7172424f842b08ce11a41a942eb80ca403c02381fb093e0bac83e90850926019c269949f2eda422c81685c90aa2113c5ce42eba09207ec24f804707fa0bac215846908ce17241a988b7080b113c9f842eb880a0bac2df907a880b134c033949f20990ff683c80670bde113c21288b725aa230cbce945f29a65644814908302f213ec2a89732877f05dc2048be086a7019c24992d51186534c96c817904ee22d2175d07920f614cc2f788ee83f7127caea41c99b6605ac44940b789a6527a032c0651f5a0bac03281c9016e07ec7c08fa317e63f8a0fdc0b70392019417584a503f63dcc7be8d3f2a3a20ec2658ad11efe14242e494bf2a7e149c03b82d986a6050a0fdc065039202dc17581fb04ba17dc4d58e2083f737fc7cf4065839202dc03281fb24450b1694494c5250507eeb2484fb2596129417580cf2f7253046a280af108616dc44381fb229e53148a841fb894a06cc3388f0525020ff411286dd277a0af4341928d07ce1da42ea85048367478ca6291e080cb592427d80b7039212940678065298219dc17581b322d653148b241b38366093c0fd82d9254d07ee1278975108621dc974830a836747cc1a38c7a80cb02dc0e480cf2c9213ec20692cb2982019417585ef094a06cca8e81d3077e458c9da8b8d0dba45bc2af82c483a744fca62913c8367448ca62912480cb53042f795ff0c260bac032951d099e135c12e89ab03a6547c42188771c22208c44385b704ba051cb30846d171a089436e81b30cba5f6c328873129b9074ea8f884310ee3844420886d0b6e547426784d704ba26ac92f8ee70306) (q (ReplayFast.packedGroup 6 0x37c09e84b32da61efc138840505ba0b7c1a34405827a0144b4c93370b6655821bcd7431e890d1e37d8e350b3e1e9c1bc43038b861b6c6cf4139809201941818347027202d416685c9007a016c202907d210a40b422a849306a62bb40f593c1116e04ac81f80d31ab6108a202c4052091109e13b870c859b1724ba794bf0f7e119c03b81952e9104e602483470606019414f82450b921ffc1f78455007a016c09c907d210a0d4c26c882f116e424c21285c3275a367a09cc065053e09142e487ff07de12a42a88189080a0b3409c846909650fbe2a885c92d5e12a41f742cda0f242042f782cc880b0d4cb5b43ef8a120b6cb0585af2e26185c5744303809212a41a385c9019e3d4c2f783ef196e0c0a1f7cf4f1ea63d5c2e186db0ee2372c6e983658e4626da1a3c7bd00910c0e06787b703be3d3422784d8859b170c36d87711b96374c3918bbe8093012403e80b501a20c0c02483ef090a198c01e806519460d1c8158455059a420c29c81eb207a33d413385e91736298c2dd974f20f50b3622a829f048a127c331956d090a00f43388e950926228466d812b044e0b3481e847b1b4e0f1c67a4347809254c442688f9109620cc24b83ef19460c0c242849f0cc6016c03281fb068e33bc202802701c21aea1a3c34706ca16fc47f4405aa62212445c803d19ea17a422a9507084e04ac6ad4401893e198cab695ed19e90b3674a85cf09da121424f866329f2066c23f8da5104e0b345b743ef809201f405a80d10606198c242849f015611fc2988db3009255b414f824513220d943d583ef03d640f21f7c05b092e060ca98884b109a20cc47c897f068d0d9624f866305d21b0c1618828868f4be481d430380924134a98884911724aec82742f788224ea2175d2bb20bd08e60b3808108f25ceca57819d1dc60c9c0928a0714d64c62096c663090a127c23f85310eb602f2024c12d1e8a183c2dd849f019e5754032813d2fb202d4024823908121d6c1758197194605cc5b442eb893e5f643318485019e1d6caea8409126a11fc3b585310c1e16ec09e804b2ada02d406f855505ee02f47209083211e48543ba856311e222a41a3824b071a0b9408784f306060baca04434796de294467b40bd8c1e16ec0c180bd27110bde2aa80df010250d4a0487a305d717743464239a09a02d40c08ca30c1e16ec24f97d9047214cc05e8867117e414a11cc49f2baa412a0c0c13d0096127cbec86632ada121405580df02ce51fc23f82f7286a0424040876b281217742228b6e8093121424f866300ca417482d833f241e060c299847f017a219c45b88eb1d3a480402485630ed233dc346826b12e5012602580df2e86059c0859033099601244d4842882671dc436f8d86825b07ec6f98f45025a328c099908520be40b48458e430b7e14cc24b898113ae23ac4c581ad29fe424c1f387690baa141426b806720f904ce826812d194602d40cb904b208616fc811836520a6175436e8c50825b413c8268065025a412c5758183092e4804aee88eb25aa23441e484fb16fe534c82c412d81be04f402580b528fe059cb4b8081286a042c26584e5209a060c71990310e06535435e88b729d6412205bc9a308010196032882d025a02dc099818115aa45420c0c13303f604b402d80b700ca121424f8663026206047829281258e20ec42092d525a621b430797d908ba16ec946919b035e02ac1f7847f242a154c2aa872d2dde493a0c0c13100b60d1c4fd4133816e405409680b705d504b60328485085602dc032849f025a3de48a895d52fb2033c8ab860f080a44e2096c6c9016e019424f95d5025a3f3c7e681830a6620044ba412d940a1b2405b8065093e5754bec80cf0c1e04b422b80650c1e127c06780b7090a198c05a89f312ea20ec420862910da493c946898b07e62964668847f0dc2155411c8d66825b233405b806513e625d4421883b1082221c314886d1e063c1c927928d2dde262c1f98133025a060430886e104f2087c15d4a058d92019c24980b7007e0e5c91049f3816e0194940924d250e10163148404914f16fc6ee46c983f6019424f97d900ca183c05b8f4b20e241dc0678629080a415a05bc065105a02dc03e80b501a207ec05b86c900ca115445382692c6a2dba453c45502ee52142ed8bf08d93229c80d80b70d92125c0fd88a7016e10440328485014a4064a9881830b7e14cc424884d11f216643d582e905862e224c8c2671a65229e05b8893114d23f63b4826919ed229e03280b70262228424281fb00b6229c4fa89fb16d641e2453c0b73022420a450c49f0cc6228205bc0b700ca20b6242842a89b72934a12824b116e236c5b740b7816e019426d81fb105a229a400c5bf1001229e7be8f7f0b7e060c29988012a8520b6032849f2fb2183c067882d114e550c420886d1076354c314911722de23b60bd898a914f458cc0c9114905b0194307849f019e5f643318485015611fc2aa8553105a14c42dd80430cc6127cab684852a865734421883b0ed2221c314868d1c2639fc8b7913f2bda092c4f19124905b019424f97d9019e183c2dd882d0cc61214055847f0a6255b473c9163227a45a48ac81831552592435e80bd2292144428b940910760bf4b0b9122905b010c0338493072e44c226dc0b703f6136c79f482996de2c2467b44db80ca127cbec860f019e) (ReplayFast.packedGroup 6 0x47cc52981e305160f7c61643fb827a5cf4067833903023ba410d94c107f64aac90a86e1147d0fee09e973d019e0ce477480ab025a485c55492ae8673037c055804b07f5060677480ab019e010ca6080b50cee1fd4678860f0302483c29885bb24022a8422b406b82721294afe861316fe13ec032973d043604f4a608049019e3a542358257181e210c41d85b7110e208c96988d100d61b742f79305171a0af4601865108b6117c38883390fca132c3a087430a5e24942dd85d5113e0d742ca92ab2bf246e2035c257181e210c037804b015618c444380b52e7a086ca60806b0952175436e8b8d057a1da44e844a9981e210c44382570dba256a235c0cf1d72019402481391d2a19bc5bf8507094a1af423585d52ff611a425485ef27b6132cad787450e92181c523828b157605cc65a8271175112a675c80b500de5cf409e804b2982037c03589cd0bde4f6c26595af021e0764b17446b819e3ae4032804902723a5405a84a52bfa184cb9e821b027a5304907846b00d6550c42188410db617bc41192fd0ca24f6c3a084cb0a5e16ec6a8877115f2394c8c9446ba41e19bc3d284090ee61d6c36d8d8688af2aa492f4445a6ca117c33d4405a32a606493241cb827a012c27685cf2dbe58840cf802d021d04ee1ff8b6e827304e4242842b027602d40fd81cb01a10d4e242866316e22dbc3468be32d59072e09c849f2fb2072a09dc139090a10ac24f80cf2baa5f64024806502760d4c925927724fe49e41f9853301790d4e024849f2baa121421583530c1e16ec91080670926104c05281830a66517c46f8b8086a70d4c033849f2fb24a04943818328be21341c4c86d2d050d4e24f80cf2fb2012403280b5249a483c92784d90a66060425780bc82771214215849f019e5754331841100860d4c1c4813b2a8620ec420886d0c1e16ec242842b093e5f6433180b50a3e4a7c4c5817b234a02ac0c0847f242a10062988aa08277127cbec80b5252604ec94c8aa9030249ca1c4c663093e113c26d435388220d4c92c925706f3147cbb04353889e5094bb04139809204e41a983791e123bdc70693410f510de61a98139048a0a7c4bb4353809204e4032870b2dd6132c1a98f091dee095c7498b8086a74f6c2f78ece82730de44bb8139244602d40248379093e575409c8353249649dc22b825701621754aac883b08d24b5446885f724f21efc202435380920de409c8353071204e40248379093e575412b86dd08021114b6a86dd04ae02c45c08843030616dc90a8c972d91111669a92808803012405a8379027201940358a5908890e26024837902720e241a9c35309510e2602480b5093e575426c806500d6493c65a8d3482730de409c897684b73ef456a925882730194025804908220de405a81fb093e04e4200929524b6550c421883b108222a496a851f10da4a6c215846b08ce11a43df857d15ca485c1f5838902e6096c600854c8713127c06f838925461edc2bd86c300b208422bec5c924b602d420292a30b861b844c58c0702f636aa200c139016a100421585c908d21efc20285ef027a012c914954310764f6c96984cb0a5e067c08780d301be5d148c793b52355101624f87b7101a2482200c49f009602d4200806b196a5624420886d10764b5442188870822101428f921524b21de45c6451f91a24b544d1840f8cae17da202d257252649cc36e818328be0fac986805911611006aa18843107616dc96a92d311a211ec12b930508b6195c09d85f7047a469209dd1a330324a4a09cc49f0086124c03394570272485caa194511076230c1a9844f081e51246ef95910afa163c3168a3f24c904e609c945700ce124c02180b500d60e5c202413986a65d82035c49f027a012c05580df0272059c11c813b06c655b403543fb82ce51fc641437980920de41fd80cf0b6620ec1a9921c87f7012405a8137019e27921bcc04903f6033c24f851f06f2124c200862907f602c4421883b107e16dc96a883329a6060c033921525023f3c2cf8ddb0e7918a602483790092127c03280b50c524a047e7859f258e0d9c41d919b04725092314c0670092517c424883d0b674b1c7d6459f88a63f3a2b4c4551fb5147e05a850b93ca04da282c49300ce259226cd18d06ce493226bc25704ba4752254c83b125d11ee8c7898124b102060b3808088af492c93b93b524fd1116a698849107a24ba202c66b254d100694489e71fa10de693c8ad51f950d8e1b183df02b90d1e26593da84eb114c83641b992b206e20fcc4ed071d01260249046827351fcb4487f70a3e32da024c049095204e424293768313198c6778569080104e609c80b526ba04e40248065031207e47a9902d20be530409e817b20fa534c227884b109a1364463886d2126564427d9621131642120fcc049027206243de89772982172425480b50966119c3df81f904b75c142858ac483f341242e4849300ce0d4c45b904b0bde113c18184252fd640ba0c4c139009212a403280b50aa207e40c48f53210a1724a60907d089e575c26c88b721264fcc2e1903f2e86204a0c4c0b500ca07e4024813903125edc206834704b609d42e48cff095202d406894c1027a12cc59784690346069c6198ce108124d0c1a687b710223dc4c0e434782ce09bc4aa8ba8831301940248139016a07e41bc80d1095215442e48ab50312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcdc79281b1254d0cde0248497030654c46838849026220f473d91651572198c6e2430581560a7c03d80cf0902127c70b81b11fc50b2e24f95d524660a4e33780490902127c25985bb2baa033c1008053092e060c9e18f7d1fce25d4185883b1082016403388d110da3f5c0d684490c2e37f427d85110a2e166c9c195d905260154a4a41b18cc650744b585530aaa0d84aec41399efe3fb47e08f8f0b860fcc0bd885f2a9101ae0248053040201ac09c82cb194625dc0d8902b20ba406c84789db2a9106c60248201093e312c26581b08597156405a81970092120424f80cf0966328c0b885bb16ea0b2c815901b060a3d42165c4970a660b2c16680bd066e54c44fa884d2016408447c87dd2d650cde7ab8f3f1e821f749e2413980d601241008139016a0cdc8418363a736034219bc0b501a2107c9cd88e72052422412fc8bf1302219a09cc0490402014c24f80cf2baa04e484141819c2e0602035c04904be014c10081fb00d6413405a80d101560124240849f09ea0b2c1668663283a55b42a9855515e61cb456c95d8859b3d4c4fa901c859716fc0c182c510ce23ac0d59845204204c47ab42c5a5aa23442078c1e84bf413402482011896132c067806b093e06c211cc04f0156253c9db8d98836316fc2998183293e158403388eb11e62b44437905913164202035c1fb00d648cc024820100a604e20c0caf31fc504e60c18497203242247a785c10262341a035c0492736420c0248c4b09de138c9cd8201009215dc0678481083e38fc71e806b073617f423a406b83064224473907900d65a0a040c4530f7101aea3294d280cb029424b984105ed012609c81b1009201ac0c084a500ca039c05a82390b923a545f782cd0c1e0fbc7848df51dfe020412f8eec8473383c70682c4836301240c080b5059606c452c93c3092e48820d8c337009206041658139006e019407380b5015608e47828f070362485412f92890fea183c678928d0b76100212fd2c710824bf441f883310764b5442188a90b6e00dc02d825f0ef21cf422d845f2786578c0bf85cb0aca06940d1838d010a1c6444a423980920cdc09c8477059506c611c81b12ff50cde0c08e2502710b2e024806b030204e4252806501ce3f3c0c18e951f9a16fc9ec94c515a2219c47581ad035606f6a7f83370e22047a0c0c06b016a034405a804902723a541b181812ffa010c056883f117606f413482cb02e6115446d89d8837b2b2c5b7418186c6019409c80b500920f7c74a8181008601ac0de8e0b06f23fa47c787f50c1e05ec6128fed0b7621a474e95cd11fa48521bcc04900d602d4032813907be3a541b181bd094a10441bc436380ca04e402483fb08ae0d8c23bc4a5303511ae05a97fc86c702ac05a83df053e09142528bef2ffa183c67885bb0a6226443fa8043016a08e490a8aa103d647ea11cc0df015616242528bef02ce08e41b181b128de0bc423f8a0713de1b0a22bc3fb00ca04e405a83df1d2a06042528bef08ae02ac14f8245254e33c40f5899123e1115e0248ad507f7019409c80b500920f7c0c0806b07f602ac14f824500861294aa1883b15a23fa43fa860f19e23fb42dd85310aaa154c550872d24290fee0558e95053e09147f18fe10fea33c47f385550aa62aa43968fc687bf12945f7955b053e0914162c3ef059906f67f098191f19060602494a1009204e4252841100d60604aa1883b0a3e3eca0d8c46908ce037c2528bef02ce5cec1b18bb113f9060603581fb1f6104b63a2852480d704e4252804900ca5304025813d2e7a2dfc27d850700d6060409680cf1d2a0b1422b81b0825b0604035813916fe13ec032973d0436162435e806f298201f40a280ab1dd227340a380cf02721294024806501ce06f409694c5251248543fa8a3f0dc24a32096c13925064a043fa812c837b22f4a62924e830301ac09c8b7f09f60194b9e821b2982129402480cf03023a540de418180d6019409c86bd094a2fbc5bf85070302033c27d94c10092487ca628f05249e4ed4235928c837b0f7ca62924f037a48521efd24d24da06f636e8a3e828f04f4a3f81bc80d7019409c973d16fe04f4a6084a5019e051c74a806b036305cc05a819703621754bfd83c108d20a2c4dc41b1816a065c204875b0782145c323406b8092010c09c8065028e5cf403580cf1d2a06c4056884110da20ec9698b7f0a0e04f402594c108ae2dfc28384fb0d7a530425294c507be3cc41fd846b8baa0fe61fc8aba88af1214307851108ae009c4e58ba719ed115e33184a50d7633c467b868d0aae09acb3d43fba36a23b495943df894a2dfc27d94c5019e141c09e804b298219dc19f91930cc6121430786bb2e8a144467b80d3174d06c6a6084a51aa206c4bec92a7303246ba0d8c0b5032e0f7c95591ad254e0fcc370817b03610f7e05a8197030660648d791b307e61b840d8c9bf188a33c405c89948303173cbba85f314ed051e09c8065009201ac5bf84fb094a53041ef81472fb2531491d4147809204e4032806b03020f7caa18843110e04f4b9e80cf067201bc4e681b1009602ac31880df16fe13eca6080ab043612945f794c5242a051c1298477256647ec6cd8cf087bf04f4b9e80cf0672060403789cd0362012c05586311dd2037c5bf850d094a2fbca6083fb2fb25fec9539217180a11a40c1814707d6) (ReplayFast.packedGroup 6 0x129646892d509321292077c2cb2526060c236849901de4f0c0678fd6859700fc033846d093203bc1cb94a5059511b607784af08da01ac01f806709260e5ca7d84d888db12bc236825b00d6137a257c13904b511b6b2a846d04b601ac2578d9d253912be0358481007e039c249806728aa13a49c9938300320c2ca2891b71fd605e4098930302d634ea236d39b04b703bc23684db04b6012401f9455233e019c24980ad072e20ec945849d0b921544aeb80cf08a63f4a12dc0ef019e11b47d694a509b503be236825b243a096c26780ef08da019c24c803f01ce02b4a28883b02f24b5446192ef0cba12742e485510b6213ec30a844284b704e412d8067099e126401f80ad072e20ec96a92ef2411096e267803f027212bc05684ef1076096c96a93af306e3f62257c4af00d6133c09c803f016a495c9498ba5306e504442491e9107a5102277cc4b099604e49ec922a899f01ac257846d099e49f4240842b09bf4a744b88d8f1b39133e01f80ad10764b5496c806b08da02d42ef803f0926019c1cb8139247903be03584af007e133c6d684cf00d603bc8c444cf807e133c05680ef10764b548bf89af2305133e257846d007e133c8c891a323322e144d791af1092504441e944122f1133e257803f28aa48a2257c06b08da12bc26784df016a0d8c90e44df850224e226dc46d2439133e23680b506c64892257c46d016a0d8c901446d899e11b4902846d095e133c4ba883b083e012446180670616019c78b844f1add133e25789751076230c20f8049099e019cb91830b1e2e113cbb184d9819e3faa267c4af2caa48ac4ba883b25aa54c40678fae895f02d425784cf2fee11b49038987099f12bc91494450bde48b2257c4cf12ea20ec46183f7095e25d442092fd10764b540c1942329a648a2267c97510824bf441d92d5083e0124267818328463652267c41f009220b494e8987255111b620f804909b6137c2698bb5083e01244ba883b25aa210443684cf09b2137c26584d309de136c5e9846d247913d6a7c84f188de5752277c18330325a0ca6991a9254a4a8494b854b29f1137e4ba883f117600fc21184db083e01242278bd289b3515c26c44db92ea20ec96a92d909b3107c024922f099f25d441d92d5306e26bc01f84af170a48b2257c485095310ac91544a58b7e14cc0c193df183d11de01f945288eb5ff4911445780aa17f42719382887f01ac91243ed8db20fb221dc06b1f6d103e0358fee81e3550c41f8855007e134ca228c9901e11006278967487f717bc48543efaefa26ba1cdc53302f50d5e12e85f1141a02ba19bc85704964922182c3572f090b164198855296501a621f843b00d229b211cc2b50d3a0af20d8c3f307d61dea0bdc4970306229ca98406b809201ac09cc481085502f61c883a902c101ae024806b017a0804029817b036208e419b85c3060a00fc4ba82c5107620fc26592d525a620cc6259383027201541cd4305a27e303488b42c5958e554211cc1b102f601ac05e80b504720342149c13107e64d1211cc0ab009208040298481093e54b462582390996138c277829322d64acc7998f310b864c64445955085270124029829312ea02c412b913e8527012462584cb01560804240849f10824bf4a5b8f3909be0c120d8c17b00d602d402480bd06c60804029925f22c64aac1f9803f036246b4a2a897705264a4a0d8c36301a202ac10092ab00a6458c791925f1e4a120424f952d189608e427184ef254e4c640ac8b4d0dbe11fc4218555110e17f415e822523e105ee03580bd0092080424f849702f62b549ec84cb18964e0c01a8397015a019c41d884115a221b4ab588bf1fbd05ee05a804900d602f41b1820100a605ec0d84293989612045bf825f8a225d3a0d8c1b122d2445412f913c836300fc1858975000e2104adf886d232222fc8d9417b817a01ac05a81fb01a205ec05580490402014c240849f2a5a312c11c84e309de459493092af1e523c9c98c803f117e11fc4348555107a17f45e580ae82f7060c24b8049040205649e180b1170220ec42092d510da517c02c817b03623f9c45f8fbe8363127c5f780ab0902312cab984e309de1af4a04933882f7133c92b40bd8092120424f84b30b765754067806b0402014c05a81b1032e05c405e82c5066e0a4c1b08037258e20ec41f884125aa4b4c419886d25fa05ec88b91b528220e6a0bdc17b1ca65dec5ba439b80b604c422e8085044e45ea1b0cf7f01de3e3a149c2cb258e210c42085b725fa0a4c2f48444866f46e4077916e8527120424f84b30b760a7c03d82010862576400b8304817b06c40248481093e12cc2dd95d5019e014c05e91ad22c63f840bd8131128e30da05ec1b10092120424f84b30b765754067820100a6125c0c1829316ea4f0c24b8f7d1fce3e347f193c50a7e1f7405e41b18092127c14f807b015606c4162833706c248ec1bcc6632ada25aa1b0c481093e12cc2dd829f00f610c4aec80350996138c27780ad10824bf42b0853108fe198c7999318866f01240d882c50156120424f84b30b760a7c03d820105964b1c42092fd060a4e0caec80550bd231a43028771247d0c1626584e309de1584a5b85311e762242165c0cf1f650b16024849f27b20b14265883b270600d405641b181560124240849f096616ecaea829f00f6080402982cb060a)) (q (ReplayFast.packedGroup 6 0x3e020d9c1a900ce104c07880a50cb206cc0298fcf29ca517c7c5884909ee5da411741b381e206a401f8f7f1ef2019c01f80a528be212441e822f2a3e14cc7b993931ef906a60788163030302d420097f7089e52e47e1416380ce03c40c0884b118e3c5c0b18fac83035cfc7d9417f807e3dd20b1c06701e2126401f80531efe00fc02994111ee601041cb41538f3a29da078c06b007e44d421d8ad5015610ec035805b251603c4028843b00d602ac945805b2a8620fc41981532562115427e944914aa4a742f4821b045a126cb00947524cd054e21d806b0156528494540f1a82e47e2055c06b015503be02991188157014c03bd135007f03bc74a807701de01ac055815301e2142401f81071fa500fe03580f112ea20ec96a80ef297e0164969845d0b92054c03b80ab007e12640c0945118723e2a078c15300ee01ac055803f01e206047e68fcf02b702b4252883a81e301dc077806b015603c20a9c15300ee03bc055849b12ea20ec0ad816306b63f8a0b1c0770156136a0adc06b12ea210497e883b25a64b54208815300ee03bc055849b007e14242e494bf00b211740ad849928a255540bc865914463e420adc5c90a12126c0738fef02b63e4c2a8818f02ea16ba0a9c0ef00d602ac74a882d09be02ac077882d1d2a01dc03580f1893600fc7f2887f1fd501de03b8485085601dc398806b0262016c01f83fd015a286441f845510664a2c0429411044e47e203bc73101e248ec077806b0156126c07385090b92582ca5f801f00ee01e408384d92eaa1bf437684a309f254fc16c852681e301ac02d897510764b54969845d10824bf4077849b01ce03c428485c902a6056c0b18467090616bc1f18175a97e0054b05850909362fbc37a84d92e2a5724553953e82c752fc03c801f2c165d54631918882b7172424d82372e92288c23385312362570c9b291be82a703bc24c93c302f210ac233974881e301ac1fe806b0e6203bc0788e95255103c6035805b0e62286407780f1256a1754ba7848108aa4a2a078c06b0e6225d442092fd108616dc3b89365296e117c26584d325164e0caec80550bd2473434040ab80d603bc74a80f101de5304055897510764b540a991f5019e147a0a9c0f1246e03c424580f101de5304055964909f6033c3fa852481e303bca6080ab2c9213ec24d94c501e2133c5f991f881e300fc0568843110e03bc24d964909f65314a6080f3015603c406787f502a64ff4a22815b23b247ec31e8645050237920adc0ef298203cc0678bf302a703bc24d964909f6531405581b31456493a078c0ef0936592427d94c5015603c4a2285ef17e631ea078c0ef298200fc94480cf1a0902ae03580ef298208ec055815312ea20ec96a8843110e16dc24180f11daa03bc067964909f6126c07384cf07da125ca6294ed02fe3cb4956926302ea362c13c827d260217bc5c6822b0e9e196c4c78c02815703c407780cf01560cfca6080f31af62d3441d9189130248f20a9c0ef2bfe126cb00823b009a033c03780b50066054c2f197551226027c09584770cda055e01f8163066e52320a9c0ef2c92126cb00804d00de00cc0738123047603c4c158c631582054c0ad81570352133c12f85172e9d133e07780f32c9213ec24d928b298a4a1212fc0f101ce097c1f6cc8d0bde4ac212fc183141d06a607780f3047603c402680cf2bfe01bc01f80e70bd21774b358607087a027c395812b1462092c13880af077621041f3886d0352060c646928a847703bcb2480e701e208ec24d85192a4908ee06780b52bfe50440248297009a01bc04f966b12261bb4a6087f50e9608ec055932700c626144e08641136908eeaff806f009a027c48986f729821fd43e086f5093608ec1068a4f0bc659acb008485019e048c019982b02b6055c1f29439081103c634c80ef2c9213ec24d81812982133c12f94c501e2488212fd21f12ea20ec96a80cf04be03c6077897510764b544218915110e57fc30984990a960a0451a92ef000e153424287f5230a48fc1f983ed0db2485435882bb04d6195c10d8ac101e248ca2a6c97501de126442189150a9657fc3098281162248ea2a5c0cf241114964ba883b11a24b5424c851f1456483c751925e8a3f47c4c1b91d689df309c64781a518fd137e1fe8975107603bc24d8bfd1f61136e2f794451f611366a56844687fb0604449805b07f9133e74a80ee84bf60dc903418181de1204083825f0301122e4d39234830303bc083850901e6141c27d849b17de039c9c195d9002a015433086f527c659ac188980306c23a540c08131091617fc57989c902e22c3c585864d1629122e0779383002a198402a95d9273e016c098803f015a286441f8833010a192c3268b5c86c31fd42ea8a82830303bc9c180552bb2126c5f780e71d2a06047f0848b15e60d820c0c49901de126ca628fe7030212be2e086a283033e347cf89a70301122e7f48fe11f421b447f6447781e60342236c9670617020c65e42cb8b9e122c1b140b78cb202da12dc4830ae503be165825b0616019c077939b1f5d0c2e16584af01de096c2369393273611dc185921504b23e8223bd39b13123eca236c25b01de11b42a5816b0b9e2b32236c46d093211dc16584af01de096c185939b1f1d0b2e236805b095e5294185922a81df12bc236803f059603bc056883b2456) (q (ReplayFast.packedGroup 6 0x44b420f8049007e113ca5c91348053001424280290156044c0a481b304a656241ba883b25aa60dc25441b387de484a0a4c41f00921fe407bd58910764b5420f8049245e1c240ff94d3247a03dc8c44113805202ac20f804901a6483207bc17900ed034e055804309324814a2a806722fe51440bc8183241201de24e85c9149100a60028485085600a400280b50156107c0248297027a430ca3f826b00ee132c4bd88fb0c021e84016852b0a4e17543a54077809a107c0249741027a51fc03b97930bd24f6a03bc0b5032e04f420f804900464cdc10d95432cce4f6c4218887089e2f4c31e862b05762cdc0d08c3a80530014026826b0156107c02497410bf604f4a3f870b00ee2e8c4bd80290996139427996672a8620ec069844f08f5034e242849d0b92216c0d94077815617a4b2b9204800b02ac20f804900ee04f4089824b0292001465a80d301ee430c0ad920722fe0d9c902415babfe126cb008c7881ef01dc089800501a609740a480ab008645dca2a89dd2982135a069ccb5027a51fcb6c40058292044c00280770156010c0de8ee924c2056caa19265107653042a892d524b6534c07b817901a647420dec1490156010c8ca840528aa2eba0a4c113000a01dc09e80ab04ae301451a918728fe2552089c00500ee04f4055841f009202d4089828106ea5624421883b110e4b5497794c300b24cdc10d8283056a0adc36c8149254606840d285d5052e2cd20a4d33704360a0c20f8049298235540c18a352369044e9058005121202aa07bcd4d2e750016055800501ee107c0248d9081ef02ac20f80492419034e09e85c9093a51fc5244005815600140899589107e22ec20f804901ee034a089d58910764b5420f80490e1253b45e9925c81ef001405585c9093a562441d8043083e012407b92a128aa113c2dc91ba81ef562441f88bb108616dc20f80492cea4974618930481a74a74b3a92b0800b02acac4883b25a6001420f80491daa01dc025803f016a5cf403794c12bfe09f424d9649041a13ec6aa96010c3e35ec0cb89850bae17bc98580630066034c07b92671e6e46dc5c684d5029103de2f7930b1866086cac48843110e107c024803f303253148be919703c21b745c697db188228fc115877c800b02ac20f8049037e2ac403b813d009602ac20f8049007e03dcac4930b259a210c41d883f099600240898877117660f400282e5021e037c8db94c127f62c0207bc21b00ee5cf4055841f0092562441f88bb27f648ba03bc0ab083e012401f9135015601dcaff86132c9213eca60849b007e06f40e98499008600fc14080f718fa056c8b241bd9d2a01da07bcc0f122e2c4203bc0ab007e44a4021803f00ee03dc021803f00ce058e5e7913280ef107c024807681ef2e148ae40ab807e03dc029912901ee02aca96806b01e6014c01f912d050201ac05a84372bf60a5c36b8a8c81ef00fc895920302c64cdc02c80ab25de213c48a80f7093a172456b9525244503de07b922082c7058c911848501ee10ac9104163843602ac1419202815701ac055922481ef01ac03e803f01ee060c117805324a6058c9ec85bf02b61294000886711d62ab4a5581bd0359058e2bf816300a6494401f8183092e08dc926853f13ae13b40a984f5240227b490740f78afe058c01f827901ee093c12f939b2255097e01f825f1896132c9ec91652f2e448a07bc0f102c609e4035803f05a203dc9ec80b1099620ec62584a522a903de0359165229e459cbcb80f32246456436b822501ed0b4613c806b007e4e6c8aa915305020b440e8891d22250b4601f806b273645541408183092e45141f586d729dd09e6168983704f221220a9c5cf02a509e641e80b1107a585c029892b00a604f40c191c32dc251fc90f8c252301058e24b80f102c6095c0c19547122a09e416882810506242c3168b1085a3014c21f427dae7a59acaff4279807e44ac0c1866f00d603c4079952d18964e6c2f484cb12164f646c6416380d601f4117805302c6494c29f8b270cb25fcc900934f10764934a8f96e123a508be01f913918964e6c26593d92279058e035803f00a622f48c692530a66056c9ec85bf0082132c2e591d32d124802078c97702c608bc029827902c603c4235423b82ce5ceca578bb1033a0c8c522422f82c62b5411d41fd807e44ca078c0f102c607f402982d1045e1a6401f827d020e13ecc21913084fb07f4a08805302c603c401f8ad504f90b460fe941100a6058c0788499007e3a544f3827da24a59648ad4237a31a44e427b924c83fb25dc0b180f10932279c13e816303fa1154a4241fd82c609f402d81fd04ce505c8e441fd8436058c078849904fa550c41d92d5160a09dc420886d107e20cc9e18179046e121401b805b007e0b441f382d92892021ca0685e902561a3c34891311d9a4724b8081fd01be5b4a16cc48508a2020c0d785bb2e9e48aa11bc23702c603c424c89e7230909f60b1827995aa488212fc03f225508ee01f9130846f058c07882370e0e20ea11bd2c702c508be01f912e83673074381417f807e44a20b1cfb302fe058c02180f102b63ec4c0c84f71f0d058e0d4816301e200fc7bf8f79007e269c7b9805527264e0cbfa8f7c82c7058c078803f03523e047bf8f791ef650447b980411d2a056c7be41a980a63eb20b1c03f02c606a40d98fd100a6) (ReplayFast.packedGroup 6 0x416082826f00a24cea082c3b9077a041407c803282ff3d54b258f5682f75bbc84941758002008c8274107804601ac0008053020e42447a9901d02ea01dc6914175804600040838053059a422a083c02902720004083904c82c712040a4c5d52e9d041e029806b0002029429981491e7e610c57084fb020e405a0a4c4a511d6219c0c185bf0cb212640298001014a27d4c2293dd03563d5c265812b01d217549c1852f0a4e015418484fb144e5062011c06b0002008c416904c826f000482384b71e89044e36c948880cb1b5c30a8adc804716fc03280012086008c299857f09320004c1b82730306213443688f90b321eac64590450baa1e4cb01881680cb0004032806b20a1043e2098499014a53441fb4065800201943fa80cf105a322c7a2839b2099019608780012092033c7a28065209a12742e48615294a042cc11900e80cb000424c853313ea54c40bd900f1096014c463904700ca1a94429410f8002408c416904d0b7e043c3fa80cf20a62a647a2410f80024124811904d030e18546f9810b88a61412078c5ef2e41029e053800b093203c4053c5390cb2126405387b1000e2194ba240f180224f02077c13129320cba033c451084900fe033849917d25f32014c06b00470004828401f8dee01e40ba4005a08e00060008005105a03c2007c0b1259e555a000c001000a59540784001803e000400793af29062122007c00f00a60004011920b2942480a007c023007e44a40008037003e016c01f81628003008c00f8005007e00047c08f7712160a0c1fd85e9111a4dcc6814001803e00140298029001e000402192ef1fa22d4c427400f8052014c011801f000a003c1fd8fb48053014c00280f10046007c24c8fbb1d723f0c7df80430cb206045bd8fbd2402098c57b4023800a008c01f80b5005203ba07bc7ab2a061412077d21f2ffa3ec2014c053225d008e077801f004619640028029269e3e1a014c005007e00a40858437000a02d42858fac805300a4002803f01ee042e0298f7481ef010c0028fac805300a400280f10b92007c24c94bf144601643bf4029800a3eba011c005007e02d47c080531fa204dc011817900860014078801f0932113c2b481c7297d008e05a8005007e3e040298fd1026e03c400f849900523e442278569297e01640114029800a00fc7c0802901e103be05a97fd01ee014c077922281ef07f4077c01f0cb200dc00280f1093a1724077805301ee02b441d810b269e4602085c01f0cb2016c24c800501e202d420897ad17ea5554284918281ef001407885c9093a007c24c982102f24f0a077c00501e2172400f8659093200fc963934f278620ec88781791186288c514912c803f01ac00f40aba58e01264de898a803f02d400280d1007e001407880490156127414f80ef01ee007c28484d90dee01e4233842a80f352fc03c849d17de14242e497490b5e0f8c3e1971528de289200fc0b5007e0014078804901560a7c07b80ef2d5e172400f805b24fa3c74a0b84552ffa47b4242805104ce5d042fd810b254a043c94b84ed0f2e502cb86410f88aa00dc02d95430b8620fca24948510664eb454b410b9e3a51242f4878c81ef091478540ef816a00fc00280f1009202ac00f9155105a5ff2055c05322be01de28481068093007c01b800501e2127401f94550b920124077855108b24b1a024c00501e2172400f803700ee5154337849300b6127401f80b500922fd48aa919f0aa251440bc981e8093007c03b9341000a03c42e4801f006e515424e919724a61544228804880ef0014078803f00ee014c416917080ef00140788077105a4a3a03bc4fd003f0014078801f105a103a024d7cf2a85007e002803f1f06014c7e980f10b92387c70e849d0bde515c7ee8509297e582c00f80792eaa128c7f29543108621049ed85b725fa132c22285271fe651bc3dd81df08ce570a002c0cf000900a62a8973b00ed008e0219452800b02ac20f8049007e00a4011800502fe44d401f8375049e446a002c023007e001407b9128800b008c00280ab083e012401f915f29821fd424d964922da45d427d9819298a2aa488c916703a2452a07bc023005200fc515911a81a72a6c0864023822604f401480ab0046034c19c841f009203dc033844f0216043ca5c91c0821f010c20f804928aa45f2085c44f27a250bc90640f7883e01248e29205145648ba069c0230436044c01480ab01ee034c36b8a3f036503de20f8049032203da011c0ab083e012400280290226074c09e804b266e1e84011810b029658bc08781ff099617a42fa96670426113c8ea81490c8a26b4afb410b845e042c2f482c08217107c0ff93db05fe132c3068ba702160ecc347422f890a19942f385e903fe4f6c265810b07660ebc34941ff868e043a0e9c2490c4601b499b41bd837a50a438187890d1906f617f872e822701bc01495ff292e2734b2485072e7a083424d80ab083e012413e800508965304242813d00960904a1e86f512265d541a186ed0226054cc17847f004e043c288882682271214136942680530014055841f009202d4014806f2982044cb9e8a9d052e08cc6aa87f52bfe09f424d861f032e1bd43058ba3148a1bdc204836d0f820f92089c02929820014055803f0fea57fc3099129083e012401f9135007e44c464f9136805300a4055803f02fe)))) (q (q (ReplayFast.packedGroup 6 0x4d8440d898d0a26351c6ab82d501d505d65408d9f112e16142c08c492dca365a0a1c0010286599c0ba41438002050c0bad39b21e1050e00084832e9e113c87d41378002120c259846f2caa0094085974f1b6e043c00790fb2736113c878400f84ae003a087c0011ffe113c48f410b8002120cba787690ae21e54625810b200a3ffc12a90551ff9042e0008c05001e4352012c4832e9e15e42ba8795004a00041f58ffb242e439ca2b939b21c9009634c802502162f82012cd790a824d8401296e30b21042e2a0936116b6306207bc6d7010103b63c880a48103000400280cb010203b49cd90da81db000424186cf0daa438490785d30f2212cc7fc80a588e211bc43a824b10f50206b2a8081241e02943d5800121be03b4856819700024e6c86d84110ba6125407b90e10cb2218c350909b12061744b588cb504a903de00087f521ba113cbc740ed80024e6c86d870b0f163fe407890e12fb21fd43c8880f10ea43742f4824b2de102960008081241e437c24a870b01da1e2c7fc939b21b602943fa90e101e332d448440a580021a6486e8615014a113c8708ee5101d03b6040920f000242b40cb800121be05f424a869918b600049cd90db21be05f429f80b521361d8443088f70b3a13ecb2490dd089e312205ac5d309da56bcbe095d508de29ba040c00121be125424186990f961eb42e785c10102065c856817d095e315484d84ed198102062e7848309ee01ac52187c727ca1f04b5d970f061e1bac900830706f501ae605816b08121d6c6bf40298d3215fc2e08a8480470004868400580023ec406590d080030014000904d2caa03c2002c029000a00040299046800b060c0028a75109222e495d8022800b0204002800100d6416c0678f4e80d700a40298081004601ac00084f7016a3d2c7aa8f410822196474a957f29c902d601484f70002014c073857f004601ac05a8197019e205482b90610a7e10443d88851193650ea040c02900a600a4011806b000203c427b80811e963d5407b8f40810301ac000905101e200a409e9621030615fc01182812986213c48a97ed0c2657fc0168ead00461b4c1408497000260dc4278887122a4d64588861520cd00a60768081005200048218001209232ac01140ed9d2a03c2040c0010102001482540a58cb2042a040c0a5010200040678e952afe03b401c945f0262212442588b91066231c042802300024aec514822720da4e4c81c40818002033c0358f5500723a54040907e8217185448886ae81ef14fc56940a58002403a011c001014a01ac8488005210a008c07b905f0dae042c83e854720e6014c9cd901d1ea60114b7c410b814a00040028e95210903de0528001000a42142e7848301ee5d3c83e40f7814a000403590910046033cb2c8f52814b03c40358001014a4142053c327062a050c60e40a5814a033c74a80a700460004b2c8f4481e30014000904a814b01ac00090510002410c0028001050202943fa80f70b92173c84490830db203c207bc6e5014b0014000904b016a0d8c00080f72091008e01180a4820f101c3b340b789362fba011c0b7004503c61f987ad29da17044278887122a235415d86370d6902de0028001209602dc00090430052504407880f7800252e4227904681e3000474a904880df01bc276813d266e5d443768912816f02dc076c0011be502de05b8028817727fc12d40b780fa173ca08806b090a000409b8e331c62411c8218da708aa099c74a90490c2a28a44658851016e12742a288390216201c80781793042408a05bd0490c2a414c36a8c8b127e23246f486572bf61a42052c001206101e609880ec80b7153c3ae847e807f1eb465e4005800a033c035800120a205d432c849900f2016c20880050002029401f94c12c9213ec05b823120b902de0ba807900b600046a5904c807f00fc053c001209101e601f800500d60004079904880b700fc002806b000241b483a94c12c9241c427d85bf098a033c82b403f800201ac8288175007e001400080cf1935008e000904e800b041c000904700f205d401486590932008c02d80050002029420892bb0bde11540f580a7116e255c3b8877925aa290410d908f242a02ec213903c80f305d40148659004600040838005053e32b40358559093a172405b88b700f2154400f86cf257641b430a845301ee232200fc5510b9212742848a2309b216bc0c7801e80f302dc45b8029004605d495d8078816f008c014849925aa4af40bc88d302ea02dc0118029118600045149048816f172432c86cf2625029e0788907257501e60ba81070002029c81340238002041c7a58df900d63d54002829f195a05d42f780b7093a172408785310a723d04011817f1206230c1fb8f4d0a12582c48c82da8047043c2988001016e17240ba81071e9617bc011806b1eaa328432c8005053e32b40c080f1178e240c79f88c307ee3d340ef87b500f1060629c8f411e9617bc2ac87790aba156c7a48dc1180e372c0b3931a821f000405b85c902ea041c7a5802300d63d5465084110cb21264052810f11323d34424890f297e1d9498940b782ea00040838f4b0bde10440358f550cb21264002829f195a029405a8f510a6637c417b89a3016e043c79f885110ca240c7ab8f4d01e2175424d877909663d24233823b047a3d02002c17500023d1447781070009) (q (ReplayFast.packedGroup 6 0x210c44382b70dc23b6203dceff1e123c449da8e3680231ea4008807b0196128414f8319061a1bd412386ff0de212cca9282c10902181a03dc29f00220c5c37d87c906320c6c22c81430536067437a807b0dae16fc2b68c3d18b21aac62d407b853e0c5c18c829b02861bd436b8dcf1baa1aac6934011862e1bec3e4830d0baa004422c814302d21eb4251840700f60a7c1f9840b0225004626f83170df61f2412280110baa3b6216ed543108a0bda008c8ab0b9e17542dd8319062e0c3418d82dd053e0fcc20581131e163cac29984e50836134c74396eb1c3a00f47228abf268a2a8474c812b00223bd220dcf2b1e160fcc6b98d710f9e106a272cf2b1e1616ec28e85a90ed2106e55e8e44848b137c2ea83170df61f2437f83191e0a3cd479c824508361b641f984e51ae2144428e95a11aea2a3c3128f190872360a272c5cf09be1754782841b1e72091479a86d907e6139426596eb1c3611546b344e59e0a3c8c378870109f239fc2698d7089bf173c2ea85bb062e1bec3e4830d0902032c029807b019a102c26f8e7f1e72386c1498e4089bf01ec26f8f2f1c8e388c745965b0262132c217842d00aa17a45db8eb489bf0fcc0898e451c3a3a1c26bc1312689128e122841b07e6128a12fc1eb15c2097a26ac4a1093a16fc11b44cf8bf224dca5344c783665afc0c743db87522bfc0c743d987c20bc21b7c3d906de0f6c06340b5816a2d82262ccbd19721f3465d44c3845a292c63282b1190112f65a28d610346310a25bc35b2cb20b92257c45106c912a60298366894b50441b344a38db23622022c0450446126609894d900f1125e2df8b2489272f4495d436580c2255a0f4cdb706ca36a2049c49f07be034404989cd0d75051e242849f0cc60424142847f0f96277c51981e92bda29441ff84c3098e2dc41059649262e14aa084c66319ee0794346401182ce0432006c011001a5b0206fc20d009604f406f89cd286a04242f28147286512363b885c30dbe260c60383ad1ba5122e12b8254890f12041b3447b96262fc40418b9088ef572c9ee447181522022237d59b2a850006000971c88d700045cf445f8002398a22ec0011cc911660008e608897000485a443f80023db2143c001050d10ee00090fa884f0004878441980024382207c0011ebd101e0008e58880b00048544401800242921fec0011c990fee00090a087ef000485143ef8002426a1f6c0011c950f960008e4e8753000487e439b800243a21cbc001215d0dee00090b086eb0004855436d8002432a1b3c00121990d8e0008e5486b7000484f43478002397219fc0011ec90cde00090b8864f00047b3431f80023d82184c00121750c1e00090b685ff00047ad42e58002425a16dc00121650b660008ff685a3000484e42cd8002429a15dc001220d0a5e00090e28507000488642818002435a13fc001220509f600090e684f300048724273800243d2131c00121e5097e0008f6284b7000486d425580024322124c001219d09060009098847b000487c423b8002437a11bc00121a508c60008f68845f00048774213800244120fec00121b907ae00090ea83bf000487f41d3800244220e8c0011eb1071e00090d8838300047ae41b3800243120c8c001218d063e00090bc830f000485f41838002442a0c0c00121a905fe0008f6e82eb0004860416f800237ea0b5c0011cbd05a60008e68828700047334137844a1b5c15e410f8b7e5c2a085c25701421a0a07bc021002a042203cc03900f102d65af87cd16b9009606780b5004a042c08740258002120c25980cf016a009423893f50ab201f407b974f0d32042c7ff891f0c2a113c772410b8002033c05a855900fa03dc0408483096659549cd810b026e03b48664137800212340518699026e43d420880a514861e74204875b1566486c26e8d8917da56242c186a8826f1a641f987ad0b822a92085d39b019e02d42ac807d01ee020424184b308de5d3cb2a8699004a042c12d857909c204dc0a183f30b8235e20a1c001221643d412b8908826f000420483a52d760ea428798050b2230bc2e082572215043e00096550ab201f407b80810d3240241f987ad0b82173c552410b8d3259540128a430ed2156403e80f70102042c007800121e2442c62587ad0b8215ac6ea410b80021da40e0810a804b156403e80f70102174c012410b8002562442185b711aa5a9c37c910a816b0004b2a855900fa03dc0409003016a1da4085800f2209042e000879d0f2210243ad92151ace094c5f08ce50ae21a2c9cd8d711b02108487740b5800259542419003096602d488280a5083102d600084832caa5d3c87c900304ae02c442185b7028217a4243945721dd00960008483096611bc246974f2caa0094085825b099604dc05a9005021e13b432c8a7d123e3fd402381752b0102d60008483096611bc12d84cb2caa1234012974f0d32028c0a1865904ae02c4421883b0b6e24540a087330bd21c3c243817502a214ec29f853d016a34040b48dc90b1a1acc6ea86af04fe4f942ec84391ab2396c0754169897a143c2898313063e206c56d8402816b160405a415180021964b5f8897082243aa05ac659090612cc246873308de096cba796550d3214ec29f853d0b0a160c35986af04fe17640a88c35189e316c01693e5016a144c56d816e82a3065c0a8816b02d2) (ReplayFast.packedGroup 6 0x3e1a118d4110031084611880050ba60842118c82d1f6607b47db84951e8a028c00c8231049625243c9979b0d1e195c30182dd1f5908c64168fb30f963ea47a28e071c0607b47db80190cde2b9ca0887f51f5a03ac7d7422587e6044a0f6c24d038106e624281c103721d7c333831a837320b40e08fb72a2e1f24066831d061e0f841eb8fa9048e2a547d786230dae18546968d83054e32ca0bfc7ad1b71050e3ba825306a903a60c681c3139e304205dd4111f5900667ca801928b203a200cc1b9037e0cc47d4801901763f2436b826d070d02ee7a280bb0662006400280411f52093c0e080af1076234442280e9037e090c05184850f263edc7d984950a6616fc11286d713c257d446b82770cae1a9c57d868d2bf632ca08fc5c9194903a67a281c103da047c12780e92c2d04de4f18fb8823f047c7d48041017606e409b831f064e05fc21f826919ee1da4ae585c315f2394c11886491f0d04de1268fb6823f01040df829f049e00647f9823f12d202ba05dc1c10176121415f40e99086221c08f813681770cc47d481c1049a050c0dc80e9070e1e74a2e8e130cce19941e38df91bee02ea1e3c331037e090c7d4824f18350e1e0df82431e925e644ae8c6a866303340e0425982723eb20dcc1c1019a09347db81b9008209647d480af1086221c1f5813683730b640dc824d819a00620dcc0cd1eaa0dc40df8fa9048606e412686d704da31aa0f6c0cd1f51050e37086d71fe5047e1f98fb881d308442e48019090a3ea40a181ed1f720fcc08f843f1fd602a425085c10dc22adc6bc8d870b52173c6b3851d0a2e148c0cf80051ae256846ba8b491a7a1dbc0748fdc823f0fcc36c8d8714be03442508ab70b52044c6c4819f0fa234f46bc87131ace147428b85231ae256846ba8b491fb203a60748331089e047a075c5bf01d507b67dc80192d763ea4204961904d6090c0f6823f0dc22e420f6c6d917863eca0a1c0191f52290c0f6843f02fe050c11841ed8d0e00642428fa90152128423f853103da33f21aac5c301f107b65218769049616ec2e7800501f23d547ab8f5102870fcc08983ab081103e6af78562819302a401a956d078e1dac30b96812b4100667a2860f01a23ea40e680a9006a127c331956d090a17242e785d500323eb407c84370b125784ad08a1d0a2e146428380c9148a0ba413b8143068e1a4c9be83552cf609ac0f6959486ab17a41259589107e22ec3668843110e4df424f86632ada3ea4381872b06aa0f9c15c864b05690d1e30e92fa8287198c2428b6f0d1a092c0a140f98b76127c3318485078e2dbc346837f0ed20d1c7eb844f01f1076e24285d30f22076a1a3d54310824bf4a7f8abd046214c418dc0a9094211fa083c1070f2202ee2e780ba85cf173c03542e3844e08b48ea41d18bde4aec9d081d085c3121cc0a41078f2e00d4241849d0a8a11fc083863485bf57ec0a542cf845a258211cc71b0f3d06c6aa18ef126fd061631086c481d714cc26984d1099a10440518abd2a86210c41d8841110e22a499282cf10da197c373891b1056217449881b10ef606bc0d6969104a6045c0c280eb04720e1c19d82f3044604d215fc5d319f901ee234807a82bb11342fc92c11962187c37a8a95063a25ac0cc4019819a00640ae94112b42183c1218e9500a60a6e28b824582e21d320aec15d0402073433180cd015212244a78b6f086a1a320aec0190cc6128405484890402253c34695d909c61aea00cc6630942122400c801500ea01cc06086c713d210c200cc4a1003200441bc4019891210c424486630d1a2dbc14880cd003201541368b6f17c60e7cb3b815d01860ba2108c48519fa03420edd75704965624533883f08f222ec46d868c82df128405484b1156d05ae60b8d872c32342a0b4c0b125fe53fa0a1c5cf0baa17242dd8769028605ac058884125fa53fc0b4856282d7173c2ea829f093e198cab68035090a0c9c7e68fe71fae014cad086e107e628ccbc68617077e141c4fb4143aa86210497e886d1086221c021849f02865734a7f81698a6207341184143864e3f9c7eb80750dc225f207cd7f11fcd007602880f9042200745324101827e5a8a04dccfb16e22dba01ac0110b9260543d48485006a004409c810101360b62080c319061a00d414f82470de2121437f80110272181cade8621058101ee3db81da806b00442e48139093a5304065952505b2101c22f9457068d004637f86f10f5200d400884850c0e01ec0b484850202050a0b4c07b006a032c20341438196117a080c6dd0bde120c25880cb1b9611642df816a80f738143d48319061a0a7c12386f10dfe00d400884850c0e120ca8287a9045a0404782807b1dfe3c242ea85bf0dba3292080c319062e0c3418d845528d250bc7938eaf30220b84741409b82de101ca49845e80af55e40e64011806a54143d4829f0022127c37f86fb0de20c5c186870105be0b8caea84b32ff6102c2dd87c5057e026c05480cb1db216a43cf87a30cc60ba4c0e80c30d7658440ae816700ae04045f1409b8df60c5c3e28459080e05a40b58043013500d6a8287a90022127c24080530402575425985bb006a032c625845907fa58540b54035853e00d4068409b8a6637b4ae6403586320c3414f8247057e1bec18b87c50dfe1bc4173955f2c2200d402a809b0c123a7c1748277015e))) (q (ReplayFast.packedGroup 6 0xc741918319064a08d420581c701b21f1c3e18f9b093a22cc02d40d980c654b4b0e8c4b09960c4418e832306320c9411a840b019608cc1c185bb0b521da416c856711e621140568041060d018e18e831906460c44962820904660894031848501b21f0c7cd86672f5d0366031831d06460c641928235046608240658311258a0894205848505b20d9c21580d90bea0c1a031c209019601f40dc831d06460c64192823504660c4496282d9044a001404c840b08d610340ca806313be1d2c10586eb0e3e1f0c06c842b0b9237840a7812081b30d9caff9449089e07f406c83a8844b127c36386c508fa11a421582f08383483c0ef8283199a06420cac40d17fd053e0a7819483730c7418c832306224b14aff80cb04660c9411a809d01320b640dc85d32e2200941d4829703664e6c5d082628373595410385cf1556082c581802d0e9613ac29340ed8906174c07684b2835309cc9da842681df0a9c64a40d9847a08940ef40d783d6033c059823d0032173c16c83a908aa076c0ef80298daa00a2059c01f2caa008a00fc0d9046e0a0400c81a905b200dc056883b118628a441f88551066034405994a116f6156409c830904f207ac13284072c16007ca5f860b18f20e5c00a805905a2035c07741a985b202cc4d3828082c7121c259407f800e14d43a185030976157c0d5807f0ca9054629a8415006e028c042881d034e12e4add411d84f6087415b40f9854e0fc440f80db825e584a06cc01905020b6405992c705b2036416c80db1076125429980a302a203e413985d5090e5d3a07cc84125fa611206dc84125fa0b64051853310765afc02980db06b6058c9b2840481b70b6441d884125fa14ccc2280db09964e0c02a89a705b2028c26381630321036eb2d82d881b3028c20896c12d6d02ce06c801905020b640c08231023a036400c828105b20604059857f01b6274c3e381c70f5a1b541b384551b71036e242857f01f2126c06d81c6823b036400c828105b2060405984852822090c07c849b0fea071c2bf80db823a2adc06d825481f30924260825481b3060407c826900320a0416c80b3090a14cc01b8035015a16fc41d95cd118623443b48a2910ea1a3c34982492fb2199c33280d9092a2fbc26784d90b2609ca07cc18100320b6414080f903520c1c1b694e11076230c0dc41a9830203e405982d90032028c14081c10cae06a4133823184aa13043fa82488383129424a85330822226c46381b98fea28a412441a9890a1a4470085e92c7e0d9a07cc1c701660b6400c85bd0a6600dc550836c81b71b54116803e81b3104424a85330146225c0e3865715421a4c134836c8177096c127830881670604416823680ef1154c1d4019838208c411f8f45037202c442092fd00ee02ec00c8fb32bba3eaa00ccf45066202cc06c81b903525a2405d801904de059c36e8baa81b308fc03b8e0b1e8a06e419880191f663ea47da8f8704b200369da85bf02fa553407c8c252c7620ec43488f701b2036c969800d035a05341ae86cb11465acc2cb88e5091e140212cc0191f6a01dc7d9823f1c163d140dc8b76849b20ec42092d310da51da11fd8131f6102cec098fb11eea02ec12696a51e8a08fc7d681b903524e8c42185b72bb217a4059825902823eda12cc0bb06621b3c7e2424d81763d140dc8077049a3dd49d1884125fa61147d9424d847e3eb41008fb8847f00647da8f753026136c7a2423186623ea209bc1372bb1070e2e99586835300647da81c31e8a13a47d681a9099617bc6014211892a5e3457d861304ee2c420d4c1a9099601dc19880191f823d1c7e18fc50422001411f82311f5908fe19880771f8214cc7a38053301a3dda118c533092a1964051841100860bdcb608461108a22dc05786790851084619880191f8606a47e284e91f5a3d1c0dc89088353132c7a281a9042208047d681b916190846b8881b9042106a60e18f45037200d424f84cb090613a427584e11f5a4c2c70493191b663e1c2f781a883873d1426581c2842301dc00c8fe915ce3f8a0f6c6df1d81070e0dc80771f662b9c7d841b9866200644a68fb4835301dc19880191f863fa455f8ff080ef01dc7a24137a5825e3203bc3310176253409b81a9026e01dc05d8331037256f40e196f31f79070e09b8077038606e605d8331081e0f7ca34844f067d04de19881b9026e3eb406881c3ab7a0a2405d4137838202c403b848107ea06e49dc8137038600d42e480a708ad070eb2a81c2826f210c4438136838702ec7d393b51f3d06e603b80bb0662103c7bb95bd27463ef441f884111764bf4b3a8fad2caa08047df920f2f4a0f4203bc0bb066201dc7e2840f2b7a3ef482a8fad134e34dc9d98f9680ef02ec03b843f2b7a3f74a2b825880ef02ec36980770162210c2db883b1f0e06e4b2a8004837302ec4d380a30a725afc05d865903da0bfcade8f9c80ef02ec4d386d30cb2127419880b1108620ec2db891511865ac47d685c900ee0344a7b81c303da063427d87ab1f3a18540dc41ed817619f4b5885e926e63eb20dcc491088654dc35b407b8b9a01ec9dc40bb9f6a00660e080cd003202ec7a282111f7220b47d981b9000a14cc7d481431f5617041f980192a86075455f88411eea3e1c436960728fd06e60f68fb7105a3ecc1088fb90f5a17047d48f45037208c47d68abf05ce) (q (ReplayFast.packedGroup 6 0xa612b825d066d008e24585ef00860014001813d0baa000401a80af12664c2c4218841089e132c2db92fd0a4e5ac4011829703fa0f7c35e850704760fe44024023800a010c05788430b6e5ac4001813d0baa17bc98584cb0a5e1d142938887009619bc00080530dba4c1474d86570ed2157c140849f1556372c0478d0111c2077430387b72bfe1bf409340058002007c24f80190baa122c55c883f11764aec0b1400180460b6400081fb050201bc0148005019e02ca014c00309da014c06780191d2a00a4a7c879101ae11e40f784532cb2076c1844029884e5fdc21d400580de07ec14082d90006014c002801908ea0b6400280190006173c0298e9501ae28a4462883d2a8609cc014822e80df000c276806f09ea0602037c1fb2caa0344002c5cf0006012c0e5806f2bfd0006011800103f60a02000c02305b2028c0018053000205b46e18531000a006474a94a104bd001600185cf14ee1e6c276838f0386012c09e97510395000601182d900060004002876909e2066a002c2d90142196433f400380060014011406d87ba0ee2002c09100320b64002849d0b9253041709525012e01b4200409785b2515c2f7944506b50246002807d0166024404e84050f6e025c20086630fea229406883cf058629ea04bc09d000a04e4168807d03a223044228096813b02740024091800a024404ed811013312742e48162812f4b1c16c40918b8600142e4813905a21154048830308010246002813905a2115401e85c900fa02cc00184850c920b640b886c1258e51241ad8c07107e18fc9e7406d930e10ea027c1830bde09ca002c003000a008a00bc6d502fd0046067801e800b08dc002824106ce603c16c4005846e01b40028011003e03cc16c835b003e312c265965a8023004400c804f1895004600880970902107c16c80250892185c100849f17de4d7414f8091099657649c18549002a005c22383470a2e146404c8cf10bfe33dc25f82c305d1026601b80ad10824bf40c09845038d025e002835b04020b640ef85bf007214cc240965b2b9a132c3b8842d270610ec00b894e80db000c01140058006008c002806d009f132c02782d901230244067965b07dd024600c8081806e11da027c20109960b64027965b0809013e29985bd276a55442008ae72822093c172400580da0b642658003009e02041fd8005294a09fa040c4130a6616fc0409551059902069ee88eb0b7e14cc05196c12aa21002027c481009e10c426580030c060204048965b05c90246265804108ed02060408004809f000c02780550032007c040c2812cb2061a036c24118960b64023d4fb0031000e0fd8002804b127c0b140039d2a011c00c8281004a120c01a85cf2726029c16c84b7294a04c40c7800312a209f4165843a808f4e6c012c367008e01b41f78025003200f40fd8e9505025be41ad40258b9e07ec01282cc80db033c00c8367008e3a541ad84512caa0fdcc1d82d8808f011c067836700da011c00c97fd05b1011e068806d06ce595474a82d9008e0204aa1883f1176024412b89092cea0ea2048c0470b9e00940e940478102173c01a80470906127cb8882d9015a210c41d883f0b6e4b4c45d80910426117421d81830ec2113c2e082db0392204a048c49f04ae120c98296750cae08f46d9876106f5020620c81fd089e17bca2482d880db0d9c2ac81fb00da024404b807d01020a5a04bc09103f60b642e796552a8603b44218841115221b4aea8025014a0aec14187690f3a17041f9839b081206bc1298bdb071a15c4561409185b2006474a9723026206c40fe406d83f60b6474a80cf01ae5c8c00c4063a8ae0602026c31d06460674031806d0622025c24d80f32c020b6499b85d50fea5d3c555816308ce02640268123013e10cc9f48091080602f40f8409988d651141728401134e0b3204bc23700da018c16c8097009a027c0958099036e1f2c2df809d027a1754555803301b207ac12d826305a21b5c30a95df02ad03662df853303aa0fb41f782cd06b60f94a2b80ea813b16fc29993dd2aa223cc422886f2a8606ac16889cd14ad0266026806300da312ca9695fb013e4cac29082f8812f018c0368097189654b43c7852105bd025e3e5855900c601b418e831105b2048433782370a6616fc05d93370baa5f6496580ad2b9a21043b4871110da21d4231967b0f92205c1f384030722025c0d6837106be2f32031c31d06460c6419282350466032c18892c52bfe018c03e81b9000a0364a2c81410176132c2ea8aab013a0264105802d0a4d02ee16c823727ba23cc42295430176053a0a0c0cb00fa06e400280d900c6516418e8319064608cc19282351896132c0298140829f0b64573823682830b6411b85330b7e4f74aa888f307de5bdc17240d9819601f40dc80d9000a018c119831d06460c641928235029e312ca968481099617a40b281390baa12cc26a8955016256ec42185330b6e084c15d81410475059606582d8829f032c06c831d06320c8c18892c52bfe08cc192823505b20486235836702420cdc20c89a7052d0486aa194491086113c2db843b2dba0f6a06cc06304120c7418c832306224b14119849f0d8e1b1423486632ab20594206880317fd018e18e831906460c4496282090466018c06c849f0d8e198c0b240d9819601f40dc800500c654b4b0e84810622) (ReplayFast.packedGroup 6 0x39c20c3c0632285061603182948307018c8ca418180c640920bfc063080505ee031840882eb018c205416d8022078a0b2c06304e1058e031826c82b7018c901415780c644a20a7c06324ad051e03192588287018c89d414180c6481209ec063048d04d60318242824f018c8ed412380c64762090c06323ad045e031911c821f018c8ee410780c64752019c011006503de0c68000817f02fc00040c381860002062c0c5000103ce031905c81e3018c82140ed80c64182075c0632021037e031905881b3129c00040d78942000203ac075000100ee01d8883110a21cc0e740d390865a1441f40d180c6547c4ba911c819f194c51440cd8c1e145c3a640cba2ea45842609020817b018c16740bb80c6334a059cbf918cd02c62df906881330f4c1eb8099051502a6031828c814f4abc0409092814b2dbc33183ab0d19028600095d909021284259851d2abe018c9b9952d0485027e031826e813b018cbe8409ba52e114494240998cd2061204bc29d000102561899478812714cc5714091afc20002047ca8b011636fc3ea8dba81171f3c3f08dbc80df285c516806f0fd61f8c6c2406f945a361c3f88dea80d30e4c51b40658b0e4b1a031c0cd0001013e3018242809b2dcc2f79758809709bc4aa8b7c8083335c539904e805b42140bd905e80532cb458c81a51655009e840904101164252012c0010022120c23886650956216c2a285c7156a00d408340238002032c00c401fab7a000200dc0cb000100460548000801b17a41258a2e800b095c19e400390fa0a1a000c001001a007c0678005001a004400d82d90cde000400f80030ab2014c12d920f052e010c2f787710db619640f489c501e2113c125802902b607f200dc2d90cde095c00d89090002000c02981a880370b6400180530506009c131401185b2006c12a8001001a004200dc001001a007c00180530036008c03184268047008c0218013001a001405788431082221c436802507e6071a012c1c70002007c03e800301ce1b84bed898b2dde08ac15c821f022e04d442c83630129008e14f800d000a000c02982730dc20fcc05885df26d1006e00180530496093c129818106da0d9c0009543107e22ec0218013053e000c006801f027a012c002801b086e113c21295db0bd217b4265897b2cca06cc1ba861509220704aa1883f1176576c42092fd1076230c29b8abf00d1006e000801f060e000c0ad8248801b006c0c0800d00460b6401286db0bde00043b88043091653cc34140278db617bc0008771159d003601182d9004a006c00280010006014c0c1920f009e1b7412b8a2f0032012c09e94571d364c2c0ef87792faa157426583df247e5994006844a804b006c01182d92ffa033c00c401b893e001433182d9005a006c067801908aa009c012944905b2010c24280010bd217d434681910ed20a142e1806e804f033c00c845500020b6433184850d8211bcaa19449108217a40e392fd0d1a33d43b48af902e9006e01682d9090a00042ac800300825d3c068804b027a5cf435e96490a220134032801b0e560bec1e6401b80061214068813d2e7a00042ac82d900965d3cb24851100ca0ce42f48507105a198c24f805303fe006c013809308fe04244b940658bd2085c06981fe809b121406896490a0e5d3c28b851100065cf409e8663000215645b7868d068a395c00d8092808320b416c802d008600043318485093e00142ac80030c1e16ec068813d0082550c41f884111764bf402684cb00ca113ca2485e90d1a1da44e5806f91165732032c1fd03be08f44e3827c809b108c2b0844f0a6608f2020c003027a16ec16c802d0086198c24280050002014c04d8b7106a6092c135868d17c6132c28e83b113aa55c44ce955f01ee037c227837a805b0014001805304e600b412d86e1008202640018053000a09cc000822f0b7a14cc12d82d901a204f40a182790136308c1a940418006014c12d800504e6127c331956d05b212140008559006a1624360974f01a208bc1f9804b027a5cf435e96490a66144428b8507028609e4b3281bd14b2065c0a3943d188900b60018053000a09cc00082d90cc612140678019005a4b1c3608841045e4bf4ba58af914d209e2016c00300a6033c00c82d903d600941848041289d0096331849f000a00d40018cf503de0624b578da4800b175401680250006014c0168005084e1fd40f585d50002007c13180cf2fb2096c26a85df00c900b600285d50002000c026806f003e012c09e80cf05b2010caa1883b1082230c46892fd011e1fd4bec945909aa08dc29995cd0ac21da4265846310ea56bc29385e90e9200b4a6381fe811f000400f800303a6485c20c80910dae10ec51f8f170436016499b406f971e00140c0404d80de00640678003027a012c00080050baa014c047806328b25f643c987f510ea11cc231804d04d659ec2f080bb160e132c1cc81270a4d018e16c9543107623440488063087502460e9800100065304b248d55042613ec08782da811f1754307818080df0b64002800100fa007c01e845503021214331879317265e6a002c005019e0b6400c94a1004712a4001400585b2000c0298367000a000c09e866f0baa000402980430bde008c2068029015e24cc9858843089e132c2db852f2d621d2403786dd1d36157c6e5406f800607f414b8bfb2e79))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4005802707e6011e0a586e10e3a26846424027804e04c4065403b805a0284991803900a600d400d8019045a04d400581fd03de007c2ee939f0c3e4b041b994950622600c19981df06c20a342d49021013a2bba01cc01b003200b4116800b014217a406b8201008e00e4820903f2baa40ec12089048073011c01c820100a6006c00c822d001602842f4804f2102405c01d907c809f00b4050804726460804005801b003208b409a807503fa007c30b939f292a013c13d87c5013e09046388c6f18da1f34829404f814200b402381fd273e014c00d813501ae5754122404780a600d400d802d026a028406b82530c1e011c1bc829b03dd00ee128803a807310dc023800b005a006c00c80531afa08b49758837110e00e2023c201014204e41474039805a090400d8201003208b400597db20a500b6023848100aa10bc265939300a6006c00c822d0142180c00585e9201e04c401c828720fa114c06782c5212221ac100802c8073006c00c80530142002c116900f026200e42408055085e132c9c9904b09ce414c2ea97fb20a2528c82481fd03de007cb358515092e4132023c0a10c06002c24080d70dba1b8425985d5212500c605f80f48017014c00d8019001608b4023804f028606243d4803100aa00dc240939308ae10bc0ca84cb015a020441d818d118609245148186809f011c00d8019001608b40188055086e4e0c06984cb272602040ca404780620154240842f02de006c00c800b045a050400d8046806300c4005801b003208b4113811704a6006c00c800b29f6013c15f403181ae5754050800b0036006405e822d044e045ca7d82bf03fa177430493230f5207bc1b980d110824bf443688430b6e17a41158445042e03340968030819b01d400d80190262120406b85bf035605e4bfd8137018d002e12982c300a6033400d8019006e02842f48481024202b441f883310aa4bac00580552706132c040849901a7050c00f818c8017006c00c8481014217a40668053058604840ab801b003200dc056883f10664bac42092fd108616dc41d82c3019a028c05085e9090204c4042800b01a6049c0838445003e085c09197fb2d82043a069c2c30036006401b80a10bd209040694121806e06cc0ca813112ea20fc4198855010a001c03c84cb085e0154090825d01a50b0e00d8019006e02b4161883f1066033400d8019006e094c975804f029d0b0e41f88330036033400c80370ab24bac0278140819b094c066410b82f2077a066c10b0586013e0f781fd016e02842ff801b009e035c01a8053003e141ca148af302ba05c406642c380a6028408586030036006401b85e901ae0b0c16580ad1086221c1669121049e5f64bed9160859b006c00c8037015a210443680a10c0617a406b8131121a5bbcbec91ee8597456448691e8858700dca0193548217042c029801b003200dc05085e905860b2c02a938309960b3441f80ac859b00dc419885526e212648ae42cb85962434a7d91ea85974574a0291268587014c085801b003200dc050848103fa007c161812b026245948b580ad0102210c2658887085e01548938361049e5f6c8b942c3803e042c029801b003200dc05085e9176e0a1c89391f323ee3ac405685330b7e20fc42095cd09ae20cc42a886d01b6021496d800700be0f12143c48100aa4e0c0b7c0910415042e029801b00324ae441f88551066095c03180a10bd2001401b816f02622434042800700be0cbc36e936d1376042c1f48787111e0a1a0b7c01b003202842f48005090244dcbfd913480c74ae498381ec807704c401d81ec809f018c027404b80c6012a020c063008100b6031802c80230044504400182de000215fc06305c50aee00887628423084400042b79d660002150c01107b104de09b800082d7018c0b5429f8636000200ec011003901ee03d8000853b0dbc00040c981920002074c0e90001015e02b8000852f00441a3415d82ba000202dc01100b501ae031806a820b018c0088104852b018c17542918022331a147c011129d0a3603189f8851300442b7428580c60efa141c0110d750a06031881284ff211c000427d80222ada13dc291000109e603189b284e75a2c000427191b20002137c06314b909b650e800084d325f4000426793320002132c0630eb5098e008872884bf0044178425b896a0002018c0630061096603182a084ab018c26e4253b0260002124c3f50001091e03183a48487004434d424180c6255211fc06313a508f60318bac8477150c000423780c64b9a11ac0110ecd08ce03185c483eb018c0fa415980c60562118c063060108be0088696839b0734000422b80c660c2112c0632401087e0318afc842f018c907421380c65f4a105ccfd000107fe00885a483fb5e3400041fb802218e20f8d71b000107bead0800083d70a3c00041e39c320002094c1290001077e54a80008327064c00041dd802218ca0eac0632c31074eaf0800083a3004430e41cf924600020e5c06312bd062e0c58000838f018c93441c3955e0002063c0c700010306060800080e701cc000407180e200020e0c4ad000106f6031918e8373018c82f41b780c645020d9c06324c106be031925a8353018c932419d80c63baa0cdc06324c5065e031905a832b018c89e419180c6499a0c7c01108fd03d600880f4831b018c89f418980c6) (ReplayFast.packedGroup 6 0xd4403e414b9696020c6444147990a1fac65d414398562d520a0c1410fd236c46e64141968e020c640413d82f605dc09e826517be2f5c5ec82c9087241e42699016827b05ec0bb826517a904e65988b2b05662c8a09bc311061e061203ec07d027904d603e813481930704064412d83a60fe2094c68b1429049e0e081c881330c7404c41238362005a090c0b713f904660e08eda822f4db400b410f9376005a083c493002d040e9ff801682031b7411240f3a792005a076d37f002d03aeabe801681bf014ca5140d980a624b2069c05325d503463fe8824819f070414540cd81ae5f62065d341002d028606c9600813b01cc10c408d83821b1a045c49d0b69016e24e805a811303dca9e4087816e3c6a032c0b71e41014e1168016808f0f5c1a4817480735a2428a947e802f00b422a80130072007c079804701da3a540cb85bf002e06e403286cf0baa367a00bc0d7090a5f6400b4047802607f430b801f01e607bc283802d08aa02dc01e80d70f523a540cb94b5297616fc07584cb00a612c42ea8517042e01940e68663008e09b414b936f011d019610b8197005a107c0dc81f50bde1b6c0f44053802607f430d802d08aa02dc06b87a92e9e54946cf846903721b6c1368217148e51bc3a4852e807300e4032802d2a86210497e8455289217a4a25801300fa035c00f81ef03fa011c30d81b3035253fc2df876900a612c42ea8517042e557c047823f04bd014ea248d9f0bb618ec64781cb1b41011e00981ef003e035c242866316de5434bec860f04da085ca93837f0a2e0a6201cc013003e00e40238065090a00b4aa1884125fa115400980d703de5f6410b827d17ee021c0c8819b0b8253fc5f587cf00a5021e36a8bf080cb3a540094039805a11bc22a944b0072550c41d88d10026035c0324047805a11bc22a944b0072550c41d88d10026035c0238065838e007c0f781fd035213ec30580652baa06ca032c01300ea00b4a5a85bf036e5c2c4b68182808f00b42378455289600e4242802d2a86210497e84552892004c06b801f03de07f4bec8613042e09f4023819100ca3a54ba7819b0a2e022ca7f406581ae5f6410b81910b82121413e802d2a86210c4118053050209ac3278a5b075a040a029c217032200b4aa1884125fa035c2e78517033629fc6da87cd29fd011e00980d72fb2085c0fe81ef0bd200b422a807d0daa011c28b955f151e08341a4813c808f1b94009403b81ae549201cc02d08aa004c06b8127021e007c24297d90246005e10b827d002d00960fb82fb02c9007622a802c802700b401280f10026007401c94a1035d00e60168451007206cc2f7802d02b2208201cc02d00ee00b4963883f10661e0409796fb04361144a2485e92cce132c42092fd117620ec461806114f21ea4b3a862d1e2e00ec05e81a9033a11040e38537020204a427d81eb1252085a00ec01301e200e40168143036e1144a254013805a03c40128039003a050c0ca8047002601dc0c64013805a4b1c41f88330f0204bc42092fd1076230c228944900c2004c3168f17007611040c3853709f6085c49480c329f900760a0801d008f00b4228806501e10076016845101e25124030802d08a203c4aa1883b1186264c00e80f1008e17a427d85d5005a1144b3384cb2a8620fc419878102560df43d484850a521d14a8a824b02321cdc19d883b1186210c4548061002601dca0b82211e2e00ecb6388e311d20cac44e82f300a6015c34681912d5e50a2029c7690f2608941ac838a808f03c40128039005a053c2288061008e550cb339449107620fc16987150c5a230c41984412a1e1e02023c02d08a209841b2824b0bd22dbc029401d803a086c01680f1258e20fc41996fb0281007601680f1008e007402ac45100c9014e016803d2946066a027c479282a50a200ec0f1258e20fc4198047005a00f422a846f2cce5124044808d020e132c2f48059025620d4acc817b04ca09bc00e8b82808f085c0788025005a011c0a792c70b86115415f85db1086512446a85e90c8620d411282650eea1fea023c061005a114410b80f10072550cb339449107620fc38a88c310661e0409780470c5a0b4c27f8440808f00b4aa1883f10661e0442092fd002614dc097803baa8620ec46184512892599c03085ed0c5a0b4c5368440804b00ec06f8039028600b427b81bd2a8620fc42088bb10da013c0d7802502a6051c112817d08aa265c0238216809f4aec016403b807200b401e845100c200ec41888c5010e022409780f1005a1144029804f2ccd014ea24802c809f00b4228804f091e501a027c71500c200b4228855909fe264a01dc83d005a550c0784039807200ec027805300c200b42289723288e03cc41888b9005a5c8c012829480a700b4b918196809f00e40a7803b028e00b406f8975107e009445d92bb035d00ee01d8140808f076c016403b807200b4b918061005a11440cb9447294a20c4076886111721d8414a8267030100e6c08802d8016056a012c1fb0049009e9e9937e80370ef41dd82fb013d00660bb817300a222ba005c019001603c200cc0a10902035c01a80390076006405b81fd003e133c333815c8033006c00c800b005a014c01c80d700765f6401383f3014257ec1168135008d00ee24080d700761754259403b814200e401d95fb00a6006c00c802d045a)) (q (ReplayFast.packedGroup 6 0x540188021005a004c0f781fd0a36202c0a0402184a6008c00586df0db24a3c956909107e601249a295ab190100562428041043212c4011800b01ae1f2c163834d04660a340ea81af1bc2077c06394710026008400a85e90dbe1b64088820103b5052e0b5804f00461f2c3ed87e702960b1c1a68233051a34c466181df0552004a0a5c2530fce1fcc24280230062052c28d81ef00261b7c36c85c3255905ae02784b102d632940fd8cbb046627c20b5c04f090a12c4020808b00461f2c0b58d9f01062d5428d81ef00261e0c0ea8c0682d7013c24284b10082022c011816b0fd607dc28d81ef03f105ae24280410f9605ac129802300161f2c3e882050062020c5a4851b0a4207bc6b8855f038d081611981d51831022e04582048443094c011800b00261b7c36c928f25424ab422885c319d90866011800b0996144c0f780130dbe1b6494792a12f4642420fac04f090a01042588023013e08140fa85210a2631340f7801304460862102cc6518d61f9c63741f58046005c129809f0082008c11182191a1633e4680855f238d013e01187cb0416013c2e485230a2e07d4b5d81ef002608b410242198dbe1b648fe4205840a31c463587cf18dd081601187cb03aa11ec5cb87cf172907d601180d70f961724291851704fa07d2100d17125624a3cc07909083f732f465d87d1194906360c68022838f071c228922883f30fcc0094069942601a20fac1ef002607a40fa81f70fa611b46dc41f796be36dc0418cba83eb1fa415987dd198507a601181d703d22a7c3e7814a83d335ac3e78d6c83b7094c8439285013650aa0ebcd671692020c642405b84be016c3e141d3869a05d20cec19d2f7633ac3f48d10809f092c020868f0d26384c38e82530f96148c02080350e7250a401180d70b92145c28e8ce3009e07bc26481710026008423d813b03970abc1588b8283935c940f941c784a6487a024c0492a8506f63318263070a17745b741b7a8520a0a0d8ca3d142106be1d1817a8357094c37486f30f3d06763d597bb0f9e1f74674419baf7a1f5a0cbc5c30525065618a832102e906460c880690fd61f7c6f7419180d236243e88d86831b1b840094189875a05ea0c3c22d01c9061601686dd242d06060b7908081df03ac36e80ef202d05be30981fc82db1c64a3e402b84ae00aa0aed72f2d410566aa1883f106604c407641578016411a0a9cb4716aa0acc59241458fc22d5a09dc247058e324c06341278dc2045a089c20900f903c611281132b1e452a04cc13b039901ae04c83d504e5019e186831702e9010607882410082002c12c814500d648d40119543107e22ec419824b302244cc17d8067245a007c0f7923b0072461c029845502fa27aa033c04308a24e3caf5806680d7173c241804100160964078814501fe3b4c01a81532476055c921806b157e049c8c3415781e201040058259008605140a9923b0f1617448c3980b2265054e020800b04b203c40a2802303f2007c8999723245901ae005825901e2051407f92432482173c24180d7247609f42e08abf0f5a01ac8c3414584ae03fa078c0f1209d04966478d6102370d2403e40f18016096407880230236412436e80ee8237002c12c80eb00450456075904881df07f430980d881c70aec14e408b80a6008a018c0310046022c0298c94811700c42588483090a119c011800b0116045407f80ef028a030c07184ef024a08a4159821d04460abc6b08c4319ba35ac0b68bd510360e7473783af0a36353c1b88d391abe0b5c1e5871305de1cdc08d92de822b00c4258848308ce008c08a8817002e051607780c309de0acc1578cdd025e2f5208ac485090612c40458145152204542e181b2828b022c24292428117008c2338483096200c404580ff802e008a045c6df01de030c277812504520acc11182af1ac2310c66e8bd5025e35ac045839d1cde353c1b883af0ea20f2c69c871305de2224415889f1276590c964814501fe3572045cc431ac2022c6b688170b1648fa097c945076a39ba018c0310962030c011812504120d3c03e4125824a12f458e81a5169d049609584bd034e0684623411587e62a443ed8d6c81c7054cba340318962121401180e31ace347c01881150546005a08accf3024a2fc2018cd671a3e0f0c6cf81571b6a053c0fe8daf00261cd410282a319e6027c6db8d67037e07840eb8d4305aa0cb43c388890c22045409781a516a231245f88031143d055e6cf8d1f1ace1d040ac82a319e6055c106813503ca2ffa0abc07d069e055a0adc1e50269038e2588483090a008c00580e31ac2345c0ad8d690fda05740ac881b1ad60a9466e816d0ce6358c0f2809e82db4a4495790930abe55c20aec0e30016008c242815b1ad218bc6b28dd70c76358a0adcd17029e07f46b28013054a337431383351ac5038e242802302b6038c0fe8d1d00260ac4664809f056233240f286271a35038e258815b1a321fcc011814f1a42038c09a8217056233240f2815c81c7056c011814f1a4212c440d8819002e0ac466480e3083a057631d8d1a824b0ed40b240e38046053c10684b10906002c03a81ef03be04942d683e3033204d403e81d702da0d3c4b680e30e8d056e01182ab002d0566037881b042d055e6b381a716a103be639815701de359a0abc2a9055631fa0a9ca890fe61f9c6b5414f841a) (q (ReplayFast.packedGroup 6 0x5400083490f9605d403b802280030004011800b0022006403680c52fe2004a00cc01b00460064037801480370044000802300da004c1f9800b0036008413a802308a24122008c02300da004c1f981330021006e000802300da004c1f9800b018a424436c8d668003008c0368013002a086c00e92c7107e20cc00d96fb245a022c00c802301ae00543e58001009216a2045c01b004601b40088019002a086c0378023258e20fc4198843110e004c055817907e6020c02c97f88107020c0e1401b8046005400d806d0026086c00e800b244600063e580152c3a0d4439c801100464b1c421888700da004c055817904360fcc01a80d700021a3c125826b056a1a5413b80e88037008c00a801901ae1f2c2d48049004601b400985a90022065c05580150436007400c800b00021f2c03791530856254c944801b02fa059c0a5406faa1a056c67b4011802201b600c802301ae00543e5807500c616a402d827104be022c037405b84fa064c02d4063829e07f2008c02300260fcc00897ee809301dc02d40218046000400a87cb00425874024868e8043359c6b587e11ad1004603182530016008c00980150436004400e802107e633dc04d86d904a633dc00080150f961a3c67282312c3a079c03685a880c7002c0118013002a086c008801d00420004024c26b0269007612b80628023094c008401980460054258806f029e07f400987cb2c3a1214018846908ce002c000821b07e600640a380c502f200dc0568843107e221c419801d0db200842e181971aee0124947808d010709dc02082b480931144210821318125cec8d3402184a6012200ec2530046004c1f9800b1af2260c0d192950f024a0a00cc25300460054258806f029e07f4009821b00620fcc3e5961d0016000424686df1b0e360433c8063002322d4837400184a61f2c008800102e612c400c400184a600443e58173000200661328bdb17ca1f9c5f040018b92000402082530002023c00881730046035c3e580190542005c0b288dd17320aac5d5401984a61f2c0088173002a16a40ce851d0a460784086826504a600440b987cb050a2f943e78be68003094c04787cb002205cc06b80150212000414485a92c3a1474291868f03c20ddc086921504ca03c2008c01d0962094c010801d002a1f2c0058023011e020c0bc80bf018600440c585a9017a145c28e814f0a461bac39081ef02320064009946d027a050c60281650339050e00980150b521f2cb0e868f04960da455c837710820e2490a408380421f2c011803501ae005404185a90e720d44089811180fa03a618e823a817b00743e58021004616a428e851719c600540a7961d0e72023c01a80d7017a063ca1481650082067205ec4792d56502200cc25302ee00640ec896c8107035c041408f8046035c00a87cb011e097c18e830f0d29023e00a87cb0b5258740b1827901760672010c5c9003b094c0748021002a1f2c011801d00dd020e12f8077863a0c3c03e401d86a21d2c03e86eb063a1f1200ac023003a00540298077010632fc3f78cba81071f943f48cb880ef00546438c890fc2321200ec08300ee00742e49270810701dc01180150f960f5c11b842b096202f404781110286020c5014143802a32a43f08ca6822305145ac40bd802a044405e87ed0fce32fc0418b62817b005408881f70fc632e40418b5c811f050c6cf408b8b4607ba03bc01d00ee022c3e596bb0046005416381df031a08b4262408b80461f2c04540778046005c3e58077039a267c00a8023045a1b84262407784a601dc825825300ee007402083e70046005c005808f25065624421888702064a540ef82770dc20ae2047c3e7005501de011801700ee413401b8041015e21044368843110e035c2e193b5016a023c94d40b58082040a03bc0410046005c2998077209e008c05a888300a607b205acac926c901de01192c7108221b442188870b7a02042658017032e00dc0ae93b500161f2c0bd8041016a052c03b968902ce02f40254077a2a601dc8ae414ba34e01dc8ce40b581ae023e03a86e104d1022e00982c703bd007601180150116004405a84c5011e1b8400e414784a603140558048818b41cc228907c816b022c0088015016a020c04740b580221f2c146834b018602d406282a9002d031659d8b3d0f9a2cfa008c0c50f96169c25880108117014c045411194421f9c3f18db4811700540d882530f960f540af828d0696091c0bd800b011603dc4a987c52d7225e4297408b833216b42964069869a0a32010c069032100563e58111002a0084258871d01ae27242e4830f04bd00860458021028e008a00ac015011604440108023029605ac0a3c053028d05ae01184b1053e1ae40fe816a8297005404581110042008c06b87cb08ce11e43af814b03fe19d412f827302d7148c00983f303ad052e00a84672a1a010404581110042035c3e58147033e052c6728d81013e51c40a086bf0c5a360a0a5c4672a1a010406b87cb02961fac6808dcb013e51c40a086bf152d052e233950d0082342c04f8de328e218b40a086bf1bcd051e0a38ca4828309c40af80c68223022c01081910a46008c0f481f70fa636e41858b60811700543e581d301ae01aa027d74f0a2e07ba024d29508a24a0a010c6e101fd0056011800b009e1214258804103ea022c0b582190296) (ReplayFast.packedGroup 6 0x5b0444b86ad00fd00863b69752803b07bc28385d5006a04b200dc02300220f9c00b845507d600c400d801d0262403a00ec02108aa005c01e80ed106222e401d94b5004e1094809900d0bd2007201dc2532095008612984550042041c84294b52039008600b813101de407200dc02308aa014c00b801128d2008400d94b500aa05248ae40218046005c1f5801104a6005c22a942f007a002c0919543289204c441f85e91066034c2ea974f14c2448400ec7931825006e129845528d205648b240118046000400d90210022006c12980013022422200dc0010022085c1f483eb07e2010c00d923f003a550c41f883310aa008c0108001247e007c06991608043134c098802100f20ab4a6c40218002085caa1883f10aa20cc02195a709a626ac0989723008a01e40aa800701aa1c5c04282ef043a2224308801f1e3d0076129800122d2007c94c97230045006e0088015301e00660009136802b000412992388023000400592268003000400887cb04c90006129800100221f2c06b87a5090a07443d1871b14a2008c00b86e102f60e046b3401184a60054008824b0046007400c801b03660fcc093401b8032004412580150046007401b80af10824bf44368001073e0ed41d8801b06e21da42e181690a6e394c2b3802107e602acb778bc117920f2cb2787048043060c04481a88033094c008824b002a008c00e8037015e210497e80010f96006411c83b500361da401085c3276a1814a5b802d08421b8a010c2530022092c011801d006e02bc42185b70002002c3b486db0d0617bc90f401d800200441da801b003a008c00b83f30dbe2f8200ec25300021f2c00a80190f3e1c8c392801100160ed400d81b920e60fcc5ee401981fe004406b800103a212c43aa83b500360fcc5ed8be10fb62f9a008c253002a004400087cb00321c9c3cf87550eae1d6401d8a9300360a7c25883828033004401d953900021f2c0108019007e290a00cc0150082008c008803b03e6006c023846909620064031814f00260e1400e404784a6005402080d7003600043e580488043094c00a804101ae004401d801b0f96000401080470093074411c804c808f00043e58a930031008612980150082008c01a80d7002200eca9c801b00421f2c00086ef0eaa034450081930f86011c25880ff07e6339cad48cde808f54e40f9804700fa0d3c02480fb0b4207740634049a70a01241db83c101ee4b0a024c253017a05c42a881dc808f07cca9c820704125e4c13f80bd01c60eda01fc2712a4d00ee00a80010042002c21e401b84a6005401087cb000206ac3778011075a0e9c1d5839501ae00d400d803b007e1c8c14b8467096201040b08de106d60124b0e9351027500fea9c81f30172031a01dc25300020eac1d3801500221f2c3aa80470391006e129803501ae00041d583a7002a00843e581ab0dde00441468069069201040f98723052e1e7c3aa8018802b000400a83a7002209ac01d82f52a72006a01dc0150f9602a40338195002200041d3826b0f321e2434486852bda00ec06b8023046a04a409d811b26a100ee0e680990191005600a801104d600043e580d7006a00fc025803b0e7258740cf8a7102520ffc9a88137012a031a01dc5310076008c00b800b04a60e0c2dd80010ed21b8402d8a8f2cd6115422981fd20da2b8c93b405b8dc2014c3ec404b807e11e4b378010807f004413580150076008c00b848501ae00043cc87cb04860a7c51c8665007e244c5ff403f802209ac026800103e60ecc0e5899a80771214011803501ae00043e5873b14863e6c02d807726a60ffc1214015802209ac00087990f121f2c0e6866316de00d4242956f07fe0322008c0010046005401f8011076a04d40298b9717221f745c14011802a0044045803a807f004400a803b0cc60e14242800100162c24052403b800203fc0118135045a026c01d83b507e62e0a01dc001004604d407f822d01360104072401581fe008c00087cb0076027c09a822d0096062400a403b802203fc01f87cb000200ecb1e403f806a002c0088023038200043e58093039a05040388073007659dc187808f076a00fa01dc1cd0b4200ea05ec2530742078c0b840938046000409a822d0126026e1d6804a8127286c1da806f808201b6036806f15e1023e39d83290d2a0f5c50d408b801612140008799006a06f401f406f85661d4a036cc6b18ba0aac62f404d833633ac68787ef1a19012612987cb032a00d40e080010dde1e7c14893190eaa006406781d2807f2dbc58489d4803312c41b540118046005c02986e100da0fcc15e8883107a4b1c008801900a61b84024800100da0fcc02682bd110620f401f800b258e115483a406d8dc2014c0088019009201b4037803f807e4132037c24f007e4722036c04900021da4828824f00da17048fc406d84a6093c8fc809323e9013663f83ab18c1006e06b801a8093094c41687cb001600048ef8011003e004c0c6822d195e01342e1811e80371f2c00d402184a600043e589b0803b0fcc1108ce480370a3445680c68033094c00087cb14861d5400c86ed0f3e121433281ff0075006639d80010f96290c7cd83170eaa006404f8799090a1a1c11a870280331f2c0008f9b1486064c03a80130eaa5f2c2a08011031a08b463b8c6b0546321200ac041030d004609a80228003)))) (q (q (ReplayFast.packedGroup 6 0xfc401b82572572032c4e18843107620fc42082770b6e234441988bb25fa036c95d92871e263c3c93f81ef003e077c27d923f02f216fc299847702d20f2400280210b2e1c4422d80030f5e59844a089430bd623d4438820302a100262ea80070046039c1f380090026006c09f874910360094155802700220d0c01481a71a5200bc6894029967600bc5994027800e008c0048013004a0acc15885d507ce006c3a4881b027e0facb8c80e7004e00a40d2803b00662c2c01f813880670d0c01780328077030c590403381862c6a014c027000e04fc187802301ce00a45ab8343005e2d02013c30f000e008c07381a7034200a41a180c318a600bc61f4025800e006c09f85d5004a009c0d381a10075009e5aa81a501862c7a012c5d507ce006c3a4881b000e04fc01180090026039c008804b0686069c5a1802f16b9006e12980070046002400983e70baa5c6401a80d70036009c02180331032053c03b807d026a01cc191820712da025c2bf8045004a0a8c0248047034e340451d8c06808f011c58940498a363244233820a808f094c07a8173076a2cc2012cd27034e0092022c1bf07d20fac1f880e705620aac02281a7008e013402480f51651013615581bf07d20fac1f880e71cae01341768bb301ea2cca026c001111224f436b87b2808f2ef407a8b3e808b00046958ccb1a4a395c34f89a51a2500ce00380270086006c011800900260fac2ea80e70ffa0114023804d05620aac0198d29199600bc72b8d128067001c01180e7034e00cc6678b29005e03f4662404d800e039c011804707d6012c0d38033009a0a8c6978b39005e03f468a404d81ce3424598802f01fa3352019c94b0065012e6e88d27005e0a8c6a48e571a01011e0238e5700922ee41518baa80930ac41558b98808f011c1558bb3005e2eea023cc15178a00be000802f037e04d2022c3e7004e010c01185d52e3200d406b81108087044c011403f928a00ce011800b0065004600380230012004c1f585d500160f9c0084033876a00fa013c01b000e008c004801307d6175400583e70066004601381a5034e286c20b894b007e0ed403682ad002100fe129817303e248542df80b1024649b2019c01b0046002400983eb0baa0f9c0618033019a082c02084670062115401f82b3030a07145c5403f84a634040978c068067094c061801b0046002400983e70baa0694066820b0082119c0188455006630d40978b7480670fac159818516ca0ed4610401b80460024009801b02260f9c2ea881707c2206cb8c8007006a0fc41f58029034a069c06080c300662c7c1598b1680670004073946f0a42083c11780f516da2d9c5bc855f0ef900a60148033056600ee0618c508067030c6144029800e00d41f381a102a651bc039820f01ea2e2c1598c06803717541f388170012008c009801b07c601dc20b81a5004f009c15982ab18e9009e69382a71949006e0048023002617541f39719000e00d406b823b00360a8c15682b10022349c05f807d034e081c012cbb901ea2ce200dc2530036035c01a83e70baa5c6411d80090046004c1f5881b0e8a205c003802500fa04d4039820700a225b4019873f01c21ed438185fb041611a4b5581e703ca4b0c1dc921702e604045d54025803617541f3881b0e8a205cb8c8007006a0094b5787b504b61c0c0dd809c804b03341f385d50036206c3a288170016082c234808d0f921bdc30382c08037035c01a83e70baa5c6411d80090046004c40d814f2f3e009c00d832313d2188c11680570022009403640278012008c00983e70baa206c0a7979f0e8a205cb8c8007006a5abc3db87b50b561c0cafd85e3053e12140378025800e027c028802480370f9c2ea9719006a035c11d80090046004c40d814f017e5e7c003809712da08b4008806d019a027a008c2a3056231da004c5d5000e00d400583e700ea1fd40fe81ef003e5d3c2868507004611a400487450e92053c470800f0142004440b93e50036077c1f18199008204144b6962f02ca01b411e401b87c20852008c25307ce00d400385d50fea07f400f81ef0a0e0024ba784690e92003c050800b0e8a2384011814f0a36119c286971900220c7400d80c30782010409780170052069c261401b84a607f430f8f71000e0f9c020801700da0ec41da8927013d004603a8007006a035c1f38329042a186404b878512da059405d806d002d003e0e78a468013094c40c881b08ca1d540ef83e32a2e048409697130f4d001e00d81570046014c00d802d07d20fac1f8800b002200dc00480ad107e20cc42a80d30076453477c8131019a0214003927a8013094c011803700a6006c01683e907d60fc40058011001e453c77e8f0102621fd49639283107e20cc42a8085000f0024003805d15be0cbc0b68078801f006c008800f00161fd4911400f8016008c00d8037015a20fc42a803b108221b401682570dba003c087802704ee042a01dd5a71ce5009e0058e75003e4b6c2df8f06801f006c016825700461b74087827703be05e40298037015a20fc41980db086e0fac0058011000a000c0428131228a00748aa400387d20fc402f8002800b000412b86dd021e014c01b80ad107e20cc06d884110da210c4118887108a20ec05183e907e2003c32c800506ae04743bb876d0bd603e430888f5036a249420a853502a2) (q (ReplayFast.packedGroup 5 0x11a01dc1ef0a1a01d4467896d00ca0282015c05300a9001600298110075000e001802a80d7000c26b4001800248fa01ac0d7006a0a5a034c00104a9019e000821680cb00d40f54063806a509a02fc0352851017600181ac80b7000c6b44059800631fa005c253001641ba02bc001001649fa028c00b04a60004943404d801600048ab404b8002002c78a40498002002c8d0404780060ad2022c0030579010e00091ee807f0004918403b8002458201cc25320f100ce0008253253100c60008064805f00048ff4029801600048f34027801641c2012c00b20e900860059064801f002c00090768013002405a82530002000c06b800f2546002401092950baa004caa1883f1066210c443808708aa014ca17981102465124b338a5523d6457409585e9099601640208117056a1b5c13b820b2542031c03d80270061003e0018009002e003c01286d70082045a007c2530002000c00480170042014c03a800f255e550c4218841110e21b400f8083247e05e4a64400f8012008422a800e804f035c129806b01ba009ca3f88fa804f094c602817f06220d241a68341016621e404f400f806a1754ba7801d08d200c4136800f2cce087c1a69374804b094c00080090042115402992ad256e048cb3385d503fa007c09584cb256214bc2df814f191d0086129800300160024016928300a6008493d8075003e4a2496385bf108621049a2888710da06b40bc82b701061b5c94740218016002412c81028013008400581b920e600241298001000600940fe90930baa421484585bf00a6323c1068124804b002c22a90728043002c0dc9073003e002683e80c500a612bc02080010016000c839803d2126018402980d301be20dc4179091110e230c15e82b50c4e214c220827712c5001e08b800384a6000400383e70046002413280030042014417d802500ea02dc0f7801f0a0e00e491f8027006e00a495780a7015a46f42df84cb049900a6129803501ae12140148799036d00a617d80e32f09009e00082530012009400f923f04ca008400381ef007213ec28382fb0006035c8449093205e16fc242826b004e23dcb8590950cc60a0c67b40278a6616fc1f38ac910c2158c0a6876906090096000800920a6001c00482650042000c0118037015a20fc41980d3000b00040118037015a2104436883b25a60bec02892a3000a20b491f402180120046008801b8002414a008c0010016489c0008011239d0036242950d001a33da008c46f004500161298001253216fc23b84cb12de51dc8d540038002002410b802300161b74001907701d6060406c400384a6000400482170dba008c029800b07d2) (ReplayFast.packedGroup 3 0x140078051258e2104436804b00ce007c00085bf010201ac02e84cb009a05e40be81df009209dc023803b005100160338009090a014c22a801b285e00140088007026a00bc02c800d009e06243a640078022002400d802b0062001c125806903de141c0fe84852e9e024428b82fd00c6017c2ee80350d25001e00881ef003611540048485145e001c2f4863b2e9e145caaf8cd900b601dc1358af48023006c015803e800b019c00d802b08aa50bc36b800700d20044019800500850046033801b0dae001c034824b08aa1a64029803d03fa028430989010bd2004400a981100310046bc98010808f088c1279617260e))) (q (ReplayFast.packedGroup 2 0xc0008007000a07f400f861300a60364022800f004e220c00e85330b7e2b249c88020800f1b7400040058002005c00180170002001c01e80050072014c36e85ef08aa05bc4804007805a0004001800a800b10dc00980010006002c03080f3000300240668005001e00dc963883f1066000406980568003) (q (ReplayFast.packedGroup 1 0x4540004005802e0014000866f0081001600380090016001400081fd003e184c02980d9008a220446888d3004a009c2df82108017000c00040098002) (ReplayFast.packedGroup 0 0x23000600040ab4003800a002c0094001800a004c0008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36840 : (runProg 6 (evenMask 217) (s36840,get4 s36840 0) p36840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h52 h70 h72 h80 h85 h100 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3294,(R Z6895 u70 70),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R Z4356 u120 120),(R (R Z7567 u21 21) u85 85),(R u27 Z945 27)⟩,⟨Z1650,(R (R Z5168 u14 14) u120 120),Z1650,Z1650⟩,⟨Z2585,Z5974,Z2585,Z2585⟩⟩,⟨⟨Z151,Z3545,(R Z7008 u70 70),Z151⟩,⟨Z1158,(R (R Z4575 u100 100) u120 120),Z7754,Z1158⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5366,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R Z2778 u38 38),Z6216,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z499,Z3799,Z7158,Z499⟩,⟨Z1353,Z4726,Z1353,Z1353⟩,⟨(R Z2194 u44 44),(R Z5490 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2944 121),Z6547,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4142 u14 14),(R (R Z7322 u21 21) u85 85),(R u16 Z732 16)⟩,⟨Z1513,(R Z5076 u14 14),Z1513,Z1513⟩,⟨Z2383,(R Z5739 u120 120),Z2383,Z2383⟩,⟨Z3183,Z6761,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3322,(R Z6916 u70 70),(R u65 Z25 65)⟩,⟨(R u52 Z999 52),Z4436,(R (R Z7592 u21 21) u85 85),(R u52 Z999 52)⟩,⟨Z1726,Z5193,Z1726,Z1726⟩,⟨(R Z2644 u116 116),Z6025,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z194,Z3591,Z7047,Z194⟩,⟨Z1202,Z4612,Z7794,Z1202⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5393 u120 120),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2815,Z6353,Z2815,Z2815⟩⟩,⟨⟨(R u91 Z550 91),Z3841,Z7206,(R u91 Z550 91)⟩,⟨(R u91 Z1389 91),Z4934,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2265 108),(R Z5548 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2976 121),Z6600,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4178 u14 14),Z7361,(R u16 Z783 16)⟩,⟨Z1536,(R (R Z5092 u14 14) u100 100),Z1536,Z1536⟩,⟨Z2411,(R Z5771 u100 100),Z2411,Z2411⟩,⟨Z3206,Z6801,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3376,(R Z6958 u70 70),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),Z4490,(R (R Z7630 u21 21) u85 85),(R Z1037 u116 116)⟩,⟨Z1789,Z5241,Z1789,Z1789⟩,⟨(R u52 Z2661 52),(R Z6082 u70 70),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u72 Z332 72),Z3641,Z7090,(R u72 Z332 72)⟩,⟨Z1229,(R Z4658 u120 120),Z1229,Z1229⟩,⟨(R u121 Z2100 121),Z5416,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2852,(R (R Z6413 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨(R u108 Z611 108),Z3882,Z7235,(R u108 Z611 108)⟩,⟨(R u91 Z1421 91),Z4984,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2294 37),(R Z5612 u100 100),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3052,(R Z6715 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z885,Z4242,(R (R Z7489 u21 21) u85 85),Z885⟩,⟨(R u27 Z1554 27),(R Z5116 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2445 16),(R Z5798 u120 120),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3258,Z6824,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3443,(R Z6980 u70 70),(R u1 Z92 1)⟩,⟨(R Z1117 u21 21),(R Z4540 u120 120),Z7675,(R Z1117 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5317 u100 100),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2714 37),Z6150,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3716,Z7115,(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4690,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2144 108),Z5458,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u52 Z2877 52),Z6456,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z668,Z4096,Z7264,Z668⟩,⟨(R Z1473 u21 21),(R Z5053 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z5710 u100 100),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u121 Z3144 121),Z6737,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z920,(R Z4299 u120 120),Z7525,Z920⟩,⟨(R u91 Z1597 91),(R (R Z5144 u14 14) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2523 121),(R Z5857 u120 120),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3275,Z6869,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3302,(R Z6900 u70 70),(R u1 Z10 1)⟩,⟨(R u91 Z967 91),(R Z4384 u100 100),(R (R Z7573 u21 21) u85 85),(R u91 Z967 91)⟩,⟨(R Z1656 u80 80),(R Z5176 u14 14),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2589 u116 116),(R (R Z5980 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3563,(R Z7026 u70 70),(R Z164 u8 8)⟩,⟨Z1181,(R Z4582 u100 100),Z7760,Z1181⟩,⟨(R u101 Z1937 101),Z5371,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2796,Z6229,Z2796,Z2796⟩⟩,⟨⟨Z506,Z3816,Z7170,Z506⟩,⟨Z1357,(R Z4904 u14 14),Z1357,Z1357⟩,⟨(R u108 Z2201 108),(R Z5503 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2948 57),Z6558,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z763,(R (R Z4150 u14 14) u100 100),(R (R Z7330 u21 21) u85 85),Z763⟩,⟨(R Z1524 u14 14),(R Z5080 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2389,(R Z5749 u120 120),Z2389,Z2389⟩,⟨Z3193,Z6767,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R Z6926 u70 70),(R u65 Z29 65)⟩,⟨Z1006,Z4446,(R (R Z7599 u21 21) u85 85),Z1006⟩,⟨(R Z1737 u38 38),Z5201,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2649 52),(R Z6030 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3603,Z7052,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1208,Z4620,Z7835,Z1208⟩,⟨(R u101 Z1998 101),Z5401,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2821,Z6381,Z2821,Z2821⟩⟩,⟨⟨Z560,Z3861,(R (R Z7215 u21 21) u85 85),Z560⟩,⟨(R u91 Z1393 91),Z4952,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),Z5569,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2980 121),Z6664,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4184 u14 14),Z7368,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1540,(R Z5096 u14 14),Z1540,Z1540⟩,⟨Z2420,(R (R Z5775 u100 100) u120 120),Z2420,Z2420⟩,⟨Z3210,(R (R Z6806 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3384,(R (R (R Z6962 u21 21) u70 70) u85 85),(R u1 Z45 1)⟩,⟨(R Z1041 u116 116),(R Z4514 u100 100),Z7640,(R Z1041 u116 116)⟩,⟨(R Z1814 u100 100),(R (R Z5273 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2665 52),(R Z6100 u70 70),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u72 Z385 72),Z3649,(R (R Z7095 u21 21) u85 85),(R u72 Z385 72)⟩,⟨Z1238,Z4666,Z1238,Z1238⟩,⟨Z2112,(R Z5421 u100 100),Z2112,Z2112⟩,⟨(R Z2856 u120 120),(R (R Z6427 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z640 u14 14),Z3938,Z7242,(R Z640 u14 14)⟩,⟨(R u91 Z1425 91),(R Z5008 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R Z5634 u120 120),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3097 108),(R Z6720 u70 70),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z901,Z4262,(R (R Z7496 u21 21) u85 85),Z901⟩,⟨(R u27 Z1564 27),(R Z5127 u14 14),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z5819 u120 120),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3263,Z6837,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3470,(R Z6986 u70 70),(R u1 Z103 1)⟩,⟨Z1136,Z4548,Z7685,Z1136⟩,⟨(R u101 Z1892 101),Z5322,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),Z6166,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z475,Z3724,Z7126,Z475⟩,⟨Z1323,Z4698,Z1323,Z1323⟩,⟨(R u108 Z2154 108),Z5462,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2930 121),Z6473,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z704,(R Z4108 u120 120),Z7282,Z704⟩,⟨(R Z1495 u85 85),(R Z5062 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2361,(R Z5714 u100 100),Z2361,Z2361⟩,⟨Z3158,Z6743,Z3158,Z3158⟩⟩,⟨⟨Z925,Z4306,Z7533,Z925⟩,⟨(R u16 Z1614 16),(R (R Z5148 u14 14) u100 100),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2541,(R Z5865 u120 120),Z2541,Z2541⟩,⟨Z3279,Z6875,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3311 u120 120),(R Z6905 u70 70),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),(R Z4408 u120 120),(R (R Z7578 u21 21) u85 85),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5183 u14 14) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u116 116),Z5993,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u72 Z172 72),Z3569,(R Z7034 u70 70),(R u72 Z172 72)⟩,⟨Z1194,(R Z4587 u100 100),Z7767,Z1194⟩,⟨(R u37 Z1970 37),(R Z5376 u100 100),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2802 u120 120),Z6245,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z510,Z3821,Z7176,Z510⟩,⟨(R u91 Z1380 91),(R Z4914 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2250 108),Z5508,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2952 57),Z6566,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z768,(R Z4162 u14 14),Z7337,Z768⟩,⟨Z1528,(R (R Z5084 u14 14) u120 120),Z1528,Z1528⟩,⟨Z2401,(R Z5756 u100 100),Z2401,Z2401⟩,⟨Z3198,Z6776,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R (R (R Z6946 u21 21) u70 70) u85 85),(R u65 Z33 65)⟩,⟨Z1016,Z4462,(R (R Z7604 u21 21) u85 85),Z1016⟩,⟨(R Z1761 u100 100),Z5215,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2653 52),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3616,Z7059,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1216,(R Z4634 u120 120),Z7846,Z1216⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5405,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨Z2829,Z6391,Z2829,Z2829⟩⟩,⟨⟨(R u16 Z576 16),Z3873,(R (R Z7222 u21 21) u85 85),(R u16 Z576 16)⟩,⟨(R u27 Z1397 27),(R Z4962 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2276,Z5586,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6678,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z830,Z4202,Z7386,Z830⟩,⟨Z1544,(R Z5101 u14 14),Z1544,Z1544⟩,⟨Z2430,(R Z5780 u100 100),Z2430,Z2430⟩,⟨Z3234,(R (R Z6812 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R (R (R Z6969 u21 21) u70 70) u85 85),(R u65 Z69 65)⟩,⟨Z1108,Z4522,Z7649,Z1108⟩,⟨Z1822,(R Z5294 u120 120),Z1822,Z1822⟩,⟨(R u52 Z2669 52),Z6106,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z3663,(R (R Z7101 u21 21) u85 85),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨(R Z1249 u120 120),Z4674,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2134,Z5431,Z2134,Z2134⟩,⟨Z2861,(R (R Z6439 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨Z647,Z4062,Z7252,Z647⟩,⟨(R u91 Z1429 91),(R (R Z5017 u100 100) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2317 101),Z5656,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R Z6726 u70 70),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z907,(R Z4276 u100 100),Z7501,Z907⟩,⟨(R u91 Z1580 91),(R Z5135 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2473 108),(R Z5847 u120 120),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3267,Z6845,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3479,(R Z6996 u70 70),(R u65 Z125 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4562 u100 100),Z7696,(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1896 101),Z5326,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2758,Z6188,Z2758,Z2758⟩⟩,⟨⟨(R Z484 u14 14),Z3747,Z7134,(R Z484 u14 14)⟩,⟨Z1330,(R Z4710 u120 120),Z1330,Z1330⟩,⟨(R u108 Z2158 108),(R Z5468 u100 100),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2934 121),Z6512,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4118,Z7290,(R (R Z719 u70 70) u80 80)⟩,⟨Z1500,(R Z5066 u14 14),Z1500,Z1500⟩,⟨Z2374,(R Z5721 u120 120),Z2374,Z2374⟩,⟨Z3172,Z6748,Z3172,Z3172⟩⟩,⟨⟨Z930,Z4320,Z7552,Z930⟩,⟨(R u16 Z1623 16),(R (R (R Z5153 u14 14) u100 100) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2554 52),Z5872,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3283,Z6882,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3315 u120 120),(R Z6911 u70 70),(R u65 Z21 65)⟩,⟨Z985,Z4426,(R (R Z7586 u21 21) u85 85),Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5189 u14 14) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2636,Z6009,Z2636,Z2636⟩⟩,⟨⟨(R u72 Z179 72),Z3575,(R (R Z7040 u21 21) u85 85),(R u72 Z179 72)⟩,⟨(R Z1198 u85 85),Z4596,Z7786,(R Z1198 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5381 u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,Z6286,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z522 27),Z3830,Z7186,(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z4922,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2256 108),(R Z5544 u100 100),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2956 57),Z6582,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4172 u14 14),Z7356,(R Z773 u80 80)⟩,⟨Z1532,(R Z5088 u14 14),Z1532,Z1532⟩,⟨Z2406,(R Z5767 u100 100),Z2406,Z2406⟩,⟨Z3202,Z6795,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3359,(R Z6950 u70 70),(R u1 Z37 1)⟩,⟨Z1027,Z4472,(R (R Z7622 u21 21) u85 85),Z1027⟩,⟨Z1773,Z5224,Z1773,Z1773⟩,⟨(R u52 Z2657 52),(R Z6064 u70 70),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3633,Z7083,(R Z322 u8 8)⟩,⟨(R Z1225 u8 8),Z4646,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u57 Z2074 57),(R Z5412 u120 120),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2843,(R (R Z6402 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u108 Z600 108),Z3878,Z7228,(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),(R Z4975 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),(R Z5598 u100 100),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6686,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4222,Z7391,(R u65 Z866 65)⟩,⟨Z1548,(R (R Z5111 u14 14) u120 120),Z1548,Z1548⟩,⟨Z2434,(R (R Z5785 u100 100) u120 120),Z2434,Z2434⟩,⟨Z3246,(R (R Z6817 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3432,(R Z6973 u70 70),Z88⟩,⟨Z1112,Z4530,Z7655,Z1112⟩,⟨(R u37 Z1879 37),(R Z5303 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2703 37),Z6130,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z417 1),Z3706,(R (R Z7106 u21 21) u85 85),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4682,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2138 u44 44),Z5443,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2868,(R (R Z6446 u21 21) u85 85),Z2868,Z2868⟩⟩,⟨⟨Z660,(R Z4082 u100 100),Z7259,Z660⟩,⟨Z1451,Z5040,Z1451,Z1451⟩,⟨Z2329,(R Z5689 u120 120),Z2329,Z2329⟩,⟨(R u121 Z3137 121),Z6731,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z911,Z4290,Z7507,Z911⟩,⟨(R u91 Z1590 91),(R Z5140 u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),Z5851,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,Z6851,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R Z7003 u70 70),(R u65 Z130 65)⟩,⟨Z1154,(R Z4570 u100 100),Z7736,Z1154⟩,⟨(R u101 Z1901 101),(R Z5342 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2771,Z6210,Z2771,Z2771⟩⟩,⟨⟨Z491,Z3754,Z7140,Z491⟩,⟨Z1347,(R Z4718 u120 120),Z1347,Z1347⟩,⟨Z2168,(R Z5477 u120 120),Z2168,Z2168⟩,⟨(R u121 Z2940 121),Z6535,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z724,(R Z4128 u14 14),Z7314,Z724⟩,⟨Z1505,(R Z5071 u14 14),Z1505,Z1505⟩,⟨Z2379,(R Z5734 u120 120),Z2379,Z2379⟩,⟨Z3178,Z6754,Z3178,Z3178⟩⟩,⟨⟨Z934,Z4342,Z7559,Z934⟩,⟨Z1636,(R Z5159 u14 14),Z1636,Z1636⟩,⟨Z2573,(R Z5956 u70 70),Z2573,Z2573⟩,⟨Z3289,(R Z6889 u70 70),Z3289,Z3289⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3296,(R Z6896 u70 70),(R u1 Z5 1)⟩,⟨(R u27 Z947 27),Z4360,(R (R Z7568 u21 21) u85 85),(R u27 Z947 27)⟩,⟨(R Z1653 u80 80),(R Z5171 u14 14),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2586,(R (R Z5977 u21 21) u85 85),Z2586,Z2586⟩⟩,⟨⟨Z161,Z3546,(R Z7022 u70 70),Z161⟩,⟨(R Z1170 u21 21),(R (R Z4576 u100 100) u120 120),Z7756,(R Z1170 u21 21)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5368,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2779 u38 38),Z6222,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z501,Z3810,Z7161,Z501⟩,⟨Z1354,Z4728,Z1354,Z1354⟩,⟨(R Z2195 u44 44),Z5491,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2945 121),Z6549,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4144 u14 14),(R (R Z7323 u21 21) u85 85),(R u16 Z733 16)⟩,⟨Z1515,(R Z5077 u14 14),Z1515,Z1515⟩,⟨Z2385,(R Z5743 u120 120),Z2385,Z2385⟩,⟨Z3184,Z6762,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3326,(R (R (R Z6919 u21 21) u70 70) u85 85),(R u65 Z26 65)⟩,⟨Z1001,Z4438,(R (R Z7594 u21 21) u85 85),Z1001⟩,⟨(R Z1734 u38 38),Z5194,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2645 u116 116),Z6026,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3593,Z7048,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1203,Z4614,Z7795,Z1203⟩,⟨(R u101 Z1995 101),Z5398,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2816,Z6365,Z2816,Z2816⟩⟩,⟨⟨(R u91 Z554 91),Z3854,Z7209,(R u91 Z554 91)⟩,⟨(R u91 Z1390 91),Z4937,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2268 108),(R Z5550 u100 100),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2977 121),Z6654,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4179 u14 14),Z7364,(R u16 Z784 16)⟩,⟨Z1537,(R Z5093 u14 14),Z1537,Z1537⟩,⟨Z2414,(R Z5772 u100 100),Z2414,Z2414⟩,⟨Z3207,Z6803,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,(R (R (R Z6959 u21 21) u70 70) u85 85),(R u1 Z42 1)⟩,⟨(R Z1038 u116 116),(R Z4498 u120 120),(R (R Z7631 u21 21) u85 85),(R Z1038 u116 116)⟩,⟨Z1791,(R Z5258 u100 100),Z1791,Z1791⟩,⟨(R u52 Z2662 52),(R Z6090 u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u72 Z334 72),Z3642,Z7092,(R u72 Z334 72)⟩,⟨(R u72 Z1230 72),(R Z4660 u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2102 121),Z5417,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2853 u120 120),(R (R Z6414 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3883,Z7236,(R Z612 u80 80)⟩,⟨(R u91 Z1422 91),(R Z4987 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2296 37),(R (R Z5613 u100 100) u120 120),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3075 u44 44),(R Z6717 u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z894,Z4246,(R (R Z7491 u21 21) u85 85),Z894⟩,⟨(R u27 Z1558 27),(R (R Z5117 u14 14) u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u16 Z2451 16),Z5800,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3259,Z6826,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R Z6981 u70 70),(R u1 Z99 1)⟩,⟨(R Z1119 u21 21),Z4542,Z7676,(R Z1119 u21 21)⟩,⟨(R u101 Z1889 101),Z5318,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6158,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3718,Z7116,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4692,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),Z5459,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2915 57),Z6457,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z669,Z4098,Z7278,Z669⟩,⟨Z1476,Z5054,Z1476,Z1476⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z5711 u100 100),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3149 121),Z6738,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z921,(R Z4300 u120 120),Z7526,Z921⟩,⟨(R u91 Z1598 91),(R Z5145 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),(R Z5858 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3276,Z6871,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3303,(R Z6901 u70 70),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z4390,(R (R Z7575 u21 21) u85 85),(R u91 Z970 91)⟩,⟨(R Z1657 u80 80),(R Z5177 u14 14),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2590 u116 116),Z5981,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z165,Z3564,(R Z7028 u70 70),Z165⟩,⟨Z1183,(R Z4584 u100 100),Z7761,Z1183⟩,⟨(R u101 Z1939 101),Z5372,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2797,Z6230,Z2797,Z2797⟩⟩,⟨⟨Z507,Z3817,Z7171,Z507⟩,⟨(R u27 Z1377 27),(R Z4905 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),(R Z5504 u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2949 57),Z6562,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,(R (R Z4152 u14 14) u100 100),(R (R Z7331 u21 21) u85 85),Z764⟩,⟨(R Z1525 u14 14),(R Z5081 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2392,Z5750,Z2392,Z2392⟩,⟨Z3194,Z6769,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z6927 u70 70),(R u65 Z30 65)⟩,⟨(R u52 Z1007 52),Z4450,(R (R Z7600 u21 21) u85 85),(R u52 Z1007 52)⟩,⟨Z1758,(R Z5204 u120 120),Z1758,Z1758⟩,⟨(R u52 Z2650 52),(R Z6034 u70 70),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3613,Z7054,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1210,Z4622,Z7836,Z1210⟩,⟨(R u101 Z1999 101),Z5402,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2824,Z6382,Z2824,Z2824⟩⟩,⟨⟨Z565,Z3864,(R (R Z7217 u21 21) u85 85),Z565⟩,⟨Z1394,Z4955,Z1394,Z1394⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5571,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z2981 121),Z6666,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4186 u14 14),Z7369,(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1541,(R (R Z5098 u14 14) u120 120),Z1541,Z1541⟩,⟨Z2424,(R Z5776 u100 100),Z2424,Z2424⟩,⟨Z3211,(R (R Z6807 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R (R (R Z6965 u21 21) u70 70) u85 85),(R u65 Z63 65)⟩,⟨Z1095,(R Z4516 u100 100),Z7643,Z1095⟩,⟨(R Z1815 u100 100),(R Z5274 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 Z2666 52),Z6101,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3651,(R (R Z7096 u21 21) u85 85),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u72 Z1239 72),Z4668,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2117,Z5424,Z2117,Z2117⟩,⟨(R Z2857 u120 120),(R (R Z6429 u21 21) u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z642 u14 14),Z3951,Z7246,(R Z642 u14 14)⟩,⟨(R u91 Z1426 91),Z5010,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z5636,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3100 u116 116),(R Z6721 u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z904,Z4270,(R (R Z7498 u21 21) u85 85),Z904⟩,⟨(R u27 Z1565 27),(R (R Z5128 u14 14) u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),(R Z5839 u120 120),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3264,Z6839,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3471,(R Z6989 u70 70),(R u65 Z116 65)⟩,⟨Z1139,Z4552,Z7688,Z1139⟩,⟨(R u101 Z1893 101),(R Z5323 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2740 101),(R (R Z6181 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z480 u14 14),Z3742,Z7128,(R Z480 u14 14)⟩,⟨Z1324,Z4700,Z1324,Z1324⟩,⟨(R u108 Z2155 108),Z5463,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2931 121),Z6484,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z4110,Z7284,Z707⟩,⟨Z1496,(R (R Z5063 u14 14) u100 100),Z1496,Z1496⟩,⟨Z2367,(R Z5715 u100 100),Z2367,Z2367⟩,⟨Z3161,Z6745,Z3161,Z3161⟩⟩,⟨⟨Z926,Z4308,Z7536,Z926⟩,⟨(R u16 Z1620 16),(R (R Z5150 u14 14) u100 100),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2542 52),(R Z5869 u120 120),(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3280,Z6876,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3312 u120 120),(R Z6906 u70 70),(R u1 Z18 1)⟩,⟨(R u91 Z979 91),Z4412,(R (R Z7579 u21 21) u85 85),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5184 u14 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6005,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z173 72),Z3570,(R Z7035 u70 70),(R u72 Z173 72)⟩,⟨(R Z1195 u85 85),(R Z4588 u100 100),Z7782,(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),(R Z5377 u100 100),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2803 u120 120),Z6254,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z511,Z3823,Z7178,Z511⟩,⟨(R u91 Z1381 91),(R (R Z4917 u14 14) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),Z5514,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),Z6567,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z770,(R Z4164 u14 14),Z7338,Z770⟩,⟨Z1529,(R Z5085 u14 14),Z1529,Z1529⟩,⟨Z2403,(R (R Z5757 u100 100) u120 120),Z2403,Z2403⟩,⟨Z3199,Z6777,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R Z6947 u70 70),(R u65 Z34 65)⟩,⟨Z1018,Z4464,(R (R Z7618 u21 21) u85 85),Z1018⟩,⟨(R Z1762 u100 100),Z5216,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2654 52),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3619,Z7065,(R (R Z272 u14 14) u38 38)⟩,⟨Z1219,(R Z4636 u120 120),Z7847,Z1219⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),(R Z5408 u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,⟨Z2830,Z6397,Z2830,Z2830⟩⟩,⟨⟨(R u16 Z577 16),Z3874,(R (R Z7224 u21 21) u85 85),(R u16 Z577 16)⟩,⟨(R u27 Z1398 27),Z4966,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2278 37),Z5587,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6680,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4210,Z7387,(R u1 Z840 1)⟩,⟨Z1545,(R Z5102 u14 14),Z1545,Z1545⟩,⟨Z2431,(R Z5782 u100 100),Z2431,Z2431⟩,⟨Z3236,(R (R Z6813 u21 21) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R (R (R Z6970 u21 21) u70 70) u85 85),(R u65 Z70 65)⟩,⟨Z1109,Z4524,Z7650,Z1109⟩,⟨(R u52 Z1828 52),Z5295,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2670 52),(R (R Z6117 u21 21) u85 85),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z406,Z3665,(R (R Z7102 u21 21) u85 85),Z406⟩,⟨Z1254,Z4676,Z1254,Z1254⟩,⟨Z2135,Z5432,Z2135,Z2135⟩,⟨Z2863,(R (R Z6440 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨Z651,Z4070,Z7254,Z651⟩,⟨(R u91 Z1430 91),(R Z5020 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2320 101),Z5661,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R Z6728 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z908,Z4278,Z7502,Z908⟩,⟨(R u91 Z1584 91),(R Z5136 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2475 104),(R Z5848 u120 120),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3268,Z6846,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,(R Z6998 u70 70),(R u65 Z126 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4564 u100 100),Z7699,(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1897 101),(R Z5330 u100 100),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2764,Z6193,Z2764,Z2764⟩⟩,⟨⟨(R Z485 u14 14),Z3749,Z7135,(R Z485 u14 14)⟩,⟨Z1331,(R Z4712 u120 120),Z1331,Z1331⟩,⟨(R u108 Z2159 108),(R (R Z5469 u100 100) u120 120),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2935 121),Z6513,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4120,Z7291,(R (R Z721 u70 70) u80 80)⟩,⟨Z1501,(R Z5067 u14 14),Z1501,Z1501⟩,⟨Z2376,Z5724,Z2376,Z2376⟩,⟨Z3173,Z6750,Z3173,Z3173⟩⟩,⟨⟨Z931,Z4324,Z7554,Z931⟩,⟨(R u16 Z1626 16),(R (R Z5154 u14 14) u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2555 52),Z5890,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3284,Z6883,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3316 u120 120),(R Z6912 u70 70),(R u65 Z22 65)⟩,⟨Z989,Z4428,(R (R Z7587 u21 21) u85 85),Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5190 u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z6010,Z2639,Z2639⟩⟩,⟨⟨Z181,Z3578,Z7041,Z181⟩,⟨Z1199,Z4598,Z7788,Z1199⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5385,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2808,Z6288,Z2808,Z2808⟩⟩,⟨⟨(R u27 Z531 27),Z3833,(R (R Z7202 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z4924,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2259 108),(R Z5545 u100 100),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2973 121),Z6592,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4174 u14 14) u120 120),Z7357,(R Z774 u80 80)⟩,⟨Z1533,(R Z5089 u14 14),Z1533,Z1533⟩,⟨Z2407,(R Z5768 u100 100),Z2407,Z2407⟩,⟨Z3203,Z6796,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3372,(R Z6953 u70 70),(R u1 Z38 1)⟩,⟨Z1029,(R Z4474 u100 100),(R (R Z7624 u21 21) u85 85),Z1029⟩,⟨Z1786,Z5230,Z1786,Z1786⟩,⟨(R u52 Z2658 52),(R Z6066 u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3635,Z7085,(R Z323 u8 8)⟩,⟨(R Z1226 u8 8),Z4648,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2086,(R Z5413 u120 120),Z2086,Z2086⟩,⟨Z2847,(R (R Z6405 u21 21) u85 85),Z2847,Z2847⟩⟩,⟨⟨Z605,Z3879,Z7229,Z605⟩,⟨(R u27 Z1402 27),Z4976,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2287 37),Z5601,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6688,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4226,Z7395,(R u65 Z872 65)⟩,⟨Z1549,(R Z5112 u14 14),Z1549,Z1549⟩,⟨Z2435,(R Z5786 u100 100),Z2435,Z2435⟩,⟨Z3247,Z6819,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R Z6976 u70 70),(R u1 Z89 1)⟩,⟨Z1113,Z4532,Z7657,Z1113⟩,⟨(R u37 Z1880 37),(R Z5309 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2706 37),Z6133,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3707,Z7108,(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4684,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2140 u44 44),Z5452,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u52 Z2870 52),(R (R Z6447 u21 21) u85 85),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z663,Z4086,Z7260,Z663⟩,⟨Z1457,(R Z5047 u120 120),Z1457,Z1457⟩,⟨Z2332,Z5691,Z2332,Z2332⟩,⟨(R u121 Z3138 121),Z6734,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z914,Z4292,Z7509,Z914⟩,⟨(R u91 Z1591 91),(R Z5141 u14 14),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z5852,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3272,Z6853,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z139,Z3531,(R Z7004 u70 70),Z139⟩,⟨Z1155,(R Z4572 u100 100),Z7738,Z1155⟩,⟨(R u101 Z1902 101),Z5347,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2774 u38 38),Z6212,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z496,Z3756,Z7142,Z496⟩,⟨Z1350,(R Z4720 u120 120),Z1350,Z1350⟩,⟨Z2170,Z5481,Z2170,Z2170⟩,⟨(R u121 Z2941 121),Z6536,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4130 u14 14),Z7315,(R u16 Z726 16)⟩,⟨Z1507,(R Z5072 u14 14),Z1507,Z1507⟩,⟨Z2380,Z5735,Z2380,Z2380⟩,⟨Z3180,Z6755,Z3180,Z3180⟩⟩,⟨⟨Z935,Z4346,Z7560,Z935⟩,⟨Z1641,(R (R Z5161 u14 14) u120 120),Z1641,Z1641⟩,⟨Z2574,Z5958,Z2574,Z2574⟩,⟨Z3290,(R Z6890 u70 70),Z3290,Z3290⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3297,(R Z6898 u70 70),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z4364,(R (R Z7569 u21 21) u85 85),(R u27 Z954 27)⟩,⟨Z1654,(R Z5172 u14 14),Z1654,Z1654⟩,⟨Z2587,(R (R Z5978 u21 21) u85 85),Z2587,Z2587⟩⟩,⟨⟨(R Z162 u8 8),Z3547,(R Z7024 u70 70),(R Z162 u8 8)⟩,⟨Z1173,(R Z4578 u100 100),Z7757,Z1173⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5369 u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2784,Z6224,Z2784,Z2784⟩⟩,⟨⟨Z502,Z3811,Z7164,Z502⟩,⟨Z1355,Z4730,Z1355,Z1355⟩,⟨(R u108 Z2197 108),Z5493,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2946,Z6550,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z734 16),(R Z4146 u14 14),(R (R Z7327 u21 21) u85 85),(R u16 Z734 16)⟩,⟨Z1518,(R (R Z5078 u14 14) u100 100),Z1518,Z1518⟩,⟨Z2386,(R Z5747 u120 120),Z2386,Z2386⟩,⟨Z3188,Z6763,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3331,(R Z6920 u70 70),(R u65 Z27 65)⟩,⟨(R u52 Z1002 52),Z4442,(R (R Z7595 u21 21) u85 85),(R u52 Z1002 52)⟩,⟨(R Z1735 u38 38),Z5197,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2646,Z6027,Z2646,Z2646⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3594,Z7050,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1205,Z4616,Z7796,Z1205⟩,⟨(R u101 Z1996 101),(R Z5399 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2817,Z6377,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z557 91),Z3858,Z7210,(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z4945,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5567,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z2978 121),Z6656,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4180 u14 14),Z7365,(R u16 Z787 16)⟩,⟨Z1538,(R Z5094 u14 14),Z1538,Z1538⟩,⟨Z2416,(R Z5773 u100 100),Z2416,Z2416⟩,⟨Z3208,Z6804,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3380,(R (R (R Z6960 u21 21) u70 70) u85 85),(R u1 Z43 1)⟩,⟨(R Z1039 u116 116),(R Z4500 u120 120),(R (R Z7632 u21 21) u85 85),(R Z1039 u116 116)⟩,⟨(R Z1812 u100 100),(R Z5264 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u52 Z2663 52),(R Z6094 u70 70),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u72 Z335 72),Z3644,Z7093,(R u72 Z335 72)⟩,⟨Z1232,Z4662,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5418,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2854 u120 120),(R (R Z6425 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z618,Z3886,Z7238,Z618⟩,⟨(R u91 Z1423 91),(R Z5002 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),(R Z5616 u100 100),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3090 108),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z895,Z4250,(R (R Z7492 u21 21) u85 85),Z895⟩,⟨(R u27 Z1559 27),(R (R Z5123 u14 14) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),(R Z5807 u120 120),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3260,Z6827,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3449,(R Z6982 u70 70),(R u1 Z100 1)⟩,⟨Z1132,Z4544,Z7679,Z1132⟩,⟨(R u101 Z1890 101),Z5320,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6160,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z455,Z3719,Z7118,Z455⟩,⟨Z1307,(R Z4694 u120 120),Z1307,Z1307⟩,⟨(R u108 Z2147 108),(R Z5460 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2924 57),Z6469,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z670,Z4102,Z7280,Z670⟩,⟨Z1483,(R Z5057 u14 14),Z1483,Z1483⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z5712 u100 100),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3150 121),Z6739,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z922,Z4302,Z7528,Z922⟩,⟨Z1603,(R Z5146 u14 14),Z1603,Z1603⟩,⟨(R u121 Z2529 121),(R Z5863 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3277,Z6872,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3306,(R Z6903 u70 70),(R u1 Z12 1)⟩,⟨(R u91 Z971 91),Z4398,(R (R Z7576 u21 21) u85 85),(R u91 Z971 91)⟩,⟨(R Z1658 u80 80),(R (R Z5179 u14 14) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2591 u116 116),Z5990,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3566,(R Z7029 u70 70),(R Z166 u8 8)⟩,⟨Z1184,(R Z4585 u100 100),Z7762,Z1184⟩,⟨Z1958,(R Z5373 u100 100),Z1958,Z1958⟩,⟨(R Z2800 u120 120),Z6237,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z508,Z3818,Z7172,Z508⟩,⟨(R u91 Z1378 91),(R Z4910 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),(R Z5505 u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2950 57),Z6564,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z765,(R Z4154 u14 14),Z7333,Z765⟩,⟨(R Z1526 u14 14),(R Z5082 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2394,Z5751,Z2394,Z2394⟩,⟨Z3195,Z6773,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R Z6929 u70 70),(R u65 Z31 65)⟩,⟨(R u52 Z1008 52),(R Z4454 u120 120),(R (R Z7602 u21 21) u85 85),(R u52 Z1008 52)⟩,⟨(R Z1759 u100 100),Z5211,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 Z2651 52),(R Z6038 u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3614,Z7056,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1212,Z4626,Z7840,Z1212⟩,⟨(R u101 Z2000 101),Z5403,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2825,Z6389,Z2825,Z2825⟩⟩,⟨⟨(R u16 Z566 16),Z3866,(R (R Z7218 u21 21) u85 85),(R u16 Z566 16)⟩,⟨(R u27 Z1395 27),Z4959,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5577 u120 120),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z2982 121),Z6667,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4188 u14 14),Z7383,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1542,(R Z5099 u14 14),Z1542,Z1542⟩,⟨Z2427,(R Z5778 u100 100),Z2427,Z2427⟩,⟨Z3219,(R (R Z6808 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3386,(R (R (R Z6966 u21 21) u70 70) u85 85),(R u65 Z64 65)⟩,⟨Z1106,Z4518,Z7646,Z1106⟩,⟨Z1817,(R Z5276 u100 100),Z1817,Z1817⟩,⟨(R u52 Z2667 52),Z6102,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3652,(R (R Z7097 u21 21) u85 85),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u72 Z1241 72),Z4670,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2122,(R Z5427 u120 120),Z2122,Z2122⟩,⟨Z2858,(R (R Z6432 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z643 u14 14),(R Z4052 u14 14),Z7248,(R Z643 u14 14)⟩,⟨(R u91 Z1427 91),Z5011,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2313 101),(R Z5643 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R Z6722 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z905,Z4272,(R (R Z7499 u21 21) u85 85),Z905⟩,⟨(R u27 Z1566 27),(R Z5131 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2469 104),Z5841,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3265,Z6842,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,(R Z6992 u70 70),(R u65 Z117 65)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4554 u100 100),Z7691,(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1894 101),Z5324,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2748 u85 85),(R (R Z6182 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z481 u14 14),Z3743,Z7131,(R Z481 u14 14)⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨(R u108 Z2156 108),(R Z5466 u100 100),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2932 121),Z6494,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z716,Z4114,Z7285,Z716⟩,⟨(R Z1498 u85 85),(R Z5064 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2368,(R Z5716 u100 100),Z2368,Z2368⟩,⟨Z3166,Z6746,Z3166,Z3166⟩⟩,⟨⟨Z927,Z4310,Z7537,Z927⟩,⟨Z1621,(R (R Z5151 u14 14) u100 100),Z1621,Z1621⟩,⟨(R u52 Z2544 52),(R Z5870 u120 120),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3281,Z6877,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3313,(R Z6907 u70 70),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z4414,(R (R Z7583 u21 21) u85 85),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5187 u14 14) u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2600 52),Z6006,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z175,Z3572,(R Z7036 u70 70),Z175⟩,⟨(R Z1196 u85 85),Z4590,Z7784,(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z5378 u100 100) u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2804,Z6273,Z2804,Z2804⟩⟩,⟨⟨Z512,Z3824,Z7182,Z512⟩,⟨(R u91 Z1382 91),(R Z4918 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),(R Z5517 u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2954 57),Z6568,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4166 u14 14),Z7340,(R Z771 u80 80)⟩,⟨Z1530,(R Z5086 u14 14),Z1530,Z1530⟩,⟨Z2404,(R Z5760 u100 100),Z2404,Z2404⟩,⟨Z3200,(R (R Z6793 u21 21) u85 85),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z6948 u70 70),Z35⟩,⟨Z1021,Z4466,(R (R Z7620 u21 21) u85 85),Z1021⟩,⟨Z1763,(R Z5218 u120 120),Z1763,Z1763⟩,⟨(R u52 Z2655 52),(R Z6058 u70 70),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z300,Z3620,Z7067,Z300⟩,⟨(R Z1222 u8 8),Z4642,Z7848,(R Z1222 u8 8)⟩,⟨Z2064,Z5409,Z2064,Z2064⟩,⟨Z2831,Z6398,Z2831,Z2831⟩⟩,⟨⟨(R Z589 u44 44),Z3875,(R (R Z7225 u21 21) u85 85),(R Z589 u44 44)⟩,⟨(R u27 Z1399 27),Z4972,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2281 37),Z5591,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6682,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z852 u21 21),(R Z4214 u100 100),Z7389,(R Z852 u21 21)⟩,⟨Z1546,(R Z5104 u14 14),Z1546,Z1546⟩,⟨Z2432,(R (R Z5783 u100 100) u120 120),Z2432,Z2432⟩,⟨Z3240,(R (R Z6815 u21 21) u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R Z6971 u70 70),(R u65 Z71 65)⟩,⟨Z1110,Z4526,Z7651,Z1110⟩,⟨(R u52 Z1834 52),Z5297,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2672 52),(R (R Z6119 u21 21) u85 85),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u1 Z408 1),Z3666,(R (R Z7104 u21 21) u85 85),(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4678 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2136,(R Z5439 u120 120),Z2136,Z2136⟩,⟨(R u52 Z2864 52),(R (R Z6441 u21 21) u85 85),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z656,Z4078,Z7255,Z656⟩,⟨Z1446,(R Z5038 u120 120),Z1446,Z1446⟩,⟨(R u101 Z2322 101),(R Z5671 u100 100),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R Z6729 u70 70),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z909,Z4282,Z7503,Z909⟩,⟨(R u91 Z1585 91),(R (R Z5138 u14 14) u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R Z5849 u120 120),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3269,Z6847,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,(R Z6999 u70 70),(R u65 Z127 65)⟩,⟨(R Z1147 u70 70),(R Z4566 u100 100),Z7703,(R Z1147 u70 70)⟩,⟨(R u101 Z1898 101),Z5333,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2766,Z6195,Z2766,Z2766⟩⟩,⟨⟨Z486,Z3750,Z7136,Z486⟩,⟨Z1344,(R Z4714 u120 120),Z1344,Z1344⟩,⟨Z2161,(R Z5470 u100 100),Z2161,Z2161⟩,⟨(R u121 Z2938 121),Z6526,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4122 u14 14),Z7292,(R Z722 u70 70)⟩,⟨Z1502,(R (R Z5069 u14 14) u120 120),Z1502,Z1502⟩,⟨Z2377,(R Z5728 u120 120),Z2377,Z2377⟩,⟨Z3174,(R (R Z6751 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z932,Z4328,Z7555,Z932⟩,⟨Z1628,(R (R Z5155 u14 14) u100 100),Z1628,Z1628⟩,⟨(R u52 Z2557 52),Z5915,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3285,(R Z6884 u70 70),Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z6914 u70 70),(R u65 Z23 65)⟩,⟨Z995,(R Z4430 u100 100),(R (R Z7588 u21 21) u85 85),Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5191 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2641 u116 116),Z6022,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u72 Z184 72),Z3579,Z7043,(R u72 Z184 72)⟩,⟨(R Z1200 u85 85),(R Z4606 u120 120),Z7789,(R Z1200 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5386 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2810,(R (R Z6349 u21 21) u85 85),Z2810,Z2810⟩⟩,⟨⟨(R u91 Z541 91),Z3835,Z7203,(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),(R Z4927 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R Z5546 u100 100),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2974 121),Z6596,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4176 u14 14) u120 120),Z7359,(R Z775 u80 80)⟩,⟨Z1534,(R Z5090 u14 14),Z1534,Z1534⟩,⟨Z2408,(R Z5769 u100 100),Z2408,Z2408⟩,⟨Z3204,Z6797,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3373,(R Z6954 u70 70),(R u1 Z39 1)⟩,⟨Z1032,Z4480,(R (R Z7625 u21 21) u85 85),Z1032⟩,⟨Z1787,(R Z5231 u120 120),Z1787,Z1787⟩,⟨(R u52 Z2659 52),(R Z6078 u70 70),(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3637,Z7086,(R Z324 u8 8)⟩,⟨(R Z1227 u8 8),Z4650,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2093 121),(R Z5414 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2849,(R (R Z6406 u21 21) u85 85),Z2849,Z2849⟩⟩,⟨⟨(R u108 Z606 108),Z3880,Z7232,(R u108 Z606 108)⟩,⟨(R u27 Z1403 27),Z4977,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2290 37),(R Z5604 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6712,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4234,Z7396,(R Z878 u85 85)⟩,⟨Z1550,(R Z5114 u14 14),Z1550,Z1550⟩,⟨Z2438,(R Z5787 u100 100),Z2438,Z2438⟩,⟨Z3251,Z6820,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3439,(R Z6977 u70 70),(R u1 Z90 1)⟩,⟨Z1114,Z4536,Z7658,Z1114⟩,⟨(R u37 Z1881 37),Z5313,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2708 37),Z6134,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7109,(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4686,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2141 u44 44),(R Z5454 u100 100),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u52 Z2872 52),(R (R Z6448 u21 21) u85 85),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z665,Z4090,Z7262,Z665⟩,⟨(R Z1469 u21 21),(R Z5051 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2335,(R Z5708 u100 100),Z2335,Z2335⟩,⟨(R u121 Z3142 121),(R (R Z6735 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z916,Z4296,Z7510,Z916⟩,⟨(R u91 Z1592 91),(R Z5142 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R Z5853 u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3273,Z6854,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z141,Z3539,(R Z7006 u70 70),Z141⟩,⟨Z1156,(R (R Z4573 u100 100) u120 120),Z7739,Z1156⟩,⟨(R u101 Z1903 101),(R Z5348 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2776 u38 38),Z6213,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z497,Z3757,Z7143,Z497⟩,⟨Z1351,Z4722,Z1351,Z1351⟩,⟨(R Z2191 u44 44),Z5487,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2942 121),Z6545,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4132 u14 14),Z7318,(R u16 Z728 16)⟩,⟨Z1509,(R Z5073 u14 14),Z1509,Z1509⟩,⟨Z2381,Z5736,Z2381,Z2381⟩,⟨Z3181,Z6758,Z3181,Z3181⟩⟩,⟨⟨Z936,Z4352,Z7564,Z936⟩,⟨Z1645,(R Z5162 u14 14),Z1645,Z1645⟩,⟨Z2577,Z5963,Z2577,Z2577⟩,⟨Z3291,(R Z6891 u70 70),Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3300,(R Z6899 u70 70),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z4368,(R (R Z7572 u21 21) u85 85),(R u91 Z964 91)⟩,⟨(R Z1655 u80 80),(R (R Z5174 u14 14) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2588 u116 116),(R (R Z5979 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3550,(R Z7025 u70 70),(R Z163 u8 8)⟩,⟨(R Z1174 u21 21),(R Z4580 u100 100),Z7758,(R Z1174 u21 21)⟩,⟨(R u101 Z1936 101),Z5370,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2788,Z6226,Z2788,Z2788⟩⟩,⟨⟨Z504,Z3813,Z7165,Z504⟩,⟨Z1356,Z4732,Z1356,Z1356⟩,⟨(R u108 Z2198 108),(R Z5499 u120 120),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2947 57),Z6551,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z739,(R Z4148 u14 14),(R (R Z7329 u21 21) u85 85),Z739⟩,⟨(R Z1521 u14 14),(R Z5079 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2388,(R Z5748 u120 120),Z2388,Z2388⟩,⟨Z3192,(R (R Z6766 u21 21) u85 85),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,(R Z6922 u70 70),(R u65 Z28 65)⟩,⟨(R u52 Z1005 52),Z4443,(R (R Z7596 u21 21) u85 85),(R u52 Z1005 52)⟩,⟨Z1736,(R Z5198 u100 100),Z1736,Z1736⟩,⟨(R u52 Z2648 52),Z6028,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3596,Z7051,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,Z4618,Z7834,Z1206⟩,⟨(R u101 Z1997 101),Z5400,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2819,Z6379,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z558 91),Z3859,Z7212,(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R Z4948 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5568 u120 120),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z2979 121),Z6662,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4182 u14 14),Z7367,(R u16 Z796 16)⟩,⟨Z1539,(R Z5095 u14 14),Z1539,Z1539⟩,⟨Z2418,(R Z5774 u100 100),Z2418,Z2418⟩,⟨Z3209,Z6805,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,(R (R (R Z6961 u21 21) u70 70) u85 85),(R u1 Z44 1)⟩,⟨(R Z1040 u116 116),Z4504,Z7633,(R Z1040 u116 116)⟩,⟨(R Z1813 u100 100),(R Z5270 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2664 52),(R Z6098 u70 70),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z352,Z3645,Z7094,Z352⟩,⟨(R u72 Z1235 72),Z4664,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u121 Z2109 121),Z5420,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2855 u120 120),(R (R Z6426 u21 21) u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z639 u14 14),Z3891,Z7239,(R Z639 u14 14)⟩,⟨(R u91 Z1424 91),Z5005,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),(R Z5628 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u108 Z3094 108),(R Z6719 u70 70),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z898,Z4256,(R (R Z7495 u21 21) u85 85),Z898⟩,⟨(R u27 Z1560 27),(R Z5125 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u104 Z2463 104),(R Z5811 u120 120),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3262,Z6833,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3469,(R Z6983 u70 70),(R u1 Z101 1)⟩,⟨Z1134,Z4546,Z7680,Z1134⟩,⟨(R u101 Z1891 101),Z5321,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z6162,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3722,Z7119,Z459⟩,⟨Z1319,(R Z4696 u120 120),Z1319,Z1319⟩,⟨Z2150,Z5461,Z2150,Z2150⟩,⟨(R u57 Z2929 57),Z6471,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z703,(R Z4106 u120 120),Z7281,Z703⟩,⟨(R Z1494 u85 85),(R Z5060 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z5713 u100 100) u120 120),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3155,Z6742,Z3155,Z3155⟩⟩,⟨⟨Z924,Z4304,Z7530,Z924⟩,⟨Z1606,(R Z5147 u14 14),Z1606,Z1606⟩,⟨Z2537,(R Z5864 u120 120),Z2537,Z2537⟩,⟨Z3278,Z6873,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R (R (R Z6904 u21 21) u70 70) u85 85),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R Z4406 u120 120),(R (R Z7577 u21 21) u85 85),(R u91 Z973 91)⟩,⟨Z1659,(R Z5181 u14 14),Z1659,Z1659⟩,⟨Z2592,Z5992,Z2592,Z2592⟩⟩,⟨⟨(R Z167 u8 8),Z3568,(R Z7030 u70 70),(R Z167 u8 8)⟩,⟨Z1193,(R Z4586 u100 100),Z7766,Z1193⟩,⟨(R u37 Z1969 37),(R Z5375 u100 100),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2801 u120 120),(R (R Z6241 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z509,Z3820,(R (R Z7175 u21 21) u85 85),Z509⟩,⟨(R u91 Z1379 91),(R (R Z4911 u14 14) u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z5507,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6565,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z766,(R Z4156 u14 14),Z7334,Z766⟩,⟨Z1527,(R Z5083 u14 14),Z1527,Z1527⟩,⟨Z2395,Z5752,Z2395,Z2395⟩,⟨Z3197,Z6774,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z6931 u70 70),(R u65 Z32 65)⟩,⟨Z1010,(R Z4456 u120 120),(R (R Z7603 u21 21) u85 85),Z1010⟩,⟨(R Z1760 u100 100),Z5214,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2652 52),(R Z6040 u70 70),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3615,Z7058,(R (R Z270 u8 8) u38 38)⟩,⟨Z1214,Z4630,Z7841,Z1214⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5404 u120 120),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2827,Z6390,Z2827,Z2827⟩⟩,⟨⟨(R u16 Z570 16),Z3868,(R (R Z7221 u21 21) u85 85),(R u16 Z570 16)⟩,⟨(R u27 Z1396 27),Z4960,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5581 u120 120),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z2998,Z6670,Z2998,Z2998⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4190,Z7385,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1543,(R Z5100 u14 14),Z1543,Z1543⟩,⟨Z2429,(R (R Z5779 u100 100) u120 120),Z2429,Z2429⟩,⟨Z3233,(R (R Z6809 u21 21) u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R (R (R Z6968 u21 21) u70 70) u85 85),(R u65 Z65 65)⟩,⟨Z1107,Z4520,Z7647,Z1107⟩,⟨(R u52 Z1821 52),(R Z5288 u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2668 52),Z6103,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3661,(R (R Z7098 u21 21) u85 85),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u72 Z1244 72),Z4672,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2126,Z5428,Z2126,Z2126⟩,⟨(R u52 Z2860 52),(R (R Z6438 u21 21) u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z645,Z4054,Z7251,Z645⟩,⟨(R u91 Z1428 91),(R Z5014 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2316 101),(R Z5653 u100 100),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3110 57),(R Z6725 u70 70),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z906,(R Z4274 u100 100),(R (R Z7500 u21 21) u85 85),Z906⟩,⟨(R u27 Z1570 27),(R (R Z5134 u14 14) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z5843 u120 120),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3266,Z6843,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3475,(R Z6995 u70 70),(R u65 Z118 65)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4558 u100 100),Z7695,(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1895 101),Z5325,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2753,Z6185,Z2753,Z2753⟩⟩,⟨⟨(R Z482 u14 14),Z3746,Z7132,(R Z482 u14 14)⟩,⟨Z1329,Z4708,Z1329,Z1329⟩,⟨(R u108 Z2157 108),(R Z5467 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2933 121),Z6510,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4116,Z7286,(R (R Z718 u70 70) u80 80)⟩,⟨(R Z1499 u85 85),(R Z5065 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,Z5718,Z2371,Z2371⟩,⟨Z3170,Z6747,Z3170,Z3170⟩⟩,⟨⟨Z929,Z4312,Z7538,Z929⟩,⟨(R u16 Z1622 16),(R (R Z5152 u14 14) u100 100),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2553 52),(R Z5871 u120 120),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3282,Z6881,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3314 u120 120),(R Z6908 u70 70),(R u65 Z20 65)⟩,⟨(R u91 Z982 91),Z4424,(R (R Z7585 u21 21) u85 85),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5188 u14 14) u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,Z6008,Z2632,Z2632⟩⟩,⟨⟨(R u72 Z178 72),Z3574,Z7039,(R u72 Z178 72)⟩,⟨(R Z1197 u85 85),Z4594,Z7785,(R Z1197 u85 85)⟩,⟨(R u37 Z1973 37),(R Z5379 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2805 u120 120),Z6274,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3825,Z7183,(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z4921,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2255 108),(R Z5532 u100 100),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2955 57),Z6581,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4168 u14 14),Z7341,(R Z772 u80 80)⟩,⟨Z1531,(R Z5087 u14 14),Z1531,Z1531⟩,⟨Z2405,(R (R Z5764 u100 100) u120 120),Z2405,Z2405⟩,⟨Z3201,Z6794,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R Z6949 u70 70),(R u1 Z36 1)⟩,⟨Z1026,Z4468,(R (R Z7621 u21 21) u85 85),Z1026⟩,⟨Z1765,Z5221,Z1765,Z1765⟩,⟨(R u52 Z2656 52),(R Z6062 u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3632,(R (R Z7082 u21 21) u85 85),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),Z4644,Z7852,(R Z1224 u8 8)⟩,⟨(R u57 Z2067 57),Z5411,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2832,(R (R Z6401 u21 21) u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u108 Z595 108),Z3876,(R (R Z7226 u21 21) u85 85),(R u108 Z595 108)⟩,⟨(R u27 Z1400 27),Z4974,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2284 37),Z5596,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6683,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4218,Z7390,(R u65 Z859 65)⟩,⟨Z1547,(R (R Z5105 u14 14) u100 100),Z1547,Z1547⟩,⟨Z2433,(R (R Z5784 u100 100) u120 120),Z2433,Z2433⟩,⟨Z3245,(R (R Z6816 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3417,(R Z6972 u70 70),(R Z87 u70 70)⟩,⟨Z1111,Z4528,Z7654,Z1111⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5299 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2700,Z6126,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3670,(R (R Z7105 u21 21) u85 85),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4680 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2137,Z5441,Z2137,Z2137⟩,⟨(R u52 Z2866 52),(R (R Z6445 u21 21) u85 85),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z657,Z4080,Z7256,Z657⟩,⟨Z1447,Z5039,Z1447,Z1447⟩,⟨Z2325,(R Z5683 u120 120),Z2325,Z2325⟩,⟨(R u121 Z3136 121),(R Z6730 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z910,Z4286,Z7506,Z910⟩,⟨(R u91 Z1586 91),(R Z5139 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2488,Z5850,Z2488,Z2488⟩,⟨Z3270,Z6850,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R Z7000 u70 70),(R u65 Z129 65)⟩,⟨Z1148,(R Z4568 u100 100),Z7735,Z1148⟩,⟨(R u101 Z1899 101),(R Z5336 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2768,Z6197,Z2768,Z2768⟩⟩,⟨⟨Z488,Z3752,Z7139,Z488⟩,⟨Z1345,(R Z4716 u120 120),Z1345,Z1345⟩,⟨Z2162,(R Z5472 u100 100),Z2162,Z2162⟩,⟨(R u121 Z2939 121),Z6534,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),(R Z4126 u14 14),Z7308,(R (R Z723 u70 70) u80 80)⟩,⟨Z1504,(R Z5070 u14 14),Z1504,Z1504⟩,⟨Z2378,Z5732,Z2378,Z2378⟩,⟨Z3175,Z6752,Z3175,Z3175⟩⟩,⟨⟨Z933,(R Z4332 u100 100),Z7558,Z933⟩,⟨Z1634,(R (R Z5156 u14 14) u100 100),Z1634,Z1634⟩,⟨Z2560,(R Z5954 u70 70),Z2560,Z2560⟩,⟨Z3288,(R (R (R Z6888 u21 21) u70 70) u85 85),Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,(R Z6915 u70 70),(R u65 Z24 65)⟩,⟨(R u52 Z996 52),Z4434,(R (R Z7591 u21 21) u85 85),(R u52 Z996 52)⟩,⟨Z1712,(R Z5192 u14 14),Z1712,Z1712⟩,⟨(R Z2642 u116 116),Z6024,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z191 u100 100),Z3589,Z7044,(R Z191 u100 100)⟩,⟨Z1201,(R Z4608 u120 120),Z7790,Z1201⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5392,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2811,(R (R Z6350 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z544 91),Z3840,Z7205,(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R Z4933 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),(R (R Z5547 u100 100) u120 120),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2975 121),Z6599,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,(R Z4177 u14 14),Z7360,Z776⟩,⟨Z1535,(R Z5091 u14 14),Z1535,Z1535⟩,⟨Z2409,(R (R Z5770 u100 100) u120 120),Z2409,Z2409⟩,⟨Z3205,Z6800,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R Z6956 u70 70),(R u1 Z40 1)⟩,⟨Z1036,Z4482,(R (R Z7626 u21 21) u85 85),Z1036⟩,⟨Z1788,Z5240,Z1788,Z1788⟩,⟨(R u52 Z2660 52),(R Z6080 u70 70),(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u72 Z331 72),Z3639,Z7089,(R u72 Z331 72)⟩,⟨Z1228,Z4652,Z1228,Z1228⟩,⟨(R u121 Z2096 121),Z5415,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,(R (R Z6410 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u108 Z607 108),Z3881,Z7233,(R u108 Z607 108)⟩,⟨(R u27 Z1404 27),Z4978,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),Z5606,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6714 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z883,(R Z4238 u120 120),Z7397,Z883⟩,⟨Z1553,(R Z5115 u14 14),Z1553,Z1553⟩,⟨(R u16 Z2439 16),(R Z5788 u100 100),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3257,Z6823,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3441,(R Z6979 u70 70),(R u1 Z91 1)⟩,⟨Z1115,(R Z4538 u120 120),Z7673,Z1115⟩,⟨(R u37 Z1885 37),Z5316,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2712 37),Z6146,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3713,Z7113,(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4688,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2143 u44 44),Z5457,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2874,Z6454,Z2874,Z2874⟩⟩,⟨⟨Z666,Z4094,Z7263,Z666⟩,⟨Z1470,(R Z5052 u120 120),Z1470,Z1470⟩,⟨Z2341,(R Z5709 u100 100),Z2341,Z2341⟩,⟨(R u121 Z3143 121),Z6736,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,(R Z4298 u120 120),Z7519,Z918⟩,⟨(R u91 Z1596 91),(R Z5143 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),Z5854,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3274,Z6855,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z150,Z3540,(R Z7007 u70 70),Z150⟩,⟨Z1157,(R (R Z4574 u100 100) u120 120),Z7740,Z1157⟩,⟨(R u101 Z1904 101),(R Z5363 u100 100),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2777 u38 38),Z6214,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z498,Z3763,Z7144,Z498⟩,⟨Z1352,Z4724,Z1352,Z1352⟩,⟨(R Z2193 u44 44),Z5488,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),Z6546,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4140 u14 14),(R (R Z7320 u21 21) u85 85),(R u16 Z729 16)⟩,⟨Z1511,(R Z5074 u14 14),Z1511,Z1511⟩,⟨Z2382,Z5737,Z2382,Z2382⟩,⟨Z3182,Z6759,Z3182,Z3182⟩⟩,⟨⟨(R u27 Z941 27),(R Z4354 u120 120),Z7566,(R u27 Z941 27)⟩,⟨Z1647,(R Z5165 u14 14),Z1647,Z1647⟩,⟨Z2584,Z5965,Z2584,Z2584⟩,⟨Z3293,(R Z6892 u70 70),Z3293,Z3293⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36840 ok36840)
