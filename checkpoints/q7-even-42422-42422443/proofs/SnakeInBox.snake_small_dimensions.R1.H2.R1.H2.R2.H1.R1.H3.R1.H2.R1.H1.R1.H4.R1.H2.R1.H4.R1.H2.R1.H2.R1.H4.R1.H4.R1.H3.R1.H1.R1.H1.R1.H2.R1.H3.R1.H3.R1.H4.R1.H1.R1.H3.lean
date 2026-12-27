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
private def s25887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86870747512862) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 7895981169550786134046) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269653364884) (lf 16576462916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067180253) (lf 990873288056553492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9961593097067773902854) (lf 1144021519816441908) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93089501971846011145191444) (lf 837764095133827116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 139652943790294) (lf 999889283538255880) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304291885248) (lf 1071946878650204196) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 102815008792731) (lf 139651063988320) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 9298276011418640646208) (lf 1548349) (lf 1548349)) (node (lf 68726792478821) (lf 792723697592205324) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424567) (lf 130849266253892) (lf 3424567) (lf 3424567))) (node (node (lf 6510092319) (lf 6641539521041959993372) (lf 6510092319) (lf 6510092319)) (node (lf 8657575997) (lf 1112470481350590478) (lf 8657575997) (lf 8657575997)) (node (lf 9224480056518695862450) (lf 9445471634152094990350) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3187075))) (node (node (node (lf 1597575) (lf 1035935127954047016) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9150620975343705309214) (lf 1433647) (lf 1433647)) (node (lf 2039961) (lf 140746079264838) (lf 2039961) (lf 2039961)) (node (lf 9445872513899808129212) (lf 10335322138) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161240211) (lf 963875882702389312) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 1026915279752134700) (lf 1515699) (lf 1515699)) (node (lf 8634112179769926238370) (lf 103358656905224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260681) (lf 129754989428796) (lf 3260681) (lf 3260681))) (node (node (lf 51129237069845) (lf 1144040762276560998) (lf 51129237069845) (lf 51129237069845)) (node (lf 95507501207548606221221916) (lf 1117018059967430756) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 138554371817644) (lf 15972810764) (lf 138554371817644) (lf 138554371817644)) (node (lf 3260741) (lf 1071978764487606342) (lf 3260741) (lf 3260741))) (node (node (lf 55528894308389) (lf 9371702679952213475356) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 999897533499818004) (lf 1597507) (lf 1597507)) (node (lf 16980549845) (lf 78070023749646) (lf 16980549845) (lf 16980549845)) (lf 878287699444989976))) (node (node (node (lf 2483200005) (lf 1026927928967725100) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622121) (lf 864783494948585512) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 4697718792) (lf 16846119067) (lf 16846119067)) (node (lf 9445881521099734106302) (lf 999883785980379162) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99516339658901) (lf 116557561462868) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 1116988373153349678) (lf 4362543157) (lf 4362543157)) (node (lf 1892455) (lf 1153042459476590600) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 140752387571806) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730843) (lf 702645112269930520) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 974856) (lf 106115557073053) (lf 106115557073053)) (node (lf 140203773452463) (lf 130849266237452) (lf 140203773452463) (lf 140203773452463)) (lf 3539285)) (node (node (lf 8412526040113556504708) (lf 7084387479601361141788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063621130) (lf 990882084149420068) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16712114361) (lf 8707556838504631844884) (lf 16712114361) (lf 16712114361)) (lf 1116976279800709144))) (node (node (node (lf 9740061028098481635332) (lf 1144021519413788718) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953460911) (lf 1035920280788975656) (lf 12953460911) (lf 12953460911)) (node (lf 121510666338460) (lf 81368424022024) (lf 121510666338460) (lf 121510666338460)) (node (lf 70926889590881) (lf 120957285662756) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10671546515) (lf 117657073221718) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 954868681635692608) (lf 16711688377) (lf 16711688377)) (node (lf 8121016361) (lf 990873288056143884) (lf 8121016361) (lf 8121016361)) (node (lf 3309861) (lf 8781650074967428808752) (lf 3309861) (lf 3309861))) (node (node (lf 122606218076311) (lf 774702706307989528) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 98417296834572) (lf 8523341883) (lf 8523341883)) (node (lf 1007699) (lf 81373390077966) (lf 1007699) (lf 1007699)) (lf 3195245)) (node (node (lf 2751782921) (lf 9150611967044938924060) (lf 2751782921) (lf 2751782921)) (node (lf 14698586323) (lf 15838666860) (lf 14698586323) (lf 14698586323)) (node (lf 16846119099) (lf 140747421515796) (lf 16846119099) (lf 16846119099)) (lf 85771235885084)))) (node (node (node (node (lf 548871) (lf 1144021518340046878) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 783713204097630238) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672278) (lf 122053777408068) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719069) (lf 8707854076080038838292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745222791) (lf 102263910301754) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 8412580083304722071596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144036915530088606) (lf 12616957960) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227907) (lf 9445723847825856102436) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 125357412712548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 125351842578528) (lf 68723839311931) (lf 68723839311931)) (node (lf 68726792429613) (lf 990882084149297164) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 1071977664975962180) (lf 3391803) (lf 3391803))) (node (node (lf 6510092313) (lf 711654510547943452) (lf 6510092313) (lf 6510092313)) (node (lf 106115691421873) (lf 135799216046094) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121131061) (lf 9530032142) (lf 8121131061) (lf 8121131061)) (lf 3416479))) (node (node (node (lf 1335443) (lf 1116999921246863400) (lf 1335443) (lf 1335443)) (node (lf 131403519221927) (lf 774711501327269928) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 1112519964609069148) (lf 8255152219) (lf 8255152219)) (node (lf 70927023726687) (lf 129752707727386) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 46731190542357) (lf 1026926277485690944) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023609) (lf 1144008871808598060) (lf 2023609) (lf 2023609)) (node (lf 7315693637) (lf 120952453627912) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 14898937924) (lf 3195149) (lf 3195149))) (node (node (lf 1946329101) (lf 138551552344176) (lf 1946329101) (lf 1946329101)) (node (lf 106115557187765) (lf 1144050653250650224) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129856929839) (lf 990888681219162124) (lf 62129856929839) (lf 62129856929839)) (node (lf 3211591) (lf 8781713149551467921500) (lf 3211591) (lf 3211591))) (node (node (lf 99517413499043) (lf 774704905331245084) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 738675004706947098) (lf 1859779) (lf 1859779)) (node (lf 16443416757) (lf 999877188910628878) (lf 16443416757) (lf 16443416757)) (lf 774702708119928856))) (node (node (node (lf 11007066245) (lf 1116987274916986924) (lf 11007066245) (lf 11007066245)) (node (lf 62126769446957) (lf 954855486422417448) (lf 62126769446957) (lf 62126769446957)) (node (lf 68725987057749) (lf 130849265778696) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 1062934181703106586) (lf 2105473) (lf 2105473))) (node (node (lf 6641530511650192507012) (lf 1035944475614822484) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543145) (lf 837768493180338228) (lf 4362543145) (lf 4362543145)) (node (lf 7449927719) (lf 1153051255569743880) (lf 7449927719) (lf 7449927719)) (node (lf 3408153) (lf 8707709976285125509168) (lf 3408153) (lf 3408153))) (node (node (lf 120958896808090) (lf 711652310450946072) (lf 120958896808090) (lf 120958896808090)) (node (lf 139100905971885) (lf 120952453488648) (lf 139100905971885) (lf 139100905971885)) (node (lf 139654017630382) (lf 129749620408332) (lf 139654017630382) (lf 139654017630382)) (lf 3539287)) (node (node (lf 11342766243) (lf 864776897878818844) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 1153011673150677028) (lf 1794187) (lf 1794187)) (node (lf 8523849851) (lf 738671707312914452) (lf 8523849851) (lf 8523849851)) (lf 1143997877564981272))) (node (node (node (lf 1188972293469052932) (lf 954870335466537012) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953460905) (lf 1144006672785473576) (lf 12953460905) (lf 12953460905)) (node (lf 1826911) (lf 1062930883167813640) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 792723698934480932) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1677910025) (lf 1135024766928781398) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1035933474257371200) (lf 1531963) (lf 1531963)) (node (lf 8121098281) (lf 738675003700232204) (lf 8121098281) (lf 8121098281)) (node (lf 3211569) (lf 1062952873400762428) (lf 3211569) (lf 3211569))) (node (node (lf 122608365592719) (lf 9371729699350954491928) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 4563820556) (lf 12953575599) (lf 12953575599)) (node (lf 2007267) (lf 666610814874189838) (lf 2007267) (lf 2007267)) (lf 3285391)) (node (node (lf 3288670217) (lf 1116978477548830748) (lf 3288670217) (lf 3288670217)) (node (lf 64327672045637) (lf 17180917879) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926889492573) (lf 8191147083631627206676) (lf 70926889492573) (lf 70926889492573)) (lf 1035935127148740636)))) (node (node (node (node (lf 1106053) (lf 864783496760524840) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 7822284265248361283614) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761493) (lf 130853897093188) (lf 1761493) (lf 1761493)) (node (lf 141304224522429) (lf 9445732846229017837588) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1441934) (lf 1035935129162006586) (lf 1441934) (lf 1441934)) (node (lf 134702859460773) (lf 9298023798844391161900) (lf 134702859460773) (lf 134702859460773)) (node (lf 8657838173) (lf 14898937864) (lf 8657838173) (lf 8657838173)) (node (lf 3416479) (lf 11811733552) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 1135032463510175844) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064438813) (lf 136347495825504) (lf 33539064438813) (lf 33539064438813)) (node (lf 13429788191944845590572) (lf 1153011673150554124) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326269) (lf 1071986461069115460) (lf 3326269) (lf 3326269))) (node (node (lf 1297089473536032792) (lf 7084306414808068325404) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 141300197728433) (lf 1062947927880466446) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852564565) (lf 130851414065166) (lf 7852564565) (lf 7852564565)) (lf 3359103))) (node (node (node (lf 1089541) (lf 878300894926897196) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 9297933724652820332584) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 78066265194504) (lf 14967087323) (lf 14967087323)) (node (lf 141304358985967) (lf 8117360110635189665818) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 83418980732527781374738436) (lf 107215269527616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564839) (lf 1135001672419770412) (lf 1564839) (lf 1564839)) (node (lf 59930162274341) (lf 140746078846984) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 14764703814) (lf 3326221) (lf 3326221))) (node (node (lf 6241361933) (lf 1135043458626453624) (lf 6241361933) (lf 6241361933)) (node (lf 103916399665325) (lf 16575987720) (lf 103916399665325) (lf 103916399665325)) (node (lf 69826438324327) (lf 103358656905228) (lf 69826438324327) (lf 69826438324327)) (lf 3342663)) (node (node (lf 125906229469349) (lf 7084333436405832597532) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565910645915652) (lf 990876586591281178) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 974935) (lf 8707863079980758712334) (lf 974935) (lf 974935)) (lf 963853892469833752))) (node (node (node (lf 2617319431) (lf 1144021519279570988) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333678124) (lf 1035920280117837864) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492374438441861204) (lf 78070023307272) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841345) (lf 8781641055673546145818) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7822230220957683957892) (lf 1117009268907638868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639529) (lf 9371810779537410097204) (lf 8120639529) (lf 8120639529)) (node (lf 1108016365720846502) (lf 1152999578522468364) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244315) (lf 1071953475719954480) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 7084306412609045069848) (lf 2080595991) (lf 2080595991)) (node (lf 9298023808194401697964) (lf 130853897093128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584210993) (lf 1071977664975962124) (lf 7584210993) (lf 7584210993)) (lf 3162463)) (node (node (lf 11745419427) (lf 8412670146501176623132) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 12616958003) (lf 7449731143) (lf 7449731143)) (node (lf 17114833147) (lf 8707601874500905631764) (lf 17114833147) (lf 17114833147)) (lf 878294296783290396))) (node (node (node (lf 221195) (lf 1026927929504596020) (lf 221195) (lf 221195)) (node (lf 483379) (lf 6641611587432091074604) (lf 483379) (lf 483379)) (node (lf 52232909938719) (lf 84667093172232) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926084087873) (lf 846766894463025188) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10268893333) (lf 126456924258400) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 1144019866924875840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449960547) (lf 84666958954508) (lf 7449960547) (lf 7449960547)) (node (lf 3375413) (lf 1062952873400778812) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459918) (lf 864774698855563288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 122057803939852) (lf 12819325087) (lf 12819325087)) (node (lf 2023651) (lf 6936669404126758780942) (lf 2023651) (lf 2023651)) (lf 3359091)) (node (node (lf 828759099802173604) (lf 9372062967922403770396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12544308434414017740820) (lf 1112510066051481648) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 114852675792889672658419772) (lf 846758098504220692) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1116999920441557020)))) (node (node (node (node (lf 1597573) (lf 107213658783784) (lf 1597573) (lf 1597573)) (node (lf 129754184655012) (lf 9298023791147809767454) (lf 129754184655012) (lf 129754184655012)) (node (lf 16711868569) (lf 129754385449030) (lf 16711868569) (lf 16711868569)) (node (lf 139104127525053) (lf 6936714446720102334490) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1812127763) (lf 1116999922454822970) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 9298113870836938735660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15504023779) (lf 96761587040264) (lf 15504023779) (lf 15504023779)) (node (lf 3383707) (lf 12617023548) (lf 3383707) (lf 3383707))) (node (node (lf 4093878299) (lf 126456924340326) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 1144050653250650208) (lf 35738221977629) (lf 35738221977629)) (node (lf 139104127639725) (lf 573452) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 1062970465587003462) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 8486258964412544385052) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 792714901700608020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712114405) (lf 846754799969337358) (lf 16712114405) (lf 16712114405)) (lf 3473791))) (node (node (node (lf 4630585349) (lf 954870334929666092) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731410574) (lf 7084360464600666636328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070931) (lf 98312) (lf 14967070931) (lf 14967070931)) (node (lf 141304358756543) (lf 8117414153830718210074) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99516071190675) (lf 1135014321366990912) (lf 99516071190675) (lf 99516071190675)) (node (lf 2023591) (lf 810743597954924590) (lf 2023591) (lf 2023591)) (node (lf 129757741858980) (lf 130849266253832) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260687) (lf 129757136912476) (lf 3260687) (lf 3260687))) (node (node (lf 51131384569877) (lf 5829873772398985314328) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 98417296834568) (lf 139100906021021) (lf 139100906021021)) (node (lf 110620845065368920025317422) (lf 4698177548) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375445)) (node (node (lf 6641602578041397330052) (lf 7084360458003596869660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 1071955127940530202) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2023639) (lf 6936669407425293664276) (lf 2023639) (lf 2023639)) (lf 1026927927625547800))) (node (node (node (lf 4764852231) (lf 1035935128356700206) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783085) (lf 1144006672785342504) (lf 106114751783085) (lf 106114751783085)) (node (lf 12839492374438441811996) (lf 1071934784021839880) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023743073) (lf 96768029491236) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 5838725143) (lf 117660831187030) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 864793390553235514) (lf 12416622745) (lf 12416622745)) (node (lf 8121016421) (lf 792714901499052044) (lf 8121016421) (lf 8121016421)) (node (lf 3211553) (lf 1062946276331012144) (lf 3211553) (lf 3211553))) (node (node (lf 6375596047) (lf 9150341748868272947224) (lf 6375596047) (lf 6375596047)) (node (lf 4362592303) (lf 140754065293320) (lf 4362592303) (lf 4362592303)) (node (lf 70926084186161) (lf 1153043558988234764) (lf 70926084186161) (lf 70926084186161)) (lf 3473761)) (node (node (lf 15503515783) (lf 1116978477548699676) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 14764703795) (lf 7449731087) (lf 7449731087)) (node (lf 17114816747) (lf 120956211920916) (lf 17114816747) (lf 17114816747)) (lf 864776899690758172))) (node (node (node (lf 1206988890263601156) (lf 1116991672963498036) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1532083) (lf 9150368781461153497132) (lf 1532083) (lf 1532083)) (node (lf 105785658223678075989245982) (lf 1153006175592333320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358969537) (lf 1062939679261229092) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 85231410240267290920763402) (lf 136352529055840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004373065261234) (lf 9150620994035402981440) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846266603) (lf 1062934181702746124) (lf 16846266603) (lf 16846266603)) (node (lf 3506485) (lf 8707863105269526151228) (lf 3506485) (lf 3506485))) (node (node (lf 4362330141) (lf 1035911484695953432) (lf 4362330141) (lf 4362330141)) (node (lf 17114325151) (lf 135805658841100) (lf 17114325151) (lf 17114325151)) (node (lf 2056371) (lf 6936714440123032567822) (lf 2056371) (lf 2056371)) (lf 3252619)) (node (node (lf 101166882300068) (lf 756691605259616286) (lf 101166882300068) (lf 101166882300068)) (node (lf 16443482325) (lf 990895284127760444) (lf 16443482325) (lf 16443482325)) (node (lf 114852675792886373586534460) (lf 990873288056537108) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 864777999202385950))))) (node (node (node (node (node (lf 155653) (lf 107212987695134) (lf 155653) (lf 155653)) (node (lf 33538393350157) (lf 774706003769131038) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 120952453627955) (lf 1761367) (lf 1761367)) (node (lf 139105067180221) (lf 1062930883168223252) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 9961593105863866925062) (lf 864793392365174842) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 8412553061706957799468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610177982622) (lf 1062939679260966920) (lf 122610177982622) (lf 122610177982622)) (node (lf 141304291852480) (lf 1153011673150832676) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 120407194837147) (lf 1035953267949748324) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 9372062987713613070400) (lf 35738222026805) (lf 35738222026805)) (node (lf 68727060930661) (lf 846766893925957644) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 140746078863428) (lf 3506487) (lf 3506487))) (node (node (lf 4362313753) (lf 7084261378811794538524) (lf 4362313753) (lf 4362313753)) (node (lf 4362543153) (lf 806234502782550030) (lf 4362543153) (lf 4362543153)) (node (lf 2007157) (lf 96766553096206) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 1204363) (lf 92368305782824) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 1116979577060458526) (lf 61026184060943) (lf 61026184060943)) (node (lf 136353804877976) (lf 140754065293382) (lf 136353804877976) (lf 136353804877976)) (node (lf 9335178535360133824700) (lf 10335338522) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7748434236364146507923) (lf 963877535526600768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564857) (lf 94565516967980) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 990895278289027080) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 140750105870396) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 136348770959472) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 1117019159479058534) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1135037413930598572) (lf 17180917772) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293509) (lf 1071986461069115462) (lf 3293509) (lf 3293509))) (node (node (lf 55528894341157) (lf 6420241642551826022428) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 1062947928283119636) (lf 565315) (lf 565315)) (node (lf 16980549813) (lf 999877188910612494) (lf 16980549813) (lf 16980549813)) (lf 711652313336627224))) (node (node (node (lf 4630683653) (lf 1035935128222482476) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688745) (lf 9150449844055423057960) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675162) (lf 120952453169160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 1062934181703090202) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99516071190661) (lf 116561319559252) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 1144009971320225838) (lf 3825639465) (lf 3825639465)) (node (lf 7449927779) (lf 1062971565098647560) (lf 7449927779) (lf 7449927779)) (node (lf 3227925) (lf 130857722298476) (lf 3227925) (lf 3227925))) (node (node (lf 121508719730837) (lf 6198817661073102192664) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472877) (lf 2023432) (lf 139101174472877) (lf 139101174472877)) (node (lf 139654017663206) (lf 140746078846988) (lf 139654017663206) (lf 139654017663206)) (lf 3359063)) (node (node (lf 8412526040113757855876) (lf 837755300114546716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 999889283538378788) (lf 1794243) (lf 1794243)) (node (lf 17249018041) (lf 9445426601454356086804) (lf 17249018041) (lf 17249018041)) (lf 1116999920173121560))) (node (node (node (lf 1188963496369373188) (lf 878304193998700596) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751766697) (lf 9150620980841263448104) (lf 106114751766697) (lf 106114751766697)) (node (lf 138553297944732) (lf 81368558239752) (lf 138553297944732) (lf 138553297944732)) (node (lf 70926889590849) (lf 122056797306916) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 14429708439) (lf 117660831318102) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 963875879816708160) (lf 12416524441) (lf 12416524441)) (node (lf 8121098341) (lf 999880487445102604) (lf 8121098341) (lf 8121098341)) (node (lf 3375401) (lf 8781713125362212110384) (lf 3375401) (lf 3375401))) (node (node (lf 105014032031887) (lf 6641611576436974796824) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 135800692178956) (lf 4228243487) (lf 4228243487)) (node (lf 111830139851395718072385586) (lf 6493920524759159963662) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3244397)) (node (node (lf 26940786647049) (lf 9298185919634883772444) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 16577822828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034554964132026) (lf 792714902841458708) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 107212853477404)))) (node (node (node (node (lf 286739) (lf 878296496611885096) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 7084360459103108497438) (lf 59926403915789) (lf 59926403915789)) (node (lf 14967038163) (lf 135804584968260) (lf 14967038163) (lf 14967038163)) (node (lf 141304224719037) (lf 8781641052375011262484) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745353871) (lf 107214866743354) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447573) (lf 8486367059599694495788) (lf 103916265447573) (lf 103916265447573)) (node (lf 70925010329693) (lf 557064) (lf 70925010329693) (lf 70925010329693)) (node (lf 3252619) (lf 9445795905419894161444) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 1117018061242564708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504365) (lf 1135032458745249888) (lf 33539064504365) (lf 33539064504365)) (node (lf 13429788193594314408036) (lf 999889283538255884) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 1153042459476590660) (lf 3522875) (lf 3522875))) (node (node (lf 1297071879068287000) (lf 9297870667660967264284) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 141300197744817) (lf 98415820718094) (lf 141300197744817) (lf 141300197744817)) (node (lf 8389566565) (lf 120955809267726) (lf 8389566565) (lf 8389566565)) (lf 3441021))) (node (node (node (lf 1597587) (lf 1134999474403246120) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 8412490009113151242280) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869851) (lf 1062971569863491678) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634747966) (lf 130852219371546) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 46732801155093) (lf 1026927930309902400) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564851) (lf 9150611975841031946284) (lf 1564851) (lf 1564851)) (node (lf 7315693605) (lf 122052099473416) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 15838576708) (lf 3244301) (lf 3244301))) (node (node (lf 4093878293) (lf 139647305891952) (lf 4093878293) (lf 4093878293)) (node (lf 106115557187757) (lf 1144052852273938544) (lf 106115557187757) (lf 106115557187757)) (node (lf 69826572574823) (lf 999895880608120844) (lf 69826572574823) (lf 69826572574823)) (node (lf 3227975) (lf 9445795936206219739228) (lf 3227975) (lf 3227975))) (node (node (lf 125906229436579) (lf 9150359765465805717532) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487139394) (lf 10335182874) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 991351) (lf 1062927584633339918) (lf 991351) (lf 991351)) (lf 878300893584719896))) (node (node (node (lf 1105927) (lf 1116999921515298860) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 9298113868637915480104) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332555767837) (lf 140746078388232) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023841401) (lf 1153006175592693786) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 7822122132367603810436) (lf 116557561593940) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 9150422829054728552500) (lf 4362543129) (lf 4362543129)) (node (lf 6912794663) (lf 1153052355081388040) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 96761721421872) (lf 3522841) (lf 3522841))) (node (node (lf 990895282651873428) (lf 711652311524687896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 139100905971869) (lf 120958292295688) (lf 139100905971869) (lf 139100905971869)) (node (lf 7584211053) (lf 130849266253836) (lf 7584211053) (lf 7584211053)) (lf 3195229)) (node (node (lf 11745435815) (lf 9150449837458353291292) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 1153057305299779620) (lf 1925259) (lf 1925259)) (node (lf 8389615675) (lf 738671707447132180) (lf 8389615675) (lf 8389615675)) (lf 1144021517937393688))) (node (node (node (lf 1138699) (lf 98965375418420) (lf 1138699) (lf 1138699)) (node (lf 864788446912544936) (lf 9298275998224501112872) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701911) (lf 1153002877057400840) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089889) (lf 792723699068698660) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1677893641) (lf 1144031966183538774) (lf 1677893641) (lf 1677893641)) (node (lf 67624193466427) (lf 105560633245760) (lf 67624193466427) (lf 67624193466427)) (node (lf 1621357445350457384) (lf 10334978060) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3244337) (lf 1071960072789721148) (lf 3244337) (lf 3244337))) (node (node (lf 855771350710796430) (lf 810731502253277208) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 12013043724) (lf 12953575583) (lf 12953575583)) (node (lf 2007251) (lf 8191020979543525720078) (lf 2007251) (lf 2007251)) (lf 3309935)) (node (node (lf 89462576903014139050622984) (lf 1134992876326748188) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 51132995510293) (lf 98418102403120) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889492541) (lf 8707655917696434176020) (lf 70926889492541) (lf 70926889492541)) (lf 85771236016156)))) (node (node (node (node (lf 1138821) (lf 878307491728326696) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 864777996316704798) (lf 130304812916909) (lf 130304812916909)) (node (lf 16711868629) (lf 135805658841156) (lf 16711868629) (lf 16711868629)) (node (lf 139104664527069) (lf 8781713109969049321492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1204243) (lf 102263910432826) (lf 1204243) (lf 1204243)) (node (lf 134702859460757) (lf 9371810775139363586092) (lf 134702859460757) (lf 134702859460757)) (node (lf 1585337444088922204) (lf 15838576648) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3449251) (lf 120958090969136) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1144039659006836836) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 138546787516512) (lf 68723570860077) (lf 68723570860077)) (node (lf 13429788193594314358828) (lf 11811553292) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 1153051255569743940) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 7822176177757792567324) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695665) (lf 1071955127135223822) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564533) (lf 140747018862606) (lf 7852564533) (lf 7852564533)) (lf 3383707))) (node (node (node (lf 872488965) (lf 878304193461829676) (lf 872488965) (lf 872488965)) (node (lf 855780697969049742) (lf 7084333443002902364200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832853203) (lf 81365202731016) (lf 14832853203) (lf 14832853203)) (node (lf 141304358985951) (lf 8707655920994969059354) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 83418980840616371454885892) (lf 1116998270033264704) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564823) (lf 1144008871808729132) (lf 1564823) (lf 1564823)) (node (lf 130307497681061) (lf 120952453644296) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162383) (lf 14898937926) (lf 3162383) (lf 3162383))) (node (node (lf 6241624093) (lf 1144050654123114616) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021045) (lf 98415820259336) (lf 139100906021045) (lf 139100906021045)) (node (lf 69826438324271) (lf 103358791122956) (lf 69826438324271) (lf 69826438324271)) (lf 3162443)) (node (node (lf 99517413499013) (lf 783712104586002460) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511682) (lf 990890334647713818) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2040055) (lf 9445795893325266255886) (lf 2040055) (lf 2040055)) (lf 83572212629528))) (node (node (node (lf 4764803079) (lf 878307492130979886) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678120) (lf 92366493712424) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12839366271999406669852) (lf 990869989521211400) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023808625) (lf 8707863086577828479002) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7822230220957885309060) (lf 1135023663659057236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120639513) (lf 98963563479092) (lf 8120639513) (lf 8120639513)) (node (lf 135255434215590) (lf 693635708220506124) (lf 135255434215590) (lf 135255434215590)) (node (lf 3277083) (lf 1153018270220582960) (lf 3277083) (lf 3277083))) (node (node (lf 2080595983) (lf 756688306724732952) (lf 2080595983) (lf 2080595983)) (node (lf 9298023808194401697948) (lf 140746078707720) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70926084202545) (lf 1153042459476590604) (lf 70926084202545) (lf 70926084202545)) (lf 3277151)) (node (node (lf 15503515811) (lf 963856088607408156) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 1466436) (lf 5302181903) (lf 5302181903)) (node (lf 16980599019) (lf 96766955749396) (lf 16980599019) (lf 16980599019)) (lf 774704907143184412))) (node (node (node (lf 1171595) (lf 1035935128759353396) (lf 1171595) (lf 1171595)) (node (lf 417827) (lf 7084333445201925619756) (lf 417827) (lf 417827)) (node (lf 69825364451359) (lf 990876586591076360) (lf 69825364451359) (lf 69825364451359)) (node (lf 116061638501487749844697152) (lf 8117414159328276348964) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 12416393365) (lf 9329049696) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909018) (lf 1026926275673751616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8255299691) (lf 84667093172236) (lf 8255299691) (lf 8255299691)) (node (lf 3391797) (lf 1071960072789737532) (lf 3391797) (lf 3391797))) (node (node (lf 999903581552427150) (lf 1026904284635856920) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 129754385448972) (lf 17114325179) (lf 17114325179)) (node (lf 2023603) (lf 693632412504244238) (lf 2023603) (lf 2023603)) (lf 3391859)) (node (node (lf 96768366002340) (lf 9372080982320913285148) (lf 96768366002340) (lf 96768366002340)) (node (lf 14832804051) (lf 1112518862144634928) (lf 14832804051) (lf 14832804051)) (node (lf 114852675792889672658288700) (lf 8117414150532183326740) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1134992877333479452)))) (node (node (node (node (lf 1138823) (lf 1026913083346157608) (lf 1138823) (lf 1138823)) (node (lf 129754989985965) (lf 86868935573534) (lf 129754989985965) (lf 129754989985965)) (node (lf 2040021) (lf 130853897093190) (lf 2040021) (lf 2040021)) (node (lf 9445872513900345131228) (lf 8707601877799440515098) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659219) (lf 1144021520219095098) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 963864884700430380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15772459235) (lf 96761721257992) (lf 15772459235) (lf 15772459235)) (node (lf 3178761) (lf 12617039932) (lf 3178761) (lf 3178761))) (node (node (lf 6241361947) (lf 1117019160754192486) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 1144052852273938528) (lf 68723839311925) (lf 68723839311925)) (node (lf 139104127590573) (lf 14764703756) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178821) (lf 1071977664975962182) (lf 3178821) (lf 3178821))) (node (node (lf 29139809902627) (lf 756690506821730332) (lf 29139809902627) (lf 29139809902627)) (node (lf 1153027620231151792) (lf 846775146168942612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712114389) (lf 8117414147233648443406) (lf 16712114389) (lf 16712114389)) (lf 3309953))) (node (node (node (lf 1409392645) (lf 94567328907308) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 864783493874843688) (lf 1450033) (lf 1450033)) (node (lf 16846151899) (lf 96760244568072) (lf 16846151899) (lf 16846151899)) (node (lf 140204578824415) (lf 8707709964190497603610) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99516339626131) (lf 1144019867797536832) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023575) (lf 864786792409727022) (lf 2023575) (lf 2023575)) (node (lf 134155788370084) (lf 999920069864292360) (lf 134155788370084) (lf 134155788370084)) (node (lf 3293455) (lf 130856648556636) (lf 3293455) (lf 3293455))) (node (node (lf 51131384569869) (lf 6198808653873847435288) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557138605) (lf 135800692178952) (lf 106115557138605) (lf 106115557138605)) (node (lf 110621361578709332567638062) (lf 120952453627916) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391829)) (node (node (lf 8412526040113757855906) (lf 810733701276532764) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 11006271524) (lf 745551) (lf 745551)) (node (lf 2039929) (lf 693635711039127572) (lf 2039929) (lf 2039929)) (lf 1035935126880305176))) (node (node (node (lf 10134610055) (lf 107214061568046) (lf 10134610055) (lf 10134610055)) (node (lf 11879702701) (lf 8486529186987256873000) (lf 11879702701) (lf 11879702701)) (node (lf 139103053766813) (lf 1152999578522468360) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023743041) (lf 103365099356196) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 5838659591) (lf 1026938372113596502) (lf 5838659591) (lf 5838659591)) (node (lf 16711622837) (lf 9150449853951027707962) (lf 16711622837) (lf 16711622837)) (node (lf 6913040425) (lf 846758097832804364) (lf 6913040425) (lf 6913040425)) (node (lf 3244321) (lf 8707854091473201627184) (lf 3244321) (lf 3244321))) (node (node (lf 6375858207) (lf 9297915701458217795608) (lf 6375858207) (lf 6375858207)) (node (lf 8523358271) (lf 98415820259340) (lf 8523358271) (lf 8523358271)) (node (lf 8657969201) (lf 1071986461069115404) (lf 8657969201) (lf 8657969201)) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 1134992876326617116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 14765416540) (lf 5839167571) (lf 5839167571)) (node (lf 17114816731) (lf 122055723565076) (lf 17114816731) (lf 17114816731)) (lf 878307490923020316))) (node (node (node (lf 1206988891270258698) (lf 1116999922052169780) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466531) (lf 810742497369554988) (lf 1466531) (lf 1466531)) (node (lf 140202699612375) (lf 11006148616) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224751809) (lf 1153011673150816292) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 85232590831888008332066826) (lf 138547794247776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 1116998268758130752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943843) (lf 1071941381091704844) (lf 16040943843) (lf 16040943843)) (node (lf 3522869) (lf 120952453644356) (lf 3522869) (lf 3522869))) (node (node (lf 6509813789) (lf 9150620972045170425880) (lf 6509813789) (lf 6509813789)) (node (lf 1581121) (lf 140749501890572) (lf 1581121) (lf 1581121)) (node (lf 1859795) (lf 738668408778031118) (lf 1859795) (lf 1859795)) (lf 3408249)) (node (node (lf 1417261) (lf 8486258965512056012830) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 4698177587) (lf 14832803989) (lf 14832803989)) (node (lf 141304224768237) (lf 999880487445495828) (lf 141304224768237) (lf 141304224768237)) (lf 878307491057238046))))) (node (node (node (node (node (lf 155655) (lf 1026907585788018718) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 9371720695450234617886) (lf 59927477755949) (lf 59927477755949)) (node (lf 52232641470535) (lf 120958292295748) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067049149) (lf 1153002877057810452) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 9961593105864873598986) (lf 878307492936286266) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93091568025198314593337364) (lf 9150422824656682041388) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139652943790238) (lf 1071946878649925640) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304157634752) (lf 8707854084876131860516) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 102815008776339) (lf 1035953271707844708) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026797) (lf 1026937269984690260) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129722662957) (lf 90164517175308) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522871) (lf 999920069864292420) (lf 3522871) (lf 3522871))) (node (node (lf 6509797401) (lf 7822131141761518780444) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 9529876494) (lf 8657575985) (lf 8657575985)) (node (lf 8389599349) (lf 103363622961166) (lf 8389599349) (lf 8389599349)) (lf 3375485))) (node (node (node (lf 1335435) (lf 107213658914856) (lf 1335435) (lf 1335435)) (node (lf 11142328850567662002214) (lf 6420241649148895789096) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794139) (lf 1062970470351863900) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 120956614574106) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1220629) (lf 105562445185088) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 1116987273641721900) (lf 1515687) (lf 1515687)) (node (lf 6778806341) (lf 1062952873400696840) (lf 6778806341) (lf 6778806341)) (node (lf 3326217) (lf 573508) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 136352529055856) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714816837451367415836) (lf 1144040757645934694) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138554371768492) (lf 96761587040268) (lf 138554371768492) (lf 138554371768492)) (node (lf 3342661) (lf 1153051255569743942) (lf 3342661) (lf 3342661))) (node (node (lf 88255274378863047984037892) (lf 7822194192156302082076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1112518860265586708) (lf 581699) (lf 581699)) (node (lf 16443547861) (lf 1062927584633323534) (lf 16443547861) (lf 16443547861)) (lf 756688309610414104))) (node (node (node (lf 4630814725) (lf 94567329038380) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 9298023796645367906344) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 122052099014664) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 1071941381092048922) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 117110136316053) (lf 1026937272601968724) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 1035923579323858990) (lf 3825639449) (lf 3825639449)) (node (lf 6913024071) (lf 1071978764487606280) (lf 6913024071) (lf 6913024071)) (node (lf 3277077) (lf 140753327095916) (lf 3277077) (lf 3277077))) (node (node (lf 103364630364308) (lf 6641539518842936737816) (lf 103364630364308) (lf 103364630364308)) (node (lf 139101174472861) (lf 12013043720) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407344877742) (lf 120952453644300) (lf 131407344877742) (lf 131407344877742)) (lf 3408215)) (node (node (lf 3154452519) (lf 9150422815860589019164) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 999897534573559844) (lf 1925315) (lf 1925315)) (node (lf 1153058410315284664) (lf 90169885884436) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1134990678310223896))) (node (node (node (lf 1188972292462395396) (lf 864790093830291508) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11879686313) (lf 1116985074618597416) (lf 11879686313) (lf 11879686313)) (node (lf 1135028616763703452) (lf 990873288056143880) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889525345) (lf 129753378816036) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 7895918115861830975622) (lf 1117010364661170262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 963875880890449984) (lf 16711622825) (lf 16711622825)) (node (lf 7584129065) (lf 1062930883167813644) (lf 7584129065) (lf 7584129065)) (node (lf 3457327) (lf 103358791188540) (lf 3457327) (lf 3457327))) (node (node (lf 122606218076303) (lf 783709905562746904) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 1466380) (lf 8523341871) (lf 8523341871)) (node (lf 2023669) (lf 6936642382528994508814) (lf 2023669) (lf 2023669)) (lf 3309933)) (node (node (lf 3288670245) (lf 1035913683719208988) (lf 3288670245) (lf 3288670245)) (node (lf 1744981) (lf 15972810803) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 792714902975676436) (lf 2072701) (lf 2072701)) (lf 1026906486276390940)))) (node (node (node (node (lf 548883) (lf 810740301231980584) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 810734800788160542) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967038103) (lf 129754385449028) (lf 14967038103) (lf 14967038103)) (node (lf 141304224653533) (lf 9445723839029763080212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 783713206178758790) (lf 1026922978950807610) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 864785693971841068) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338141) (lf 573448) (lf 6510338141) (lf 6510338141)) (node (lf 3318163) (lf 103365904662576) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1117018065000661092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 126451354222688) (lf 33539064504349) (lf 33539064504349)) (node (lf 13429734148749317144620) (lf 1062939679260966924) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195197) (lf 1062971565098647620) (lf 3195197) (lf 3195197))) (node (node (lf 1297089471254331416) (lf 6346436651858344083484) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 106115557171377) (lf 135799216062478) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389566549) (lf 122055320911886) (lf 8389566549) (lf 8389566549)) (lf 3506557))) (node (node (node (lf 1597603) (lf 1135014319756378152) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 774711502401011752) (lf 131403519221903) (lf 131403519221903)) (node (lf 8255168603) (lf 1071986465699643500) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634616894) (lf 140747824168986) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 46732801187861) (lf 1035935129564659776) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466535) (lf 9298185928430976794668) (lf 1466535) (lf 1466535)) (node (lf 7852564549) (lf 129749620391944) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 15972810820) (lf 3260685) (lf 3260685))) (node (node (lf 6241361941) (lf 139651063988336) (lf 6241361941) (lf 6241361941)) (node (lf 106115557187741) (lf 135800021213210) (lf 106115557187741) (lf 106115557187741)) (node (lf 62129856897071) (lf 1062946276330831884) (lf 62129856897071) (lf 62129856897071)) (node (lf 3260743) (lf 9445804943405474496604) (lf 3260743) (lf 3260743))) (node (node (lf 99517413531813) (lf 9297933718055750565916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463387459588) (lf 12013748250) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1040503) (lf 1071934784022298638) (lf 1040503) (lf 1040503)) (lf 864774700667502616))) (node (node (node (lf 1006706695) (lf 1135001673426501676) (lf 1006706695) (lf 1006706695)) (node (lf 11215908654132681343016) (lf 963862686750916648) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057693) (lf 666610811518697480) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023841393) (lf 8191345245313766752282) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 7822230220957885309074) (lf 116561319690324) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705081) (lf 864790090944610356) (lf 8120705081) (lf 8120705081)) (node (lf 131407143526567) (lf 9529573388) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162395) (lf 990888681219326000) (lf 3162395) (lf 3162395))) (node (node (lf 120958896808084) (lf 9150296712871999160344) (lf 120958896808084) (lf 120958896808084)) (node (lf 139100905906333) (lf 122057803939848) (lf 139100905906333) (lf 139100905906333)) (node (lf 62129856946225) (lf 140746078863372) (lf 62129856946225) (lf 62129856946225)) (lf 3277149)) (node (node (lf 11342766215) (lf 9298023790048298139676) (lf 11342766215) (lf 11342766215)) (node (lf 128657491771530) (lf 11811577904) (lf 128657491771530) (lf 128657491771530)) (node (lf 8523833403) (lf 8117306064141126238228) (lf 8523833403) (lf 8523833403)) (lf 878288799225069596))) (node (node (node (lf 106507) (lf 107214464090164) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 9372062974519473537064) (lf 1466419) (lf 1466419)) (node (lf 53332690001951) (lf 10334978056) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621089857) (lf 8117360116132747804708) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 3825410057) (lf 125353654517856) (lf 3825410057) (lf 3825410057)) (node (lf 67624059232283) (lf 1116998268757999680) (lf 67624059232283) (lf 67624059232283)) (node (lf 1925227) (lf 792718200033984524) (lf 1925227) (lf 1925227)) (node (lf 3260721) (lf 1153024867290349628) (lf 3260721) (lf 3260721))) (node (node (lf 999886538786652302) (lf 810731503327019032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 7986511884) (lf 17114341567) (lf 17114341567)) (node (lf 2007219) (lf 8707529813608332689422) (lf 2007219) (lf 2007219)) (lf 3457393)) (node (node (lf 97318121824421) (lf 1144000075715706908) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308438262509879364) (lf 135801497747504) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926889361469) (lf 8781442893991406600212) (lf 70926889361469) (lf 70926889361469)) (lf 107212853608476)))) (node (node (node (node (lf 1204357) (lf 963877533915988008) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 864777997390446622) (lf 130304812884133) (lf 130304812884133)) (node (lf 2040023) (lf 120958292295750) (lf 2040023) (lf 2040023)) (node (lf 139104664527037) (lf 9445795896623801139220) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1543675923) (lf 107214866874426) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 954857685445673004) (lf 134702322458773) (lf 134702322458773)) (node (lf 6913040483) (lf 15972810760) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 129754184122416) (lf 3514795) (lf 3514795))) (node (node (lf 1946378261) (lf 1144039662764933220) (lf 1946378261) (lf 1946378261)) (node (lf 68723570860061) (lf 139646433362016) (lf 68723570860061) (lf 68723570860061)) (node (lf 139104127639781) (lf 12616957964) (lf 139104127639781) (lf 139104127639781)) (node (lf 3375425) (lf 1153052355081388100) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 756690505747988508) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118384) (lf 806229005626982420) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852433461) (lf 792711604440793102) (lf 7852433461) (lf 7852433461)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 864785695783780396) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731410598) (lf 783718700582027304) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846135515) (lf 84664140267528) (lf 16846135515) (lf 16846135515)) (node (lf 141304358887647) (lf 8781442897289941483546) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 83418980840616371656237060) (lf 1116999922857476160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023615) (lf 9372062976718496792620) (lf 2023615) (lf 2023615)) (node (lf 134706081079461) (lf 122052099489800) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 15838576710) (lf 3211535) (lf 3211535))) (node (node (lf 33537050976269) (lf 1144050657881211000) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399599773) (lf 135799215603720) (lf 103916399599773) (lf 103916399599773)) (node (lf 69826438291503) (lf 990895278289027084) (lf 69826438291503) (lf 69826438291503)) (lf 3195211)) (node (node (lf 125906229502117) (lf 9150368772665060474908) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 999897533902471194) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2089207) (lf 6051225691885624573972) (lf 2089207) (lf 2089207)) (lf 107212585041944))) (node (node (node (lf 1543626759) (lf 954870335063883822) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333661736) (lf 1116985074618466344) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839492374438441861148) (lf 999877188910170120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808609) (lf 8781713113267584204826) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 2080579607) (lf 1135023667417153620) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 1144013269855240244) (lf 12953526453) (lf 12953526453)) (node (lf 135255904018598) (lf 738671705165299724) (lf 135255904018598) (lf 135255904018598)) (node (lf 3293467) (lf 990888681219342384) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 8486258962213521129496) (lf 6375596059) (lf 6375596059)) (node (lf 9298010295745849426076) (lf 140749501890568) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657969261) (lf 1062971565098647564) (lf 8657969261) (lf 8657969261)) (lf 3318163)) (node (node (lf 11745419399) (lf 1026906483659112476) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 2023492) (lf 7449862223) (lf 7449862223)) (node (lf 16980599003) (lf 9932668948) (lf 16980599003) (lf 16980599003)) (lf 878296495806578716))) (node (node (node (lf 1269899) (lf 98965375549492) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 783720899605282860) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 1062934181702746120) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304359002361) (lf 8707709969688055742500) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 101165338640532) (lf 13087146080) (lf 101165338640532) (lf 101165338640532)) (node (lf 138001394393243) (lf 9150611986836148224064) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040960235) (lf 990876586591076364) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 8707854098070271393852) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140077751713934) (lf 83570400690200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 135805524606988) (lf 12819226783) (lf 12819226783)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419)) (lf 3506547)) (node (node (lf 101166412513444) (lf 6420223629252828135454) (lf 101166412513444) (lf 101166412513444)) (node (lf 14295916693) (lf 103366106054716) (lf 14295916693) (lf 14295916693)) (node (lf 114852675792889672121417788) (lf 8707709960891962720276) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1135014318951071772)))) (node (node (node (node (lf 1204359) (lf 1026927928699289640) (lf 1204359) (lf 1204359)) (node (lf 129754989961380) (lf 1116979577060327454) (lf 129754989961380) (lf 129754989961380)) (node (lf 1745049) (lf 135805658841158) (lf 1745049) (lf 1745049)) (node (lf 9445872513900345131196) (lf 96767358402586) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10403094675) (lf 954868683447631936) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 8412679162496524402732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15772475619) (lf 990888681219162120) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 120958896275516) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 1117019164512288870) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 1035953266137808996) (lf 68723839311917) (lf 68723839311917)) (node (lf 138554371817700) (lf 14898937868) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195205) (lf 1153042459476590662) (lf 3195205) (lf 3195205))) (node (node (lf 29140078370853) (lf 9150341751067296202780) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119024) (lf 98416223371284) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16712114357) (lf 8191201123528620867598) (lf 16712114357) (lf 16712114357)) (lf 116561319460875))) (node (node (node (lf 2483134469) (lf 107213927219244) (lf 2483134469) (lf 2483134469)) (node (lf 26941189365801) (lf 8412580081105698816040) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967070875) (lf 103358119641096) (lf 14967070875) (lf 14967070875)) (node (lf 140203773386943) (lf 84667093516314) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136283283) (lf 1144021520621748288) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361316282518) (lf 1035923578652721198) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1099008066820260004) (lf 1062970465587003400) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326223) (lf 129757271130206) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 7084252369413516525592) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557138589) (lf 417800) (lf 106115557138589) (lf 106115557138589)) (node (lf 140203773485287) (lf 122052099473420) (lf 140203773485287) (lf 140203773485287)) (lf 3424597)) (node (node (lf 8412490009117514285188) (lf 810733702350274588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647179) (lf 98417297096740) (lf 647179) (lf 647179)) (node (lf 13872528070710259515448) (lf 693635711173345300) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 83572212760600))) (node (node (node (lf 11208351879) (lf 1116999921649516590) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783081) (lf 1026913081534218280) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103053717661) (lf 693635708220506120) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 11006410788) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10268893331) (lf 1026938375871692886) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 1144016568390123578) (lf 12953526441) (lf 12953526441)) (node (lf 8121098343) (lf 81368424022028) (lf 8121098343) (lf 8121098343)) (node (lf 3277089) (lf 8781641067768174051376) (lf 3277089) (lf 3277089))) (node (node (lf 52228882915343) (lf 6420241640352802766872) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 98416222961676) (lf 4228341807) (lf 4228341807)) (node (lf 13577380161132323242032) (lf 1153051255569743884) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309929)) (node (node (lf 1384489) (lf 1144000075715575836) (lf 1384489) (lf 1384489)) (node (lf 5704933395) (lf 14899634270) (lf 5704933395) (lf 5704933395)) (node (lf 17114816699) (lf 129752305074196) (lf 17114816699) (lf 17114816699)) (lf 954848892238331932))) (node (node (node (lf 9887652997285959254020) (lf 1135006071473012788) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466515) (lf 810742498443296812) (lf 1466515) (lf 1466515)) (node (lf 140202699612319) (lf 846766893925957640) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304291885304) (lf 999889283538534436) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 85232590957989897477251082) (lf 138551552344160) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126003273486450842) (lf 1135012667536048192) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846282987) (lf 1153006175592333324) (lf 16846282987) (lf 16846282987)) (node (lf 3359031) (lf 122052099489860) (lf 3359031) (lf 3359031))) (node (node (lf 4362330137) (lf 1116976278525575192) (lf 4362330137) (lf 4362330137)) (node (lf 4362592305) (lf 140754065293324) (lf 4362592305) (lf 4362592305)) (node (lf 1859763) (lf 738668408912248846) (lf 1859763) (lf 1859763)) (lf 3424633)) (node (node (lf 33538393350181) (lf 756691606333358110) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443416725) (lf 12013060164) (lf 16443416725) (lf 16443416725)) (node (lf 141304224768221) (lf 1062930883168206868) (lf 141304224768221) (lf 141304224768221)) (lf 954849991749959710))))) (node (node (node (node (node (lf 286727) (lf 1116979578335592478) (lf 286727) (lf 286727)) (node (lf 59926672416781) (lf 7084333437505344225310) (lf 59926672416781) (lf 59926672416781)) (node (lf 52232641372183) (lf 122052099473459) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224719085) (lf 8191345242015231868948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671480967) (lf 954870335869190202) (lf 10671480967) (lf 10671480967)) (node (lf 93091568007182266614972436) (lf 864785692898099244) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139652943757470) (lf 11811553288) (lf 139652943757470) (lf 139652943757470)) (node (lf 3162371) (lf 8781641061171104284708) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 125353654616164) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026781) (lf 9298185950421209350228) (lf 35738222026781) (lf 35738222026781)) (node (lf 68727060930605) (lf 90164651393036) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 1062970465587003460) (lf 3359035) (lf 3359035))) (node (node (lf 6510092317) (lf 711654509474201628) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 98415820701710) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121131093) (lf 9530015758) (lf 8121131093) (lf 8121131093)) (lf 3391869))) (node (node (node (lf 1597579) (lf 1116985075893731368) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 7084324435803647606824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6376104027) (lf 1071977669606621276) (lf 6376104027) (lf 6376104027)) (node (lf 2089087) (lf 122056126218266) (lf 2089087) (lf 2089087))) (node (node (lf 29139004497941) (lf 107215269396544) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515671) (lf 1135001672419639340) (lf 1515671) (lf 1515671)) (node (lf 7852630117) (lf 4698177544) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 14764703812) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569883) (lf 138547794247792) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899516968988) (lf 1135043453861691504) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1957999) (lf 96761721257996) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 1153052355081388102) (lf 3162439) (lf 3162439))) (node (node (lf 88255274414894044026257412) (lf 774704904257503260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1153002877057654804) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 1152999578522910734) (lf 16443547829) (lf 16443547829)) (lf 878294296514854936))) (node (node (node (lf 11074183301) (lf 107213927350316) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605737) (lf 9371810772940340330536) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057755) (lf 129749619933192) (lf 68725987057755) (lf 68725987057755)) (node (lf 9408965512754617893054) (lf 999883785980395546) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136348821) (lf 1026937276360065108) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 1116988373153480750) (lf 8120639541) (lf 8120639541)) (node (lf 7449927751) (lf 1153043558988234760) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 140753461313646) (lf 3375385) (lf 3375385))) (node (node (lf 120956816408724) (lf 7084261376612771282968) (lf 120956816408724) (lf 120956816408724)) (node (lf 103915996946589) (lf 4698038280) (lf 103915996946589) (lf 103915996946589)) (node (lf 139654017663150) (lf 122052099489804) (lf 139654017663150) (lf 139654017663150)) (lf 3490135)) (node (node (lf 6912548903) (lf 864776896805077020) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 1062939679261089828) (lf 1925339) (lf 1925339)) (node (lf 2056315) (lf 6493992585651732906004) (lf 2056315) (lf 2056315)) (lf 1135014318682636312))) (node (node (node (lf 1188972293469052934) (lf 878307492533633076) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12953460909) (lf 1134999473396514856) (lf 12953460909) (lf 12953460909)) (node (lf 138553297895580) (lf 999880487445102600) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889525313) (lf 140748495257636) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1253401) (lf 1135024763170685014) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1026926274868412480) (lf 16711622809) (lf 16711622809)) (node (lf 8120999977) (lf 1153002877057400844) (lf 8120999977) (lf 8120999977)) (node (lf 3178801) (lf 990895278289092668) (lf 3178801) (lf 3178801))) (node (node (lf 122606218043535) (lf 9150368770466037219352) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 2023436) (lf 12953575611) (lf 12953575611)) (node (lf 2056437) (lf 666610814739972110) (lf 2056437) (lf 2056437)) (lf 3342701)) (node (node (lf 2751766537) (lf 9150620974244193681436) (lf 2751766537) (lf 2751766537)) (node (lf 51132995625029) (lf 17180917811) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889607261) (lf 8117360107336654782484) (lf 70926889607261) (lf 70926889607261)) (lf 1026927927893983260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878300894658461736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 7084387480700872769566) (lf 103915728511141) (lf 103915728511141)) (node (lf 1108007568553951382) (lf 130849266237491) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224653501) (lf 8707863083279293595668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1450127) (lf 1026927929907249210) (lf 1450127) (lf 1450127)) (node (lf 103915996881045) (lf 9150449846254446313516) (lf 103915996881045) (lf 103915996881045)) (node (lf 8657838175) (lf 14764703752) (lf 8657838175) (lf 8657838175)) (node (lf 3326211) (lf 11811717168) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1135032459752079460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 1117019159478976608) (lf 68723570860085) (lf 68723570860085)) (node (lf 13429788193594314407980) (lf 1071946878649925644) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309885) (lf 1071978764487606340) (lf 3309885) (lf 3309885))) (node (node (lf 1297089473536049180) (lf 6420223628153316507676) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 141300197728441) (lf 999897533097164814) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389566517) (lf 129751902421006) (lf 8389566517) (lf 8389566517)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 1144021519011135528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 9150359772062875484200) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 1153057310265835630) (lf 6376087579) (lf 6376087579)) (node (lf 115457138711701987074490430) (lf 792718201510559770) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 83417800140907063963435012) (lf 105562445316160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466519) (lf 1116987273641852972) (lf 1466519) (lf 1466519)) (node (lf 6778560549) (lf 130849266237448) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 17180917828) (lf 3293453) (lf 3293453))) (node (node (lf 4093878285) (lf 1135043454868357240) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472891) (lf 12012584968) (lf 139101174472891) (lf 139101174472891)) (node (lf 69826572574767) (lf 1071953475719790604) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293511) (lf 8781713150650979549278) (lf 3293511) (lf 3293511))) (node (node (lf 125905692598437) (lf 6641611578635998052380) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221259480481796) (lf 846775146571595802) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 974951) (lf 1152999578522927118) (lf 974951) (lf 974951)) (lf 954870333587488792))) (node (node (node (lf 1543577607) (lf 1135014320024813612) (lf 1543577607) (lf 1543577607)) (node (lf 11216124826914795126824) (lf 1026913080728879144) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 68725718556701) (lf 9529573384) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841377) (lf 8707854079378573721626) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 7822230218758660702340) (lf 1117009265149542484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 9150449850652492824628) (lf 3825541145) (lf 3825541145)) (node (lf 135255904018658) (lf 1062927584632881164) (lf 135255904018658) (lf 135255904018658)) (node (lf 3195163) (lf 1062946276330995760) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 6346436649659320827928) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 129754385448968) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657969263) (lf 1062970465587003404) (lf 8657969263) (lf 8657969263)) (lf 3342685)) (node (node (lf 15503532199) (lf 954848889352650780) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 12013928496) (lf 6375989319) (lf 6375989319)) (node (lf 8255266875) (lf 8191093040436098662420) (lf 8255266875) (lf 8255266875)) (lf 756690508633669660))) (node (node (node (lf 122891) (lf 1026919680415924276) (lf 122891) (lf 122891)) (node (lf 434227) (lf 9372080988917983051816) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 84666958954504) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926620958785) (lf 8707655926492527198244) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10330428896601853558792) (lf 125357412614240) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104751533025091634) (lf 1135012667535917120) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7449976939) (lf 846761396367736844) (lf 7449976939) (lf 7449976939)) (node (lf 3309873) (lf 990895278289109052) (lf 3309873) (lf 3309873))) (node (node (lf 999903581552459926) (lf 864774697781821464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 12013060108) (lf 12819325103) (lf 12819325103)) (node (lf 2056439) (lf 9445399576558056931342) (lf 2056439) (lf 2056439)) (lf 3482023)) (node (node (lf 101716705222821) (lf 9298275991627431346204) (lf 101716705222821) (lf 101716705222821)) (node (lf 12544308438262509879316) (lf 990888681219186736) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68726792364093) (lf 846758098370002964) (lf 68726792364093) (lf 68726792364093)) (lf 1116978478823964700)))) (node (node (node (node (lf 1335429) (lf 92368305651752) (lf 1335429) (lf 1335429)) (node (lf 103365905588388) (lf 9150449838557864919070) (lf 103365905588388) (lf 103365905588388)) (node (lf 1761433) (lf 122057803939910) (lf 1761433) (lf 1761433)) (node (lf 139104664395965) (lf 6493992588950267789338) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 8412670155297269645356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7181475939) (lf 17180917768) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 140749300564016) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 126453166243942) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 1135043453861691488) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307900350637) (lf 557068) (lf 130307900350637) (lf 130307900350637)) (node (lf 3440961) (lf 999920069864292422) (lf 3440961) (lf 3440961))) (node (node (lf 15235080355) (lf 8412471988117571960860) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 9932529684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16980582645) (lf 846754799835119630) (lf 16980582645) (lf 16980582645)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 878307491996762156) (lf 2483101701) (lf 2483101701)) (node (lf 1071953480082833550) (lf 783718701655769128) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832853147) (lf 90162369495048) (lf 14832853147) (lf 14832853147)) (node (lf 141304358887615) (lf 846761396904886298) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 86321931657363) (lf 1135012668542779456) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368215) (lf 810743596881182766) (lf 1368215) (lf 1368215)) (node (lf 134156258156770) (lf 129749620408328) (lf 134156258156770) (lf 134156258156770)) (node (lf 3244303) (lf 17180917830) (lf 3244303) (lf 3244303))) (node (node (lf 51129237020685) (lf 1144052856904466556) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 98416222961672) (lf 139100906021037) (lf 139100906021037)) (node (lf 110621361578709332567834702) (lf 1062952873400696844) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342667)) (node (node (lf 125906229436549) (lf 9371729701549977747484) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 1062947928685772826) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023655) (lf 6493947549655459119124) (lf 2023655) (lf 2023655)) (lf 1026904287253135384))) (node (node (node (lf 2617368583) (lf 1026916381881040942) (lf 2617368583) (lf 2617368583)) (node (lf 97318524526761) (lf 1134999473396383784) (lf 97318524526761) (lf 97318524526761)) (node (lf 12839492372788973043740) (lf 1062927584632881160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023808577) (lf 9445795899922336022554) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 5838675991) (lf 117657073090646) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 864793389479493690) (lf 12416622761) (lf 12416622761)) (node (lf 7584145509) (lf 9932275724) (lf 7584145509) (lf 7584145509)) (node (lf 3178785) (lf 999895880608301104) (lf 3178785) (lf 3178785))) (node (node (lf 2080563215) (lf 756688307798474776) (lf 2080563215) (lf 2080563215)) (node (lf 4362592315) (lf 140746079264776) (lf 4362592315) (lf 4362592315)) (node (lf 7584194609) (lf 1071978764487606284) (lf 7584194609) (lf 7584194609)) (lf 3342687)) (node (node (lf 15503581351) (lf 85769423945756) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 1466438) (lf 6375989263) (lf 6375989263)) (node (lf 16980598971) (lf 9932685332) (lf 16980598971) (lf 16980598971)) (lf 878300893853155356))) (node (node (node (lf 1206980094170578948) (lf 107214464221236) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482931) (lf 783720900679024684) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664121374) (lf 1071941381091704840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002305) (lf 990882084149559332) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1269787) (lf 136348770959456) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1035933474928508992) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15906726115) (lf 999883785980035084) (lf 15906726115) (lf 15906726115)) (node (lf 3473717) (lf 8781641074365243818044) (lf 3473717) (lf 3473717))) (node (node (lf 2080612377) (lf 1116976278525444120) (lf 2080612377) (lf 2080612377)) (node (lf 17114325167) (lf 130853897093132) (lf 17114325167) (lf 17114325167)) (node (lf 2056403) (lf 90169483231246) (lf 2056403) (lf 2056403)) (lf 3539315)) (node (node (lf 101166882300070) (lf 7084306415907579953182) (lf 101166882300070) (lf 101166882300070)) (node (lf 121510330785941) (lf 135802303053884) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852565098911132447113276) (lf 81368558632980) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 878294296917508126)))) (node (node (node (node (lf 1335431) (lf 1035920282600914984) (lf 1335431) (lf 1335431)) (node (lf 1062952877965025444) (lf 1035914783230836766) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16711852185) (lf 140749501890630) (lf 16711852185) (lf 16711852185)) (node (lf 9445872513900345000124) (lf 103364428267546) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14161191059) (lf 954870336271843392) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 9371909854331165917228) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15504007331) (lf 1062946276330831880) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 122058407919676) (lf 3227913) (lf 3227913))) (node (node (lf 33537051025429) (lf 1135033563021803622) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 9150621013826612281444) (lf 33538661785629) (lf 33538661785629)) (node (lf 130307833233580) (lf 15838576652) (lf 130307833233580) (lf 130307833233580)) (node (lf 3227973) (lf 1062971565098647622) (lf 3227973) (lf 3227973))) (node (node (lf 55528357437477) (lf 9297915703657241051164) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620096901296) (lf 990873288056397844) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16980549861) (lf 8707709957593427836942) (lf 16980549861) (lf 16980549861)) (lf 125353654517827))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 8486367057400671240232) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569883) (lf 4563501064) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099734106334) (lf 990876586591420442) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86321931657349) (lf 963886881576763476) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 95665028595758) (lf 1515577) (lf 1515577)) (node (lf 134156258156708) (lf 1071977664975962120) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178773) (lf 130856782774366) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230805) (lf 702645111196188696) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472885) (lf 1466376) (lf 139101174472885) (lf 139101174472885)) (node (lf 140203773485231) (lf 129749620391948) (lf 140203773485231) (lf 140203773485231)) (lf 3490133)) (node (node (lf 8412526037914533249156) (lf 9150395794262824747036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 98417297113124) (lf 876635) (lf 876635)) (node (lf 17249018101) (lf 8117261028144852451348) (lf 17249018101) (lf 17249018101)) (lf 107212585173016))) (node (node (node (lf 91269532598407) (lf 1135014320159031342) (lf 91269532598407) (lf 91269532598407)) (node (lf 11879702697) (lf 9150611973642008690728) (lf 11879702697) (lf 11879702697)) (node (lf 138553297944788) (lf 9932275720) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926889590897) (lf 11006427172) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10671562903) (lf 1035945575126450262) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 954868680561950784) (lf 12953526425) (lf 12953526425)) (node (lf 7584145449) (lf 81368558239756) (lf 7584145449) (lf 7584145449)) (node (lf 3227941) (lf 8707863098672456384560) (lf 3227941) (lf 3227941))) (node (node (lf 87421577519247) (lf 7084324427007554584600) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 98416625664012) (lf 4228341791) (lf 4228341791)) (node (lf 1007733) (lf 1153052355081388044) (lf 1007733) (lf 1007733)) (lf 3178861)) (node (node (lf 26940786663433) (lf 1026906484464451612) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430150867) (lf 16577708126) (lf 14430150867) (lf 14430150867)) (node (lf 16846250171) (lf 130851816718356) (lf 16846250171) (lf 16846250171)) (lf 954870333855924252))) (node (node (node (lf 1171471) (lf 1135014320561684532) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 140202699579551) (lf 990882084149297160) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157564759124410560) (lf 1062939679261245476) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 85232590957988797898440714) (lf 139647305891936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 1144019866925006912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941613) (lf 11006148620) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 129749620408388) (lf 3408183) (lf 3408183))) (node (node (lf 6509813785) (lf 6198817663272125448220) (lf 6509813785) (lf 6509813785)) (node (lf 4362575921) (lf 806225706689396750) (lf 4362575921) (lf 4362575921)) (node (lf 1728691) (lf 8191093037137563779086) (lf 1728691) (lf 1728691)) (lf 3449251)) (node (node (lf 26941055082509) (lf 9150341752166807830558) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206549) (lf 7986528324) (lf 134705007206549) (lf 134705007206549)) (node (lf 141304224768189) (lf 1071938082557165588) (lf 141304224768189) (lf 141304224768189)) (lf 963877533244899358))))))
set_option maxRecDepth 524288 in
private def p25887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a5418188b307320db4491865912651a5634880750ffa1dbc00d88790f620514052845d119e165422282c304de0a1437c86950e7e0fbc1ed841711c91ff634887ef00ea01cc47b818502f6061c3e088071166037c0b8c36b02d505b60b682b302e11ec634880750f62051c3f7847f11ee01d4248887c88ff01d423f87fc90cb16d47cd47b190ca1dbc348801b10f201d401280230026107447b80c902921ec41a08849037206742488e6090cb1dbc348801b10f20b0c03a80230026233c465892f10ca03440a483450f61219603a81470fde02b443287fc919721e4467859504de01d401180131196051c0a480a5019e0c0420b828511ee239437c844907b61a5439f83ee9197233c43c802300261fbc06880ad089e1ff2460c6a9116f1e0c36c48a1896e220e2ba861a8f633e54491417586f205d23a1cdb9024a37ca00dc7b10d22006c3f787430f911ec6348801b0fde03043e08883028623dc3d8889d831222ca3d8c8f705aa0e641b587b091071a4400d87ef00ea05241a5833d125e22cc333892280371a443a188cf0ede0f2403a80230026044c44180cb082e23dc230844b113a33d4639848f030e04bc0f48e4d116638e471883890035227608b8c430232079c69a828f1a11220e0898743079211843488743119e01d443287fd10fb04a408a8cf48ffb01d43fe4865889623da23fc47f1f251ff623f8dbe8f930f2403a8147028a0d2c22f47c5893212da17bc36705ed1ec60bf880682eb01d403980e302e91d0e348892311ee16a413b86650cb23e54497893305aa0cfc2e8829b07f6187a348c6910d9221ac2d987430b8a0b84432867110e91d0e2cb887d0cca21d2379c5b30b32239c15285c48d9316cc2ce82db0b891a46012827f002616cc34885c50b3206fc2cd85970b061dbc3d886c90de6234c33288ca8de71dbc3d885b30d2217142c185990b2e166c012827f002606fc36486f3121e199448346f38792117c21081a1058609fc0118013019e1bcc3e286650f791bce13785b101ae02ac1438dcd0de2122c34c87428d930f2422f8013058609fc13785b10046230447688fb07b6068421080cf0f6602ac1438dcd1b921bc42f384a50ee11b1e3c486c88d231dbc13f87b1080616cc1e4807500e6008c00982a105460a9c17085c105ce106c06786910de6227445287ad0b2a02ac06b87c911061ff445d86c7113a22941e4845f116e11246ec47fd8b620d8445047c980ea0bfc2eb85dd116e193c45d46f38806009c01183c907c60a9c15182a10b621bcc06b81891182165405587fd0aea1f2444485d71f2223ec32888fe8f9316542d887c88ffb01d417f88890f930d5c45047718d321dc42b147438e8602fa379c3c900ea01cc37946918f62100c1e4841b05ce0b8415382a30ede0b0c2d9807500e63d4434886f39f1a1ecc32e87c90d8f17447cb86428d230a8c16187fd01ae09bc2d8807507b6165405580ef0d8e1b2434c86910e861bcc39d80bf050a0fbc18083030916188c4444f518b62227445287ad07b6165405580d701de1b1c36486990d221d0c39d80bf09160fba7a6c18911d9239e24c84d291c31e2437948d78bba190a3fec2a7054601d4039817d02d61ff2450c2c304de079c0f08f4d050d1bf634c86fd053d1ec62d988a10b8a0b9c17084150f61228620a859711ce235c33288e08f6322843d8818911ad1dbe3b7882690230f6c7a880be8edf208c40b85b30ce21994408882b05c21db62cb85c48eb31d643b7876c9f370db42e8801b0c853e662bc82bc81bb17442c0401b879201d40398027004a006c009848301ba05aa7cbc16b09053e56459867111ed3e4e0988cd288ff045c08d8ce082eb11fc0ba4f3584f23cd27c8c2790b6a17742c0429984ee0a6214ec27705393e3e0128013037e06f41a4821a9f1b1ecc3e286690f59396672c8e950416344a7c5c20d1d190bbe13882ee9e6b177479a42398ba2190211bc237056208e27c4cf8501613e1e0c981da9f0b1c84362c7690d893e0e21b810a8c4b09e417c856f05790a5e13b82968c4318942b386209f0309e42eb82fc8c4709e417b44bf8b42188a25cc5b703a6127c268439f897215a425f439b873e0a8c1cd4f7f95e22c543368b189efb169425b4f7b85c607da1c9c39307160af23aecf6f09521c8c275868d8d1a1d723b1c7630e3f1de438f4f79926623dc32e88b28dcb1dbc3724f778c6a151c1e3848083f3073c26a41f383e60a940fc40dd81be037424183c9005d3dd603c8f73849e3dc635487830dd13dbe1d184a900720eba345c0790d561a2c38f83ae9edb12a42864f6b8d5a3da63b4874c9ecf167c2c04f65806e079c0324f6389ea0f32370c7550dc13d8621c85809ebf13d428f4f5d8446020a7adc43d07993cee01e8f3b00f301b403c4f5980a60192041c06f01053d5e02281e5095e06927aac2df07393d4e2048f518ac61d143b9c7890ee51c9e3c087269e9f15342864f4d853e1bc43c986fc9e97109c23b4f4980b2020a7a3c6a71e8b1e043594f438d363d063c086cc9e7f1b3c3c186b49e7b1d943aa86ae9e77069435586df8ef21b7a79cc35704e20c1417740bf87b6102205bc0b7017e00ba79bc5b7039e0af279ac37305fd2c8e1b985dd05f5298e79a8b2309ca298a79ac4d709b62992799c1cf09a53cc61608303070d2b1e124823f158d) (q (ReplayFast.packedGroup 6 0x1de43614fa78d9a1e0438d4fa5839608d217cc27905f11b5e0c586cd0f021b5a7d1c4fd09f616027d0c37f031d3e7e008801f043606f27cec2d507291cee0df828d05791b1e363873a9f3703ac01a8097015d3e5e01583cc9f2b039c0654f938c7a12127c6c6350a8d3e0e2eb82f89ef30ea42c0470d8f061c327bac2df07293d4616e839691770a3406743bd877a0eec45d4e73840a080c6a446b18e261ac236ec7690db939363c1874a9c6307a40324e19886218d42424dcd80ea02747c14251870a09426dcc09d087a042a681c03300f112262dc85b5091131ce2dc85b509011346156857d09a124ce03b86a70d521e043c186cd0d3a03ec0028064925f00cc032492b81960cf406746d38ed21b4a305c5ff0c161602493c5ef041a04ec2878f3d00f523fe13e827b005d23ee01981e91ee91bbe3aa86ee911300fc44448f780da00ec09480768ecb1d543b248f3878e120a46bc5b506e6235a321c5b50c8518ae17281f68b9317242d6864d0a5e18aa473c27701820b6414d46b38d661e0434d47378e6e0f02472c36d072d2296355806510031de434f47f98466075c2a147b387ca117a3b0c7830ec1052e324814a8f5b01d4039836b01c605aa3d1c7a3114a20043d947a38ff21e8c3d647f983121fe20b8c3c900ea01cc2428481081a05c2467c07301211e4e0988e3085e309c417847918f261e42465c42f02ba03ea159c2b3073922ee04b80fa916721e403c489d8d6a1c763c1871c912f03ec449cf410d4d222603b83ad10f31ac4389872490eb1cac3bc86b68d331a6438a46f58efe1bd2435c0ab05091c1e3c987068f4706043d1480182fa0624400433380ea0ccc7c0486584d20e6a426c3691099211615980f48f93337408b8dba8df70d340a4414b8036052c3fe86fa8297006c16e814b0b3e1a44422892310ca1f22422c01b05ba052c2cf869110ca1f244224865879601cc2da836d047221342a281cf11cd21360e5825d0465052e0a5801b0686004c19f802503820b74426826903e11db62d9876c909b0f2c15882b90396073c2a282390f921db449188459266196447b483b85c603d2415c3f30b01205e1b5839c8297006c0a587fd8b660b943b6476f86ee151237dc6fb11e61dbc49146fb9f2a1ff433588a48297006c40b814b11ee196437d89328297006c3e487fd0cd6052c4524817803623cc491866f0f92052c45747fd8cda19bc47947a985620a8c0fb46fb9246052c7ca45c58b660b942e246918b6617120a5c2dd06da09a41cb401b80361bec33786550cd61a440a588af0f5224aa37dc6910296006c37d882b0f53105c43246fb8ffa006a09cc13919e911fe3d4847e8d231a4400d445d86e6117234bc6970df50a161378284901b16d42e8863e8fb31e2439d47bd88ca1ea603a8129022a04b467a47a584ee0cfc16a85a305351a6634c870705dd17de2db88e688bb01d413c85dd05fd05d668d811b19d5052e00d817508ba052c2fb883b105617443fe83430c42187c2d182670fb1052e00d866b0caa208c495801b0bee1e9400d866b08ba05d403a802500261744422834305ee1884426861f0296224c28d85a30fd606fc4838875061a068443c445d803611743d287fc8efb1dfc3be47a58f52006a22ec01b08ba17de2fb865f0cd623ea22ec01b02ea11740fd802500260d1419f81b90f4a004c01180c9101a1ef427487ea901b21ac33588748f7b0674274880d014e1ef2406c0751b9a36d40928cd48f4b004c011801b02ea11741a2833f01921e943e7880d014e11fa22ec1fb08ba19ac3308655102d21e603a8e731c320494681484d8046004c2e8861f0b42168c0674817879624ac49386210ba2147c3d8c59f0c3d117640b84e911e505d600d85bb0792008c009845d08c2108c3d88143019e05d416a839906da1f263e4882b91fe194c4794175909a21e442687b3114a23fc0ba817d10011f26335865512551ec600d845d0792117c23080750f6205141a2834d10551ec600d85bb08ba108c1e4845f08c201d40a287c9068a186442687b110f319bc3d688bb02ea1fe60bf87f88f6307ec012801303721ec440b445d80360fec1fc845c909b195432b88a485ef01d413c82f6906b174430e47d9804a004c10b851b037d1f0613b82d5053511761e4807508ba05142318f810f821f6433587bd030a1faa3ecc075028a21ac3d987e11112029c1868cdb0fa7045c6dc47c180ea051413b829b05aa1f623d4c66b0edf19bc457445d8d22117430c876f0f4a205c0c287ce8edf1dbc3d487b310761f841a1818311491ea633787c106861f4c0c287a8905720d4337883a8edf1dbc19f87d98fb21ff6452866d11e51f6633787c18f5a06143ec476f83f6009400981b90ede1ec6273839f11d91dbe273839f0fca06143db46918d22205c330882a8d2b23843bd469390761984426469189d217de493866111e5006e03a802500261dbc348801b10f209bc16187b1088a1ff434a88f70f820fec22e8145125e0c042c7866911660d0419688490372225c0ce85cb05061bd4349878b0bee13fc284839f12151f0647b87c1079201d40118013019e117c0a283451139201e1fd845e8d2b1ec434a83c9083a117a34ac6910ffa01d403988f70d2a0d144598f790302201c43ec0df06f205aa34ac6910ffa23dc00d887900ea05147c080f3112e) (ReplayFast.packedGroup 6 0x426e0028062801f003c39283ae8bbb025c83443738bba0dcc3205099809a010c8238fe12015425e1b8810ea017010c80550958ea217c2830c159091a4182849c053006a411c848c69b211f1c9c798508da002417435e874ea11700d402690470d3a1a6c3678f45077942260a98888a10f1ac403e4f4f89de3d3a842c2d905353e167c283aca07b40f403e5083845e08c415e508187ee40e283fc43108c141f60b38169057940062469000a0f709045145079827e02740875077879a043c2ef82f8a0eb1a743548896a0e71e142f8507180ee1aac400904ea0df1aac38f8f6e835706ac017506d8de20a0a385c70b0ac541ae151816ea0d3055421780fa917704a480c90468fb303cc45d416380b6017415e415f82c6057a381c73f0e0510261ed840907de1f643a246d38856054c36980faa0cf007c0df50659f463d6a831c0f301e20af2830d05d031a1b7435c505d87ae41721dec153077a020282fc097016141760ac8080a0b7102c1f1505980b20f4c0a9811720af02047a38076a0ab184c1ff8464a0a713d47adc0751eb541461b88718a09f079c7ac504d809a018a825c03f0952412681e8076a08f03ac0314875876e21d4040448b89161142822c6c50d59410e0ff807887670f4426383b2a08300fc0ff84af207f01e481ec879075d40ee35a86a900f140e627c903789ee160281ac1b9037a12d414d5033876e40c611084c10a8940be7ed858109f20f32807c3d7201d40b604f83e2a05700a40de4fdf9fbe0a6a069c3b710ea3d22066c0d3002a0332814c03303ce3fec7f0892ea03f12d4259901ea04f18042c05025887e16027e6c6130c023f6c7e68580a047011c0de80290195408626083b6a03f3f6c23184610c0220aa80ec36f0e31405680a8fc8a0373f2480ccfd100ed405e27a82110a3d40567e88d02a02704dc1f58776a0231aac4008062a01f0574040500d8c1a1472805c3eb075940262ed86469e630f44798500780b60af27f4c3d91fd140160f480651fc20eb2801c42b01fd400621384529fff1ac403b4ffd8e4e1c6a7fdc4af075d3fe64008f589fef1ca435480769fdb3fb47f94ff58c6a12027f9c097024203ea17dc5e105f53fc67a280808da71b4c35c80809fdf16942004fed9f4e3e0a7f5c5e90ab2143a7f4c04d1eb93f9e2728064844b07141124fe5884e1cda7dfc42b01f93eb609b803b00f93e0e1f583b0801b3d0421580fb001a1c02798c4c7076d232e04e810a912f00cc03b4775885e1dd2444c04d01011e6e1038d028f1301340414787890a1e0e2ee837305f11e060ae8755000a020229dc4ef044614ea3bfc04d0d4e3d14041477984f23efa3bbc06d11111a2e01f868a8eeb00ec44b475b87463eb2258c3a309611d5603888ca875b0e8c1d643b187460ec21d5c3a307550ebe1d183ae85e709c417944098b62102205fc5b1017d16f62d585bc8c5b16b4316462f8b5a18ba07cc07101f103fe03880fe81fb01c407e43b3874a0eca1dcc3a507710ede1d283b681f701c407d408580de0212140c26f05010a0e1378282850f09bc143408180de02021dac3a507691cf61ab8f3080ef01b403b407b80da01ea03ec06d00f91c6613c8f828e171c6438546cb8e321b2a347c77f0d1d1c4e3bf873c801f1c4c00747118e261c4235ec7130d790f063c183c08e8f1d6c3a3473f8eb61cfa3a8c7890f0d1c263c487088e6b1d543cd470f8eaa1c3a344c7790d111cae3bc872a8e031e0438046878f021a1a399c7810ea1158e3bb85628e071dd42b143c18e6a0f02380c73307810a7e381829e8d1f1c0414f400f8d1e003a344c689001d1a1e343800e9fc701d4039816c8ee70e8c25480390ee53d261e9806f1e9117261b285c89e6716dc79942398b6a08e20fcc5b703f1043603a810c821301d4084410f80ea043a088c07502210236039808c8c7f16d431f42ff84f20bfa17ec27905f9191e2da86468c8316d4320410b80ea042a1f1c3a707c519162da8644814709f4051429b84ee0a6a269c5b709a5133e2db84ce89ab16dc26a44a1875212822b9c5b91e65103e2dc840e89a315cc268401b8c92006a3b4c3e508c11d4e3b48752912f01b408e8097112e01f27f0c71d0d393f6e21a8fda8ed71d543b5422d845a15127efc047037912c601f820b09621a2a3b9c3af0ec71d8c28646a58e261a9237fc053125d070e14f85630ee61bfa0ddc1c3002e06ea7eec2d505be03220afc15f05793f6e21985809fb308841264705853e1c6438246cf8f061b3a45bc029019d1d2e22a8191116e1d2a7ebcfd719de046c69a4fd7822e04c471c4fd5840e34527e9c1e900cd3f4634e86a98f061aa27e7c1af03e53f361d383cc9f97081c7504eed9dce17a47764fc980663eca6dcc0751b712c8e13c8b228e9b1d343b487209f8f176c3214fc5806607a403c8f7104a924ce01989329f8729ac52b865514dd3f0631b82310a8d3efe7c1846285f709e41b882fa9f7b04bc08c813319e93eee24884549f7309e417d4fb78b023e8c1d483cc8d9b0a9411a46bf8d9a02c43c086be9f6b00e46a04faf80223eba7d9c1e91eb10dd606f837502d53ec600f81bc9f5f007c0dc4fad807e12a43454fab87ca1192360c21b150d01a6058869d0f061b02033c0690002019a34fc2550d3e1de43754e31809a38c27d4c6ad0dba0642059c0b30d87))) (q (ReplayFast.packedGroup 6 0x1aac40086af0e1e1bbc01f813f0e8226ac89b8323064e09c41af89bf043e039c0cc8151116a43d47bd41518b5619ac1638255050e327c71986f100c205444e2c0510df926fe547866b151926ae10d81bb224e289a3a0c1dd043606ec8938a8909ce2a3a2b9c30d022643ec35588010d4e1c9c01f85970c2e167c2d086130b461d042118403209226ac63485731c0526ae45b914b12e7099410d4741822643ec35588010d4e1c9c01f8423080641242578c831cfe15ce02990c107710c660898df51dd234dc01f90fb0d56200438f83190ae63fec73a431981ce3294033806303d2013418c8ec88ae7452c0ee8ef11eb2329218fc30d0226450c2d186130b42167c30486170b2e0c7c2b98df51dd234dc87d86af0dde1d0473a88b7229607ec0ee82651d92456c2ad82548e8334dc08986c1895e41222b9c5970c2e18242cf85a10c26168c8a1830d063e160c22286c107021d041cd8acd15da2b7c57382c50ae60a1c0cc8973043e2a1a2b9c5690b061be439f89bb15c6139c26c8a3b0ae62ba23a0c5970c2e167c8a1860907021d048a7826515da2b9c2738a3a8e83165c30b859f0b42184c2d19143061a182418f83810e8226ac67282091ba206ec1348aed15ce138c57549ab916e44d24b9cacd03462b9a45bc047116e07023a0ca87154a2a8413484e714511b064b989770d820e044b746c1873609a42738952863f044c073831f0d8204fc672838103221b6435490fb1bf91b06360874091af023c667474181ce34fc089831f0702064436c86a900ee00cc65646c181ce0c7c089838103221b6436d86a9100243ec360808f188e333c01c904c8d830e6c5668aed15d6194c5788b2315ae0c2c360431f822637d409f8ee91a6e38ec87d86ad0dba06440c6915b02a60c660478d9e861b450c2d186130b42182430b844522ba1184218843722b20c3477c8e3b091e1d0408b8d36861b168c2d08567135626fc1868381159a453c7dc8a7b06222b22186c5670b060c64186831f138a2b7c56b82fb11ae284c578841722aa2b8a4e2d14f1f722a024dfc5a30b2e159c4df89c5139e061c56749cfa29e3ee453f83111595271618c830d063e27148a78fb91509271656d82fb02f6285a4dfc5a30ace19bc32a866b137e0c344e28aff11ae2b624e2d1531f720db456e49bf937e454c1b68ad4937f2b4439b837902f6282a4d5c5a30b2e1d044d589bf0cd626f24d5c3810b2e167c4e7856713a6272c8a78fb913560c2c4e249d38cd6139c4e4839b04d2266a4e7c9e10cd6277a4ddc3db07dd1d062d185a10b3e165c2c189d913aa273c4dd82c7082e274c1ed83ef0e821a5c2578286a2b33ba47868e4322b20e042478155138e261c1b59152a2bb03342308df5070210c421b8e0f1b82123c08c8155138e261c1b5816f054e0e628adc3851d9145660978d3ea2af045c87d515588ea0364204515385be0e627cbcf97021d419e0089066908b0b7c4228398a2a31a54143514f84ce0e6a8a6c6ab0e3e01160228ffaa297011c0679149805206fa8a3c15311120eec07d514587a644128a1c6130c123b128a0c13500ed44fe104807ca27b161c2de513b842243aa89cc04d219e019289bc2031f163a5289acd1f04123992899c03900c544c601f8078a25f01340298b8aa25b184423347819e823d141eb8780a257013402c8c40a2533f847ac5049807e4122893d1271d9208247375127840607fc73a5125878e14724f2c4e113c9448e3838784916700fc45983aca2430f1c88fc5b70b6a150a88ec04d00c9446e091807aa233011c06451178e3a1ba2802c03920091a2e1d1868a91ff0f0c1e482af00be23fa79fc4a909562ef23aacf3f0ea942de02380cd019609dc85b51158d4e01e27f8c04d1fe21a9a889c2070a9a143a888c14f0905443e092842b01f5443609b910122173dac229510980b20eda845c1152115441e01f90d0a20b01641da4ff388563fca388c7110e9d440e14580c8a20300ec09b8076a1ff014c1da50fd824a43ee01f8076a1f31b240dc410d887a043287bc02f11fe074415e45d38ba617541e650f5839a072405b50f38022007c0e0450d807a12ac28650f18b9a0bc27dcc3671f7143be1a588e6a1db168c47350eb89ea148239bc5d10c850576037815d085e1cdc0404f3b88620f32346c4ab1e7513ae26384eb0d1a1cba874c3790c8d439e1f19036a1cb13b42f28520a1c70f8c81c50e191e612041bc8640a1bf03a420450dd89ea147284bd0971195436e1e3851ea1b30f1c23050d7806a411a86ac3f307f240e2869c03321a304c403b50cf9fe21a6a81bc5250a3e174c81b50cd84163a82865c6890d55432631a8486a18f014c45dc03311754316306845e8a1b143479e8078a18700ec03c50c189b63d62373cf450dcd42fe1eb8159010942f67a290a8a17710f40b950b989ea151a39bc6bd0e6d227601c83d3111222741d74db982ca36e2852c5a7214942de04d82bc8e470ebc39187250dc21a940d2800700c942d62ab8772a167175c7dc50b181ce033a857c02f01760702856c6a500c942ae0028060a15301641e98080a14f1c747b74f9580720eb403183e51f2941ce3b89072a14b06d414c50a3844602127aec3d91eb942861f5900b0e9a400284fc2231e921adc3958f30a1371c8439286c50d4a426c058509d88c611842d085d30b01) (q (ReplayFast.packedGroup 6 0x16f42c185890b0e13a443788c510360b5c14d821d07f6147c25f417180aa243c00980730cee23b4489819b111a0d8411280990f5a05c43ca88050e1211bc87881531b3908960098391119d066e03a832f1f0101ae476819b00aa243c0c3806b0fca215c1a6823f107d066e02a890f0026192439e886f11da0d2c0c387e4818f01d402a890f1f022234009864906ae0e1c16682cb121610843db409980aa243c00986490cee1eb44768913100a0d8431640558026192402a8099115219e448588ed120e1614063819b0f161df438985bd0db60afc16982d109ba21bc3db881b1206073c20e84171ef6231446d83910f7a11244dd40c78bca015422e888d06020c3c18a886f018e1f920cdc0550026026445486791216161448388ed08ba22342e5864900ea17cc2f88445089a141c3f2883f0682052204cc8ed013206243db409991da015403a8073030221f4402406b831206043db83751009015602a85e50d02004a02ac06b00aa215a035c36904c20f2c03987f9046d015648985e5079608841b289070a8e147429785c90f321b9402a88cf04c620fc2838ec280ab206c12182248027004c0a5890f00aa244c32788ec80ab004c00d805505ba0db41ce8013003609a402ac0130296243c4548667120d009620f80c880270c7441f879f00ea01ac0398be717d2348c6c98e2d0026399c01e802510de378403e86a70a4608ec132826704b6206c45488570586066c34781c506b20e1c38b80550131148e0128de10fca21bc009831d107e148c10c830106820cd41a684ff1152223448783570b1e172c2f8912305dd009603a8e2d1a460c7441f80250a460d1c08b87e4804b0c7441f82650049004e18e883f119e083c7518013043a009640d890709d21b244854013804a004c43781bf0d1e098c4544fb98e0e1bc26f0c0751c5a045c69145239d2e3a8c1cd837f11510c761e58075004a004c0fd8d231c5a3f8c73381c1063a3a5c10182071d463b141478fb90a450c760fd8013004a3f8c73381bd03ba070403a8e2d00e6364c6918c9704d222a418e8ea31ca60a3c08e8de09fc7348c0fd83cb0416147c7624fb98696378408e87e48d1f0c0c3474fb18b1e0a127cbc58905053dc616a8ef18b460a62347c31b111a3bc448740998d1e02643434e5b9cb6433468a43338182051218ec31d060a243c199888c8f7b0f2403a80a5028a0a6c3f285a30b521ef21bac07500e60dd27a8c5890db50dbe1b782fe9df33fc444b4ef180ea0cdc7c04ee98ea21dea764c3770e6d1a4e19d833f0d251eb603a807302da0f243d68677090139d623284a307ca0ec2063c3c900ea05140a480c708bd394e019804d20ea01926d8c4a3209118b62e6846f0c59015e272904880ab015402b868e8f473f8c3d14d9f85b60a6a564c2db0b3a0a62424c3d315911a4e3498848843b0f2c16b81ad043a0a642d385a30a391f062d480c70f8134de307852091a7084c29047f38c3214823eec7dd0896113446947dd8fba11243f948e585c219e44724ccf84aa3dc403d4ca58b3217123abc6bd0ead311e1a0839a95f304c403d49c58c2e1602373c4310909013e02789c4849f1b9c1274af58b023e8c1d48f3a852f0b6414b4ae980b23cc2571c0e70321055e02a815701012b7e867806295bb00447d84adb806e413a56cc499099d2b5e02990911eb12b560998fa095a30a3c0dc4acf896a12cc2c04acd83ba128c0dd4acb80ea110417a8f9695030f4c5404ac980b23d143939033010503ee215811b01f52a26097807c950b00fc1d64a818e4e3d1402c91050102100c8884a7f809a40a253dc053076d285e10380788ed3044c3b449d3806604c480d4451875a1d3422849cf826226fe22a8fff0e9d26ae05083e291af224c03b48458c1e149241dd10b00f51d0621890c481b3036405f46db858e16f2350c2e310760c7e15b81f683170594088415182a2184c0c58cad011e34fc2b98da4831705448a186130b42185c2cb831f194a1a8436d80e702560e04021808f188e315c8a086a70d5a3d1436e905d0316330c0a7843113551a8635086db811e315c36cc059196d1a86021808f188e315c8a084230d4e100c3938741196d0c7e0a886130c2e1a8418f804d139d0c7e021904711761a7446b86a907a60c7a350c5970b42184c0a886a1025603ac8a183810db20644052859f0c12185c2b489bf084621144e946d980861b6436d86a91002450486b804d11ad274e1c089d30cd62bd427284d714863ccc57c49d395f62bcc27384d914823ccc57b49bf937e235c45d89cf80a6023c6d549bf8806010c02690470d3a1a6c3548727076a0c7a3a0c3d307691a860a886130c2e023c69b8d9f0ae7013445d431f80863bc48a08d48863309a47a8430d82461e020a8c6131a3e185c2cf85a10c26168c8a1830d063205446fe8381022604fc7218eff195a00cc18f80e720321bfc82781dd229639e218fccad0066044c18f869d0d421aa436e807d031644dc0a9808f1b490c7e6568eff00a600cc03141518ae60c342cb86170b3e168430985a322860c7c18c86090bca160c0a8808f01ce044c87d86ad0dba116c1c0848f0316053c3a089ab882e120a3a0ce0f1b6204fc0a98e5282a30c6408990fb01ce1aac400803f02a231a470185ab80a6018a0a8c09100e60e0408990fb0d5a1b74073818b0736) (ReplayFast.packedGroup 6 0x9ec0df4bd18c6a1a0a5e6c27704f615b42be84b7037d2f26158816e978704f40874105848e08fc51a40e181c20412370c1550dc12f060a18460977700a40dc46e182323e8236ac0eb05f61b5436881a58dc220040d24ba7974e144a5d8c385091e063a0afc15f01163e1a5d5c43708c92ea609581908d7f03ac17d8115012e1afa5d3c2550ec21ba25c2c12d17092e7e3148afe972f027409e9118970b0fac800426d80e209b2483c43d120d04161b8810502dd2d261c28254965b2a2423086171fb52a26231846707f23f6a493c43720f1244e1c0818e836f04a408b81311b7d06ae0db81aa921f005481548ed84ee09ec0e047d3825e04a43e948db822209f40509038918b05344838148911b10ac09284548f6f0594046801d02211ece1e385208f2b01f443c83ac881b402c7d38ff2870f0e1c80540e580b6059c206809b01e203923bec61915121e7a2dec131200110be28e83c708bd09d61e890fe84db10bc3804253851e22dc0dd80e703ba019a057c0eb21ae001405741a78d5620043538727079e0c4437f40ff885e055407e40f984ee09e41aa40b384fa09e4087400f911a003c0fd803f00f21abc37080b30efa07ec10a823b0f6d02ce0478bcc801f003c5c28927016600fc07c80b311d903e603b86af0e1e16f45e840b3921e00fc12984a3016618645e681a70db603e425a84b30f2a01dc35386ab1e821c7c1d883e501fe18641368b2d1fb6117a07fc3e504ea09c407f842508bd1e5636d8117175503e601f8ba9022e03e403b81550d562f0c38f84310f660ec236dc61904e7050421b84628167094c25180b3118a4122059c2530946243c36d803f12261aac38f83b107ca2f64059879504e62d245cb479584a6128c0d38bba8db72fbc343c1312091094e3de825284e704f45cb42538db61e54493827504e600fc1d1806d12261abc35386ab0d5a1bbc39a86870e3e1b7402583ad075e0f9446d8bd9016614942f2860f173e156c2488385031e19cc0a784e7011a08841294b9f974e2f245a3c09d027a2d1a46dc3e5022604c446d8bc1169302745a3c047051e03423cac795124d2b4622090248db72eac36d8bd895130f1c2314927921e2f32489d10717b1243e007808f1709242e00c802d037103e613a8271007e045c46b80f885130a240dd4907813a0442481c5a7053123fe2b38575097523b60978bd091b704c40948b9e91a7183c39b48cf8ba219dc30f48c58262045c5d848a9898e153c3148b249127167c25d488d801e2e1243ec28f037505761eb815c877b04541de46d382361b4a437c0431fd90036038800c8a1b082c286453b8a9a14ea42bc06d124d177601a85dc907f00cc544481b841a446a402c301226d1fe61038f8a8fcb0ab447f47c18746404a3d6c0431f051e661638f968edf0f4c88447638872416a39ec763075d1c560b4837701191c4e19f8f708d13168c877400f807e0e8c037827504e6003c0fd8079167a1a9c0268686801f1dbc01f83a3001e1cf430c8b3d009a1a248758be4801f1dbc38a803f00de1f04251800f0c321eb41e387130f31003e1d1806f04ea09cc0078b488f831c545ec876f0f7b186429247b784e62f347ab8bba8f5b1dbc3cfc61911a51a263448bcc8f3300fc1d1827504e61a1c34c871b02263eac1d8400f809a003a3cac4af034f00fc0d3477d97a200fc3be478b9fbe06ea3bec20300f21abc38785bc8edf2f441d1806f167a013409786988ed3037c0b9473d8e2a2f620d3d04303fe1abc37081a68d1301bc13a82730d1114ce042853308ed1a2634486b71eb91c5e07991028e2b0e8c03781310d321c4e02c804d168d16f610185bc8e13169c25b4707842a147a36dc12521fa224c13a827120051a6613a8273007e432c87d426f8ede150a059c03f04ea09bc88083eb01651a3e0238ad0834f09cc137803d034d02ce09b80b30d5518b6542876921f517fe1d187768bbb09d413780eb015d172609f8dcc8b7b09c4137812f06fe0c822d4c43108bd14fe21b814108c9148e09690a0897f1234213910c88bb016484f438790f23eb21bac0b9005d0d96026905c86c3109c22a435b827e3e5218ec2070eb50c561d38f788623136c53d4307809a435a17dc1150bb90bbe07582d3822a417a168c8490d3506960308007800e0692166c0331f923f4450b42c3874a109c1e78700820f041c17d42bf87ae020211bd0ad0e49089619b901c843b0274084419b881a120a0b8c53f0799031e2e585f2813301d4035cfbd1fad01562d480c52109004e03a80130c920154487806b06023e0444680c7107e0c141858311115221bc3f2867b01321f04876890b0f2e23143db877d05a644f2063c06b0602015448780130c92031c454867b120e242c04c87970efa13a440d821d1ea221ba04cc07500aa243c03583011f02026444640c780aa243c035830100ea3e04446830310de0c1c3f290ed1e9a1eda035c055121e004c32481711152031c0cd891308ba19d4446890b00d60b3438b87150efa1c1c2de855f0b1221bc1a48f39107d066e0098055121e031c2ff8171115201d40cd888d06720bfc3f2837102f220120cdc5cd02e222a41ad80c70d3201aa063c8cf02e222a403a8055121e3e0444683570476031c38b87150efa1c1c0cd89130b9a0bba0cdc055121e004c32483cb0cea17444858907059a)))) (q (q (ReplayFast.packedGroup 6 0x50c3be43dd825204c40978df2877b1dac29b43bb87f643121c3c0df02dd0d6e3088272853f18144e242538252045c6de40fd8ade3e6206cc131025e366a057c28f008e2fba040d0ad01020a7c05780d90e760e1a06cc0af007e01e43538f450e76330c01f80790d561c7c1d788010d4e1c9c39d804d174a4472057c73b015e324c39d8d77007e01e435588010d4e1c9c7a288b3074601b402680d920b502be057873b1926011c052803f00f21aac38f83af095a129440086a70e4e22cc39d83a300da013488e835b09b61dbc0e386991d4239242228f411e8a42248a3815307760f7407e83ef05da1ce45f08770838f045c0978e3a815f00fc03c86ab0e3e011440086a70e4e3d14459873b178e320a040c0af1cca083c14f873b007e1a3c03c88b30d4e0f947a28f410102094c70781c70db20ef2040c73b18d2020470742538ef202a482d40af9cca083c14f873b007e315c03c88b30d560f9440086c30e3e0ebc2518253015e35b277ad0bb021d386e1a380ce870f37741c38eb89beb04a40978df48eef417c353871b0c590f8e1f983e2853f1ddc39d803f215a0a7c03b86a71e8a383c0e38cc38db24174661905f196d0ef682e83bd198631d4218909e9c1f00fc03b86a70e4e412439d804d1ca62e9626d876f1176380a14fc777215a1cec3bc81290103013408b8113007e2e945d18dc1026204bc7048df5086e0a7c826817708c209cc1f283f907e618141d683150e363d1482e80811c1e0f648328e1283df039c1ec8ade83db07bc0f682bc8ef304a46344777a15a1cec3bc8c93007e01dc35588010d4e1c9c7a283a30eee1cec036804d209a036634c80d91d691de60fd90ad1c361a3c39d87791aef04bc0988ef48ef31cec08b8113025e38ec49384370b920dc43bc468f8e7600fc1d18d770d1e412403b877709461aac1f28801168e426c63a9059196d1a3e14780470e7600fc0898fa70d1e1a7438e8bef875e0eb425183e517dd3e9e0988cbc9aef1cec01f81431aee400c39281dd0d621a9488e8077022e3e9c63a4bc7978e00fc82680d91cfd3ffe1fd8ffe9c371cec8568e1b14fe324a70dc03f1906386c82480771ca61a9c26d87270ede39fa70dc1130262045c7428e1b21db10dc873c3fb08c13d262578e849ccb42b439d8c930e7629fc7324db1865a04420ead0f703aa0af21b1c5250f6636c4231429fa0661a720e3cc690f8232f206cc03f223a0b3c02683d3228a29ec8548f490b62035c0e38363053e417406c50cfa06e027c85850cd8426149430a9036a1970f1c23250c187ae2b7a6d8c1131b61393e08b8e4ea163436c873468f807e1a3c0ee911ca15b1cec6c750a794a6296432d8a3a9aeb0db42a34d65825204bc6b24229845235d27f1c27d1fc5428609e88ca9f733ee4178509f82821182828c27704f606e2821c14f215135d611582bc8e771d6c6ba803f09520ebc39286b10e7623dc62f4d77875e0eb425183e51aed36161f285a89aeb00fc25483af0e4a1ac439d8d75220e323a6bac20d0e7632246ba873b2096045c7d38c6c9aef011c107828f02862fba651c12f0262328a6bac75b20861cee0478f6f0e4a1a9435884a909fe00fc825875b022607ec106873b21a623dc08b8d75009a4134497817703ba22746eb868f1d3535d66c28d6120060a3c0ee806701ce2e5c06683fb1ae91cee258803f1aee41340bb889d1cbd007e0238bd9003e016c39d504f8b92249c8288baa86b702741ad4fab84ee3eaa347c03f209e0a3c34784a300520ebc88c872501ce1a94826509b841e094a057c12901d602ba801c047051e413c3478029032a3df406840af80ce400c05750918e4e1a9a7d6c8c100ed1cf627784a90a961cf243ccfad10f21eb2842c3d70e0141e636481bea0eb15dc30d450b89de152c2854adf809a2b7a836c029002e0342834c1350276383282fc4311501416e6818fd12099413e107887ca07f128c81f50478b6616d43414d77896235da821c20b18f518de11586370a9140ce354871d0c5940ae22f882b87f220aa812c1311f753f5e08b8bb182aa2ec27ddc5e91f752f967eb815517c9407601f845f08c60f940898794972f0a3c5cb4bab827e2eaa80dc13106c312341b05019839618aa3dbc43d0f6d404e0a18466a007077413f81ba9fff050c8964f6d89de152c7b64f4d807e12a41d741c386ae070a04dc09b1e990cbe1b3832f0e310cc619880c88fb3011c3ec426d879e09b27fdc1e915ad235e08b88d71fad3fc61c281909fdb0ea40ca802e9fc709dc06742518ab20942279c4f3085a1c024efc4e713bd3f7e0eb84d49faf045c8344fbd8b3e12f27b9cf73142d3eae16a82bc9f4f0fec5a34fa183fe3992437c42b10dd3e5e01c8f6f03d244a27cac3fd052a033a7c5c42b07d60484229428d851a03327c3ced5098e3b727c1c5b90b6a121a05fc0d7017d3e0633b82388def0da41cb46e58dca1bda7bcd0a70d391d1e027906c8daf055436b82fa81b31d1c06c4f5387d20f9c7a94f71807203ac80583eb025a426a79cc36d0c892bd61fa8f388e231c4419346098bfa182457a4f578e363dba209c45f082619f27a6c09d02dd3ce604f87629bc31a7438e80449b9b06542504d9d88163fd26c9c60908bd1c0e1ed870313752fbe068802903812fa61ed81c297cf0a348a54be5831a024c8584bd984ee) (q (ReplayFast.packedGroup 6 0xa54312808f08ce105c02f860d22a51c4e14d87a50b4e1492312c2690132038402a8277018602e4060829504ce098420b808f0c4a08743e7806b035642e40fc41ab83561c4c4cc84dd13351c4e27489e4835726744f484df13cd017e13b82b5056242c402f85f703561c4a3e7c5b5119e14843d990e28c4b0dac31247198b6a0db47d541ab8e321f3c26e8823104a06aa3e7c821103e443238cc4e909c2246448b910c8e271c4c38c84df104e20a40d54719924624940d54713923624740d54625883205aa17bc36b043a01aa12cc0c1029904e625182f704b104d608c8cf8824f04d409c8cd3024e338209cc11f027104d609a813a8533192c52c4297853615ac051409980aa0b6414b890315921c4c06082990792004c232826901310c4e060809981321fbc27387ce85330b6414c85691592240c189826909a607b2189c2d9052e02e406187131592240c0708313039a03f40f644199dea042207ec1d301f90c4e13483c50a3a099c12c82f7111e210448883131cb50bde27384e310490966414892509ca2432070c2d906ce03844d3829883db296c5318b2114be2c7a083c44f089a230a07ec1d906e903861b382f705b2454c47388cb020e1c643c182f901fa07b401080e10cfa106424041ed84b20b641b382f901fa0e5413b856f03da177c2ba87830c4a076c2a384ce84b30b641b382f90ace09dc1ca856f03da177c2ba87190c4a09643c589ad8a4212da473c9a711cd232e4d683672176232c31150bb878642ea8afc36705f126b616c83670536269e2b382f8934b269c4d68449134903861b3862502e6038402e802f008e03d2312c1930c4944360d5890286eb030c1ba41cd839a4432878c4fd07991d3e878874ea11b04b4846515d8d7a0d92860c1592181456e7a3905ca07700fc81d905ca2b343ec89ac1a72091448e1e99145227e100c1e38ff48eef10c43bb40d380b20f4c0694fa9a1a604c47d445f5835a17d2886c1c9005d42562ec863e8e8310c4306874108c60f9408985fe9ec70fac8864c9d80e63d8a63fd0950ef52c7658e8e6d03d231fa58ec1e503ce327252fc4df14bd296e52d8b1d14ba13645304b1d89ce138458e4a5b89d213742718a5aa177188c17c809d088224ca7fbc14f120f10f43c3c90721421e1a3b7c0331fee1dba837c5470a86075c2694bc7a0de434a3c0c1170f021a9c8ab4b1ba29a2f1a25fc3eb097d2a7e04b88d695370fe42d44a05846202322fccde122390bc62e585f122460bc22fac2d71de1157e2fa855f0bf1280e32d8b1a9403280454d8a0308ea2aa2500ca9f140211ac5024a9f88da11bc54f4c7d83d2079463e4df3826204a46f94805900a44d284bc1ff217509b61d2826c9f2b011c7ca46bf806a1afa29dc3d90a7541de04e9096973704bc5cd42878b2a0a1a1f1c43307c524ce03a907680e301c449950af808e42ba84ec3c7213945562ec83cca28f1a9c87d5143900201340f4892ea28318c42a1513f80b218d4069c5470a86088426080d2a26f0f5c0378f450e02002482e400d824a0f640a9800d0d4e434400080030da544d63fc8ea0a25b00dc0f18064a2530ebc3a68454846709bc11951278a8609bc7e3511b870a3a8a889c4ef2225444626f876ea11f423c38d50a387b2428a7d0c2071f413b4e7698f130ab63b3a769c5570aaa3b4a885ca810d4d44261bb8640a20b167c44184bc9d0b07fc1038e848def097416e86f6a20743f475584ab1a0943f625484af1a19093e1278082a0c304b483050f7886e40ca87ac437027e1182878c6b121a12f0e2208bc2a1df103c21150bd9fb6431284fc8c50219182601f83a300da10ac38086a7213d104e2188ff50c6a102c3048412a04b05942424feb8c1e43aa1dfc20715f21abc35687651ed23fac1df9024a15b10c430c814308c52c66019807c893f074c24f84d2850f0b140558286960742b45818aed0cb62c6285dc2091d192c0e32c867116052a3e5478671154942b6336866b0ca62bc2677c047051e0702090cd3519b6048467744a189ee128284fc12500ed3fc62488ff0857f013415f509b87f60332843c2110975416e13d8277008e06fa5fcc4f51e752ebe0f28b3896bf183c10b479796b6054c5af46f58dea1e5a5cdc279026204a408b8bf91736249c5d741038206052249ec93d02fe05dc4e3493d92de05ec49e40f9828603e25afc14f04f209f45ad8b5f02b2044421e8b7081670aac157827904fa042485d80b2a0a342f435340f98c3203e23bcc2ad05560a841578778a09b05047fe5003812e1b4a7fec43701653e9e25584a91a0938de09781171c6d3db635391069787027417a8bc28e7b169c2c0472f825a34ea25cc73d1eda0004847875e83f307e456c84b903790ef61de872e8a1f152c2874f999ffa366a1f1c0a107c539960b2808c9c9f366c84890d29c77102c8704e39887a05942414e0fa12633726e0c60d085e435428e4dbd8c1a14926cdc0531e611dd60aa87749aef05944834cc3813a2f0a641c42b02363eea62bc03703ce2b5a5f7d0870ecd2f86828821117992f1e01e913e974b39741058d16938b20c40d0884091273a641048e5c8efb1c6c022477996ce2d9415e474387520f1429088930a3d1b66290852509ee12ea08ec11d1c711a3e0988e4e8c0b16e4211413b8e86048c09d8dbe8a6f045c0948dc0895b) (ReplayFast.packedGroup 6 0x37c1bc8f3693f714541e649f38c32161a4f8ce1b019527be4f3852093d717ec303831493cf180c30a83148917109c2f4848a8e4700e439149e58a42147c2f284a32251278e01f86190fe6278628e81fb207d276e72683c121ca1152491c42712451d9e21e810a8ebf081c7a7875f0ece3d143588f5d0002285a4eac4770442189c2a349d1811602424d3c3410731269621c83cc933f0f1c82a9080933300fc42491148d67013488e86b31eb9265e27a879e9327014c1688064924701bc842491b85c21a4248bc36d1f8d1e3e2ce8d9e853b167416d829c8be7035c07743ef867242ca142c58d050a1be434b873f0f1e0fbc2b085f2920742544068520919f032c067828f0291232e2f289be8fcb020c5e94797a10e1472041cbcf167e00e4465827b04ee020c5b98b6f011e2d6c3cb83d3119e44e2041c7e5167e2f3c04188e7811e0202041c57d055a134c5e78039011e44bc45d902911ce240c48d8083173a2efc48b8c1a92372f3c5c18b7f1726245e02384f50a8a097c5f040839e8a41641e98083150208841e3843d0a8a2ee2481c727225e3cc45eb48e7917600e413b86a70d361c6c87d915700c62a1408980e707ca03340598b948fcb2d9459f803911962f3c15582af04f209f44738c17011e014c8638173171e40a45d09059178a2ed402387e50221239e5eb8279218e45640898131022e2e6c4738c25176e249c5d148e7811e02cc5d984ad1729233e56f81dd03ce03ac5b08b5d0422011c0dc48cb979e1cec5b2488f90921a9a413cf452111062e13c827d087a062a411c41b0d09207e15682a103ee2f323bfc77f1a051fbe0198ffa8fbb00cc3e78078849f088c1ec824e8f9f3f4437f47a5870a289a2d3c3851f890b660f48b3e80ab07a45d7401385b2004c19f833b00aa169c07a828f0c491e362a286408e5f3a3c1038d16826b0e9c2318400824f04d44ec812713ad04d609a89ef0cca27a209ac66b02691b662f183148d2704c40948dd88c4b1b641cf45eb840e374a2eac5210979161e86587f2890f19344f8444f86d209841ce444d9a363a4c0ff8e6087130db4321433386da19e41ce4313825a34a205cc0b90e5e3372105c1b7041633d408a8ce085ef081c74940c58bb63d8202ac055018a0b6407a4297823604b46dd40c7818e3c1a105c12d0236334a07ece59040233fa063c4ab1ced030e77480c6817304c40948df8813304a4704405f8076017a02ac42100260c4c1c48391082e030c05c833b06520cfc18082d904d203d4052828f00aa082c7d58099089e0a5c07e8e88852f0c0419f83290676105c052844f09563cac07ec69303da04e407e409980260b6407a80c3051e398404c8013051e030c05c83331a9d082e2db81ec8133082c68d4055802609a41c4839100260cfc19e805506760a5c17b819f05b203d414780b906f6039c04c8fab089a1f7424384911d15121e282850912522c9c07e8a5a889b11347d48c7a889b348c68685e90a0a2c4a04ccbcb167602645b143138172004c19d833d067e0b6422680f5051e0c4c02a82971f4207cc87e82f703d230fa189c01305b203d414780a5089a105c06180b906760ca419f83010626113c0f98b1d145a138c517444f955a2a5c5418aab15422a742e58587137619842f9873f0f191136009833f018602e419e8487089e1132243c01305b20a3c07a444f889e3b3c76684ab00a9113e25780551db612c4694444d9cda39bc02a84a91cd10cce730820b1d7101562f58054852f26941998297154d0cce227844d15290bde19982f7089a11244c943339496295c225899e86273a146a782011a110bde17b8994852f112c54c41ab974a3aaa09bcfa11cb1030e009833d067e0b6423380c501e902e6009833f0676149205acc3b03ce340202fc1372202411405a405593c6274422489d480270b6402f801305620e52009c4210c4a0a5c2ea805506660b6477887a500be1f3c7bd81ab06d61c6405c841709a60e6c243857b075215d424e860d08860f3418980128173175402a80b906660b6477887a500be1f3c06181ab1f1e134c7cf8fec8f9f06c42fb81aa8d133a347ea8ea08537265c4ce84e3133509664f484e513c1038622f814c80ab0154070868904b210dc22f40e181c20a5c1b582d9043a0a6c2ce87a50c4b1c6402f867d07351756089829706d603842ea821d0c4a1c4e08c812f19d5189668a81171c3d04860908ea08bd717ac225844d160d17ae582844f1615175602f839b0e321e9416c829b0b3a19f217bca49089e295a14bc2d900be0e520e3c36b02dd02e616c80b9052d04ee1c5865f0c9627b209ac66113d5049e32f82f68243071c09a411d824e048409d8137023904860938120883316cc2da867c87930f247768ea0879317b42f58f06871727ac4f7865313e50bde4f7866b13b505ee1068eaa813312447d4405f88420b6407a805f04ce09a404c80e1017203040bd838b0356023c17b841900d50e2e14a80c30f8a127c0de417b84ee0154070809904d2017c0608295124e05ec2db846708c20f241e185d501fa0e4c30e417b8356119c23085d5086218741c5816f0c4a1c4c3e784df13fe05ec52a47cf944605ec5884713944205ec58746258c4a13a42708a1f02f62c32312c62509ba294c0bd89fc8c4b29440bd89fa80bf099c134809900aa0b6438980b90182))) (q (q (ReplayFast.packedGroup 6 0x71674b82d3196207143cd42d3863a3a5a0c6c2071d89055e1e289ee81ef0b7422740df8662055c00c802b08ae03dc4f880e701bd03de0c682d31aa612346ac8eaf1a9a055c18083a119ce0fac096879d0fbe0d341a38341066a051c46a8869113e221c07b8a99088e163c0c0835719a242a417883d30d6a0f0438e85010f59037e0c682d31aa6115c2468d5906623abc6a681570786006401589f101e6312c01c85ab0d3a1a6c38e872715020ebc6688d4d16f60f141e18417084212042418d9b0272037c04585451abd115e757818d1a9a115c3da8c4b007216ac34e84210e3a23d447c84e3075d115e1988eaf031a0b4c6a98157003200ac07389f119ce0fac4614331831a312c1f28eaf031a00e41d687250d4a115c67e86e3031a055c1e180190056039c0758ce7198604f41984457831a35341698d531d5e00e41f283ad0e4a1a943908f690d8a1c6c3938f4116fa2dec1e283c3023610ac5ad900108a6115c6738d590bca0ff418a86e302fe3efc17485e30c762e3a371c18d1a9a014c8998eae85a70f0c0ab83a9074e06345be8b7b053e1b8c22f83e51d5e050c673814119fa312c02180eb1f0a0b4a371c15707520e9c0c68b7d16f60a7c29fc3c308c506365e58157111e2d8454c81fb1d5e44c43568f6907522d645aa8cc7031a16f46608141144106360ab888f16c22a645e58cc716aa2d64371814f03f63abc89886ad0dba006401583e50a7e330409883eb091a31ac5ca818c8a7f0ea41d3829f0a7d2f2e0ab888f16c22a6475b81fb1d5e44c4355871f100200fc00c802b218e16ac45983af01ce0f944f881a71c212d8675781fb16c222cc1f28c7916c23adc0fd8eaf22621aac400803f02ae006401590c70b56370c5cac0e713e12d865b08eaf03f60f944594b61822e3adc44781fb1d5e44c43558801172a2d845d183c308c2055c1e1834d08bd2e8e75b8e0d218e33025b0c445028e1f7c1f5808f16c231aa5cac0190056055c4f88eaf03f644c475b803f0d56200407385ab192d2d6e7c582d302fe3fca54cc1650dc5223e75b81fb1d5e44c4355871f02ae223c54c8215008a360254cc88f03f63abc89886ab0e3e3d346d9488f83f63abc89886a71e8a00fc0ab90592152053c71686e387862d6a0e2cf031a861aac4008e971f9232c20abc6e3038a055c1d484cf04ca1fee1d48b951042139427489050ff62472371cd23038a3adc0fd83c504b6023c2a283a91e663a8c54c81390d160f146d3888f0dc52a661d484d3054a3ccc75183c5078600b400c802b08361b2421086f30eda033c0df845f0a3a41a40a68081153239ea5cac3a909ba137c26b88290ff620725abc4dd16a7137c4144adf878a151448e825710a713a4410483f87320a9426947fb8b322c1a0e2c1571d6e3a8c0fd83c507523a5c1cd81c51a860dfc62580390aa207a47d98d5f10261a8c79986ef1fb215120e2c1571d6e07ec1cd8e971d46071404846e3907e44c465841c586fe04bc1d481c503ba07ac65890491e660d6626b88ac83d71f3c41f41c586fe04bc409824310a6022c3fd8ba3038a32c40198053202220fa0e2c0571025055e75b8ea303f62e5474b808f229e099412d88b1104a216c5e5815719a2312c1e9803911ea06040c48ade82af3adc75181fb22621aac38f86a71e8a07141ac82c91d2e04bc5e68b5716a6316c1e981570dfa1b8c02281ea979b07ec89886ab0e3e02043b78045042236025e5cd431b4e32c441f86a71e8a42a40c088f4978b08840f4824c97733ccc4094bb59156140c4584baf90ce0c3c4424ba592122074274890c86172e9441b830b10cd2e96182830310612e8e0bf817d114d2e863d3818910312e5611d8ea307360dfc4584b63878a2d8a3b7ce530ede136c8244b8f9b36357a5c1c3c5042627ba5b1d11f185d1ace0f486b296c33f2474b4b5d8b3e12da2fcc073087643c20d9c1e70bf106a60d481b3005d0ace15382b296b700ac085833502212cee1088520952f329487c412b952e04bc099812b19c12ad60eb85f70a852ace7cc83ae949b29a42358a4c955310ec5674aa595662ad4554865315492cb675182031d2d2ad632c866b15692ace5578ab30caa2a8a590c48d137d2c7e33a876d054608e2587c2b109a609ba31ec4d309aa127431e85469617033c4f88ac8960f12ec10884b6849f1534103824f044600047b94b05a2b623da556c5d10b2e19d430e40ad815602b2555c599096d0c4e1898cd8952f37cc54b8d348d8f10f481245f387b617cc36383f087df19ec48d410182020dc41f745f5869217d2553c2dd04c60e52550c2d506760e5254ec43108c5058e0b1808c815b0b147d840a9815a02a43d54a998fa21f5c0d087e68f931f240948a98852f0a5c6fc81151c7d2a6608a8cf083af150c0eb8546952f04b40998cda952b127c26983a9005d1d5e3ab8476951304fc87643f787ee0ffc7db4a838c1a08446e085210f660fce25a903907e64312531c37f025e333a52fc1ff1a2d04de74782231d5903f607e81371a3d1a263448805040a344a07ec13701f912e667884b919f5296e27a911f062a3f6c64e4a4b83ca28b24cfc2150a49161e30c87f3133e161a524cb111626198c57540099e8a13bc38080091eb90ef626383bd1b35288e25b81ec94432a2459683f3053d287e7f08fd293ff285c7a38f5c81bf) (ReplayFast.packedGroup 6 0x20fc310834b069a21340e0859f0782186a426c1570c420d3406f81ab109619b4423483f86aa20a606f87d5826e0cd21aac3550f8912f61d484bc8f8b23f406f8671125112f62cc84bc86ab1cbc0ab80df0c42165c3ce83550cb6242432d834b10ee196c1a5834d005a00642cb879d0382211c3c6c1a31cb90d5639781570c420d2c1a6802d0032165c3ce81c10c36174442888810f1a245428283548f3b0ea425b478d8b2e055c30d85d112591cbe09b87db01be1f8c33887ec8dc71954492450986d235d21aac1a31cf107162818840826f04dc8a78355026e055c1d4850904c21b8c2cd880b0e5e133c0e2472f878a0ea437b883f0a891b8e423859b9a2e05ee0bd8e988a1304dc1cd435590ca04de0ab80df00420d541a083450b363b4c28482dd026d14260ab850901bd166e134850985223aac2aa8847071b2424284892886ab055c1e1801900561b8c3978355071a09a414881390d92246c3b6859b01a2119405c413982722e92148c3a9005a00641cf84b7052206e21aac6e302ae008476983550f1a04de1ce844f06d61bdc09b885a8f1b0ea415282dd09a620a21aac6c905c21db41aa836707391cbe37181570faa1c8413487ed0fa2137c27284e90fd21f9c3f885990f891b8e0ab82671da61fb401583c30656043c1a182670676037c00c8463052e0324068841f1eaa0db437147218e5e3aaa371c6e30e42240432588fc8e43195433089368dc724c449a864f11f110062d08400833b27140ce819f10e117062e089370cba23f22e0c6690ca224021cbc3c50752148428e821504b904de046813686630de411c4137826e361a182c3a9177222b2116c2b1054a0e720f8c3a9120a3ccc40e415782ae08b406f83c507521b8c0f8855b0a9e2fac7688331060a0a9417085c109a60c542a188ad0ba2199c48f4331845a037c0f8855b17d61b8c0ab83a9072e0cd41a389e70e42138c7998139066222aa271c91d09c624121cbc22d01be07c42ad854f1da21bdc0ab83a9072e0a9416e84d310a6247237bc3c507522c3a1cbc22d073907c60ab822d0752246479984d3054a0ac4182813906620e7445841578f3a2a6455980df0dc61e7454c8797098208b41e286f70ab613745f587fb116a2434137854505ba0e5c0e58157035e07c237bc0df0dc61e7454c8797098208b4484892511620b743c686f7055a07da3c6c0df078a148449481af0c9623fc0f8892d0562072c3c646e3878a1b8a37bc3c513ce1c8437b8ab5125a213442d479796ae1e5c4924a99860a2a6417088b109be204a3cec0df15be16cc3648257060a2a642e0879d160e2d4c26f8667103a146c4164b53960e242428d89290cd223d2583c4d709b6209256fc3311567136426b892486630dec11680df152e0cc254cc2e506090cc61d38925066a24342ad83470a362fac5f68330952f037c336866f11e927c62da85d1062927be43888c70f72237416285f3815617ca485c4490fc5226660084c718251fee76884c71d951b162638d408a033b942638eea84c73a942638eac84bb166425d422d847608b43f283a9099e0f1412e851f0a3a098c280890909b2136c49287fd1049140626b87fb09ba1ff44864263878a08ec11687e504ba147c28e83a9099e246448287fb09c61ff448e425d878a037c11682630a421b14280872104b91b161d484cf18021b14609425d81be08b4131874304ba223e0168019152d217665281b884bb037c11683a9099e223c1a3890b04ba137449a425d8ca6226412e884d10b9242e48e8653124122663298b52911f037c11683a9099e249448c892d0cae22c4426885b04ba1e5a426c5351d59098e1d484cf160e146c2cc833504c61fec414c92512321e5e2708824845b08b41e2911f07521b2412b8305054a0b942e084d3062a1e742a185d10f2d1e761d483a7121612ec81b4305878a1db434885990a39095e150856d0d2108b61e2911f0a021e742608545045a150c3c1888f09be137426b890d1052226412b884d21d6212c18288b4911f1e742608501078a150c3c1822d0a8a447c492889509b21384484882504ae2134875884711620c16390830517e91e761e2911f0a02037c1d4879d12323ccc2698139055a075c4f789088f3b140411d87e5078a447c06f83a9111e3ccc269813903ae1e7448689ef8e42115a447c3c5223e150c56f90eb0e423d7a3cec0df0cbe13a440e882d0e430f141d480271f9a17443d8450181be0f1428086e38dc6447c60946e3980216dc362c4c70a9e2462280c23b0fca2e0a241c5d1068d0cd619a8929124a198c4584457888e23e447e865f11e9111e22389290cd624c2223c6650cc224921e0c5d1068e24b432b8924874321b432e8880868f0d1c32d866d12690d1e45e865311690cd619a88b90cbe22d219ac66d0cce24c2178c66d11f1037e06f8eae838b137c42140df85e2312c01c81c51aba2df45bd8eb701be0f141d3851f0a421d0c2518acf0ba22ad45598d5e86631d0c2e88ace85e30bc474b803f1d6e037c1e283310a3e148425183af0e4a1ac435291311f662cb45ac8b5513cd0cc61788e97038a3adc66481e9031a1f72178c8e71d6e08ec0418c9700a600fc06f83c5074e147c290874309460ebc38d87271e622d8c56785d1156a3b1a0e2c1c51a461cec75742d382b2415a0e2ceb71d2e07146a18f971895)) (q (ReplayFast.packedGroup 6 0xc5c4314803952a06821aac5970cea0d523edc3c30c6612023e8c7d10fb6092c3f647ff8e1200b400c88708fef212c498465385420aac41944758ca624d43fb892c88df0bc434180de88db11bc480846d101111be237880308d61ffa237c46f08ea2362302c3a9074e1812425c9250a0e212a438c1b9073d04d61e185a5026921ae2cf89f09067020c11d839c8c0b09dc2d18580862f0c5c41943358b661812178c2f1114e22d433588b0823f047c19a46e387520e9c30586e30b011e363c6882e90cf006401587df01960472432c01900563f7242ec2a9056a0e52371c3c30056175c2fe810f00d5194e37186590ca623e2371c6e311e921661d483a7106e04e42db872f0b3e03723fbc6530cd62402397c3a91052133a297c52f0e5e24b2297c52f0a6a24623c6c78d08de1fda40ac2b9055a27aa3c6c46908d61e3440a485388d211ac3c688de90a3235428188cc909b0f1428e90a50a411ebe01f903c8b1316243d7483f81a2082a41ec34110791b5e36b87d0907b0f142908290906f1e5c410891909d224720d0c1a10f2e2082414c3c50032009c010802b03ae2a542a1480f89ba212a3f8c877124a233416387990d2a44f218dc31b175d19fe2d985b50cfd138e271892509c6246426c890889c7138c26b84dd12191f161d484d2863f0a9c18f47af858e45447a8478d874e038c20745858752160c2c2858b096e2432054c0a9015a22e2091c0ad024624da282c4d7095212bc3dd88c910e602ac6e8438d878a0ea412e8599035e26b20e2c38d109e0714423438d871a141c28289108e7f159c320446d88da23aa397c52d12411be6295885886370c6c18488628de7242426f890484bb0ea412e41a183421e5c27489188daf1fc427487ec878310cc1e046d5878e438209bc36d026d16ae01c85aa8d330e9c4d245c184c227422c7c2131a6d0b16162886a818b16d4062457788622f0229fc03f075d0cce170833287df165c1f744f386da3e0225ec08317d502b62f280ac8907045c5f24447806a1b520afc08702bd0f261e9913e878315dc71d401f80ba007a1d0c3a30d310d9e1ea84f2868f045436b4305878e236a14ec0ad015222e413080df015a23f42238929078a15143798911052e1394416429787523cca056c0df015a115a107c10f041506861d4879709a624720cec19d103a203c0d1880a815b108420d80df015a1b24436866510ed02b613f829d05c2037c09181a1066616cc1b68399004a08ec0418b8306020f0c00c802b08be033c05688c30f6a23d40558305020e17a43f189a7052e083c25e8dd1034623ba182c5551c1102b62c78665119a1efc22480ad01561be439f84151376238a14ec0a907810a5e41e8665108d068649686651201055e0d7839e826f0f141e182b506ce1b62091c0df0246193432788f4824724a432c88fc81530c1406f40a7815221a405387ae804b037c09b8347004a170445e88b90c9e229a08fc7c5117a19644584025852e0a742d983a9074e0e8414e8597004a06840898157078600ac30e85d7021e048c0948d31023e33c2091cdef1b76048c66e43358f8a229a14bc29d0b2e00940d0811302ae0f14310861b15960a5a012c335053a06840898019005600940684347868e0a742cb835584ae27c21a3c29d0342044c1e1801900560cd41aa841f08ca03441a343558342044c19a80190056032429f83478172068219ac6c905390c1624189290ce223f214ec29d0e5e2a5c14ec13701be0cd409b88b5068e055c06f829d13e2167c45584e709b20c121a3c0df026e0d1c45880df026e0d1c1aa865712590d5606f8137068e249214ecc0d116215643f241a182ae037c14e813703420ea425b859f066906861e4829d03420d5406f802d003206fc414866f07523ccc41b878c90530a741aa872f81be214447c470987521c221e4c157053a1cbc1aa83c910510a760d08157005a006414e9079106b0ea455547c5909a19c432d8900853b037c1aa81dd107e120c3e2420f805a006442e81c08343083c39781a1106a2b240a1829c906b06841aa872f026e055c06f83350793037c1a585a3106a0f220d0c1a106aa037c178c85105e223d2428c6710cde249241bc4d911e10f261e489010cae23e21e4c66f0cba24d20d0c35502ae037c41b859703420f2455685c510321974417483f86aa037c3fe883e909b24b432e88f4907f20943388818879316cc10783a9074e0e8612b829e834320dc2cb872f041e0f24251835502ae037c0d08579177a18741a6819c8343165c2d983a9074e0a7c18a8aad0bae0e840d08e710606222c32e889a906f083c1e187d58836117a241c6690cce23d21e4c35502ae037c1e483a909063ef43c6c8ef0cde2432241c4bd11de19c448443c986aa037c1e489110cce24221e4c157073d0d56107813702ae037c4588355117204dc1e0c0df11621994453435587520e9c45386590cd622f445a85b5155a2f4c14f420f8e5e04dc0ab80df005a00641aa820f117218841a5834d078206e40e0859f194a186c24188b0878304dc10788b902ae18841a688370696219c882878d1155083e09b815701be083c1cf88ab018e17a4755420f841e037c2f287d4841f037c0ab83c90d9204dc4588157005a0064769820f111e07021aac35501be055c75585e91d4d0d56397813702ae037c016801906aa) (ReplayFast.packedGroup 6 0x2a409a868508360f0c22f81dd078a02b428e8f291e3632fc25481c51f2e07c41328f86834304d402a801301521a140dc8297083610540da8421015a097c148844904e2030c0c481a085232334464852d10a9097e02a825f125109c602a8013015204d4342841b0786117c0ee83c5015a147478c8cbd00722b5a12fc91f0a5a217a0dcc25f203106d61d4801300aa02a434083a70d0a16fc7c880ad0c9223bc47a88a711fa23c446188d91116162c28185af092a0f6c13885cb061241ca0d0c0ad00262ed209ac055002602a433f80ad07521a1434085bf023a134c26782ad0c620c5208ec2f1160e24642728820815b015400980a9015a097434240ad815a0154009810f8d0a02a2056c42100aa004c05485bf0f3a02b41e1845f09460f141d48019074e00ac59d85210d020e341cb81b51f22033c0a6802b0032033c00983c3021e219c08e81b90fa2412466c40ad80aa004c41180a880270a7418c8013026a015414880ad053a19f41b6832904ce0d045538395054a17dc0d04329878a0ea42908f7c826b004c20e80550752006401583290b4a04d40648865065a21347be432d878a0ea419d828f0ba90ca618c829d8836004a148c01300aa0a4420d893085230154494829100aa24a414b829c858f1f7c0dcc0a70f4202ac3eb40cb86820532061c7bf0a061ee2009c0cb0026037c1aa80c304d2099c0cec7ff0631037e1b682e10cf20e62061c01301960db400c8027004200ac4728395054a0b74401401386aa032c1b685b500aa0f0c00c802b0602030c0ce82df01be02b432486790722117c078801301a20d0419682c7037203f40f98b1d101506e61e2802d0032066440f81b90fe20af414b844b08e9037e02a80c3014a0d54065801900560ca443f80d10682037c42786490cf20e4449880fd03321622194c0c3033a0d5402a83c301820cec1948709051e11943fa8cc31222071434790fc852313a441640c386020d540658055078a0f0c22f80df0c9219e41c8838f05220d04196833d058e030c494893108ea13a441682971096112e0e5854481870cf41968341072219e432483c308be0c042c280c3089621ec3fb8e09063202ac41e86a10f85112e32483c308be0c0422588771062141c75c444b9ea21dec47087510f32157c0cc839f0389030e4688869110e030c7a842c78896161416388d1119a20e443488870a0e3d442e58c7e858f11241f588f910da3d4416386951f61112e02a88d5125224c443f83eb09d21624416819903e50a4602a8291020f041c46a87f5089623f2148c0cb06aa037c33c839100aa0f0c22f82910fda0c6425190491a9e155c694429188ae0d5402a83c308be0f1401585050416043c085832b05220a5c2e085448a0b032c06f86790631115e065835501be0e4433c864900aa0f0c22f830108ae041c23a85050631041e083890b0fbd1416384839f03321fc223ac46f1db61544794446f8aae152c76e44578752133c4948931053b137448f40df86da015406f84570666246c14e873e86ab01541aa846d878a099c290435581960db402a8355078a0b740f98521042a0e521aac0cb06660db402a83c507861474290820f88be2a841e183a9003200ac41b84d3054a0e5441e832b01a2083c36b4137803200ac067819d1f39048e2d983c5078609dc2ce83150bc60ca409b878e819701541e18123078a19f42d980cb084216fc39783970f3a0d5413b83290db10d5602a839702460e442d983c5078600b400c83550c5607cc15681c1062a0cac2f14355833a00b400c81bf05e21414583891885e31bcc40e419d803200ac49540cb80aa048c33e842100aa0f0c22f81230cfa032c0a6813785c200b400c802b1fc6033c2ce884d15921e7409b839504d2099c3c540cb80aa048c33e82e1078a00b400c802b01961e3c178836b072a09a41338521106a07040ce88e7038a3432178c02b0032032c17883c308be04aa178c7cd0f4205fc3f1405580aa0bc408f83198752138c7998138823f0ea45ae405587de0d5408f83190b660bc41d483a70c16020c11d82ad05420f0c00c841508421cbc41481f70902207c2378055104a20bc3c685cc8633175c2cb82f1155a0c643ce841b082a10842368901117a06243e5446d90521cbc2d6846d11de135c478446d878612042e6846d08d611d426b88dc8b9b173429588ad03121eea2e6cee10aae3cba2d6c5ad11ea225448488cd0f7e238c48c82710b9a164424a80d708d62042237c8f5114e092c40c431986321db4178808f0102165c3ce823b010620242fe8aad0bae0f0c20a84210e5e20a4240846f118a1b8c329892109ae2452371c8f5116206243df46538ca6355c2a58d548ca711d426b852b11de12346a8447590a623c2237c5970b661b8c3f687e709ae1fa218cc5c305e22ab408fc11f01bd0bc6237835508ea037c23785b505e20db4329886b13ce0c6409c447588de16d433a881513d6020c00c802b0042009c54a823b054207dc41b446f803211d42fd881508de19ec40482a1010608ec20d84210c563f8c4198bd900aa2e84409446f88ea11bc40a872f10e227ac150886290e31cbc23782a910c720dc425c26903ed11d606f84751096037a2ebc2790bae2022425c3ef023d20ce2cf83a9005a006425b84bb0c1e146c81a48098b66165c18a43178686453a185c30b110a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c01084ff0f3a106c013402b8032160c053802109fe1e7400980250cf219d441180278032009c488859111a9009e00c858d0b16231a010c0a70026009401380210cea20a2010c0270032160c05385b300260f14010851d181a02a418a4027814e16cc0098025078a009c7888c1113d6008428e4027804e029c00980250cea0ea426780ad004206e408e4027804200640538013078a0ea428e8eff0836133c263891f0b1a2322010c0a7004200642c1879d072e041c00980250836170c42680e08043029c00980250cf6015200cc0a70026009401080190cea19ec02a88b111561cbc1ac4019814e004c01283c5078600b400c802b020e043c33c88290836105422f8123019e03d40658521106a009c0e281c11dfe3c4462b8e78821f008445c80a70b66004c01283c307520e9c20d85bf082a117c44f88a70d02228c1ed84491f2216c41f68efb180a300c4428739062a172c3b880a9098a133c45641078842029a010c0a706f6008416482cb0582041c087829708420e343df87b909ae1eea087c0a708421e9a083c0a7015610843d385f50f5500861bd80a700260094010867500aa1cbc4148107021e3042083c02106f602ac0098025014e16cc1d483a713d6182c4b980a70026009433a872f06f6015408e40ab80aa029c00980250b660f141d483a70a3e02ac3058013004a029c1e280550a3e19d43978829020e3c44087c11d037202b2083c0a70026009433a872f00aa00b400c8107037a06e40ab4107814e004c012867510520f1402a851f0bae2b2412f830b108e152c77540ab8026006460688ed1e7e097c4204055814e165c2eb85b3002600943ce85fb036a146c302830a8043008413b80a70b66167418a85c706f6004c01283a9074e105434087db01523e44053841b082a01542d883a9099e0f0c22f801301563c247808c0f1e1e1014203848d11e2222c26584c5038502ae053841b082a01542d883a9099e0f0c22f8421002602ac26384c309922fec77e8efb091a222c3da88c306ae035c5f440ab8786117c0538013123e246447888c91122152c22483091e0e0e5c77340558752133c1e1845f002623a445f88d911be112477d84c71e1100860538013078a00b400c8055020e00842908835015607140e081b91dfe32b473c854518ae3c42083c0a7020e16643ce8397083610840704107804207ec05383c50a3a02ac210841b04ca06e42a280f5020e044c09a4107814e0f0c20a845f11b2238c47488bf089211ba055c021023901561bd80a7002600941d483a70156106c21085bf00421a047c880e106a2029c00980250b7e0e5c3ce811f0842106c07a81fb022600ac00c80cf005a08640df810f026a041c02a4135802607c469f411f84ca0472087c0131d96378c8638d24820f004c0758cdd059a37da070c0f50056006406783c301c103d60158019019e0f0c22f8013033902ae201837b014e004c01283c507520e9c0108027072e148428e838d04ba1664108841b08421a047c88ba10156004c3df88770be62332055c37b09be092c48f831b1d19009e010802701ea029c2b3879d00260064015841b0842033c4f78cad195e329c630805510a2131c055887281eb004c01283c52281009e05385b3002600942df8b450629008605385b3002600941d48019004e0084015872f152a133c15686310269029e07a80a7021d03d6053811f034206d407a88ad020e09dc13c887306062242083c1a101ea23c408f8013004a181c1e189eb13e216e4639892111be11ac60540f5823e004c01288150f89029e08f8013004a029c40a80f5052e17dc09c40f581ea09a441b40f58026009405383c50cee150c0d08919023e183c42e89eb097a154460840a7823e0f1423685210a3a029c7e78836814f083c1e2811f0026009428e82d30a420db42da846d07860ea400c8027004200ac14b84cf152a18c415b82ad054a0c54138845f026e041c14e8df901ea029a09bc83d1eea04da169c2d5078a148419d884c841f004c33e8024833b029c0838df882af0f142a18013015a3ab208fc157033a055c0d0801307860ea47998919108623c418c811f1efa247c22f88c90a0e112478341578026009400c8027004200ac0ab8297152a0ab4107826710b21a12107c157002600941d484cf003200ac0108027152a0ab437b829707860c6442c8f7d041e1a120abc4e302ae20da163c5571f8907c60098eff03ba32b402981b18066229458c41a18362004c0d08eaa836307c40d8879704ca3f3a14ec01900560a46068841d019109c61e285a10b4a1472053c0a7058d06860f884ff034209c442381570f2d09c60f884ff03421e5c1cf81af101d04de1e1845f026e032a131c033132506860d081f084bf004c0d541f18982138a0dac013004a183c5fa8bf713d506860fd81a10363004c01283c507520e9c3cb85210e86167c30781b1036a447c41489eb0cee3e441858bf4836b004c012860f102a226428089eb04f20a84425830a834307ec2608013004a0f1408f87ff0d0a0b7413481f70396151413141358b7e0c52061c13105a502b6297885b0a5e1be443040a980260094318882880ab030c3e34013826a015400980a9078a0a5c342841b082a06d40dc81f1015a151422481a0815b02b402a89291222135c48f41f1815a231c46684d7119106860d080550026) (q (ReplayFast.packedGroup 6 0x46c6dc8cf288af011c22b477b806e00d46e4430d861a3bf23b3c117112d1cf66fe8fff1e25178e15b8bc88bbf15a444145878f523e9208ec5df02390be617c85df0b0d1786213913681431d9c08680a10bc6243c17a873c823b178409a4043812e010c215811b023a1eb4437817f1f111d5621e909e8e131af482145c18b821c223a8c2031f951d3620d85bf217901e610385c100f11d0e7a390a28e7f39cc75082071a650dd61ba86b48e5f2abc3378661154a2a342798ab08e4718a44f646218c422f0c30d45c789521eba2e0c24f0d5d0ece1e38d9d1f450a4e14985c081b73cc41d985c701b619da388d05100f514467f385108c8b0dfc322424f8ed6093a384c20721851c0e71b807a861b36847728e3d061a1a9c40d46f98aae0952239c68506da19f2004c47300111a361eb855f8066157a239c53b08e6428a29cca7704822a32005c5390016235a2a6c4270262123441d4539840e0794346424f8a9a13bc11183d90ebe093c26d85388def195452083ef14c9132632484c88b9b17345018aee8de70f6484446e38c32084c3cf87b305811b661ec88268daf3f5c46091568d9b00fc4e746a1889e0da4366463fa12a18fc2ed81348d2b00fc89890fb03f6044c29287b31ce919160758ba889932c5479c880d0992174a2c2c1ff0b09188e26d8b0c85372c0c14d86230cde1974594462385362c0c57f865515f516be1e3843508662b3c28e45878b5e188c03a81348993191431f82a30ace1a42214c42909910ef61e883bc81f303e42c345cd8cce173206ec5b501b91a3e16e884a874301b41d042c58b2a0b121c8c4b307211a261fd90128cff16c4381467b89fe1a22004c06f001119e602388ce8cef16c47a945878286161a31ec20314c516ee158863c827716ec09d465789ea08ca329c3f5205908f62b485750c3d0416082823d1475194654584db144d19366998eef1dca1f046f84631872e4462309ce9b1d22080c68c460b8c16368c0a98e408c1705640aa8d7282470594091460595d62a8c1238a528bfb10e4554428985ba0a222ebc6650bad17ee7e1864f0cc229b22fcc6c906a112d62fc84b513d219bc4e444b58ce212d22fcc9d913ae19b44e345f38d9217140dd45e7962a2c4c3288aea8bc700545dd45d78cd619c458045d58baa27244cd8241136517562ea8245048626422eac98f049626c22e9ca490ba62c5c3368aee8ba7199c332865f15d91736326866515e10a667e1829914a9172e1bc802a8b8f00fc3ca45c187fa033226ccafb09b22bda06ec5a101b916e61fa8ace85372c0c7bf8b110cae2baa12cc29b04b213a44ef45af8bc20be22d6c0eb1bed1696075804d20c1167651d8a570ca229622c5c4af0e4516168a68d02824b0494038c42b00e1157e02680c28a0b141468c45079cbe141c68c411d8f5a1d3408e452f842e1492296ceb1024a388a283c2091d3514160ff8e908a0723fc20386431569140625787ae8513085414444e3886e070a265c48f122512d633589ca85a7070c21a82d3096612d452d44c98922179c22a44c589b60ee2107c303041d130e1c28491031d12f61c2849115d5129e246847688df085414788b688db01fc048446b883a079461b4443813e02742214465813a04f4068445780ea0274017423384661512229c3cf08063ddc6aa444b83ce39ba146cc7d1d1906562ad8aea817b156c516401f832a011c039801f1fda06fc0e280bb017a0a3220ec1e9016908de01c8237075d101e15885f704dd1016651807a87ff081c64343db87b6321a1f6c4f910550f6e1018c8883a7074c0b143cd88060eca04cc13101310f16098812f1ded0f0e1ff90808753335c17d8cea874f13d42a1439982362ec2069c63b01a50e5e00a9148862b13e418a439189ee37321c7c02d15290e360dc814b0b510e063138f4a86eb07ec4ed4359894614fa1abc37914090d560ee801a867b10d409a433b813a033a196c4f51f1900960f4802486531a6c2d5431b89f6288208fc059023d0c662128134851b0a3485b4315887604d211ec23d15750c2e10a887c861310f47fa4303887613f409a42f18a4a181c81b42d389ea4032165c60d083237020dac4f70369097e12f8e9707023a32164c2bb056a05ac7c142c1a1aa117a14ec61315350a5e04e9077033909c68908c7284d303ac8604265870a2baa12fc37f223509761218a72841f447c7b0813483e304cc3888360835306cc2214013802606a20ecc0130bf1075600989fa83a7004c0ea41cd802607320e2c01306e9070e0098c9c837b004c82941b980262fe20dac013205d05c600981708367004c2e941a180263cea0cec0131265055e00990ae8273004c832413780263d6a09ac013079902de00980b6805f004c0174123887a36c43b3411f8eaa403a08ec3eb08a5043e01b81b2820f0db433b873681eb18d455a40e1a0fa058a065c4311fe902b60e785f6815702ac4fb8a0704862852055c0ab13ea09144fe40ab8482092c50440a9927a06040be8179127d000e02c83d30da6000c82c40a7a09e18645d540558686086a016c01303a60764017402b80263f1c8aa8642804f05bc0b1402583ca3212010c1170f25006623e8fc6802700642c180a70026009401084ff0f3a00ac013867b01561cbc414802d1212241408e855704ca1fea016c021094e0062013c0190b06) (ReplayFast.packedGroup 6 0x34741b286b50e3a3dbc68f417387463f92071cf6f1a5902ce09e80b3078e428483b81730ed20aec07182930ca63e8a08fcf5f0f6243aa042c2530726047c0de808500fe1f24048835504d237e46fb80031b7509a6134825286ab08ec0de846909ea13fc293844503421e7c0a28a9d0fd61f840a5855d0eb2124a129c393023e06f404287c6823f094c042839309ea01fc08f803306aa37ec1eb836502b2157c35b8df910021cac3eb861d02da1f246fb81451eb229ec26f898886ab047c134c57304a5047e0428cdd04a602142d28253006a047a129c393010a329c27a88490d4e318447b8c3e823312343ab40858726021408c826904a50ca6353871b0fb6340a129c329037a13d403f809114fe094c10590490ede128c80b8dca84a710343bb82528653337c27a8039037a0ca403f87e307921a6c01c8cd3012233841058ce715b610ac2488cd504222792194c1a119be334c1e983c902a6339c1aa913884d302142b98393023202140de80eb10221c2208cc07f01220ca4042811904d20e4c21f8e07026229fc82483f71b9d10fe1948085023209a41c984f5087e2124353876f1a06140c1ee877b83f63faa21fc3d70abe3802194c085023209a41c984f5223e01fc3eb809113c608ec0a2808314fe1fdc80f9016823309a467183d7023209a4042839309ea33841b28159091a109c35b86b90e561d4c23b86270a86130453d8cde823309a4671808504d200e403f83d706ca056435b91390e56024403f839309ea1f5c0b6879f19b605146698cdf023244444c442d1842210fa134c393010a0b44075832900723dc41348f16865313d419442d1810a00e408fc39309ea1f5c27a8269060e422c1688e46810b0e4c08f8085186600fc0de8c6320b2317237ac999109207ec38d83591ebd021608f83930dea1dec6328c67091a05642138085220d1ed670387811b7d1dee37a811f072613d43eb8c670f02317237ac11f1865148e7af84bb21d510364f185ff028a1ed208fc393023e06f42918c7102a610343bd8c408a471f8c353871b2016148c47b8c428a471ddc61c411f872613d408f86f50a461fee3eb8c710f0232d237ac11f072613d40948849228d047e08f8c8c8a4732d42918cb28a0713d428184718dea1f2c80b411f80b20e4c08f8c450ff6310a08fc4f50fae311408f8c3487270e4c2388dd48727204c2b98392902b1a9c3f18ea49027204c2388393102a11c41e98d38902b206c69d804d200633c440a843d150234e240dc4311a72206654088158d360c1a409c4711baa0e4c2388ea9101f00d413445a59a7a169469d447188e237741c98573101e11c41c9830721321a6c6a7905f1a91203e2388ddd08e20e4c407803904d23552238c07f08e2202639d809088e30e4c23888091ede1c6c3f18cde901320241c9416182c2066a408c5ab0fc61a6a194c849065111c6238880f80fe202e040809088e30e4c2388cdf1a8e00e41344471872620242388ce290133de418344719ede1c6c3f68f450e4e0afc23891448727322c6498c39063a30e403f8081190d08a631a854703ae08a41c985c317a1200e1eb8159091a109c4ea90be8fff01fc040431b8fae050418d47fb87d6423208fc097022a047a3fbcdb50f02373a3f8c5750ba241ba203cab5080e00aa281c4f50dea140c7af82130fe109be27a854304de234a3facad104f204223f8c23d20de2c3c39b47ed87a60e9403787010fd313b442447e78ad641d23f1ca81078e21221e4c635079117be03a843f03a9144601985ef0a22215a3efc3f720911f6e29f85c983f617223ebc075086e04d2042c0850d4d04fe09f878c8fa305243e6c4f51ebe0d3428e44bb8b3e126425d4303815224e41818982835306a409a47cb956a101c39b46f589ea2cec281851c8c3b01fc4cb809087872ad4321876b056217da053c43700ea04d41e180a68b93128c7af43f78946405a042c3d71e8a1ccc04284770442189c85c432b87a644e2181c0e70312067209fc437209a04fc639830285eb0a0437a862e84570cac8af419d9292284c0c18986827f10dc09f809d0b92249c83b819d02e60bd415d83f682d7032c70c80e3045605aa181c0750605034e069861c8f8f30fc66e908b19e11c266208cf32116337a1e4c3c922460f1c39887090909034e27e80d286070c0c1fbc43700ea0fdc87a47c587ca19e23e1cfd122ad1efe7b58af88f77045c0948db68627111409883128f73027c33c47b587ca41fa21fc43f08822b3c86d47af80b2423a3d5c079007631823d4d09115d11dee647874d8eee3232350c5b30e99098613086a08ed70f1c893470b80721dea2e0c43f135515c625181ec803f15c400f453b89de3482285c1b30c350bce38582f280f3326403c8cac8013285c35786a70ed63d141ec853b0012428c313850b0b811e9e01c86b28ec3189c285c14f0dcd0eae25487610e3a0eac285479582b21e521d5c3ab0bca36123cac15319ed132631484c88c6f18dc68e4105820a1e523d0cb971c911e760a990568c6f18a4691404387d6010a115c22b0b7618da1fcc3f91b25170662a85c118cd00267a280088f3310e46ce4069806a01a403347958f2a29d23cbc43d02691e5683d8a868f271aa43cd4743a2ae054c3a1478f822e31b23c6c437027e0a5a1f6c60d1b7a14843d9841908be126c1f6478b8226))) (q (q (ReplayFast.packedGroup 6 0x3762069c059013a1a3419580851512034c02690291cc10276195808500b2013401d809d1bb6034c135409d80b23a7c0978e5300b20cac026809d042209ae8148e62813b077402c820507b20cac74f812f21f61a9c7a2878904421aac4008ef9029e0214019804d007609ac824806314fe128c07385250a3e376c5ef8e63065e0c1404e8f94810b0c2402c820507b20214713804d02b20d9481d8ef90d6a07ec08987d300d61c7487383c7061d021619483091c3a0c24713805906ca1a3435a86a90e3a0dd404282d086eb12b41848e2486570c24710832b151201641aacea90d1a3a9a195c03b1ba90ca610280591fd2450c35b430f86b2147a186c03b1bb50c2602c820506121b6435343098ece0162168c03b0f690aee3598dea80b3324415d8c8b007e081402c8c8f0f022a2463641d380fe074c040845d193d0aee01d8c5e840b008c1028eac84cf186434442058046081475d80231d7e008c1298a890f0238aa102c2050d1a04c410280231e1e1dbc79042538076377a02cd0d100b21a9a061c23b012101663998f4507b2094a01dc26700460aec1688caf004600ec82c8e45018610dc02c8819160a3c3a061c02300764164722805907a63c2486880c30d4e3c3c183c43d15010b461338c8b21260aee1338ea484e30a7481c426784ce23dc3538727004609c402c90c7160a3cc43bb8cc484e3099c13888f70d562004183874c84e33acc47b86a71e8a0d94646426784ce23dc353872715d223dc35588010f820c1c6594267804615cc3e08cbe84c7131c1094253891a109c0ac85330bc108ce0408eaa84531a9c3938d9b1d4908160118c9483a71ebc7a641a989521d7a0bdc42511961eca01bc07303a5001e0f1803710021b7c003912c82c30934294825482870e141bf85f082330f5c0ac811906c9047e10286f8816703ac1c28fa880df01bc1eb915d02e5021630c86948047008c04280b309ea047c0a18bfd168a098c0ee81e903ce2f3c5de804717c1050e08f81431d4905462fe8f5e8287016408f80b30046021403f814315ea06f43f186a70d3602441e480df02a205840198f6521a239da0b0cca9000631ba0a8c3fb215a41fc0b0889302262c6465841438286008c059811f02a200cc27a88490d4e43447534151995232ac24681508287047c05984f5223e021403f80a70122182c10984c10a8a096c7af90eb07da1f2a08fc0b309ea01fc08f82ad0afa020c269823b0465047e0a180b30046021403f811f15ea06f404880df06aa18d40bd852d209212bc72f417b87f642b483f81610a0e044c2808e82823f050c059802300fe05ec04880b3004613d4281858f023e32d478b8a7f02621f7c73e411f8746047c0ac83d719663bbc0978ef882f713d43fd83291e8a0d9475941438166050c0114151826201641e983a500de0564213905d06ea1c420a1c4f50de9047e08f8f6c816702cc236413f82621dba08fc7331e8a248c27688028167008c059811f027e2054114413f8166047c7528023010a0fec2bb859b00fe04fc3f186a70e05047e3ff80228167008c0a187ff023e0f4c0d480b302f6054435786a70d561d947a288012152056402c8e9f1e0a32ac3f485108167008c08f8023010a01fc1298f051956434c00186a71c8202cc424425380b2008c82e86b50d5208a664590d31d4d050e011808500fe050c040878d0c1608a41868efe845342a435a86a90b361c0a0a1c023010a01fc0a18fff010204fc873860b0ed61304752821387a6016443a41a99e1a3c1c2af8cac82a3340c202411f9dfa3bec3468ca6816b11ac05a410f87f615da011c0231a2d034e04e8047027a0a3c148402380fe0244069802304e206f40428af50476020c89580df06aa18d431d810f007205440b081a9023e05240358267096a106c21086c9019906a601c823b0106037c27a8213219a43ac251814b075e04d438d8725084a1fb43528f651a0d05861fd838c82a333f46888d4d02a6079c195410f988230dc3f1877c81bf13d489d87f107ed034e2368023010a30e406980df007201341298d491a9e33e41e987e31022043c369871b01ce343404987c50759037e01180d31872021411d808304e2027457a80df1a92204408780e71a1a3e5409c40df810a08ec0418271087a058404e81a901be043c18482291a0e0ecc20b8f9481bf35146a684a901bd034e61c8023010a01fc21883fb027e201c2bb816b04a635240a880d284a734640d4c7e31ead05b62aa85e916122c4c2cf88a081bf12442aa85e916122c4c2cf8620804701fc048825318720b443ca8023021e342c80b84a3113a351a011cc3906ca1ae43a986b710020f5c16887950476020c12984f50072013404280df057644ec0b68023013e06a215dc2bb06aa12341c0416d86ca1ad438e8039202e128c86083b101ce1f1206fc3650d721d4c1eb807f02da0214052844507f6265c86080e701da0e4c2128433086a0fdc1aa8627164611dc23c8189091e100c2118ac901be426c5058a11141e116c50c830f05090fde27a911f159e405a1c9c3fb09ea431440381350f961e8c1338f5e85a301fc048825309ea01d409a84250fae30e488f823b01060b441aa86270726043c6854393809a0f5c0ac83650d6e1ae44008753094e0aea1aac4f52172150c12d852285773d946844269807238c476d42539872) (ReplayFast.packedGroup 6 0x462c42278002089a1d5c0011b550ea60008da4874b00045c34397800235ba1c9c0011ad90e060008b7e86eb00046b543658002358a1aac00117010cbe0008dac865700046b843298002361a187c0011ad10c360008b8a86130004628430780022e32182c00118a50bc60008b3485a300046bd42c9800235e215fc00118610aee0008ccc852f00046b342938002364213bc0011b3109c60008d9684d700046d342698002360a131c0011b11094e0008d60849f00046d4422980023632111c00118a9084e0008da2841b00046ca4205800236820fcc0011b5d07be0008c4c83a7000462741a9800236020aec0011af905660008db282a700046c7413f8002316a095c0011afd03260008b32814700045c940a183ca154412a407f8ad60e5c14a80a280f70e7414d4079803a0044064407582ca241a02cc03500fd008e4ee81410736097c578400d8a4e11a424784c8801300046c5400380f204d2000c00300023474095800900b200048958075001a01d4095800900b2008c0008c3f0d8a01ec3b08212801b3cc41d587288007000c0ac800d057e1ad438e8f6f00b1003600680011886028402c802300022a2461f8c49186a0e8c277912b02b9028609f8153000244ac050905d0d6a1adc38e872b00b200047b78d9b1a71054e0008023101e312209fc00119ad016601180011a4201d402c800118ae30e2095c00d0002346a042c6cf0752347202cc059010904661e0869881a713e4300852080df18341658521083216bc1f9405980b201ba058cfff0241016600680011a360164050c001187101660048023000201645b38b651a262a0c1088d19098e366c39886bd014210c440c82130de6335c0a7890719d5028668c84c71a46153c31b8903077a2c942768ad90a3d02160008cfe80ff03ac058407b89de152c1de40798daa120403bc43b0bb204d203ac0011a3101be0008d1e80b3000468b87a7187101362a98b9e8077105c45b400d800200340118d20801b00340008d19187200ec68e84c72126084c7fb8cd6807700041ec842706ca046435b872b1a2e01bc2988a7a801b0004675800102a6098c68c40098046000469040039a2e0006004804d001a00ec00080590006149c03f82c900ea10c41dd880700ee052c757407787f610c41dd8af5062a04d436a81d50a3213dc1388417082a133c13b82a1055a07b445b81f480eb0034753404d801a00ec5448ea6801300340048033000608a4868400d80ee020c02c803b15ea00240198001000601e487d8113001a01d421e8797120e0a5c6399039029e07bc149400d800201640048033000601e486890fb007601341ec8713001a38948568e1e80f30024001803b009a01641ec86a71e8a1c9c4448d9b029e241c0068e2280ef002401986b3000500ee01d8dd5001200cc00186b30012013401d80772052371203bc03b0106375c02c80090eee0004019800315ae1dbc26381dd022611fc095820b0426085421e8797029e122427b80a080130024645874d00b100266458003191e32343d49106800301fc4058eab0002002402c8431100e17948738113021e01e4106807b00ee43ec0198ca080f7000400480590862439c08988070bca01e4106810f0ff21a9c02c873b20be3b9203cc00309de01ec35787650a1d003608b80848013002401d8dd3007601fc0408dd48013000400183d900fe08ec111800d040e1dfc03c8009007e1eaa03cc00d000601640008431040e439c40381130bca01ec79e9112801b0004001803b001a31a45448cad0e8631d2006c0330476000c01d82bb00063fa435a86a900020164681810f0ea10006001800d0002013401980791fd227fc35b880101a609a478340d38006000403c8fe90d6a1aa486940798002003403c8e95178e3a3a03cc00d1d25000600180d300f2000401f8f5d195a093c35d407981a6003400180790352324a069c00d000632640e98c9a801b003403f80811d4d0036006807f0102322a006c07f01023aac00184ef01a604fc3ff800d1c4104fe02c800307b2241c0a781311df1034e001803b21a61a9c3938d9b1bad000e0118002813b434c46084c2800701fc048807f00b2000c11d809d04a62bd4069804d1e02307481480811d02011c10881f9072204fc79382051e360fec14e90270b510816019804d220e04c424886ab2092394c4008fe70c4504fe60e83ed1e3604c482484a305e102760418c108007016406980330006416427f83d3009a00ec03f809d010237fc7228a89087a3c240989057029e1e1a04ec0d300060b3402c80d30066416401d8ded1c6a3b44544843d013a3b72001c0d30076016409f820521a61a9c00183071c8908166ff8af5182630447888f0907f610c41dd82710b523c540a58134827f016401d8777040a04fc705420581a600cc82c80590eee013457a813f18523ca46138e5100ea1e5c81c90290ede0ff47438b47078904fe09f80d380b232bc01f8cb920b21ddc63b8cbf087a02768859106810b00fc3ce405988da021403f80810612027402c8a891c41016602c8355010a1ffa04ec07f0122021401d807f013a02046fe409d80b20c3401d83650d6a1c747b78dd4810b11b4195808500b208141ec809d0d1a0d940ac86b51df21aa438e812f01a609ac5448e9c84d70f7421b862c81a7027402c868d0656021401d80d30db6)) (q (ReplayFast.packedGroup 6 0x104421740d5990e323c64b84bd0922311c4eb404d857604b408d8c32804b00dc643804d004a325c1c280d5198a04fe247819481ab0e142a98afd115e18fc57f864f15d5034624680d4804b325c01b8f39009a07ec643839b188e08540f980d1004a3314247855b14a504d60988c8e81a330e40688c8f08ce0f944598c8a81a3154c09887231921013601b8c87101a03441d6813f009a088a068c51903f600dc6438073026a0c5c64b8425101a17941c2829b01a210843b682a70546040c64787d708b61e3c0b7830282071244081404d870a01341a1839a820704c43df845481a331240268c44806f00dc61c40ad8c1a13d434284210d4212642a2808b13f227dc0c48942806f024464381c309ea322c1ac8f5f0a3a00dc30684e313c6116c18b878f04be02b464b4037990e0244645807303860d647af81fb22621ab47b484f50a3a179401b831701a21e5c081813106120d842488ec0820732ec660848f01e3156c13240d18f1e1f4464b8385015b156c4e440379916321c04881c306b23d7c0fd88b307ca13d428e87f10bca00c47e0860f194600dc0de8635065a1f441d3808b042e02b4864841504b100de65191310d5a3da4357870f11660f940e184f5223e323c3e0836118ce3a7c820844306fe320419387d9008e09fc06880cf020603c401b435989464124098878f086e323a190c1b31ecd0c3630682ac8613441c3568f6902620d843668223084a0c1e03981348237044c08d8db918690a5608c860d20550836098812d0f16337a03fcea5041a01fc0478c8d1a3200e40ee820d21a61a9c3558f411002019402580050b0e0234732814f221e388a03fc20d011e3a4468c8c8d041a023c14a8ea51ee207a40398315006211140988143209217fc07384a307ca0cd46eb807515ea039412b830b0cf20524014807f132a16040c484a113223f7c2dd8394852b397c106808f191a079c106808f0a0a162c75241e783ce07a4735420d8612081415d830721a604c47b886ab0d8241242ff830f1002057425183e500760c34106403b95ea00c4108852521b6147c81b83cb052a181c01d8002861b3f24131429d89523dbc3d681ee836b10c4639907f07be427208cc29d006210c409a811903690be60f4844a85e7165c30d42c392a60b0c4ab866b0ce225641f789508587256c332895682c312ac2578f12828743ec7e88fd281df134c2a440d58262109c1f583e907ce0e8c03686cd21f61abc35386ad0dde1c3c16183670dba13c42b187710d2e1b2c3c281430be206440c786e1040603540ad82f302c20c84167828703c603ba16cc3d90cd2197453742af8c1a0ab4645427984f22d7c7af42ad86c607ec898901d0d560f1c38f83590a3905060a082f884fb10c480e40bb95f23dac1b04013808e02ec1c780130ca1095e0798be6839b01cc15e81631e6e07342a48635013508ee11d831d1925090e01481930fb20af211dcfc90d3a1aa487d811300a640141f2831d220e455c75c90d90fae38a2051cfd1220d01ee0f490150b920c7a018c2ad0afa00c404184d3179e01ec06483a5061a07a401c8f9715ae0eec32b80a280f70ab4150808303ee2f3c2be84d300e6062c03d8b6b16de2cbc01c8f9703d2014c7fd8b7316ee13d483782370c6a095c2b8407b855a0a840fb8bcf047601ec5a28c0517fa1fbc1668c110372303203dcbcf007e0c7403d824316962ecc3e18fb284872f3c18e857905560a8421890330d3a3f245a781b90e82190412b839d05362d5203dc57905560a8460c8c1503721d04320825700f6307a11dc131047600fc87d87c12092410435584a31002090c7d98bbf20b62e72121cb3720b62ce211dcb4513a62ff2041c23b010500c63f2823b0122090c15682a10fca08ec0fb857d09a61de41fe803117a609f435590fb220e455c0898bdb1ffa2eb213ec2ad054208ec0fb857d09a61c7c29f84a3100200fc18e85710cea09e460c8fb3169d09e689281c28063090c3f2823b055a15f426982a103ee0ff413c827b00e615fc157840f0ef215b413e906f0a920e9c27683c70442022c04484b7022200bc01881ed08360b6422f861104361d445008bdc85b31034098840505b230aa206cc25182a0b345a544058262434416c86a7183209b45db43fd8afa15b412b876b0386288a16cc557040e23ec2e38b448487090c3f240838106023c1d242438486306c5a88b771f920b340f4869d185a1aa438e8c1121f62a1488387dd02260f946138b9b03f627ca121c2ad04760aac11a84d104760aac2bc8647055a0a840fb82d9080a0ff41218ac30a562af2202ca5314a214ac52c42d985b22dc45a687ef182d0b662bf82af081e0aac2bc8647055a0a8411d81f70aa20b6452643fd961a2c5429a8abe82e704c487d86b102e50fde0758fa886e30ddc01542ff86de0bfc1b8808c87e7153c1f6ca6914ca192c53343dd83d21814514824914750f66523864f1489010602081e301d642ac02c43d7943e3dba1e9c05300720dfc34f8064863f014c11b41af8b42142a056c1cf035e3ccc056857b1ebe085411e868f063e3dec3158bd121dd06be27a90eb035e14721e4cfef080214720b5c4f5150611c209cc4310f3205ac1fc8138878b04f40664269840e09a21e0c74f0b790ef603981a0800300046b240d9800203621ddc00117210ec60008b88875b) (ReplayFast.packedGroup 6 0x19bc59340c98b9a179a063c7cf21a502d614583c4811f023c00040a1814225f44ab84e112f10286050895509ba2562050c4df09d225ea048c001088202d2041c0c709523d22040c21901fa2632039c07302c23a2a039c4a9095639ea026c8050cf6347a01ec8bb0bd5006e0048001087a062c0b286e7034238e47c9817109f61edc0a081b4801b000400483bd09ee0c542188c7300620a52004c07300030024026800102a6003419482bb0036155425480090bd200fc098826917de144a006c3290576006c000800d02b23a5c08882070d15006e0408001801a002427a82bb003602440008687057600fc00484a3095e14740d485e5029604c42488319137d006e048800300120aec098820500020b4401e9070800313d400680310002405c59d80df15ea1f2a006c009088a000401880d1001a0ec41d482bb040a006c27a80030066014c04890d30d56200456d806305a2039c10890171676037c2f783f50f71006e0268008801b0024026800d003603440a9401b8012111427a82bb0006024406c90fb20921b042518f5f202e096c16480c901b63e34095400d80060aec0688009009a00e40a984f50c1e2784290400980120aec068801b0526024404180d50019020e00083fb000608cc862860d01060f1c59d8c57061a0b42006c09100360a4c15d82330576000c0008a8904ce020c6cd87290d52028487d826b001a084a00dc2bb0036202c1d440d181a20aea065c303015206740c28187128d000600080090006032c06a8119026a0e5c31a811b072613d41968091156a096c28f411b826a0a5c14e87250d62046a08cc119026b00d40758f71040a014c031869d0d52046e86982ba823312443248001052e04641c984a902d9046606582970072035400081bd0576051c0db90d320920c3c4eb86ab09ca3fe2088c159095209aa065c001001208a41298329097e0aea061c0330781000619480cb00020d94001803901860e4c00d82931ff60c3a061c36500063e5c187400180060ca4065830f01860dd41c0835501021b8c15d800122b10206040832881970ca406580910103020415d40cb80360aec04190c70005006e048801b0005030e19482bb0006035408880cb018604a486385ff209207e41f284a9071a0eaa061c0c306ca006c0404111886240cc394869d0806105c208841520fe044c8248111061e014c26286fe82234124075806700ae139c4be4103878e0f0a050c117025e0caa041c20501aa093c15d832f061a07e4006c54f0019006e15d8997003609dc102812f0fbe032200dc05309ea1f5c4cb82bb003609c41959029022e1f7c164401b810613d488f82bb025e040c0dc81390862006c34e90330651006e02982bb0dfe435c56d81dd003606a40508396820713d488f82bb006605ac08186ab01b6200456d812a820743ec03e820905a1036e35581a71002412456d82d081ab0aec0268009012203441198003052610c463983290e8240cc15681190e52052c6cd81f881a32024194404d8526000c15d803321a21a9c3938d9b009a2f1c102404d80060aec0268263008a0ca2064c20516360572026c153009a01fc114404d80060aec7278292808b00cc86881312269000e61c804519161d6c0268003193e08ec65b40a78ab22d22022c04d00060ffc649403b82ce066a01bc111003a1c52012c1690c721212001c1d3011e322c61c80c9192e000c6488037191e109c6438045191204c42478385004a441c7b186d70d5a317c63686dd15c62e5a01bc037192a000c64880c9192e18a42478c8718722d0c59f803b19161b5c63680a718be04a401140c9987203241578c8e8193000c6488037192a0f5461c806d019207ec1ed860f0a4213b40b98c8a8193000c6488649190e30e45a08b3d006e325427f854d191603446464037806e074a01dc1d30076176c05ac4f9060d00ee00181d3192a191c04782b105460ddc1b68c8703ee323426a8551098e2b1457b824114c1000e001803b18f501162f68203020500ee61c81d3007602d404783db008a183413e8c8a808b074c02280b583a600dc647803b191204bc59e8c9500e60c54234808f0086321c1ed8c6d05fa052457c85510d4e270c39382ed00fe322c1e880db09e2182201dc2150076183c29284a319161d0409a90488077074c0228c8f026200ea022c03700e610c463981188077322c10a8c970076321c01f81d3191e1244022817b060d011601b8c9521f61a9c35687270dba130c0a7807f079a23ca021c1650d8e1e0c3aa403b8086323c645808f057e0bc409890490bfe1f0425183e5007607ba021c4f5006e447c80b913b01920c1464584a30bde1794636842b008607bc02280a195ea037a022c037057e322c01f81311642088a012cc7b000730e401e8003191e4344355871f008a322a001cc39055e013464381d3006e03540128003014218643f987b309f213dc05a8b31165e40aa05ac04d033207cc64381ff149502860cc81f3187a425c1468a2c809b023c0e9402583a6023c01b8c95004a00f4104812f190e01f435786ef06fe0282012c2bb004a00de0478036804b023c62483010332321c0f980b503fa154410b8a2c8007321c01b80d5004a0244026800281ab156c2a88cca809b044c06a8c8f0262013206ac3bd0a322a72001c025012201cc01b80d508620ef400185170a32)))) (q (q (ReplayFast.packedGroup 6 0x1a9c39384c5002605bc01084a3080606bc2ff83e521f61aac40085ab01ce0cd43f284230b7e433c0fd80d70b620b3c35387270d5e1c3c029800f008a40a40f08f31007a02fc3a2874911c21c14143805721ba147410d8af52071015e2f2860f052a0bac192402182de006c07181af0352014c02b81dd004243ec2ff90490d4e1aac0d3859109b61c9c40083b921be16aa02bc06d035d004e0d7816f0036004c0ee8057035201b63ee831f03f6128c7af806c80af004c0ee816f21a61aac40086ff0339004e0d7816f0036015c00987dd0dfe0c7c0fd869d09463d7c35490d300db06bc01c8ad70451018e1e3902d2071004e0b7801b0352434c35588010262015c0d780390d8217fc824806500ce05ec1f284a30096039c185914b03e6097c17b80131321015e149816f003606bc03181a921a604c424881e700ae1abc82487350946139c185829504be17b4339406382de006c03181310043008404887e5045a0a5c0978295061616e45a3406380a606bc149816f01c643ec2ff90490d4e1aac2c88727100216ac074806309b6069c20483b880c706bc87d86ab100216ac3568f69001e10a4074803da1f61a9c39390490bfe014c25284db034e19dc1dc401b803605a407181a1035e2a24129811722ae1aac356871f0dba00f4119800d04ce069414a8155099607fc149403d9ede06ba00dc0e3035e00e402980af0d3a1ca4031806501ce03a40b781dd00362a240ee801b07f6077400d81af00da128c01e88b30bfe07ec0cf8113022e408c100406d835e14fc8248725022604bc35880cd08ce0a54898828f0c3203f201ec03d079e0c4201ec59100a6111420484c48037014c0d7844502d6085c00d82090612455c2ff90490d4e0f9425185911e8200f42188219079e09b407f83b5092e173c33f403d82d606bc230845f028a0d341a58619037608ec258818a8037014c0d7801b0e4a1ac487d9131025e0a5436d803d0475006e3eb84ed086e06bc0368217088a0e8c542853f0c5a1644353816d0432102400d8275042505b62c88053079e29ec1da8701092a10b433f40af835e038c35480af02d6455c87b8208815f1c7435481af00722a240b7915721f644c429f8113025e07ec25182950f7a02bc10284b10401038e0dc816d05e2088c02990c721ae05cc34e871d035e431c00680e28447431c11142f1837206a40b681a5035e05a447b86ab001a1c7c7b7823282db05b40ce41ff861a06ba0b6c1b9218e014c0d7822321ae424c34e816d0d9e1c7417d80e305e207fa0dccf71035d00360dc800c803f096c7c680f50c6a07e400f906e867737847e941618aa205820a6c14d0292011c19d433383d20b6616c859c844f126c5ae420d95ae343a047c6e5044d02060478080809b023c026403d811e00f2004c0090b950006106800083cf023c0f3411d8012047202ac08f00a907360e68000865f00241b84307860e000201dc03b0001004e0048012815b02b400042ff85fe0002012c0250001010e021800086570ef4000432180120c8203ac075000101de00480768047023c01140e3811e038a194c08f08390c66004850a862b00242034313811e205a187c08f06250c2604787ba860b39940004303801218fa17ec08f0a5d048e091800085f30d5c00042f7811e184a00fc01f00010b4e169800085e3138c000425f811e097a107c009041d00ae004802a81c303840004021811e0082176c08f0e410b4604784748593023c59641d983b20002159c08f0565075600481d481fb023c07e416382c6000215fc08f1ea90aee0048698855f023c19942a7811e0bda14ec08f0899071600481c48387070c0004297811e2c7214ac08f1d190a4e0478e96851b023c769428b940a000213ece39000106e600481b884f335dc00042778012104a138d07d000109ae841800082bf057c00042698f6e0002072c0e50001099638a800082e300240b84263811e311a0d9c0090365055e004815684b73f040004259811e3b8a046c08d00010226044800080bb0174000405b80b60002129c08f1c5d093e0478d2c8477023c6f54235811e3b6a119c08f1db108c60478ede845f023c5f9422d811e2fc2114c08f1db9088e0478d28843f023c6f3421b811e3b8205bc009016d08660478de8842f023c5cc4213811e37b2108c08f046908260478db6840b023c7194201811e385a0ffc08f19d907f6118800083f308bc00041f7811e0e520f9c08f073507be047839c83a7023c10d41b7811e085a0dac08f043d06be0478e8e8353023c76a41a5811e3b5a0d0c08f1bc906760478e908337023c0fb418d811e07ca0c5c08f1b8d05ee0478e6a805f0024017416582ca0002043c0870001022e045800082e7023c695416f811e344a0b6c08f1a5d05ae0478cd882d3023c69341678d5e0694355416183d213ac6cd415d801206ba0acc4ab040228aa0a9c08f05f100b60048001005a401c1c7414b891a34d206dc36906da036c2844141811e08b209dc1cf0d1d04e6000808f04f104d62ba84fd20dd04ae7af84f50686147208dca29146219845174119811e063474b4111811e0862077c5b50b6e302c60988a91801037e09d838b090e27a206dc4fb01dd009e013800081b30a9c83540d58012191c2ec833c806f000421e816506e600dc11c40d18ba6175c06886690cc22bea068c5d715fa) (q (ReplayFast.packedGroup 6 0x6d405880f91a7e07ac77f40f98aae06ba058c1af000607a40c68007073e28ac12a86e91d561e4c88140ad80ca019c02985ac810b02c4042800701f20464056811506b637d208cc0850006003c0c58145063a03ac66f40b18006003c05880f8810b000c00780f9010a02c60908118810b001c08983fb08ce17945448003001e02c47ff808500ae0514254855703061cfc5d341158a6e339408a8cf88163001c54480b08233001c6ae8129022e38545448e5681f303e4003811902aa02b46ae4155800600e487d86ab100203a40018007009a380a056c007015a352409fc007000600e40978d5a815b001c0018031007233945ba8d4901d609dc07480ad0d3a1a6c1e786cf0e4e43fc17d840319f20f8c21b87d707f23e8a08cc0f9000e046468f80071ffe000c00787511d6a05bc00141198006001c6ae8f25023205ba07cc1e701f204860018145063a353207cc00301f2079c7ff8145063a34cc1bf81be81f3000c82580f901d6062a07cc00301df051466f40d5840e0b1a056c003000e062c6aa40858006001c0c5812080df045c7d68fd6809b43ec355880101d605a2006cd391c1e3502003c0d50c32001c36d8689001a000c0268d3919e2337469e805700a60bec01a8f4300c9013606a80070006003c00686190d121b6c01c804d03c6335c0758067010a1a72026c0d5000e000c00686190d121b6c018804d21d6437410f8215031a0ca46748cd51a1603ac1a3815506f602b2026c003000e01340dc8d06809b013400380d5042a01bc69140d392de25d41258952809b192406a8619009a10bc07c841b01a10136324800d01aa186410f83030006001c018804d0b66106c2cc8ca508be246c16c85af06510136324800d01aa186410f8303000e000c01880d102821a3c02682150966034c0ca805707e62de2026cd1d0652123c14c400781aa18640038649001a087c06a86db0c321a2415687c9001a001c324830301de013406880df06821ecc29080d309ee0692026c0d50c32003400386490606000c026841b08ce117c21787b3194a098c19940f981aa186428e8525078e098c2314097856609840e3808c809b06dc0d7400781aa186400382ad035d001e06a8619036e2f54757835b0006388408b800703f61ecc07c845f1baa0f9404b80eb0099001e06a8007027e3972003c003006603541ad8e21022e01f43558173000d06de06a8619055905ce2518172827f085403740d5801a04fc06a81b70436106c3488599085d086e00180d503e604fc068821b1a86353401c812f1abe087e27a831521b906de1548031027e06dc10f87b2836f0aa401882c1060d0356018813f044e19f423980d521d60b4c0db4227827e089c01884190b5e1f52113c2fd036e1664312421f8b5e06da0cac5af205504fe306825f032a087c001800f03e6003409f8e9f0406088e2ad819c832b087c006860d04be088c0ca848f1a8d088e10f8003001e0034306860104be06542478e9f1a7a00e42ad8057025e0f4c6ab81fb09ea070c1e18f5e832b087c001800f0c1a07cc0ca421f801a000c3068ec10436350c6a6803901d20f3c029812f0d36357c39381c320421daa10dcea30592015c0f58eb68433072c0cd421780ba43cc56e82d70335084e21884808423015c16c415182a2070a07ec0bf00fd01a615082ab03dd013602b80688047084407e804d05da084c0118eb90006441c355871f100207ec7b88ddd051e3ad401f86ff159a0eba011c04d05da084410981e717c600c410b8ebd04323b1401186d7063638a210cc211009a0bb401f8213042e3af41ad8fff1c522a7c6ee4217809a08441098003021e37748638eb480470bb4108821303ce3b147618ebd0606123c36b86291c52008c54481291bb9084e10381e68423347c68c82ed028a000a106c1451a31047608e82fe841325fc49d817f132908061248181047e28220ffc0570005079e0078002839f073c172819a83cb29043348a668327115c5cb819320c5026618e809883c325844af824b129d076e15282a3042106fe02b8f6f222e047a0dcc329041906a628d85ee805b16dc01641a784f6090a0d2c031205501ee03d800e80df00c403740db8562036a0acc1e502b102ee09880ba8287050c007410b8fea042a0d0c4fd0fe1067e802800e833b3f14007418b87ae003a0bdc1151f3505ce01882ca82df4054007416d8aae0a520b5ca5f035d05a67e9800e828b3e5c007412f80ae2b5a086d0b5001d03fe02b875c81d3015c7ac40e38a2a089a01bc0371019035e3f7800e818f0b3400740bf9f92003a057c05d03b501b60b2810c80af07a4007403d802e1c5a010c1bf051e074a00dc49b096d004e20d84211615003e0d7801b02de003c009802103522f1c1194021835e008411a84a9035e0a9c3454021835e01140d790d30d5620042d580e90dfe07740989049094617fc1f286ad1ed21c7c353872700a60e843f28f4d09b63cc401e8153046208bc1dc82590852095c072840304d63ddc1494013801e05bc00d80e3035e087c11d830f2095003e0d7816f0036038c00981a1043e015c00780450431003e0d790d30d5620042d580e90d5a3da43538727061e4124029800f09b63cc401e83b9042610a420182931eee022c8644013833a00840098057818e05ba009c02102de04c40d7816f2092014c0d7816f21f6) (ReplayFast.packedGroup 6 0x15c022807314d619b453340738cc6199c532404581b6290c522865f1481006606d80030192001c324836d057e0acc0a0871903ce011400c800303e6036c0868079011a0074008812300ee14f44798411019e01cc04e40778a8a17dc28e90670046044403b409d828e049a03cc64906da043415f854102e2079c00c800301b6192403c87b304c601cc09340798c9207cc00c81e70006036c0118073024e0d0403bc1e9023101ce2ad8057014205dc4fe4045808a079c3248f3900e50116001800f0c9201140e1891700e7036c00181e90ab60fb2022c007008a346c00380450046000c007807302de3c62039c37b01a90116001800f008a34741df8f1f00df008c0b7404580ee008c001800f084e01140378d1f01b61564039836d03fe0fb2039c0030c920acc0a08055057e3eac03986e900ae029a039ce4d1f76044c096807919ad01be1bd80190006109c32481f3004601a402a808d0516088422782bf00de09443748e4d1f76122c641812d07ca33ac05a8cd680df008c06d806f022234340f1811a80df34fc5e286e90dda393436e8b8519ca064c1cc8cf8808b000c06183e50262003c039803300de0efc32481f3013a01145a3813d02a60202022cdfd008a380a04ece49008a390a03bc003001e001c3248f3903e6036c03b85590aa63cbc7888d5b1e521b5c09881151caa04f406f40778006036c3248f3900ae0fb200cc019000500ae098809c8033015c003864906d6036c059801906260b7c16a8307021a13ec27a80230236098c0888127005601dc115806d041603347be863081b7036c01a800300ae0794529410385f200640464009806a002206dc10f0c92036c0814119945228b43328a30822b384c7978f11097e356a087c10f022a0db4001800f03d200d45348a670c9e294a01ac035000504560018035000e043c001864900120c0c1bb826508360074008800f0842105436480cf04fa051c10585d4821f000c32481030422043601580770c81040e17081ee81ff001c75340f989ea083c2a184991ebd038e0b58e5c8193015c059c5fb053102c60238110810b001c2b2856f0c3501ce24880b280ab0aa415a81ee8013002406486690cba2caa01dc65d1481002e5348a530cba1bda004c0c915fe193c57e40078006003c01d800b000e008c00185a70012345a01dc55b0015002600380030046002468c813f0a76043201ac55b001d00560cd81ec801b0d140f94009801619240018007004600340078009002a2a9401d83ef0ffa00d201dc031000e008c0058aa50b660c6c32486c9083604d422f83c720de151c2b4836f12360d4200ac009001a00c400586490b6a0c6c79a8015007600ac06d85f901a100ee195843103b213ec0d240158b6a0024001800f001a00c40d9861700760cac27d8fa301c628844158763068a0d2c00a80290382063401a403b83660024001800f00161924015838905620a8c0cd8035800e008c0058003004b07a43d24009801a00c40058649000e044401285b5006a0d341a48a2109f60cac3e58dcd065e002401584cd011a0a8c0cd9066806b002c324803501a2106c36485a908be0cbc004843502061dac04681cf20cd00d600586490682036c54e802a804b000c00680070016192401a82730d12009414687c900ae00ec1a081410d1e266a01dc00b0536015416c4025806a002c324802504c60a6c01d805585ca073c10c8548804b000c006868904e6009400780070016192423184670ed6106c26080df022a156407f403b801608440014035801a00940038031001619241a68055053616cc210876d06360364065402580620cac2188c7303b2084c20584fb053e0692006c003001e001c0e9800b0c9207cc011800d150e2a3433586650cb22a3c5488aad152500361c2800b810a002c0cc800d00e6009401d81af0006015c0588b6916da337469e803501f233c41ad8d3106fe047c375880101d234e207cc0eb006a0d1c17d86bf06fa0e0c1bf86d110021b0c030810f02f502c60d785570006015c019879b01aa031c31e86ab06fa0e0c40086c3016203e46fd8e41180e3024075817b05de0184087c5950e8d03e60d782071c7a1dd46fb40b186b63a6201dc07300060214058402580e6000c04280b11ffe345c0d785570006015c063863d1dc900360058085000e00340128f1300060214005800d016200961958431100e038c87383fb0aee31cc01d8007004a069c0e9821702ad00360398003010a0034058cd43018e3c0a006c43118e60cac018800307f20ecc00680c71d4901ce04280071d55002e04280071d5604640018007010a063405880730016043c19584ed035e07a43cd86ab1002048407c850d1b91048600180eb00cd0466005843118e6001c0018085031a02c4039810f0062350c13b800c8017001c0018085035606340588073035e07a400581190242350c6828fa71a7a0d6c2238cf08243001c042818d016201cc0d5800b0232000c07581af03d21e6c355880100cd046604280071a7e3c4c786835b0eea390a039c39f035e06d475081591ce1002e04280070e7a000c0c68007073e02140d781e9001601cc6a18e7b149e00cc3cd80d50312059a005c1af00060d6c7ff870b19ba36ec6e4800b1bf503e60d78007051a03e47ff85571bf903e60d785571d4102c60018007035e07a4180837f0b36))) (q (q (ReplayFast.packedGroup 6 0x3822002c003000200146738009000a001c0008f711aa50016000800905260df41bf8383007e002c09891070d5620043618003000a00040748e04800b0fac075800500b2091c855400580020a4c88386ab0d862004098803f0bba0fac43c80eb218e010402c805f000a02542c980610506077c3788c210df9002e0038001174500267578001800e00243248001047a000c02b800f03e606cc2ad87b10c3e165c0058af314823ccc26c400b8002192412f4001800e002c00881fb000600740128001046a0e141114001804a000400881fb0016000c00e803300fa1ab47b486dd00120cdc1a68349001a0c042f28491017610a44468459006a0e140158ff1137227041af8fb9058900d6102806d04610096001801d004a0efc0074025800e000400881fb00060074019807d0d5e1d9400485e50aaa144c2548ea6803b00040048011069a003400e8003001e0e142ac89c8803b001c0008009001600441a6800d049e353c1c28491138d0006003800b000200940048649003a186c2d08035168e05d201ac035025a009466b4035800e346c012c00700121924005801d0c3616840008131022e04a46ec8b471c4900760d980088023001c00580090c9200442d183188023001c0018031000200440dd81dd21e600343248009001602140d9815d05e60a6c02182f90e6e007401280e705c6019c13886a30dde003c1c28044804b22dc012834f0196059479a4025800e020c0a3843d02e100760dd90f30392072c6778305010604741a74011801600240538b5c801b001c00580a70c92002404287e700020cfc1a18031001a0c8487981bb01ee0232006c007006200241a1833f0016029c32480850fce000418982dd064206ea005c00900160cfc0008215001a0a2487980a0801b002c324814100d201540008009067e08543018515159e003415d81a9012e1a3c7d7400d82a20c52005c00b0002085400486490062004400e800d0b663294364876d035217f47d781db01b20232006c00d0535007600883c70e0e0002008c001042a002c00680090c2a19240ea85f30535003601880090c9216d44068239008601cc56e85fd03a9002e00082150c92070c27a8f5f006244842fe831480030024001800100160044006834d031a015c4d0899b0cb62642006c00b006a028c0064011806a002c00684f50a86002425d812a801b002400081e7000606340f4803d001a0d341c28990801b00240008003031a079c0f4803d00461e92005c00103ce000c0048649001604440c681e901020034012400b800e00d400081e7001619240048ec9011607f40de81f90b6a00c4001818d00ae0044006834d028e0f7483182c3070a05fc4fb4011932a266c338866b13220abc4ce400b8022000401880350012192401d81c30206007402d805d0092234c151800b069a00da024c00709ea151430a81c3009216d401881bd0872031423d8401093242c4095818d00f1020e003833904d2051a01dc001000600240c681e9007600f61a280808023079c00380090c9200443f38031014e03742e8861b0b4600f4000818d007500f60048649068a0db415f80cc807717541a680230053020c04e85388023000401880350006002432481c309ea1514081801d0022016c02e800f005212ec3e640298e2e002e2da82bd03ea0db42ea4001806a000c00486490226000418b83370076070c00580290206003c00e8011010e063408480788053001c01a8009000200ec0e180b307c213d41e48615224200c430185810016146c08986491d92150407284a104d600a401e400b8016000a059c03500760004004851b0c2a0cdc1a48031000602cc05e800b831a002a05ec0070386044c004864902063b242a081bd018a082c83684a08167001c089801d0022021c084883e80770444000c03b0046001c01d8113006a002432481c31ebe13d430a912109460a740718131016600040818545003a021c24c810b02e9000600480030c923b2400080b580ae0c7a059c0350147002430a803101f200da04ec24b04b9020e5168a25048a289a01dc003001e063402b80bc806f3d7c25d826e806b00dc001400b801e07a401a800b001100de00380370c920024882818d001e00d40f48a5d010612445294037801202cc28d818d006e003c0f480a3006a027453482e100760f72059c009031a00dc05182a501660b6c17082e7001e07a426a803503b602d41a685d512ae061485340b5800e07a40828385092228cc5238a3d147228fc513853503463a1a059c18d01460a9426a81ec8143192405040a7800e002432485de81470024324876d01390286189844f0119027601b818d001e00d40f48a6514d219545294037831a0024324880d0ba208e4198803709e60994884801d0022003c03c8105163e00d40f4872f0402290203cc00706920d342ea82910415009601180248033028c37f40098032002416e864900e607ba004c003001e002424880f0808b01e40464043860609940864009800e000c02180190c92003c1c280d108361b242108415001201142e2827d08d2160c79a8353028e02942ad8ae112e2437c57240798442008c1264043800e010c324814900d6097c4e389cd0cca272203bc19b0562058a021c0070086002400c8649008a0342039c2b10546066a022c2e50b8a066c2b382b10c850066001801901b6) (ReplayFast.packedGroup 6 0x41047b881310d5e1aac73f8e0302861bbc40080e700ca012c0118255049a15441108f23011a053c00880710f423a82008c001000a003c02b80111a7e35746a48039063e014c07483d309ae1a8c34d86ef0e4e0934009ca7b07720884229401180ae07ac75a4009833a001600080091a460014004825f002e0044001803300424344355880101d20004001803321a21ab436e86ab10021a9c7a0828f008e00c46118f2500260854760815101f900860038001000600cc00880091e163cac78e807b025e3cb200bc009002e006e0008d22802f00047578001002e04c43608e66802f0004003829300063c2c2c28e888027001c0008f1d091a0f041f284650906392a008c0010012000c0088d43028a3532008c00100120a4c001879b018e1aac38f8f6f1e0500260028003014a0dec007800901e6170c3428013048a005c00882d7003606245608037156d006e4b3803712c5005e0028003001e004c125824906f600242e1868501e60dfc82380a5002e006c0c38181004a008449d802f03c1008616b803700410096045894c8043022c4a2401b802e001407982a3014a006c4bb82d7006e25aa00bc2a3000a02940c4817d00360b5c0458a1d006e2832009c005001203cc0098017031205f4012401792ea0604045894a80270dec00485c30d0a00140798003001e0294008803d05ae06244b6803712f9002600380050006003c1bd90470062002400b821900421a0c0e780730336063402e82b70392115c01384690052004c11f8421005606240c18aa30df6275a015c02b12ea061c4a0402b800e02dc0a4834d12c1004e55f81870312004a014c19906fa0dfc1c180a5049209140158187031200d4014803b016e2572014c24503320df41bf8383014a17d401f8281005202dc4b1403f80021bc43c885510c5d00d64db80b712d100ae0008ac314ea2af42fa852b05ea2ada010c005002e08640048003001e0dfc0528675006a00ac01f8249048a00845608a75006e17d455b4021800a02940c4802114f2257401b80c114e100fe00280a500560dfc01e8189004200fc11f8ac712ca00dc0608ab8807f02945578961006e030453e40218202044c010403d96222afc01b823f15a617d4551402b805617d401d803d030e2afc11f8aa2807b26cc11f89a88077092412289a3030e29d2015c02b048a00a401b8ac1030e26d2015c02b006e2b4c0c389bc806f00042c48199031900d61bd80170432411c0188076805727a40c38b1080532adc0c389ae802f0024001800f06f6411c00b868300220ddc00d808b030e06040148005006200ac04480b703a2418a017c225004100a60458989049625fa010c021000500460028003001e0dfc1bd801080430d34017401780120014001800f06fe0dec0108011802e061c0c081890baa02ac080802f069a00a41238010805f001c0a482791d3e12340a581431dcd0086001800f06f600bc010817d0842034a017c08b0006003c210802b8312060401740098006003c004821906f61a041bb8685208e0014018838306fe006c0c3818103120224045802b005f252c1258942805700040529063083e07440e280b7130a26044c584490509006e00d80218042092c012c08b1435008604589f880370014018837b02fa05e4069906300ba074405b89950496275a004c37b0d02000c007800906f201cc0558181002f005c12582451469005e55f824114a50026001800f06f6411c002803102c6002411f82470492004455f80870336061c0c481c9002726cc05b896480130024018837b208e058c0a780030d0a16fc34080050026066c0c6805d056e07240238457005e07342f1809f0c6611f42c08391000e00140c68457001e0dfc1838f3509da006c00b8cef02ae3a84035816d1351005e002818d008e00bc049845703ba0dec0d681d306a6044c00b803300fa06c435580530e3e3ad47b78ea4802f001c00b86d1004203ec69d8d4f05a21dca010ccf9097233ca00bc71f002e35247b78d38802f1cac40080e91b363ed2009c00906f61a142df8681208e0014018801315ea18cc0708581032e02ba009c00906f61a142df8681208e001401880131046105403183070a8a4022009c37b0006003c01480090062411c0b1801302be0442009c03106f6411c0b180050136000c007808700521a141c38021002e001c1bd88230cf2004a010c005016200ba004c03106f6411c0b18003001e1a140e7849f004a002415b85f709aa07a486e8011004200a2012c37b0d0a16fc3409047000a00c457a863308fa160424e830680430014088804700410026004837b208e00c415e81630006003c34281cf010e127c2df8681000a009c22b81e9002200a40888091104643a42e084cd0b01004611f8249146d00261bd84150d0900160048d17000e000c02b8009035e0dfc05c80050066004486886ab100202b2008c0070066015c7738efb00a6031c0978f0703621dec784400980060014007837f001200440758cd680230044007803902d21a7438e801d1ee20cec1d78cdb19aa128c005401d800e346a008c0070022062c6a78f7119c9004607580ef19c900260018057001e0c7400880091ee200647014011800e000c007837f000a1a4c006c007001e410401c814321f6412407586ab09462004074864d1b96002e307899e8013001c18e8099009a)) (q (ReplayFast.packedGroup 5 0x1b8456a80291eca0f9413f82e919ba33c40a780e71a0a001c10e401580120f3c029848d0016015c01c8237002a03a200bc00900ae00040078017091a002c2a88d411a9600e41e780e9063e005634d84d70e4e29ea005c00d00ae0044009803514a60b740c68073001607da006c0011a32003425180b4801300040088013001e002425180191a7234f40b080151a81006600484a300ae000400c831f1a8d006625180570022004c00a8017063e01fa00ac4f501e90026000800d00120072006c0011a2d002600480011ee2335a004c01500ae00040088013001e00240e184f504b63d7c86e8139034207ec023800d1a7a351c02a803900a603a40cf86a307ca1bbc3ec8025005a08842a2400d89ea096c03a8635065a007c02d81d701161a3c02c80ca8013005c004800c802b16dc15482b90b660052006c0011a7a355c0068d46802f000401d8021007a003601c812e8013000468b801100fe000401c812f1a41000600080110026003c00b91070d561c7c29f84a3100202fc00481fb0406211474d4009801e000400b91070d56200402b892f00a2012c0b490410e3e2a1435686dd0d5e1c3c3778009004a15441108131011a053c0218449001a0104022828706ba023a006c01700020044009800f001204c488386ad0dba1aac4008057125e012c35786ef004a0884046814f008612342a8816901ce02fc820871f150a0f9429f84a3001a0064779832d1d3d006623781391d01005e00b8057000200cc0088013001e04bc03d816f063e07ec10184a3108a009a000c0ff0066434c35588010002006409880110026015c05f80fd00ce13d409b80f50c6a0cb40738e3d00b6150c0458125015204ec104401981d23bf2000d0d30d5a3da436e86ab10021abc37781310066003c24680c32036012401880430b1a03b40a7815b00ae02fc0328bfb17fe012c027808d0e721e1411083f1004a1584101800080270064009802b0066434c355880101d200ba00cc0110036008c02b80d700f6006401b4005800a0352003c007029900c600283f6805b00c4016405d800a1d2a02dc0070fa10166018906280ab001c221404d800a07c2024c0051f5101160028322808700140c74041800a0c9a01fc00515cd000600085f0807b001c6a8403b800e34ea01bc001000e3cb201ac00515d500be0008f028057001c0008f0a805300140c84027800e3bda012c0050499008e0008eb68043001c6a24017800e3ac2009c0011a850046008824f1a7e352402b831f004600040028d3f00723574029805701d204bc351869b1ab61bbc3938255049a135c0094011800e001402b800f006601bc77f8f19220e) (ReplayFast.packedGroup 3 0x3000a000468b4005800e003a000c00f000200141068000800f0014000c011001e000402b8009001a005c27a8f5f03f6001c01d802100720f3c07486a30d361bbc3938025206229ea003c0110026003400b90dd0c1e17947af81fb038610940048001091a002c69c8d3300723dc40998451009a017466f912907ca09fc07384af019a001c683400b80220024234800d002e13d486e848d0016006402983cf002a0eda00cc4c109ae150c083803e802b00040088013001a005c86e860f002a34c40998053001212342f28f5f03f6003c394872d0e62393438686dd0d4a116402080450c8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25887 : (runProg 6 (evenMask 217) (s25887,get4 s25887 0) p25887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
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
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h38 h52 h70 h72 h80 h85 h100 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u103 := (R u104 (R u100 (R u72 Z2044 72) 100) 104)
  have u102 := (R u104 (R u100 (R u72 Z2050 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2055 72) 100) 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4226 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z5214,Z1108,Z1108⟩,⟨(R Z2168 u98 98),(R (R Z6536 u98 98) u99 99),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3192,(R Z7259 u99 99),Z3192,Z3192⟩⟩,⟨⟨(R Z322 u8 8),Z4468,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1328,(R Z5447 u112 112),Z1328,Z1328⟩,⟨(R (R Z2429 u103 103) u112 112),(R Z6801 u68 68),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨(R (R Z3314 u112 112) u120 120),(R Z7537 u99 99),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z647,(R Z4672 u112 112),Z647,Z647⟩,⟨Z1500,Z5750,Z1500,Z1500⟩,⟨Z2758,(R Z6947 u70 70),Z2758,Z2758⟩,⟨Z3575,(R (R Z7739 u98 98) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u16 Z787 16),Z5060,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1622 16),Z6104,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2945 121),Z7094,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4296,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z5304,Z1148,Z1148⟩,⟨(R u108 (R u100 Z2269 100) 108),(R Z6599 u99 99),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,⟨Z3208,(R (R (R Z7322 u21 21) u85 85) u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),(R Z5488 u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2537,(R (R Z6829 u68 68) u98 98),Z2537,Z2537⟩,⟨Z3355,(R (R Z7585 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z678,Z4708,Z678,Z678⟩,⟨Z1521,(R Z5857 u120 120),Z1521,Z1521⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R Z6969 u21 21) u70 70) u85 85),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3637,(R Z7789 u99 99),Z3637,Z3637⟩⟩,⟨⟨Z898,Z5087,Z898,Z898⟩,⟨Z1659,Z6214,Z1659,Z1659⟩,⟨(R u121 Z2978 121),(R (R Z7128 u98 98) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4348,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1206,(R Z5369 u120 120),Z1206,Z1206⟩,⟨(R u101 Z2322 101),(R (R (R Z6722 u68 68) u70 70) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3259,(R Z7357 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z497,(R Z4594 u112 112),Z497,Z497⟩,⟨(R u27 Z1395 27),(R Z5569 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2594,(R Z6873 u68 68),Z2594,Z2594⟩,⟨Z3413,(R (R Z7626 u21 21) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z707,(R Z4917 u120 120),Z707,Z707⟩,⟨Z1540,(R (R (R Z5979 u21 21) u68 68) u85 85),Z1540,Z1540⟩,⟨Z2850,(R (R Z6999 u70 70) u98 98),Z2850,Z2850⟩,Z3715⟩,⟨⟨Z934,Z5127,Z934,Z934⟩,⟨(R (R u37 Z1888 37) u38 38),Z6377,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u108 Z3094 108),Z7185,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z4110⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4420,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1235 72),(R Z5408 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R Z6754 u68 68) u98 98),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3276,(R (R Z7495 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z550 91),(R Z4634 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R Z5721 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2656 52),(R Z6911 u70 70),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3495,Z7680,Z3495,Z3495⟩⟩,⟨⟨Z763,(R Z4962 u120 120),Z763,Z763⟩,⟨(R u27 Z1566 27),(R Z6046 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2924 57),(R (R Z7040 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3811⟩,⟨⟨(R u52 Z999 52),Z5180,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u121 Z2096 121),(R (R Z6439 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3150 121),(R (R Z7226 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩,(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4252,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1112,(R Z5231 u120 120),Z1112,Z1112⟩,⟨(R Z2193 u44 44),(R Z6551 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3196,Z7280,Z3196,Z3196⟩⟩,⟨⟨(R u72 Z332 72),(R Z4486 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1344,Z5458,Z1344,Z1344⟩,⟨(R Z2434 u103 103),(R (R (R Z6807 u21 21) u68 68) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3321,Z7556,Z3321,Z3321⟩⟩,⟨⟨Z665,(R Z4680 u120 120),Z665,Z665⟩,⟨Z1504,(R (R Z5839 u112 112) u120 120),Z1504,Z1504⟩,⟨Z2771,(R Z6953 u70 70),Z2771,Z2771⟩,⟨Z3591,(R Z7757 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z796 16),(R Z5069 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1634,(R Z6132 u98 98),Z1634,Z1634⟩,⟨(R u57 Z2950 57),(R (R (R Z7098 u21 21) u85 85) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,(R Z5320 u112 112),Z1181,Z1181⟩,⟨(R u37 Z2284 37),Z6668,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3219,(R (R Z7329 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z472,Z4530,Z472,Z472⟩,⟨(R u91 Z1382 91),(R Z5493 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u52 Z2553 52),(R (R Z6842 u68 68) u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3373,(R (R (R Z7592 u21 21) u85 85) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z682 16),(R Z4716 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1527,(R Z5870 u120 120),Z1527,Z1527⟩,⟨Z2810,(R Z6976 u70 70),Z2810,Z2810⟩,⟨Z3644,Z7840,Z3644,Z3644⟩⟩,⟨⟨Z914,(R Z5098 u120 120),Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6237,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2982 121),(R Z7140 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4062⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z4358,(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨Z1216,(R Z5383 u112 112),Z1216,Z1216⟩,⟨Z2341,(R (R Z6729 u68 68) u70 70),Z2341,Z2341⟩,⟨Z3264,(R Z7367 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z506,Z4604,Z506,Z506⟩,⟨(R u27 Z1399 27),(R Z5591 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u52 Z2601 52),(R Z6882 u68 68),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3433,Z7640,Z3433,Z3433⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4930 u112 112),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1544,(R Z6005 u68 68),Z1544,Z1544⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7006 u70 70) u99 99),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3724⟩,⟨⟨(R u91 Z964 91),(R Z5144 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),Z6397,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3106 57),(R Z7205 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4118⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4436,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u72 Z1244 72),(R Z5414 u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2382,(R Z6761 u68 68),Z2382,Z2382⟩,⟨Z3280,(R Z7502 u98 98),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z570 16),Z4644,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1447,(R Z5733 u112 112),Z1447,Z1447⟩,⟨(R u52 Z2665 52),(R Z6918 u70 70),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3546,(R Z7694 u98 98),Z3546,Z3546⟩⟩,⟨⟨Z770,Z4978,Z770,Z770⟩,⟨(R u91 Z1584 91),(R (R Z6061 u70 70) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2932 121),(R Z7044 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3823⟩,⟨⟨(R u52 Z1008 52),(R Z5187 u120 120),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2134,(R (R Z6447 u21 21) u85 85),Z2134,Z2134⟩,⟨Z3172,Z7233,Z3172,Z3172⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4270,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,Z5259,Z1134,Z1134⟩,⟨(R u108 (R u100 Z2251 100) 108),(R Z6562 u98 98),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,⟨Z3200,Z7286,Z3200,Z3200⟩⟩,⟨⟨(R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80),Z4496,(R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80),(R (R u72 (R (R Z400 u68 68) u70 70) 72) u80 80)⟩,⟨Z1351,Z5462,Z1351,Z1351⟩,⟨(R u16 Z2451 16),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3331,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3331,Z3331⟩⟩,⟨⟨Z670,Z4688,Z670,Z670⟩,⟨Z1508,(R (R Z5847 u112 112) u120 120),Z1508,Z1508⟩,⟨(R Z2778 u38 38),(R Z6958 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3604,(R Z7766 u98 98),Z3604,Z3604⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5077,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1647,Z6158,Z1647,Z1647⟩,⟨(R u57 Z2954 57),(R (R Z7105 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4320,Z35,Z35⟩,⟨Z1194,Z5325,Z1194,Z1194⟩,⟨(R u101 Z2304 101),(R (R Z6713 u68 68) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3239,Z7337,Z3239,Z3239⟩⟩,⟨⟨Z481,(R Z4540 u120 120),Z481,Z481⟩,⟨(R u91 Z1387 91),(R Z5504 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2560,(R (R Z6847 u68 68) u98 98),Z2560,Z2560⟩,⟨Z3380,(R (R (R Z7599 u21 21) u85 85) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z686 16),Z4724,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1531,(R (R Z5956 u68 68) u70 70),Z1531,Z1531⟩,⟨Z2817,(R (R Z6982 u70 70) u98 98),Z2817,Z2817⟩,Z3651⟩,⟨⟨Z924,Z5104,Z924,Z924⟩,⟨(R Z1737 u38 38),Z6269,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7164,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4090⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1225 u8 8),(R Z5398 u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2350 u38 38),(R (R Z6739 u68 68) u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3268,Z7386,Z3268,Z3268⟩⟩,⟨⟨Z510,Z4612,Z510,Z510⟩,⟨(R u27 Z1403 27),Z5607,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2642 u116 116),(R Z6900 u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3445,(R Z7650 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u16 Z725 16),Z4941,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1548,(R Z6022 u68 68),Z1548,Z1548⟩,⟨(R u52 Z2866 52),(R Z7025 u70 70),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3750⟩,⟨⟨(R u91 Z973 91),Z5159,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),(R (R Z6405 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z3132 121),Z7212,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4448,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5418,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2395,(R (R Z6770 u68 68) u99 99),Z2395,Z2395⟩,⟨Z3284,(R Z7512 u98 98),Z3284,Z3284⟩⟩,⟨⟨(R u108 Z595 108),(R Z4656 u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,(R Z5737 u112 112),Z1470,Z1470⟩,⟨(R u37 Z2712 37),(R (R Z6922 u70 70) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3563,(R Z7702 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R Z774 u80 80),(R Z5008 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1591 91),(R Z6082 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2936 121),Z7057,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3833⟩,⟨⟨(R Z1037 u116 116),Z5191,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2141 u44 44),Z6472,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z3180,(R Z7239 u99 99),Z3180,Z3180⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4288 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1144 u70 70) u85 85),Z5266,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u108 Z2259 108),(R Z6590 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3204,Z7309,Z3204,Z3204⟩⟩,⟨⟨(R u1 Z417 1),Z4504,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1355,Z5479,Z1355,Z1355⟩,⟨(R u121 Z2516 121),(R (R Z6819 u68 68) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3341,(R (R (R Z7578 u21 21) u85 85) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z674 16),(R Z4696 u120 120),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1512,(R Z5851 u112 112),Z1512,Z1512⟩,⟨Z2788,(R (R (R (R Z6962 u21 21) u70 70) u85 85) u99 99),Z2788,Z2788⟩,⟨Z3620,(R Z7784 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z883,Z5083,Z883,Z883⟩,⟨(R Z1655 u80 80),Z6185,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2974 121),(R Z7119 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u85 85),Z5341,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2313 101),(R (R (R (R Z6718 u21 21) u68 68) u70 70) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3247,Z7347,Z3247,Z3247⟩⟩,⟨⟨Z488,Z4548,Z488,Z488⟩,⟨(R u91 Z1391 91),(R Z5517 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6854 u68 68) u99 99),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3386,(R (R Z7620 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z690,Z4904,Z690,Z690⟩,⟨Z1536,(R Z5974 u68 68),Z1536,Z1536⟩,⟨Z2829,(R (R (R Z6992 u70 70) u98 98) u99 99),Z2829,Z2829⟩,Z3707⟩,⟨⟨Z930,Z5116,Z930,Z930⟩,⟨(R Z1789 u36 36),Z6286,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7177,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4404,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1229,(R Z5402 u112 112),Z1229,Z1229⟩,⟨(R Z2355 u38 38),(R Z6746 u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3272,(R (R Z7489 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨(R u27 Z531 27),(R Z4624 u112 112),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R Z5659 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u52 Z2649 52),(R Z6905 u70 70),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3470,(R Z7657 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z733 16),Z4949,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1558 27),(R Z6028 u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2874,(R Z7030 u70 70),Z2874,Z2874⟩,Z3761⟩,⟨⟨(R u91 Z982 91),(R Z5175 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),(R (R Z6425 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3142 121),(R (R Z7221 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4458,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5428,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2408,(R Z6778 u68 68),Z2408,Z2408⟩,⟨Z3297,(R Z7528 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z639,(R Z4664 u112 112),Z639,Z639⟩,⟨(R Z1495 u85 85),Z5744,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2734 101),(R Z6929 u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3569,Z7724,Z3569,Z3569⟩⟩,⟨⟨(R u16 Z780 16),(R Z5047 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1598 91),(R Z6096 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2941 121),Z7084,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3854⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R Z5201 u112 112),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u108 Z2155 108),Z6510,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3184,(R Z7251 u98 98),Z3184,Z3184⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4228 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1109,(R Z5215 u112 112),Z1109,Z1109⟩,⟨Z2170,(R Z6545 u98 98),Z2170,Z2170⟩,⟨Z3193,(R Z7262 u99 99),Z3193,Z3193⟩⟩,⟨⟨(R Z323 u8 8),Z4470,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,Z5448,Z1329,Z1329⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z6803 u68 68),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨(R (R Z3315 u112 112) u120 120),(R Z7538 u99 99),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩,⟨⟨Z648,Z4674,Z648,Z648⟩,⟨Z1501,Z5751,Z1501,Z1501⟩,⟨Z2764,(R Z6948 u70 70),Z2764,Z2764⟩,⟨Z3578,(R (R Z7740 u98 98) u99 99),Z3578,Z3578⟩⟩,⟨⟨(R u16 Z789 16),Z5062,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1623 16),Z6114,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2946,(R (R Z7095 u21 21) u85 85),Z2946,Z2946⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4298 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z5307 u120 120),Z1158,Z1158⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z6600 u99 99),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3209,(R (R (R Z7323 u21 21) u85 85) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z455,Z4524,Z455,Z455⟩,⟨(R u91 Z1379 91),(R (R Z5490 u112 112) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2541,(R Z6833 u68 68),Z2541,Z2541⟩,⟨Z3357,(R (R Z7587 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z679,(R Z4710 u120 120),Z679,Z679⟩,⟨Z1524,(R Z5863 u120 120),Z1524,Z1524⟩,⟨(R Z2804 u102 102),(R (R (R Z6970 u21 21) u70 70) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3639,(R Z7794 u99 99),Z3639,Z3639⟩⟩,⟨⟨Z901,Z5088,Z901,Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6222,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2979 121),(R Z7132 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1208,Z5370,Z1208,Z1208⟩,⟨Z2325,(R (R Z6725 u68 68) u70 70),Z2325,Z2325⟩,⟨Z3260,(R Z7359 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z499,(R Z4596 u112 112),Z499,Z499⟩,⟨(R u27 Z1396 27),(R Z5571 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2595 52),(R Z6875 u68 68),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3415,(R (R Z7630 u21 21) u85 85),Z3415,Z3415⟩⟩,⟨⟨Z716,Z4921,Z716,Z716⟩,⟨Z1541,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1541,Z1541⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7000 u70 70) u98 98),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3716⟩,⟨⟨Z935,(R Z5134 u120 120),Z935,Z935⟩,⟨(R u101 Z1898 101),Z6381,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u108 Z3097 108),Z7187,(R u108 Z3097 108),(R u108 Z3097 108)⟩,Z4112⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4424,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1238,Z5409,Z1238,Z1238⟩,⟨(R (R Z2379 u102 102) u112 112),(R (R Z6755 u68 68) u99 99),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3277,(R (R Z7496 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z557 91),(R Z4636 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R Z5725 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2658 52),(R Z6912 u70 70),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3508,Z7685,Z3508,Z3508⟩⟩,⟨⟨Z764,Z4966,Z764,Z764⟩,⟨(R u27 Z1570 27),(R Z6048 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2929 57),Z7041,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3813⟩,⟨⟨Z1001,Z5181,Z1001,Z1001⟩,⟨Z2112,(R (R Z6440 u21 21) u85 85),Z2112,Z2112⟩,⟨Z3155,(R Z7228 u98 98),Z3155,Z3155⟩,(R Z4164 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4256,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5236,Z1114,Z1114⟩,⟨(R u108 Z2197 108),(R Z6552 u98 98),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3197,Z7281,Z3197,Z3197⟩⟩,⟨⟨(R u72 Z334 72),(R Z4488 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1345,Z5459,Z1345,Z1345⟩,⟨Z2438,(R (R (R (R Z6808 u21 21) u68 68) u85 85) u98 98),Z2438,Z2438⟩,⟨Z3322,Z7565,Z3322,Z3322⟩⟩,⟨⟨Z666,Z4682,Z666,Z666⟩,⟨Z1505,(R Z5841 u112 112),Z1505,Z1505⟩,⟨(R Z2774 u38 38),(R Z6954 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,(R Z7758 u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5071,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1641,(R Z6134 u99 99),Z1641,Z1641⟩,⟨(R u57 Z2951 57),(R (R Z7101 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1183,Z5321,Z1183,Z1183⟩,⟨(R u37 Z2285 37),Z6678,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3233,(R (R Z7330 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z475,Z4532,Z475,Z475⟩,⟨(R u91 Z1383 91),Z5496,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u52 Z2554 52),(R (R Z6843 u68 68) u98 98),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3375,(R (R (R Z7594 u21 21) u85 85) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z683 16),(R Z4718 u120 120),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1528,(R Z5871 u120 120),Z1528,Z1528⟩,⟨Z2811,(R Z6977 u70 70),Z2811,Z2811⟩,⟨Z3645,Z7841,Z3645,Z3645⟩⟩,⟨⟨Z918,Z5099,Z918,Z918⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6241 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7142 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4072⟩⟩,⟨⟨⟨Z88,Z4360,Z88,Z88⟩,⟨Z1219,Z5388,Z1219,Z1219⟩,⟨Z2342,(R (R Z6730 u68 68) u70 70),Z2342,Z2342⟩,⟨Z3265,(R Z7369 u99 99),Z3265,Z3265⟩⟩,⟨⟨Z507,(R Z4606 u120 120),Z507,Z507⟩,⟨(R u27 Z1400 27),Z5595,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2604 52),(R Z6883 u68 68),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3439,(R (R Z7643 u98 98) u99 99),Z3439,Z3439⟩⟩,⟨⟨(R Z722 u70 70),(R Z4933 u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1545,(R Z6006 u68 68),Z1545,Z1545⟩,⟨(R u52 Z2860 52),(R (R Z7007 u70 70) u99 99),(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3743⟩,⟨⟨(R u91 Z967 91),Z5145,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z6400,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z3112 57),(R Z7206 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4120⟩⟩,⟨⟨⟨Z194,(R Z4442 u112 112),Z194,Z194⟩,⟨(R Z1249 u120 120),Z5415,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2388,(R Z6763 u68 68),Z2388,Z2388⟩,⟨Z3281,(R Z7503 u99 99),Z3281,Z3281⟩⟩,⟨⟨(R u16 Z576 16),Z4648,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1451,(R (R Z5734 u112 112) u120 120),Z1451,Z1451⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R (R Z6919 u21 21) u70 70) u85 85),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3547,(R Z7695 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R Z771 u80 80),(R Z4984 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1585 91),(R (R Z6062 u70 70) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2933 121),Z7048,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3824⟩,⟨⟨Z1010,(R Z5188 u120 120),Z1010,Z1010⟩,⟨Z2135,(R Z6454 u98 98),Z2135,Z2135⟩,⟨Z3173,Z7235,Z3173,Z3173⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4272,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,(R Z5261 u112 112),Z1136,Z1136⟩,⟨(R u108 Z2252 108),(R Z6564 u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3201,Z7290,Z3201,Z3201⟩⟩,⟨⟨Z406,(R Z4498 u120 120),Z406,Z406⟩,⟨Z1352,Z5463,Z1352,Z1352⟩,⟨(R (R Z2456 u40 40) u44 44),(R (R (R Z6815 u21 21) u68 68) u85 85),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3333,(R (R Z7572 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z671,Z4690,Z671,Z671⟩,⟨Z1509,(R (R Z5848 u112 112) u120 120),Z1509,Z1509⟩,⟨(R Z2779 u38 38),(R (R (R Z6959 u21 21) u70 70) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,(R Z7767 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z859 65),Z5079,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1650,Z6162,Z1650,Z1650⟩,⟨(R u57 Z2955 57),(R (R Z7106 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4324,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u85 85),Z5329,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2307 101),(R (R Z6714 u68 68) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3240,Z7340,Z3240,Z3240⟩⟩,⟨⟨Z484,Z4542,Z484,Z484⟩,⟨(R u91 Z1388 91),(R Z5505 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2574,(R (R Z6850 u68 68) u99 99),Z2574,Z2574⟩,⟨Z3382,(R (R (R Z7600 u21 21) u85 85) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z687 16),Z4726,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1533,(R Z5958 u68 68),Z1533,Z1533⟩,⟨Z2821,(R (R Z6983 u70 70) u99 99),Z2821,Z2821⟩,Z3661⟩,⟨⟨Z926,(R Z5111 u120 120),Z926,Z926⟩,⟨(R Z1786 u36 36),Z6270,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7171,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4380,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1226 u8 8),(R (R Z5399 u112 112) u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2351 u38 38),(R Z6742 u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3269,Z7389,Z3269,Z3269⟩⟩,⟨⟨Z511,Z4614,Z511,Z511⟩,⟨(R u27 Z1404 27),(R (R Z5634 u112 112) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6901 u70 70),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3446,(R Z7651 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z726 16),(R Z4945 u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1549,(R Z6025 u68 68),Z1549,Z1549⟩,⟨Z2868,(R Z7026 u70 70),Z2868,Z2868⟩,Z3754⟩,⟨⟨(R u91 Z977 91),(R Z5165 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R (R (R Z6410 u21 21) u85 85) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z3136 121),(R (R Z7215 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4130⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4452,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5420,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2398,(R Z6773 u68 68),Z2398,Z2398⟩,⟨Z3290,Z7516,Z3290,Z3290⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4658 u112 112) u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1473 u21 21),(R Z5739 u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2714 37),(R (R Z6923 u70 70) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3564,(R Z7703 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R Z775 u80 80),(R Z5036 u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1592 91),(R Z6090 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2938 121),(R Z7058 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3835⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z5192,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u108 Z2144 108),Z6484,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3181,Z7242,Z3181,Z3181⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4290,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z5294 u112 112) u120 120),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 (R u100 Z2263 100) 108),(R Z6594 u99 99),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,⟨Z3205,Z7317,Z3205,Z3205⟩⟩,⟨⟨(R u65 Z434 65),Z4512,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5481 u112 112),Z1356,Z1356⟩,⟨(R u121 Z2519 121),(R (R Z6820 u68 68) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3351,(R (R (R Z7579 u21 21) u85 85) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z675 16),Z4698,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1513,(R Z5852 u112 112),Z1513,Z1513⟩,⟨Z2797,(R (R (R Z6965 u21 21) u70 70) u85 85),Z2797,Z2797⟩,⟨Z3632,(R Z7785 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z885,(R Z5084 u120 120),Z885,Z885⟩,⟨(R Z1656 u80 80),Z6190,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2975 121),Z7122,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3891⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4342 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R Z5366 u112 112),Z1201,Z1201⟩,⟨(R u101 Z2316 101),(R (R Z6719 u68 68) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3251,Z7350,Z3251,Z3251⟩⟩,⟨⟨Z491,Z4550,Z491,Z491⟩,⟨(R u91 Z1392 91),(R Z5535 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6869 u68 68),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3388,(R (R Z7621 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z691,Z4905,Z691,Z691⟩,⟨Z1537,(R Z5976 u68 68),Z1537,Z1537⟩,⟨Z2830,(R (R Z6995 u70 70) u98 98),Z2830,Z2830⟩,Z3708⟩,⟨⟨Z931,(R Z5120 u112 112),Z931,Z931⟩,⟨(R u37 Z1879 37),(R (R Z6349 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z3052,(R Z7178 u98 98),Z3052,Z3052⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4408 u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u72 Z1230 72),Z5403,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2365,(R Z6747 u68 68),Z2365,Z2365⟩,⟨Z3273,(R (R Z7490 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨(R u27 Z532 27),Z4626,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1424 91),Z5660,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2651 52),(R Z6906 u70 70),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3471,Z7675,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z734 16),Z4950,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1560 27),(R Z6030 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2877 52),(R Z7034 u70 70),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3763⟩,⟨⟨Z985,(R Z5176 u112 112),Z985,Z985⟩,⟨(R u57 Z2067 57),(R (R Z6426 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3143 121),(R (R Z7222 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4148⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4460,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5436 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2420,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2420,Z2420⟩,⟨Z3303,(R Z7530 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z640,(R Z4666 u112 112),Z640,Z640⟩,⟨Z1496,(R Z5747 u120 120),Z1496,Z1496⟩,⟨(R u101 Z2738 101),(R Z6930 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3570,(R (R Z7735 u98 98) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u16 Z781 16),Z5048,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1606,(R Z6098 u70 70),Z1606,Z1606⟩,⟨(R u121 Z2942 121),(R Z7085 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3859⟩,⟨⟨Z1095,Z5203,Z1095,Z1095⟩,⟨(R u108 Z2156 108),(R (R Z6533 u98 98) u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3186,(R Z7252 u98 98),Z3186,Z3186⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4230,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,Z5221,Z1110,Z1110⟩,⟨Z2181,(R Z6546 u98 98),Z2181,Z2181⟩,⟨Z3194,(R Z7264 u99 99),Z3194,Z3194⟩⟩,⟨⟨(R Z324 u8 8),Z4472,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1330,Z5451,Z1330,Z1330⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z6804 u68 68),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7554,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z656,Z4676,Z656,Z656⟩,⟨Z1502,(R Z5796 u112 112),Z1502,Z1502⟩,⟨Z2766,(R (R Z6949 u70 70) u98 98),Z2766,Z2766⟩,⟨Z3579,(R Z7754 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u16 Z790 16),Z5064,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),(R (R Z6117 u21 21) u85 85),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u57 Z2947 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4300 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1170 u21 21),Z5313,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2276,Z6662,Z2276,Z2276⟩,⟨Z3210,(R (R Z7326 u21 21) u85 85),Z3210,Z3210⟩⟩,⟨⟨Z459,(R Z4526 u112 112),Z459,Z459⟩,⟨(R u91 Z1380 91),(R Z5491 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u52 Z2544 52),(R Z6836 u68 68),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3359,(R (R (R (R Z7588 u21 21) u85 85) u98 98) u99 99),Z3359,Z3359⟩⟩,⟨⟨Z680,(R Z4712 u120 120),Z680,Z680⟩,⟨Z1525,(R Z5865 u120 120),Z1525,Z1525⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6972 u70 70) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3641,(R Z7795 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z906,Z5093,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6224,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2980 121),(R Z7134 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4354 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨Z2329,(R (R Z6726 u68 68) u70 70),Z2329,Z2329⟩,⟨Z3262,(R Z7360 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z501,Z4598,Z501,Z501⟩,⟨(R u27 Z1397 27),(R Z5577 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2597 52),(R Z6876 u68 68),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3417,(R (R Z7631 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4924,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1542,(R (R Z5990 u68 68) u98 98),Z1542,Z1542⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7003 u70 70) u99 99),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3718⟩,⟨⟨(R u27 Z941 27),Z5135,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z6382,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z3100 u116 116),(R (R Z7202 u21 21) u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4426,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u72 Z1239 72),(R Z5412 u120 120),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R Z2380 u102 102),(R Z6758 u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3278,(R (R Z7498 u21 21) u85 85),Z3278,Z3278⟩⟩,⟨⟨Z560,Z4638,Z560,Z560⟩,⟨(R u91 Z1429 91),(R Z5728 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2660 52),(R Z6914 u70 70),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3540,(R (R Z7688 u98 98) u99 99),Z3540,Z3540⟩⟩,⟨⟨Z765,(R Z4975 u120 120),Z765,Z765⟩,⟨(R u27 Z1571 27),(R (R (R Z6050 u21 21) u70 70) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2930 121),Z7042,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3816⟩,⟨⟨(R u52 Z1002 52),(R Z5183 u120 120),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z2117,(R (R Z6441 u21 21) u85 85),Z2117,Z2117⟩,⟨Z3158,(R Z7229 u99 99),Z3158,Z3158⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4262,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5240 u112 112),Z1115,Z1115⟩,⟨(R u108 Z2203 108),(R Z6558 u98 98),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3198,Z7282,Z3198,Z3198⟩⟩,⟨⟨(R Z352 u103 103),Z4490,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z5460 u120 120),Z1347,Z1347⟩,⟨(R u16 Z2439 16),(R (R (R (R Z6809 u21 21) u68 68) u85 85) u99 99),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3326,(R (R Z7567 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z668,Z4684,Z668,Z668⟩,⟨Z1506,(R (R Z5843 u112 112) u120 120),Z1506,Z1506⟩,⟨(R Z2776 u38 38),(R Z6956 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3599,(R Z7760 u98 98),Z3599,Z3599⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5073,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1643,(R Z6136 u99 99),Z1643,Z1643⟩,⟨(R u57 Z2952 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1184,(R Z5323 u120 120),Z1184,Z1184⟩,⟨(R u37 Z2290 37),Z6702,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3234,(R (R Z7331 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z478,Z4536,Z478,Z478⟩,⟨(R u91 Z1384 91),Z5497,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u52 Z2555 52),(R (R Z6845 u68 68) u98 98),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3376,(R (R (R Z7595 u21 21) u85 85) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u16 Z684 16),(R Z4720 u120 120),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1529,Z5890,Z1529,Z1529⟩,⟨Z2813,(R Z6979 u70 70),Z2813,Z2813⟩,⟨Z3647,Z7842,Z3647,Z3647⟩⟩,⟨⟨Z920,Z5100,Z920,Z920⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6242 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7143 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4362,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1222 u8 8),(R Z5393 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2345,(R Z6731 u68 68),Z2345,Z2345⟩,⟨Z3266,Z7383,Z3266,Z3266⟩⟩,⟨⟨Z508,(R Z4608 u120 120),Z508,Z508⟩,⟨(R u27 Z1401 27),(R Z5601 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2633,(R (R (R Z6888 u21 21) u70 70) u85 85),Z2633,Z2633⟩,⟨Z3441,(R Z7646 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4934,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨Z1546,(R Z6010 u68 68),Z1546,Z1546⟩,⟨Z2863,(R (R Z7008 u70 70) u99 99),Z2863,Z2863⟩,Z3746⟩,⟨⟨(R u91 Z970 91),Z5146,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6401 u21 21) u85 85),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u57 Z3118 57),Z7209,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4124⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4444 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1254,Z5416,Z1254,Z1254⟩,⟨Z2389,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2389,Z2389⟩,⟨Z3282,Z7506,Z3282,Z3282⟩⟩,⟨⟨(R u16 Z582 16),(R Z4650 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1457,(R Z5735 u112 112),Z1457,Z1457⟩,⟨Z2700,(R Z6920 u70 70),Z2700,Z2700⟩,⟨Z3548,(R Z7696 u98 98),Z3548,Z3548⟩⟩,⟨⟨(R Z772 u80 80),(R Z4987 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z6063 u70 70) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2934 121),Z7050,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3829⟩,⟨⟨Z1016,(R Z5189 u120 120),Z1016,Z1016⟩,⟨(R Z2138 u44 44),(R Z6456 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z3174,Z7236,Z3174,Z3174⟩,(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,(R Z5264 u120 120),Z1139,Z1139⟩,⟨(R u108 (R u100 Z2257 100) 108),(R Z6578 u99 99),(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,⟨Z3202,Z7291,Z3202,Z3202⟩⟩,⟨⟨(R u1 Z408 1),(R Z4500 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,(R Z5474 u112 112),Z1353,Z1353⟩,⟨(R u57 Z2490 57),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,(R (R Z7575 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z672 16),Z4692,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1510,(R (R Z5849 u112 112) u120 120),Z1510,Z1510⟩,⟨Z2784,(R (R (R Z6960 u21 21) u70 70) u85 85),Z2784,Z2784⟩,⟨Z3614,(R Z7768 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z866 65),(R Z5081 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1653 u80 80),Z6170,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2956 57),(R Z7109 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4326,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u85 85),(R Z5333 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z6715 u68 68) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3245,Z7341,Z3245,Z3245⟩⟩,⟨⟨Z485,Z4544,Z485,Z485⟩,⟨(R u91 Z1389 91),Z5507,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2585,(R (R Z6851 u68 68) u99 99),Z2585,Z2585⟩,⟨Z3384,(R (R (R Z7602 u21 21) u85 85) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨Z1534,(R Z5960 u68 68),Z1534,Z1534⟩,⟨Z2824,(R Z6986 u70 70),Z2824,Z2824⟩,Z3663⟩,⟨⟨Z927,Z5112,Z927,Z927⟩,⟨(R Z1787 u36 36),Z6274,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7174,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4388,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1227 u8 8),(R Z5400 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2353 u38 38),(R Z6743 u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3270,Z7395,Z3270,Z3270⟩⟩,⟨⟨(R u27 Z518 27),Z4616,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R Z5649 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6903 u70 70),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3447,(R Z7654 u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z728 16),Z4947,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1551,(R Z6026 u68 68),Z1551,Z1551⟩,⟨(R u52 Z2870 52),(R Z7028 u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3756⟩,⟨⟨(R u91 Z979 91),(R Z5172 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3137 121),(R (R (R Z7217 u21 21) u85 85) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4132⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4454 u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5424 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,(R Z6776 u68 68),Z2401,Z2401⟩,⟨Z3291,Z7519,Z3291,Z3291⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4660 u112 112) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1483,Z5740,Z1483,Z1483⟩,⟨(R u101 Z2729 101),(R Z6926 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3566,Z7720,Z3566,Z3566⟩⟩,⟨⟨Z776,(R (R Z5038 u112 112) u120 120),Z776,Z776⟩,⟨(R u91 Z1596 91),(R Z6092 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2939 121),Z7062,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3840⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z5194,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u108 Z2147 108),(R Z6494 u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z3182,Z7245,Z3182,Z3182⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4292,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z5295 u112 112),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z6596 u99 99),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,⟨Z3206,(R (R Z7320 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z437 65),Z4518,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1357,Z5482,Z1357,Z1357⟩,⟨(R u121 Z2525 121),(R Z6823 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R (R Z7582 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z676,Z4700,Z676,Z676⟩,⟨Z1515,(R Z5853 u120 120),Z1515,Z1515⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z6966 u21 21) u70 70) u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3633,(R Z7786 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z894,Z5085,Z894,Z894⟩,⟨(R Z1657 u80 80),(R Z6198 u99 99),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2976 121),Z7123,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3938⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4344 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1202,Z5367,Z1202,Z1202⟩,⟨(R u101 Z2317 101),(R (R Z6720 u68 68) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3257,(R (R Z7353 u98 98) u99 99),Z3257,Z3257⟩⟩,⟨⟨Z495,Z4552,Z495,Z495⟩,⟨(R u91 Z1393 91),(R Z5567 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2592 u98 98),(R Z6871 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3390,(R (R Z7624 u21 21) u85 85),Z3390,Z3390⟩⟩,⟨⟨Z703,Z4910,Z703,Z703⟩,⟨Z1538,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1538,Z1538⟩,⟨Z2843,(R (R Z6996 u70 70) u98 98),Z2843,Z2843⟩,Z3710⟩,⟨⟨Z932,(R Z5123 u120 120),Z932,Z932⟩,⟨(R u37 Z1881 37),(R Z6362 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z3075 u44 44),(R Z7179 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4412,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1232,(R Z5404 u120 120),Z1232,Z1232⟩,⟨Z2374,(R Z6748 u68 68),Z2374,Z2374⟩,⟨Z3274,(R (R (R Z7491 u21 21) u85 85) u98 98),Z3274,Z3274⟩⟩,⟨⟨(R u91 Z541 91),Z4628,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),(R Z5704 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2652 52),(R (R Z6907 u70 70) u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3472,Z7676,Z3472,Z3472⟩⟩,⟨⟨Z739,Z4952,Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z6034 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2883 u40 40),(R Z7035 u70 70),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3799⟩,⟨⟨Z989,(R Z5177 u112 112),Z989,Z989⟩,⟨(R u57 Z2074 57),(R (R Z6430 u21 21) u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z3144 121),(R (R Z7224 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4154⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4462,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5439 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2424,(R Z6795 u68 68),Z2424,Z2424⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7534 u99 99),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z642,(R Z4668 u112 112),Z642,Z642⟩,⟨(R Z1498 u85 85),(R Z5748 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2740 101),(R Z6931 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3572,(R (R Z7736 u98 98) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z783 16),(R Z5051 u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1614 16),(R Z6100 u70 70),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2943 121),(R Z7086 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3860⟩,⟨⟨Z1106,(R Z5204 u120 120),Z1106,Z1106⟩,⟨(R u108 Z2159 108),(R (R Z6534 u98 98) u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3187,(R Z7254 u98 98),Z3187,Z3187⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4242,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1111,Z5224,Z1111,Z1111⟩,⟨Z2188,(R Z6549 u98 98),Z2188,Z2188⟩,⟨Z3195,Z7278,Z3195,Z3195⟩⟩,⟨⟨(R u72 Z331 72),Z4480,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1331,(R Z5457 u112 112),Z1331,Z1331⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R (R Z6806 u21 21) u68 68) u85 85),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3317,Z7555,Z3317,Z3317⟩⟩,⟨⟨Z660,(R Z4678 u120 120),Z660,Z660⟩,⟨Z1503,Z5805,Z1503,Z1503⟩,⟨Z2768,(R (R Z6950 u70 70) u99 99),Z2768,Z2768⟩,⟨Z3589,(R Z7756 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z793 16),(R Z5066 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,(R Z6130 u98 98),Z1628,Z1628⟩,⟨(R u57 Z2949 57),(R (R (R Z7097 u21 21) u85 85) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1174 u21 21),Z5316,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z2278 37),Z6666,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3211,(R (R Z7327 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z471,(R Z4528 u112 112),Z471,Z471⟩,⟨(R u91 Z1381 91),(R Z5492 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u52 Z2552 52),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3372,(R (R (R Z7591 u21 21) u85 85) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z681,(R Z4714 u120 120),Z681,Z681⟩,⟨Z1526,(R Z5869 u120 120),Z1526,Z1526⟩,⟨Z2806,(R (R Z6973 u70 70) u99 99),Z2806,Z2806⟩,⟨Z3642,(R Z7796 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z908,(R Z5095 u112 112),Z908,Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6229,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2981 121),(R Z7136 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1212,Z5372,Z1212,Z1212⟩,⟨Z2332,(R (R Z6728 u68 68) u70 70),Z2332,Z2332⟩,⟨Z3263,(R Z7365 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z504,Z4600,Z504,Z504⟩,⟨(R u27 Z1398 27),(R Z5581 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u52 Z2600 52),(R Z6877 u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3432,(R (R Z7632 u21 21) u85 85),Z3432,Z3432⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4926,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1543,(R (R Z5993 u68 68) u99 99),Z1543,Z1543⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z7004 u70 70) u99 99),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3722⟩,⟨⟨(R u27 Z945 27),(R Z5141 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z6389,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3105,Z7203,Z3105,Z3105⟩,Z4116⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4428,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u72 Z1241 72),(R Z5413 u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z6759 u68 68),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3279,(R (R Z7500 u21 21) u85 85),Z3279,Z3279⟩⟩,⟨⟨Z565,Z4642,Z565,Z565⟩,⟨(R u91 Z1430 91),(R Z5732 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u52 Z2662 52),(R Z6916 u70 70),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3545,(R Z7691 u98 98),Z3545,Z3545⟩⟩,⟨⟨Z768,Z4976,Z768,Z768⟩,⟨(R u91 Z1580 91),(R (R (R Z6052 u21 21) u70 70) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2931 121),(R Z7043 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3817⟩,⟨⟨(R u52 Z1005 52),Z5184,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2122,(R (R Z6445 u21 21) u85 85),Z2122,Z2122⟩,⟨Z3161,Z7232,Z3161,Z3161⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,Z5247,Z1132,Z1132⟩,⟨(R Z2222 u99 99),(R Z6561 u98 98),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3199,Z7284,Z3199,Z3199⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4492,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1350,Z5461,Z1350,Z1350⟩,⟨(R u16 Z2445 16),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3327,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z669,Z4686,Z669,Z669⟩,⟨Z1507,(R Z5844 u112 112),Z1507,Z1507⟩,⟨(R Z2777 u38 38),(R Z6957 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3603,(R Z7761 u98 98),Z3603,Z3603⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5074,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1645,Z6150,Z1645,Z1645⟩,⟨(R u57 Z2953 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4312,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,Z5324,Z1193,Z1193⟩,⟨(R u37 Z2291 37),Z6712,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3236,(R Z7334 u99 99),Z3236,Z3236⟩⟩,⟨⟨Z480,(R Z4538 u120 120),Z480,Z480⟩,⟨(R u91 Z1385 91),(R Z5503 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u52 Z2557 52),(R (R Z6846 u68 68) u98 98),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3378,(R (R (R Z7596 u21 21) u85 85) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z685 16),Z4722,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1530,(R (R Z5954 u68 68) u70 70),Z1530,Z1530⟩,⟨Z2815,(R Z6980 u70 70),Z2815,Z2815⟩,⟨Z3649,Z7846,Z3649,Z3649⟩⟩,⟨⟨Z922,Z5102,Z922,Z922⟩,⟨(R (R Z1735 u36 36) u38 38),Z6250,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7144 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4364,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1224 u8 8),(R Z5397 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2348,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2348,Z2348⟩,⟨Z3267,Z7385,Z3267,Z3267⟩⟩,⟨⟨Z509,Z4610,Z509,Z509⟩,⟨(R u27 Z1402 27),Z5605,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6898 u70 70),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3443,(R Z7649 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z724,Z4937,Z724,Z724⟩,⟨Z1547,(R Z6018 u68 68),Z1547,Z1547⟩,⟨(R u52 Z2864 52),(R Z7024 u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3749⟩,⟨⟨(R u91 Z971 91),(R Z5158 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R (R Z6402 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3123 57),Z7210,(R u57 Z3123 57),(R u57 Z3123 57)⟩,Z4126⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4446,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5417,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,(R (R Z6769 u68 68) u98 98),Z2392,Z2392⟩,⟨Z3283,Z7509,Z3283,Z3283⟩⟩,⟨⟨(R Z589 u44 44),(R Z4652 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1469 u21 21),(R Z5736 u112 112),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u37 Z2703 37),(R Z6921 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3550,(R Z7699 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z773 u80 80),(R Z5005 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1590 91),(R (R Z6066 u70 70) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2935 121),Z7052,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3830⟩,⟨⟨Z1026,Z5190,Z1026,Z1026⟩,⟨(R Z2140 u44 44),Z6469,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z3178,(R Z7238 u98 98),Z3178,Z3178⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4286 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5265,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R Z6582 u99 99),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,⟨Z3203,Z7308,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z411 1),Z4502,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1354,Z5475,Z1354,Z1354⟩,⟨(R u57 Z2493 57),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3339,(R (R Z7577 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z673 16),(R Z4694 u120 120),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1511,(R Z5850 u112 112),Z1511,Z1511⟩,⟨Z2786,(R (R (R (R Z6961 u21 21) u70 70) u85 85) u98 98),Z2786,Z2786⟩,⟨Z3616,(R Z7782 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z872 65),Z5082,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1654,(R (R Z6181 u21 21) u85 85),Z1654,Z1654⟩,⟨(R u121 Z2973 121),(R Z7118 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u85 85),(R Z5336 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2311 101),(R (R Z6717 u68 68) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3246,(R Z7343 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z486,Z4546,Z486,Z486⟩,⟨(R u91 Z1390 91),(R Z5514 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6853 u68 68) u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3385,(R (R (R Z7604 u21 21) u85 85) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z689,Z4732,Z689,Z689⟩,⟨Z1535,(R Z5962 u68 68),Z1535,Z1535⟩,⟨Z2827,(R Z6989 u70 70),Z2827,Z2827⟩,Z3670⟩,⟨⟨Z929,Z5114,Z929,Z929⟩,⟨(R Z1788 u36 36),Z6282,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7176,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4398,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1228,(R Z5401 u112 112),Z1228,Z1228⟩,⟨(R Z2354 u38 38),(R Z6745 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3271,Z7396,Z3271,Z3271⟩⟩,⟨⟨(R u27 Z522 27),(R Z4622 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R Z5656 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2648 52),(R (R (R Z6904 u21 21) u70 70) u85 85),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3469,(R Z7655 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z729 16),(R Z4948 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1554 27),(R Z6027 u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2872 52),(R Z7029 u70 70),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3757⟩,⟨⟨(R u91 Z980 91),(R (R Z5174 u112 112) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3138 121),(R (R (R Z7218 u21 21) u85 85) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4140⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4456 u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5427 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2406,(R Z6777 u68 68),Z2406,Z2406⟩,⟨Z3294,(R Z7525 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z618,(R Z4662 u112 112),Z618,Z618⟩,⟨(R Z1494 u85 85),(R Z5743 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2732 101),(R Z6927 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3568,Z7721,Z3568,Z3568⟩⟩,⟨⟨(R u16 Z778 16),(R Z5039 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1597 91),(R Z6094 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2940 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3841⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5197,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2150,(R Z6496 u98 98),Z2150,Z2150⟩,⟨Z3183,(R (R Z7248 u98 98) u99 99),Z3183,Z3183⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u70 70),(R Z5303 u120 120),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u108 Z2265 108),(R Z6598 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3207,(R (R Z7321 u21 21) u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z441 65),Z4520,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),Z5487,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u121 Z2529 121),(R Z6826 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,(R (R Z7583 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨Z677,Z4704,Z677,Z677⟩,⟨Z1517,Z5854,Z1517,Z1517⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R (R Z6968 u21 21) u70 70) u85 85),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3635,(R Z7788 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z896,Z5086,Z896,Z896⟩,⟨(R Z1658 u80 80),Z6209,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2977 121),Z7125,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3951⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4346,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z5368,Z1203,Z1203⟩,⟨(R u101 Z2320 101),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3258,(R Z7356 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z496,Z4592,Z496,Z496⟩,⟨Z1394,(R (R Z5568 u112 112) u120 120),Z1394,Z1394⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6872 u68 68),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3412,(R (R Z7625 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z704,(R Z4914 u112 112),Z704,Z704⟩,⟨Z1539,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1539,Z1539⟩,⟨Z2847,(R (R Z6998 u70 70) u98 98),Z2847,Z2847⟩,Z3713⟩,⟨⟨Z933,Z5124,Z933,Z933⟩,⟨(R u37 Z1885 37),(R Z6366 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u108 Z3090 108),Z7182,(R u108 Z3090 108),(R u108 Z3090 108)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4416,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u72 Z1233 72),Z5405,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R (R Z6751 u21 21) u68 68) u85 85),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3275,(R (R (R Z7492 u21 21) u85 85) u99 99),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z544 91),Z4632,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R Z5718 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 Z2654 52),(R (R Z6908 u70 70) u99 99),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3491,Z7679,Z3491,Z3491⟩⟩,⟨⟨Z761,Z4955,Z761,Z761⟩,⟨(R u27 Z1565 27),(R Z6038 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2915 57),(R Z7036 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3810⟩,⟨⟨Z995,(R Z5179 u120 120),Z995,Z995⟩,⟨(R u121 Z2093 121),(R (R Z6432 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3149 121),(R (R Z7225 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4156⟩⟩,⟨⟨⟨Z300,Z4464,Z300,Z300⟩,⟨Z1307,Z5440,Z1307,Z1307⟩,⟨Z2427,(R Z6800 u68 68),Z2427,Z2427⟩,⟨(R Z3312 u120 120),(R Z7536 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z643,(R Z4670 u112 112),Z643,Z643⟩,⟨(R Z1499 u85 85),(R Z5749 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2753,(R (R (R Z6946 u21 21) u70 70) u85 85),Z2753,Z2753⟩,⟨Z3574,(R (R Z7738 u98 98) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z784 16),Z5057,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1620 16),Z6102,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2944 121),Z7090,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3861⟩,⟨⟨Z1107,Z5205,Z1107,Z1107⟩,⟨Z2162,(R (R Z6535 u98 98) u99 99),Z2162,Z2162⟩,⟨Z3188,(R Z7255 u98 98),Z3188,Z3188⟩,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25887 ok25887)
