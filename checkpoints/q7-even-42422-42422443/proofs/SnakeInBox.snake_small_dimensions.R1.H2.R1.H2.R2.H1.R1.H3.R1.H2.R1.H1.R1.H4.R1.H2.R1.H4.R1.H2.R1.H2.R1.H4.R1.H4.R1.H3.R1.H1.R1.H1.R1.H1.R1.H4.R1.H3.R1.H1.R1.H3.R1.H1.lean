import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s38301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 8707583863400931000346) (lf 57349)) (node (lf 319523) (lf 98966650126366) (lf 319523) (lf 319523)) (node (lf 139101174472861) (lf 936823494652878856) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 891787499184635912) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3440955) (lf 8781496943784004911136) (lf 1269899)) (node (lf 3959808045) (lf 138552693194836) (lf 3959808045) (lf 3959808045)) (node (lf 1736836) (lf 806234503185203220) (lf 1736836) (lf 1736836)) (node (lf 140203773485287) (lf 8707583855704349605900) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 8191246178216592326704) (lf 7895918115861830975622)) (node (lf 1450033) (lf 7822257242551085383708) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 103366106251324) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 846761396367736846) (lf 16712114389) (lf 16712114389))) (node (node (lf 86322065875085) (lf 1134993976845107230) (lf 8781650092559614853200) (lf 86322065875085)) (node (lf 2023591) (lf 7084387489496965791790) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 720650709317566472) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634616894) (lf 5903651739295679725588) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1204359) (lf 3293455) (lf 846761398515499034) (lf 1204359)) (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 1153019920025387016) (lf 4228341791) (lf 4228341791)) (node (lf 16040960235) (lf 122054918258696) (lf 16040960235) (lf 16040960235))) (node (node (lf 1216014783430770703) (lf 3342667) (lf 1153009474127757344) (lf 1216014783430770703)) (node (lf 7315234853) (lf 139654620758136) (lf 7315234853) (lf 7315234853)) (node (lf 647235) (lf 1112485875318915098) (lf 647235) (lf 647235)) (node (lf 70926084186161) (lf 8781442889593360089100) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715631349897) (lf 10201686040) (lf 8707863098672456384560) (lf 101715631349897)) (node (lf 132503030849705) (lf 8486285987109820284958) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 1153057307581481030) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 1062937480237678606) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636831121423) (lf 1135012668542779456) (lf 1153052355081388124) (lf 34636831121423)) (node (lf 16711622837) (lf 9298167921729048674362) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 666607517815701512) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 8707583860102396117012) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1122437) (lf 3178785) (lf 9445669799132769419290) (lf 1122437)) (node (lf 11342766243) (lf 117659421818926) (lf 11342766243) (lf 11342766243)) (node (lf 35738356162593) (lf 9395658764) (lf 35738356162593) (lf 35738356162593)) (node (lf 13429788193594314358828) (lf 1152998479010840588) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 83418980840616371454885892) (lf 3211615) (lf 7305757420083579682852) (lf 83418980840616371454885892)) (node (lf 130304007577765) (lf 9150359763266782461976) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 135800424202272) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 8707800028486463782924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404369013426501148690) (lf 14228217940) (lf 1071960072789917756) (lf 10404369013426501148690)) (node (lf 1466531) (lf 8265096200508301541416) (lf 1466531) (lf 1466531)) (node (lf 991317) (lf 130853897093212) (lf 991317) (lf 991317)) (node (lf 17114816699) (lf 1062946276330831886) (lf 17114816699) (lf 17114816699))) (node (node (lf 999887088878043286) (lf 86871619387416) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 855787295844221082) (lf 8486511197877514797142) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510223393) (lf 8781343808202534502408) (lf 6510223393) (lf 6510223393)) (node (lf 70926621089857) (lf 103364025614356) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 6936714450018637217824) (lf 13355786375)) (node (lf 10920724715757726105608) (lf 105565599039546) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115557171361) (lf 135802974158862) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574827) (lf 6936669403027247153164) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 1071946878650384420) (lf 7822230220957885309074)) (node (lf 3288719375) (lf 6346391615862070296604) (lf 3288719375) (lf 3288719375)) (node (lf 1712209) (lf 1071955128611618852) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 9445795892225754628108) (lf 2056371) (lf 2056371))) (node (node (lf 51129237069837) (lf 1008889888743620632) (lf 122059079008326) (lf 51129237069837)) (node (lf 9002857884217955877012) (lf 8855274919476792344620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846119067) (lf 630578715562180616) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768189) (lf 1071971067906097166) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10625756967207516225560) (lf 94568469331996) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311901) (lf 9372081028500401651824) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504023779) (lf 90169080578056) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 1062930883168403476) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 738675007458410522) (lf 155655)) (node (lf 1017911383462019235) (lf 117658348077086) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7084401006900703232156) (lf 74772965122056) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108016365720846534) (lf 8781541966586139164680) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 147337511141389) (lf 3277117) (lf 108862389141536) (lf 147337511141389)) (node (lf 1342104577880981538) (lf 125359358771296) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1630279) (lf 936847138716516372) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 738667310877016076) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619768329) (lf 3391869) (lf 936845485690978352) (lf 18143619768329)) (node (lf 62125695688745) (lf 8855392004271011168284) (lf 62125695688745) (lf 62125695688745)) (node (lf 51132995624981) (lf 936857579513495603) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549813) (lf 999883785980035086) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638229) (lf 1080958477897957420) (lf 140751448047696) (lf 103914654638229)) (node (lf 4362543157) (lf 8855446057362144362542) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 74772964818952) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358887647) (lf 7674539170375017906196) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335443) (lf 3227925) (lf 7674737332057157451802) (lf 1335443)) (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575611) (lf 1112477078286237708) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 129751499767816) (lf 16846282987) (lf 16846282987))) (node (node (lf 5570207763) (lf 3260753) (lf 129753110380576) (lf 5570207763)) (node (lf 33538393350181) (lf 6420169582758764707864) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 936833392875012122) (lf 876611) (lf 876611)) (node (lf 141303419363565) (lf 103363488743436) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 828746454143238280) (lf 10604339230) (lf 130853695766576) (lf 828746454143238280)) (node (lf 132504104607913) (lf 8855401012569777553438) (lf 132504104607913) (lf 132504104607913)) (node (lf 712789) (lf 1112511167710609488) (lf 712789) (lf 712789)) (node (lf 136905708437688) (lf 891802890870751246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 52228882915343) (lf 1135023663659057236) (lf 8781713150650979549278) (lf 52228882915343)) (node (lf 12416524441) (lf 8412724209487914467392) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 8781316786604770230280) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808625) (lf 90169885884436) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 1071941381092245530) (lf 11074183301)) (node (lf 11745419427) (lf 131953073193006) (lf 11745419427) (lf 11745419427)) (node (lf 70922862567457) (lf 1062947927746248716) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104127639781) (lf 6493920523659648335884) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117108257235091) (lf 3514795) (lf 8191246171619522560036) (lf 117108257235091)) (node (lf 103915460010125) (lf 8264925054926368129048) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1062947929088426016) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 9395994636) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618172539944263818) (lf 16107266160) (lf 140750105870396) (lf 8043618172539944263818)) (node (lf 93089501971846011145191444) (lf 8855446054063609479208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8120967193) (lf 14899634270) (lf 8120967193) (lf 8120967193)) (node (lf 2072701) (lf 12616957966) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (node (lf 1126004372998078618) (lf 9150666042126304673878) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025113761) (lf 7305631303900850290696) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304359002361) (lf 891794096254402580) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1122313) (lf 3309873) (lf 8707601881097975398432) (lf 1122313)) (node (lf 92919941079177) (lf 136351925076026) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288670369) (lf 135803645329422) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438324327) (lf 8191048000041778364428) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237015) (lf 3375473) (lf 8781650068370359042084) (lf 1237015)) (node (lf 61026184060943) (lf 6641602571436743295004) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271053890756686) (lf 936847140595564592) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9224480056518695862450) (lf 792714901499052046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521685) (lf 783712106397941788) (lf 130855172161606) (lf 51129505521685)) (node (lf 1515699) (lf 9298023798844391161900) (lf 1515699) (lf 1515699)) (node (lf 68725987057693) (lf 6051162634893771505672) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 129749620588558) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677910169) (lf 105563585773596) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899516968988) (lf 98415417606152) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 7305703361494888349704) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 8781650059574266019860) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 7305703371390492999706) (lf 548883)) (node (lf 88253503491431971867082756) (lf 136350046027806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 999873890375589896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870067985174806694) (lf 114358336749576) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 85771370446980) (lf 3408193) (lf 936836689597956128) (lf 85771370446980)) (node (lf 1342130966965370914) (lf 139653010145376) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 126458200178887) (lf 12013699092) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 8781388846397831544844) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 3383707) (lf 8781587024572645507120) (lf 1677893641)) (node (lf 62126769446953) (lf 9371954881531346681884) (lf 62126769446953) (lf 62126769446953)) (node (lf 134154714497172) (lf 108863664390214) (lf 134154714497172) (lf 134154714497172)) (node (lf 991351) (lf 1153006175592333326) (lf 991351) (lf 991351))) (node (node (lf 846764701413228692) (lf 1080959577409585198) (lf 1062971565098647644) (lf 846764701413228692)) (node (lf 4362543145) (lf 7084387492795500675124) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 1071931485486956552) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824383) (lf 8707556838504631844884) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 8707755000186771390490) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 123156845821996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 1112492471449255948) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478821) (lf 9445795890026731372552) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403111059) (lf 3227993) (lf 9445795903220870905888) (lf 10403111059)) (node (lf 59927477755949) (lf 8264843990133075312664) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925327) (lf 1062947928685772826) (lf 1925327) (lf 1925327)) (node (lf 141303419363505) (lf 8191246158425383026700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 32437673631771) (lf 11543273516) (lf 8191246184813662093372) (lf 32437673631771)) (node (lf 1080969475564880040) (lf 6641611585233067819048) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967255) (lf 1062963873282097232) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 11006148622) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521357615255) (lf 1080987063388209219) (lf 140753461313646) (lf 88521357615255)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 70925010329633) (lf 6493947543058389352456) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023743041) (lf 792714904452071444) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1006706695) (lf 3424553) (lf 8781650062872800903194) (lf 1006706695)) (node (lf 15503515783) (lf 102266661453876) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241696) (lf 1153019920293822476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104396091565) (lf 666609716838957068) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321931657349) (lf 3457383) (lf 936838888621211684) (lf 86321931657349)) (node (lf 846773498580074636) (lf 9298023787849274884120) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731087) (lf 90166127910948) (lf 7449731087) (lf 7449731087)) (node (lf 2007251) (lf 122055186694156) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 16912449603) (lf 8707800060372300988486) (lf 18143888236565)) (node (lf 103916265447589) (lf 7084333445201925619756) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 15839158380) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492541) (lf 13288128526) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53328528793625) (lf 117657945423896) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723839311931) (lf 9150666047623862812768) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709957996704) (lf 87970057289736) (lf 123709957996704) (lf 123709957996704)) (node (lf 141304358969569) (lf 8781541973183208931348) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 92919001325701) (lf 3424565) (lf 96767761055776) (lf 92919001325701)) (node (lf 101716168319113) (lf 117660629778496) (lf 101716168319113) (lf 101716168319113)) (node (lf 7121298999747529801888) (lf 1466382) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332567638062) (lf 9445426597056309575692) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671562903) (lf 3391859) (lf 8781713118765142343716) (lf 10671562903)) (node (lf 61026049777679) (lf 7822203199355556839452) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107839694) (lf 12013928496) (lf 16107839694) (lf 16107839694)) (node (lf 8121131061) (lf 81370034634766) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 1144000076588236828) (lf 9445804931310846591046) (lf 33537050976269)) (node (lf 2023609) (lf 9298239971626505338924) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 7674476113383164837896) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606975676) (lf 1071978764487606286) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399599773) (lf 1112477078017802248) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162520101) (lf 96766150443016) (lf 59930162520101) (lf 59930162520101)) (node (lf 9482770506746634698944) (lf 8781713109969049321492) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 96767358402586) (lf 1138821)) (node (lf 125905424130211) (lf 95668786282536) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592303) (lf 16577003528) (lf 4362592303) (lf 4362592303)) (node (lf 893035) (lf 9127559176) (lf 893035) (lf 893035))) (node (node (lf 43433863667727) (lf 3162443) (lf 999887084515459104) (lf 43433863667727)) (node (lf 3288702989) (lf 136355548954736) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575865442438) (lf 1153019920830693396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 70926084202577) (lf 792710506405560332) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88520954929289) (lf 3506559) (lf 1062946276331192368) (lf 88520954929289)) (node (lf 11216124835161333661736) (lf 6420223629252828135454) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976631495) (lf 1062958370958917683) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040055) (lf 891800691847462926) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 1008908580441292858) (lf 15972810844) (lf 1302559)) (node (lf 8120639513) (lf 9298023803242437673012) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918370892693662) (lf 6493920521460625080328) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099733975230) (lf 6936696429023057936404) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3326235) (lf 8191291202118238208026) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 138550008840236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 1112503466565697548) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314408036) (lf 891789696731037708) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1220629) (lf 3277149) (lf 8191147092427720228900) (lf 1220629)) (node (lf 59926403915789) (lf 6862963498122637312024) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925259) (lf 891811143248035872) (lf 1925259) (lf 1925259)) (node (lf 132507057660081) (lf 9445624755439914237964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404224882845128286226) (lf 12483387450) (lf 9445624781828193304636) (lf 10404224882845128286226)) (node (lf 417827) (lf 9297942731852075089960) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 1466460) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 936845484885409806) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365609119) (lf 1144037459983581280) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559963) (lf 9298276011418640646208) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010313297) (lf 693629115579973640) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889525345) (lf 8781442893991406600212) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 8781713113267584204826) (lf 2617368583)) (node (lf 26940786663433) (lf 131953475846196) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 135800423710734) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135039063399415980) (lf 9445399575458545303564) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117110136316053) (lf 3260781) (lf 8781587017975575740452) (lf 117110136316053)) (node (lf 1062952877763625100) (lf 9150548914451132366872) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966972615) (lf 12013830180) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 129751768203276) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 783709907374686232) (lf 13288308806) (lf 15944730714125)) (node (lf 134702859460773) (lf 6862999537914772619308) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070931) (lf 17181892736) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 114355383959566) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860061) (lf 9372063005305799114848) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589553824) (lf 7305649318299359805448) (lf 140752589553824) (lf 140752589553824)) (node (lf 141304358772929) (lf 114359142055956) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 756688309476966532) (lf 3424567) (lf 846764697050382368) (lf 756688309476966532)) (node (lf 792726454291169416) (lf 136352327729216) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9445602263833815416992) (lf 130853897093134) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203907735783) (lf 7305631306099873546252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 3408249) (lf 8707709976285125509168) (lf 14429642899)) (node (lf 130853696299174) (lf 7896017197248293535772) (lf 130853696299174) (lf 130853696299174)) (node (lf 14430150867) (lf 1153018270220443696) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 1071938082556772366) (lf 7852564533) (lf 7852564533))) (node (node (lf 85837127663781805736280084) (lf 864777999202385950) (lf 1071971067906195536) (lf 85837127663781805736280084)) (node (lf 1564839) (lf 6862999539014284247086) (lf 1564839) (lf 1564839)) (node (lf 69825364418591) (lf 8707493781512778776584) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 17180917774) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079196) (lf 138548935098396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557138589) (lf 846751500763291656) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443613413) (lf 846751502910849032) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 7305631313796454940698) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 6493992588950267789338) (lf 155653)) (node (lf 11208532131) (lf 102265185058846) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 936847137911209992) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400238163494748198) (lf 8191246156226359771144) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1155085) (lf 3506491) (lf 7674737335355692335136) (lf 1155085)) (node (lf 7181033517) (lf 123159664394326) (lf 7181033517) (lf 7181033517)) (node (lf 1867908) (lf 792714901700608020) (lf 1867908) (lf 1867908)) (node (lf 140203773452463) (lf 6493992581253686394892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1253401) (lf 3187075) (lf 108863462883376) (lf 1253401)) (node (lf 35737416622125) (lf 9297996768450533867548) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 135802303250492) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 891797393312530446) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186389) (lf 1144001176099864606) (lf 9445732879214366670928) (lf 103914386186389)) (node (lf 2023575) (lf 9150422825756193669166) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 738665108095483912) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711701987074490430) (lf 6493947549655459119124) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1335431) (lf 3326223) (lf 103364428267546) (lf 1335431)) (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 98415686041612) (lf 8523341883) (lf 8523341883)) (node (lf 15906726115) (lf 8707863076682223829000) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598982) (lf 3178833) (lf 122056528871456) (lf 9961593105864873598982)) (node (lf 4094009357) (lf 139654889193596) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 846775146571595802) (lf 745551) (lf 745551)) (node (lf 62129722499121) (lf 9445525676248111906828) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6789122479188201341064) (lf 10201096216) (lf 8781650074967428808752) (lf 6789122479188201341064)) (node (lf 106114751766697) (lf 8855220868584682405918) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108003719927611542) (lf 114361222529104) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477940) (lf 1153009474127265806) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 52229017165839) (lf 1144019867797536832) (lf 129757271130206) (lf 52229017165839)) (node (lf 12953526441) (lf 8265105220901695832128) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 8191020976244990836744) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841393) (lf 8781370836397368541204) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 999883785980575770) (lf 10000375941)) (node (lf 11745435815) (lf 123156980039726) (lf 11745435815) (lf 11745435815)) (node (lf 35738222010401) (lf 12013633548) (lf 35738222010401) (lf 35738222010401)) (node (lf 132507057873125) (lf 5682263784414951669772) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 83418980840616371656237060) (lf 3277151) (lf 103365099356196) (lf 83418980840616371656237060)) (node (lf 103915728511117) (lf 9297933715856727310360) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 999897534305124384) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731607728) (lf 8781587004781436207116) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008792731) (lf 14362435670) (lf 122058407919676) (lf 102815008792731)) (node (lf 1466515) (lf 9150539916047970631720) (lf 1466515) (lf 1466515)) (node (lf 696345) (lf 135805658841180) (lf 696345) (lf 696345)) (node (lf 16846250171) (lf 1153018270220419086) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581619609754) (lf 92369177608216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1126004373065261234) (lf 8855446079352376918102) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838113) (lf 9445426594857286320136) (lf 8657838113) (lf 8657838113)) (node (lf 70926620958785) (lf 8707709960891962720276) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 7674584212968361459744) (lf 13355901063)) (node (lf 10920724719606218145800) (lf 123157785346106) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557105825) (lf 114354578415630) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856929839) (lf 7305604284502109274124) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 1153011673151012900) (lf 7822230218758660702340)) (node (lf 7449485359) (lf 6862900449926877265948) (lf 7449485359) (lf 7449485359)) (node (lf 6510223439) (lf 846775148047990832) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 9445804899425009385484) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569883) (lf 1116976279800709144) (lf 8707863110767084290118) (lf 51131384569883)) (node (lf 466983) (lf 9297996777246626889772) (lf 466983) (lf 466983)) (node (lf 1126021967331868826) (lf 5460866824533992112136) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067180221) (lf 1153035862406725646) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10625756967207516209176) (lf 95667980976156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810925) (lf 9372081032898448162936) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 8707601867903835865096) (lf 15772459235) (lf 15772459235)) (node (lf 141304224555201) (lf 1071938082557362196) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 90170288537626) (lf 286727)) (node (lf 1351717) (lf 123155906297886) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 98415418245128) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108016365720846502) (lf 9445624753240890982408) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1206988891270258692) (lf 3309885) (lf 8707755003485306273824) (lf 1206988891270258692)) (node (lf 1342130966160048162) (lf 131956428636256) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6912925767) (lf 1112503467102568468) (lf 6912925767) (lf 6912925767)) (node (lf 9372026984762365821102) (lf 8191093036038052151308) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 3416479) (lf 8191291214212866113584) (lf 1677910025)) (node (lf 62126769446959) (lf 8855401011470265925660) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820693) (lf 936857586157355078) (lf 6241820693) (lf 6241820693)) (node (lf 16443547861) (lf 10334978062) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638221) (lf 1116987274916986924) (lf 8781713142954398154832) (lf 103914654638221)) (node (lf 3825639465) (lf 9150620984139798331438) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 999873890375286792) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 693635712649740308) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 729663413244969092) (lf 3277077) (lf 891797394789285914) (lf 729663413244969092)) (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 806234502648332300) (lf 12953575599) (lf 12953575599)) (node (lf 1126030764565946594) (lf 130851011411976) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10134659219) (lf 3293521) (lf 130852622024736) (lf 10134659219)) (node (lf 26941055082509) (lf 7084252369413516525592) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 98416626204698) (lf 876635) (lf 876635)) (node (lf 132507192107217) (lf 8781496932788888633356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 828750302635278472) (lf 10603749406) (lf 140749300564016) (lf 828750302635278472)) (node (lf 864788446912544936) (lf 9371909846634584522782) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885333) (lf 13960110160) (lf 8120885333) (lf 8120885333)) (node (lf 140754200477880) (lf 936838887815544846) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 52228882882575) (lf 1008923973604081750) (lf 9445804944504986124382) (lf 52228882882575)) (node (lf 16711622825) (lf 8855446067257749012544) (lf 16711622825) (lf 16711622825)) (node (lf 6510338081) (lf 9445399573259522048008) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808609) (lf 8707601874500905631764) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1220741) (lf 3227941) (lf 1153006175592874010) (lf 1220741)) (node (lf 15503515811) (lf 136351119769646) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 1112518859728715788) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307900350637) (lf 6936642381429482881036) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 99516339626131) (lf 3375461) (lf 108862657576996) (lf 99516339626131)) (node (lf 130304812884133) (lf 8855220865286147522584) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 1071955128343183392) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 1062926485121892364) (lf 2023669) (lf 2023669))) (node (node (lf 8043618171440365453450) (lf 16107044931) (lf 936857580318883910) (lf 8043618171440365453450)) (node (lf 93091568025198314593337380) (lf 9150593959243499175976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 991257) (lf 16577708126) (lf 991257) (lf 991257)) (node (lf 70926889607261) (lf 936857579513495566) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 18144022470681) (lf 102264782405656) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548349) (lf 9372026971011221946454) (lf 1548349) (lf 1548349)) (node (lf 141302345490593) (lf 7674566185375712411656) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002337) (lf 8191246162823429537812) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2751668233) (lf 3326257) (lf 7305703374689027883040) (lf 2751668233)) (node (lf 97318121824393) (lf 138550948364346) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 12013240334) (lf 141300197695665) (lf 141300197695665)) (node (lf 110621361578709332567834702) (lf 84671790792716) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080579607) (lf 3441009) (lf 129753378816036) (lf 2080579607)) (node (lf 3154436111) (lf 8264916049926136627228) (lf 3154436111) (lf 3154436111)) (node (lf 132506252353743) (lf 98418102599728) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007157) (lf 846758097832804366) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477261) (lf 963856091493089308) (lf 140750776959046) (lf 33537319477261)) (node (lf 1564857) (lf 9371810775139363586092) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 6493884492663606050824) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527037) (lf 140746079043598) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863954585) (lf 116558702215196) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187757) (lf 806225706286743560) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772442787) (lf 7674638242969750470664) (lf 15772442787) (lf 15772442787)) (node (lf 141303419248833) (lf 129752305074196) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 7674638252865355120666) (lf 548899)) (node (lf 88255274378863047984037892) (lf 138549069316126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 999897532694511624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 8707800026287440527368) (lf 1925227) (lf 1925227))) (node (node (lf 94567463469188) (lf 3440961) (lf 8191291205416773091360) (lf 94567463469188)) (node (lf 1417261) (lf 136354743648356) (lf 1417261) (lf 1417261)) (node (lf 117661570228358) (lf 9933086740) (lf 117661570228358) (lf 117661570228358)) (node (lf 70926084202605) (lf 6936768482219049484300) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2214797321) (lf 3408255) (lf 9445669811227397324848) (lf 2214797321)) (node (lf 11215908654132681343016) (lf 9150666010240467468316) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 999907980940656710) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 738678302235164686) (lf 1040503) (lf 1040503))) (node (node (lf 846764701413228684) (lf 1116988374428614702) (lf 1071978764487606364) (lf 846764701413228684)) (node (lf 4362543129) (lf 8264979113515059462196) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 5682263782215928414216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 8781343814799604269076) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 8781541976481743814682) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 126455380754476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 891811141905858572) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478765) (lf 9445804897225986129928) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 3178845) (lf 7305703376888051138596) (lf 14161207443)) (node (lf 59926672416781) (lf 8855139800492854706200) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695883) (lf 806234503990509600) (lf 1695883) (lf 1695883)) (node (lf 132507191877809) (lf 108861046964236) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50029859676187) (lf 11678081070) (lf 108864268189756) (lf 50029859676187)) (node (lf 1080969475564863656) (lf 6862972514117985091624) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6510272537) (lf 1112518864292118608) (lf 6510272537) (lf 6510272537)) (node (lf 8523833403) (lf 1062939679260966926) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014166282395) (lf 1117015862219309152) (lf 9445804952201567518828) (lf 105014166282395)) (node (lf 4094124059) (lf 9150666030031676768320) (lf 4094124059) (lf 4094124059)) (node (lf 6510321745) (lf 6936669400828223897608) (lf 6510321745) (lf 6510321745)) (node (lf 70927023611969) (lf 8191147083631627206676) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543577607) (lf 3457321) (lf 129752707727386) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 105565196386356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268019740704) (lf 135799618306062) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104127590573) (lf 81373255860236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339658901) (lf 3178861) (lf 8191291207615796346916) (lf 99516339658901)) (node (lf 1062952877965025444) (lf 8855392002071987912728) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448519) (lf 98417297293348) (lf 14027448519) (lf 14027448519)) (node (lf 2007219) (lf 8707863078881247084556) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 17046790270) (lf 8781587036667273412678) (lf 18143888236557)) (node (lf 103916265447573) (lf 9150368781461153497132) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255152219) (lf 15973376110) (lf 8255152219) (lf 8255152219)) (node (lf 70926889361469) (lf 1062958370958917646) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504365) (lf 9298240000213807661152) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668512) (lf 8707583853505326350344) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969537) (lf 9445624759837960749076) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 756688309476966532) (lf 3473717) (lf 8707655924293503942688) (lf 756688309476966532)) (node (lf 101716705222793) (lf 123158187999296) (lf 101716705222793) (lf 101716705222793)) (node (lf 9445602264933595545776) (lf 974862) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507192090855) (lf 6051252709085342334988) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893319) (lf 3424627) (lf 9445795905419894161444) (lf 10268893319)) (node (lf 131403519221927) (lf 8855220867485170778140) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429430990) (lf 16577331248) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389566565) (lf 999880487445102606) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129237020685) (lf 774706006654812190) (lf 999913472794525776) (lf 51129237020685)) (node (lf 1564851) (lf 9298276000423524368428) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 630578720796672008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606910140) (lf 1153043558988234766) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 123708011454617) (lf 126454307012636) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021037) (lf 806234502379896840) (lf 139100906021037) (lf 139100906021037)) (node (lf 1603345245797105700) (lf 8707655911099364409352) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 9482770504547611443392) (lf 9445795896623801139220) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 8781442897289941483546) (lf 1204357)) (node (lf 99517413499043) (lf 98967321215016) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592287) (lf 1062947927477813256) (lf 4362592287) (lf 4362592287)) (node (lf 909419) (lf 1062924286098636808) (lf 909419) (lf 909419))) (node (node (lf 1215997190170861574) (lf 3195211) (lf 10738171936) (lf 1215997190170861574)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (node (lf 663623) (lf 806232304564568090) (lf 663623) (lf 663623)) (node (lf 70926084202545) (lf 8191147079233580695564) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954912905) (lf 3539327) (lf 1071953475720151088) (lf 88520954912905)) (node (lf 97318524526761) (lf 6420241643651337650206) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976631447) (lf 1062958375723958342) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089207) (lf 87967104499726) (lf 2089207) (lf 2089207))) (node (node (lf 18144022454287) (lf 963875882702389312) (lf 17180917852) (lf 18144022454287)) (node (lf 12953526453) (lf 9298167918430513791028) (lf 12953526453) (lf 12953526453)) (node (lf 9371950412022486253726) (lf 6936642379230459625480) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881518900173848766) (lf 7674566191972782178324) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 114359544709146) (lf 9463472261)) (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 98415686680588) (lf 17114325151) (lf 17114325151)) (node (lf 13429734148749317144620) (lf 936825693675831308) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29138736029715) (lf 3293533) (lf 96768029491236) (lf 29138736029715)) (node (lf 59927477723149) (lf 7822194189957278826520) (lf 59927477723149) (lf 59927477723149)) (node (lf 128657491869834) (lf 936847139521822752) (lf 128657491869834) (lf 128657491869834)) (node (lf 141303419117745) (lf 936825694481678348) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10404368998033204142098) (lf 12482797626) (lf 114361826410556) (lf 10404368998033204142098)) (node (lf 417811) (lf 8264979106917989695528) (lf 417811) (lf 417811)) (node (lf 794709) (lf 2023516) (lf 794709) (lf 794709)) (node (lf 16980598971) (lf 96763197653006) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218076311) (lf 1144050654123114616) (lf 122606218076311) (lf 122606218076311)) (node (lf 138001528627387) (lf 9372062987713613070400) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555735073) (lf 8191047997842755108872) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889525313) (lf 9445525680646158417940) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 9445795899922336022554) (lf 4764852231)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 98417296834574) (lf 141300197744817) (lf 141300197744817)) (node (lf 1135037413930598572) (lf 5903651734897633214476) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136348821) (lf 3309933) (lf 999889283538714660) (lf 117110136348821)) (node (lf 8707709976289488437388) (lf 8855446045267516456984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 11006828580) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 130851279847436) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025429) (lf 783709902542848024) (lf 1062958370959097926) (lf 33537051025429)) (node (lf 6936804533563976614036) (lf 7084360466799689891884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846151899) (lf 1071986461069115443) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419772) (lf 999913472794427406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625612834976808796184) (lf 139648178307096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977645) (lf 9372081019704308629600) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751857) (lf 8707800032884510294036) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 92369178402950) (lf 3473719) (lf 8191201133424225517600) (lf 92369178402950)) (node (lf 828755251310133384) (lf 138551351017536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 581699) (lf 140749501890574) (lf 581699) (lf 581699)) (node (lf 132507192058031) (lf 7674566187574735667212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546503) (lf 3424633) (lf 9445579739234849751088) (lf 10671546503)) (node (lf 130854635831471) (lf 8486313007608072929308) (lf 130854635831471) (lf 130854635831471)) (node (lf 14698586323) (lf 1153018270221000752) (lf 14698586323) (lf 14698586323)) (node (lf 7852433461) (lf 1153002877057400846) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397525) (lf 963857191004717086) (lf 1153035862406824016) (lf 88521223397525)) (node (lf 1564823) (lf 7084360467899201519662) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 8781280757807751200776) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023726687) (lf 1071986461069115406) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880453062808) (lf 139648446742556) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472885) (lf 846775145363636232) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676901) (lf 8191201120230085984264) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 7674566195271317061658) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 7305649328194964455450) (lf 286725)) (node (lf 15235063971) (lf 105563719991326) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 936823497270362120) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143526599) (lf 108860778528776) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147336437276676) (lf 3522875) (lf 891800693324169248) (lf 147336437276676)) (node (lf 7181131821) (lf 131955757547606) (lf 7181131821) (lf 7181131821)) (node (lf 15302557828) (lf 792714906264010772) (lf 15302557828) (lf 15302557828)) (node (lf 9372026984762366017742) (lf 7305649320498383061004) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13745439023113) (lf 3219847) (lf 8707755012281399296048) (lf 13745439023113)) (node (lf 62125695688749) (lf 8265006121918684200988) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380739747986) (lf 12617932860) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980549861) (lf 936833390257324046) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386186381) (lf 783718698635870248) (lf 129756331606096) (lf 103914386186381)) (node (lf 9076653869361316282518) (lf 9297996778346138517550) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195679) (lf 846751500762988552) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985967) (lf 6936669407425293664276) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1204363) (lf 3178773) (lf 8707709964190497603610) (lf 1204363)) (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 806229005090111500) (lf 8523341871) (lf 8523341871)) (node (lf 16846266603) (lf 8781650052977196253192) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 3211601) (lf 8707863089876363362336) (lf 1204243)) (node (lf 7315365933) (lf 5829873772398985314328) (lf 7315365933) (lf 7315365933)) (node (lf 876623) (lf 891811142845382682) (lf 876623) (lf 876623)) (node (lf 70926083956785) (lf 7305757406889440149516) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 720660063086346376) (lf 10470121500) (lf 9445732861622180626480) (lf 720660063086346376)) (node (lf 132503030833321) (lf 9371729702649489375262) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553853078) (lf 135803645427792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 792723697592205326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 17044242358287) (lf 1008922874092453972) (lf 130856782774366) (lf 17044242358287)) (node (lf 12953526425) (lf 9150548936441364922432) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 81372987424776) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 7305649324896429572116) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 10335518746) (lf 11074117765)) (node (lf 11342766215) (lf 125356003328046) (lf 11342766215) (lf 11342766215)) (node (lf 35738221944865) (lf 9396215820) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091627) (lf 5903624713299868942348) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321931657363) (lf 3318163) (lf 7674737337554715590692) (lf 86321931657363)) (node (lf 130304812916909) (lf 9371720692151699734552) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 12013797408) (lf 5436465167) (lf 5436465167)) (node (lf 1153054011597390000) (lf 9445669791436188024844) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6862900449933387776138) (lf 15033524320) (lf 129754989428796) (lf 6862900449933387776138)) (node (lf 1482805) (lf 8265105207707556298792) (lf 1482805) (lf 1482805)) (node (lf 991329) (lf 140749501890652) (lf 991329) (lf 991329)) (node (lf 16846119099) (lf 891816085010481166) (lf 16846119099) (lf 16846119099))) (node (node (lf 999903581619609750) (lf 94568200896536) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9224227824150620029082) (lf 9150593984532266614870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010214945) (lf 6493974564656153624584) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926084087873) (lf 8781496937186935144468) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 738678305993293856) (lf 13356032135)) (node (lf 10920724719606218129416) (lf 125356808634426) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 141300197728433) (lf 114361222430734) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826572574823) (lf 7674539165976971395084) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 122056797306916) (lf 7822230220957683957892)) (node (lf 61026184060967) (lf 7895918118056491204636) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965263) (lf 891811144321777712) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 693635708220506126) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 774704907143184412) (lf 8781650087062056714310) (lf 18143888187405)) (node (lf 516135) (lf 8265006130714777223212) (lf 516135) (lf 516135)) (node (lf 68725718605853) (lf 5682227753418909384712) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 122052099670030) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357631641) (lf 98966515908636) (lf 88521357631641) (lf 88521357631641)) (node (lf 95507501207548606221221916) (lf 806221308240166920) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789603) (lf 8781388844198808289288) (lf 15369789603) (lf 15369789603)) (node (lf 141303956250849) (lf 1153002877057990676) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 8707601877799440515098) (lf 548871)) (node (lf 29140078370853) (lf 126454441230366) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697948) (lf 74774777397256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1108012517094375590) (lf 936823495458422792) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293049477) (lf 3350935) (lf 8781541979780278698016) (lf 95118293049477)) (node (lf 1342130966965370924) (lf 136354475212896) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 98531217821735768159698950) (lf 98416223551508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9372026984762097385646) (lf 90169349013516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 18143619751945) (lf 3441021) (lf 114361021104176) (lf 18143619751945)) (node (lf 35737416605737) (lf 8855446047466539712540) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 936857582130823238) (lf 14295916693) (lf 14295916693)) (node (lf 16443547829) (lf 1062934181702746126) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386137229) (lf 954858787842981934) (lf 9445795929609149972560) (lf 103914386137229)) (node (lf 3825639449) (lf 9298194936729743179822) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 9126920200) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358756543) (lf 8191048004439824875540) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1089541) (lf 3326229) (lf 8191246166121964421146) (lf 1089541)) (node (lf 125906229436549) (lf 105564659515436) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 1112485874379390988) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 140746616209416) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3342673) (lf 140748226822176) (lf 10403094675)) (node (lf 59926672416805) (lf 7822122132363240767512) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486246157188972610) (lf 999897533902471194) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507192107185) (lf 7674737324360576057356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 828750302635262088) (lf 11275427880) (lf 7674737350748855124028) (lf 828750302635262088)) (node (lf 8855301943827497320616) (lf 6420241649148895789096) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839167513) (lf 13959618640) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 90166127788046) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798358) (lf 1035945571368353878) (lf 130857722298476) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 5903651732698609958920) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 7305703368091958116372) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1351813) (lf 3309861) (lf 122056126218266) (lf 1351813)) (node (lf 11745419399) (lf 138550143057966) (lf 11745419399) (lf 11745419399)) (node (lf 70922862469153) (lf 1071955127001006092) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091621) (lf 7305577262904345001996) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670547) (lf 3391845) (lf 8707755005684329529380) (lf 117108525670547)) (node (lf 130303739076749) (lf 9150368770466037219352) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 891811143516471332) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1071933684510851084) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539877081226) (lf 16644137080) (lf 8191291226307494019142) (lf 8043618172539877081226)) (node (lf 93091568025198314593337364) (lf 9298167911833444024360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900407449786155032) (lf 1071978769118249054) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 68727732019293) (lf 108857825738766) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 35736342749213) (lf 105563317338136) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026805) (lf 9372062999808240975958) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345375905) (lf 720650713344245768) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304359002305) (lf 108861583835156) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061028098481635332) (lf 3375413) (lf 7674638256163890004000) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 139650460008506) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695649) (lf 122057803939854) (lf 141300197695649) (lf 141300197695649)) (node (lf 110621361578709332567834670) (lf 8707556834106585333772) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5838675991) (lf 3457393) (lf 130852890460196) (lf 5838675991)) (node (lf 4228243471) (lf 6641611578635998052380) (lf 4228243471) (lf 4228243471)) (node (lf 131956429430990) (lf 135801497944112) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389599349) (lf 891794094777597966) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521677) (lf 1008892087766876188) (lf 8781713137456840015942) (lf 51129505521677)) (node (lf 1515687) (lf 9150539918246993887276) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 6936606350433440595976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975724) (lf 14898937870) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 106113677893785) (lf 117658213859356) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 806229004821676040) (lf 106115557187741) (lf 106115557187741)) (node (lf 1053968771944571042) (lf 792708307382304776) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9482770506747171700928) (lf 130851816718356) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 792718202986954778) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 999873892053663752) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470126730) (lf 3547567) (lf 114359947362336) (lf 94568470126730)) (node (lf 3288703013) (lf 138553766936676) (lf 3288703013) (lf 3288703013)) (node (lf 126457663250566) (lf 1062947928283119636) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856946257) (lf 7305703363693911605260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88520954929301) (lf 3441023) (lf 999895880608481328) (lf 88520954929301)) (node (lf 11216124826914795126824) (lf 9298239962830412316700) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376054867) (lf 13289021510) (lf 6376054867) (lf 6376054867)) (node (lf 974951) (lf 792721498568917006) (lf 974951) (lf 974951))) (node (node (lf 846763051944411276) (lf 1008905281906409524) (lf 1153043558988234844) (lf 846763051944411276)) (node (lf 8120705081) (lf 9297996781644673400884) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 5903624711100845686792) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106334) (lf 9445426601454356086804) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409392645) (lf 3277083) (lf 9445624763136495632410) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 131952938975276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 1112497969007476748) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930661) (lf 792710503452491788) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3195229) (lf 7674638258362913259556) (lf 14161240211)) (node (lf 33538124849165) (lf 9150287705672744402968) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 806241101060374560) (lf 1925339) (lf 1925339)) (node (lf 141303419347153) (lf 8707754992490189996044) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 50031738724379) (lf 12080734260) (lf 8707755018878469062716) (lf 50031738724379)) (node (lf 434227) (lf 8264925063722461151272) (lf 434227) (lf 434227)) (node (lf 991319) (lf 1112519963803762768) (lf 991319) (lf 991319)) (node (lf 17114833147) (lf 1071946878649925646) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606352326811) (lf 1135030260728823904) (lf 122606352326811) (lf 122606352326811)) (node (lf 8254873627) (lf 9298239982621621616704) (lf 8254873627) (lf 8254873627)) (node (lf 8657838173) (lf 7305604282303086018568) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590897) (lf 96766955749396) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 2617319431) (lf 3522857) (lf 130852219371546) (lf 2617319431)) (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 98417028366350) (lf 106115691421857) (lf 106115691421857)) (node (lf 1135039063399416036) (lf 8707529812508821061644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117108525703317) (lf 3195245) (lf 114360215797796) (lf 117108525703317)) (node (lf 1062946280693858444) (lf 8265105198911463276568) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 90167940186148) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 8781650055176219508748) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477275) (lf 711652313336627224) (lf 9445669823322025230406) (lf 33537319477275)) (node (lf 101716973625493) (lf 9297942734051098345516) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869851) (lf 16577839214) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366109) (lf 1071965570347876366) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 35736342732825) (lf 131951596797976) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 9372026976508780085344) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564843680) (lf 6493992579054663139336) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358904033) (lf 936830092528189460) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 83572078723204) (lf 3359031) (lf 9445525687243228184608) (lf 83572078723204)) (node (lf 6789194545579406164104) (lf 126456722931776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595480224) (lf 2023438) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203907735787) (lf 6493974566855176880140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429659287) (lf 3252619) (lf 9445804912619148918820) (lf 14429659287)) (node (lf 131404458762415) (lf 6862999529118679597084) (lf 131404458762415) (lf 131404458762415)) (node (lf 16107962577) (lf 1112518862144634928) (lf 16107962577) (lf 16107962577)) (node (lf 8389566517) (lf 9932275726) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 783713205909569566) (lf 13959397456) (lf 51131384569877)) (node (lf 1466535) (lf 9372062976718496792620) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 8190984947447971807240) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 15838576654) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 864779649745649816) (lf 131951865233436) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100906021021) (lf 806241099449761800) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676963) (lf 8781442887394336833544) (lf 15906676963) (lf 15906676963)) (node (lf 9482761497348356702400) (lf 9445804903823055896596) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 9445525683944693301274) (lf 1335429)) (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523358271) (lf 1071955126732570632) (lf 8523358271) (lf 8523358271)) (node (lf 876643) (lf 1071931485487595528) (lf 876643) (lf 876643))) (node (node (lf 1216014782356905990) (lf 3260747) (lf 1062937480238170144) (lf 1216014782356905990)) (node (lf 4094009381) (lf 139654083887216) (lf 4094009381) (lf 4094009381)) (node (lf 581641) (lf 806234503587856410) (lf 581641) (lf 581641)) (node (lf 62129856716849) (lf 96766418878476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349909) (lf 3211649) (lf 1153018270220779568) (lf 101715631349909)) (node (lf 106114751783085) (lf 6862963501421172195358) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 1071965574978715718) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 999887084514967566) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 1008911878976176192) (lf 1071986461069115484) (lf 52229017165851)) (node (lf 12416622761) (lf 8265006138411358617658) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 7305577260705321746440) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 720657310414012436) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 8707800036183045177370) (lf 10000343173)) (node (lf 3154452519) (lf 102266258800686) (lf 3154452519) (lf 3154452519)) (node (lf 9371810785588751483038) (lf 135799082024972) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13429788193594314407980) (lf 76971988074508) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 83418980732527781374738436) (lf 3342685) (lf 8707655926492527198244) (lf 83418980732527781374738436)) (node (lf 103915728511141) (lf 8412490000317058220056) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1112503467907874848) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837136) (lf 8191291194421656813580) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10404369013426501156891) (lf 12886040640) (lf 12617220156) (lf 10404369013426501156891)) (node (lf 1482931) (lf 8265006128515753967656) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 129754385449052) (lf 8120967253) (lf 8120967253)) (node (lf 17114816747) (lf 999895880608120846) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592731) (lf 1144052853146370172) (lf 122608365592731) (lf 122608365592731)) (node (lf 138001394393243) (lf 9372081002112122585152) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 84671522357256) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889394241) (lf 7305757411287486660628) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 9445804907121590779930) (lf 10134560903)) (node (lf 31339370061833) (lf 138550545711156) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744801) (lf 103366105989134) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135039063399366828) (lf 6051225687487578062860) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 6641530511650192507012) (lf 3342701) (lf 11006607396) (lf 6641530511650192507012)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 16577232932) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 140746884644876) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069845) (lf 864774700667502616) (lf 1071965570348056646) (lf 51129237069845)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 1153051258992459884) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 13959299086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756950164884652056) (lf 86871887822876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 9298276037806919712880) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181475939) (lf 738665111853760520) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751841) (lf 8781587009179482718228) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 92369178402948) (lf 3359035) (lf 103364830920736) (lf 92369178402948)) (node (lf 828759099802173576) (lf 139650862661696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 680003) (lf 140754065293326) (lf 680003) (lf 680003)) (node (lf 140203907735759) (lf 720652912367501324) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429708439) (lf 3449251) (lf 7674737344151785357360) (lf 14429708439)) (node (lf 1071961176731410598) (lf 9297969746852769595420) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 891816092325429308) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 738675003700232206) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521223397517) (lf 1008893187278503966) (lf 122059750096976) (lf 88521223397517)) (node (lf 2023615) (lf 9150395804158429397038) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 666607512983814152) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 115457138711704186634747998) (lf 1153051255569743886) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1335331) (lf 94568603549726) (lf 1335331) (lf 1335331)) (node (lf 106115557073053) (lf 891787497708085256) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547813) (lf 103363220307976) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 720660608948895770) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 7674584209669826576410) (lf 548869)) (node (lf 15235080355) (lf 116558836432926) (lf 15235080355) (lf 15235080355)) (node (lf 139100905906333) (lf 1112503466297262088) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143297191) (lf 8707754990291166740488) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 147337511018500) (lf 3178813) (lf 8191246169420499304480) (lf 147337511018500)) (node (lf 7181131823) (lf 136353804124246) (lf 7181131823) (lf 7181131823)) (node (lf 15302557828) (lf 1112497969544347668) (lf 15302557828) (lf 15302557828)) (node (lf 9372026984762366017710) (lf 7674584201973245181964) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910037) (lf 3375485) (lf 8781541988576371720240) (lf 1677910037)) (node (lf 35737416622121) (lf 9298023790048298139676) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1062952878165819452) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 84668569567246) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223348365) (lf 1008900883859898412) (lf 130855843250256) (lf 88521223348365)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 936823494652575752) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985919) (lf 7305604288900155785236) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335435) (lf 3195157) (lf 8781496940485470027802) (lf 1335435)) (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341855) (lf 806232303625043980) (lf 8523341855) (lf 8523341855)) (node (lf 16040943843) (lf 9445732839631948070920) (lf 16040943843) (lf 16040943843))) (node (node (lf 1812111379) (lf 3244369) (lf 8781650066171335786528) (lf 1812111379)) (node (lf 7315234829) (lf 6346382606463792283672) (lf 7315234829) (lf 7315234829)) (node (lf 745539) (lf 936847139119169562) (lf 745539) (lf 745539)) (node (lf 13577380161132323012656) (lf 846753701934104588) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 828750302635278484) (lf 10469531676) (lf 129754184122416) (lf 828750302635278484)) (node (lf 132504104607917) (lf 8486466131094915432478) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510272597) (lf 999913478498795600) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284664) (lf 846766893925957646) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 34636696870927) (lf 1117009265149542484) (lf 140752387571806) (lf 34636696870927)) (node (lf 16711688377) (lf 9371909865326282195008) (lf 16711688377) (lf 16711688377)) (node (lf 6510338129) (lf 8707529810309797806088) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841345) (lf 7674584206371291693076) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155205) (lf 3326241) (lf 1062934181703286810) (lf 1155205)) (node (lf 15503532199) (lf 126455514972206) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567473) (lf 16577036300) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057873069) (lf 6051198665889813790732) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 3342687) (lf 891802892347424804) (lf 99516071190675)) (node (lf 130304007577741) (lf 7895990173451506008088) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 16577200160) (lf 6375989319) (lf 6375989319)) (node (lf 1007733) (lf 999876089399181324) (lf 1007733) (lf 1007733))) (node (node (lf 8043492070650799079562) (lf 15033172035) (lf 130854501072956) (lf 8043492070650799079562)) (node (lf 33538661720085) (lf 9150548923247225389096) (lf 33538661720085) (lf 33538661720085)) (node (lf 794649) (lf 140754065293404) (lf 794649) (lf 794649)) (node (lf 9372081034554964132026) (lf 103360267517966) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581552459926) (lf 95667712540696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126003273486450842) (lf 8855473100950141190230) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490641) (lf 6936696422425988169736) (lf 141302345490641) (lf 141302345490641)) (node (lf 116061638501487749844697152) (lf 7674737328758622568468) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 891803995751907463) (lf 3260721) (lf 90170691190816) (lf 891803995751907463)) (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728417) (lf 114357195898894) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826572574767) (lf 693631314603229196) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 8707863092075386617892) (lf 7822230220957885309060)) (node (lf 61027123601455) (lf 8486213928416270598172) (lf 61027123601455) (lf 61027123601455)) (node (lf 7584096337) (lf 1112497971423395888) (lf 7584096337) (lf 7584096337)) (node (lf 1728691) (lf 738671705165299726) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 774704902311346204) (lf 129755660517446) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 9150449846254446313516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 5903588682303826657288) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 753678) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123705863954589) (lf 102265050841116) (lf 123705863954589) (lf 123705863954589)) (node (lf 95509714830349899919622172) (lf 1112466082901360648) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 9445471630853560107016) (lf 15772475619) (lf 15772475619)) (node (lf 141303956250817) (lf 122055723565076) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 9445471640749164757018) (lf 286739)) (node (lf 55528894308389) (lf 131951999451166) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401632412) (lf 135798813589512) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108016365720617126) (lf 8191291192222633558024) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 774704907278172292) (lf 3375425) (lf 9445624766435030515744) (lf 774704907278172292)) (node (lf 1342130966965354530) (lf 138553498501216) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 127008023044231) (lf 9932529684) (lf 127008023044231) (lf 127008023044231)) (node (lf 9372022478413690945710) (lf 8707601870102859120652) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214797333) (lf 3359103) (lf 8707800048277673082928) (lf 2214797333)) (node (lf 62126769446957) (lf 9150593952646429409308) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416725) (lf 1112503470458011718) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 1071941381091704846) (lf 16443416757) (lf 16443416757))) (node (node (lf 720662262378037388) (lf 1008901983371526190) (lf 14898937948) (lf 720662262378037388)) (node (lf 8120639541) (lf 9298276001523035996206) (lf 8120639541) (lf 8120639541)) (node (lf 140202699579551) (lf 1062924286097997832) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 84672327663636) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 872488965) (lf 3162395) (lf 108861986488346) (lf 872488965)) (node (lf 6641602578041397330052) (lf 117659287601196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 846775145632071692) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930667) (lf 8781713103371979554824) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161191059) (lf 3277139) (lf 8781713116566119088160) (lf 14161191059)) (node (lf 33538393350157) (lf 7895909108658213191704) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794255) (lf 12013748250) (lf 1794255) (lf 1794255)) (node (lf 141303419363537) (lf 891789698207891468) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269787) (lf 11543863340) (lf 891816086486958140) (lf 1269787)) (node (lf 1080969475564880044) (lf 6862963506918730334248) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 794711) (lf 16577593424) (lf 794711) (lf 794711)) (node (lf 8523849851) (lf 999889283538255886) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572614550765582) (lf 1117010364661170262) (lf 140753327095916) (lf 86441664369572614550765582)) (node (lf 9150449853405299277976) (lf 9298167925027583557696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332689952801) (lf 6051225685288554807304) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023743073) (lf 7674638249566820237332) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1105927) (lf 3326245) (lf 8707863086577828479002) (lf 1105927)) (node (lf 15503581351) (lf 139649654702126) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241712) (lf 1112519959240359948) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057823917) (lf 7674512144379207122956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283283) (lf 3408231) (lf 8781541981979301953572) (lf 117110136283283)) (node (lf 130304812884109) (lf 9297969744653746339864) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 936847139790258212) (lf 6375989263) (lf 6375989263)) (node (lf 2007267) (lf 1152998479011479564) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 16912572540) (lf 114362497499206) (lf 1286173)) (node (lf 93091568007182266614972436) (lf 9371954888128416448552) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 1112519964743286878) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 999907975236206606) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 35736342749209) (lf 116558433779736) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026797) (lf 9372081014206750490710) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668560) (lf 8191075019440519381000) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358969585) (lf 8707754996888236507156) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 92919001325703) (lf 3391797) (lf 792721501521838112) (lf 92919001325703)) (node (lf 97318121808009) (lf 116561118134336) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197630113) (lf 122053777408014) (lf 141300197630113) (lf 141300197630113)) (node (lf 110620845065368920025317422) (lf 8781343810401557757964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 3482023) (lf 140748495257636) (lf 10268893331)) (node (lf 7449468943) (lf 6862972507520915324956) (lf 7449468943) (lf 7449468943)) (node (lf 15034097870) (lf 999897535378866224) (lf 15034097870) (lf 15034097870)) (node (lf 8121131093) (lf 936830091722391566) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384602653) (lf 1116978478823964700) (lf 9445795924111591833670) (lf 51131384602653)) (node (lf 1515671) (lf 9298122878036193493036) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 7305541231908302716936) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131196) (lf 1062971565098647566) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123705863938201) (lf 123155772080156) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665325) (lf 806232303356608520) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 8191147077034557440008) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171569856) (lf 140747421515796) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 8191147086930162090010) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 94569274638376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592315) (lf 12013600776) (lf 4362592315) (lf 4362592315)) (node (lf 8255283307) (lf 999873890375925768) (lf 8255283307) (lf 8255283307))) (node (node (lf 25840603750407) (lf 3162439) (lf 9445669802431304302624) (lf 25840603750407)) (node (lf 4094042157) (lf 139653412798566) (lf 4094042157) (lf 4094042157)) (node (lf 126458200121478) (lf 1112518860265586708) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856946225) (lf 7674638245168773726220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122774184073) (lf 3473791) (lf 11811913776) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 9372062967922403770396) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376054855) (lf 16577511494) (lf 6376054855) (lf 6376054855)) (node (lf 974935) (lf 846764694902669326) (lf 974935) (lf 974935))) (node (node (lf 846764701413179532) (lf 1080962874132160564) (lf 15838576732) (lf 846764701413179532)) (node (lf 8120639529) (lf 8265006135112823734324) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161129118) (lf 6051198663690790535176) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106302) (lf 6493974571253223391252) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483134469) (lf 3293467) (lf 936833391063072794) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 936847138179645452) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 846753699786244108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 3244381) (lf 792723700545093668) (lf 7748434236364146507923)) (node (lf 59927477723173) (lf 6420241640352802766872) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794187) (lf 1112492472791433248) (lf 1794187) (lf 1794187)) (node (lf 141303419347121) (lf 8781541968785162420236) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 50031738740763) (lf 12080144436) (lf 8781541995173441486908) (lf 50031738740763)) (node (lf 483379) (lf 9150368779262130241576) (lf 483379) (lf 483379)) (node (lf 712729) (lf 122057803939932) (lf 712729) (lf 712729)) (node (lf 16980599019) (lf 891809487940616206) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326807) (lf 1135030259721961539) (lf 122606352326807) (lf 122606352326807)) (node (lf 94905178124558541550665754) (lf 9372026958916594040896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321697) (lf 7674539163777948139528) (lf 6510321697) (lf 6510321697)) (node (lf 70926889590849) (lf 8707655917696434176020) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 140747824168986) (lf 1543626759)) (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744829) (lf 87968916439054) (lf 141300197744829) (lf 141300197744829)) (node (lf 1080994218402152620) (lf 8781316788803793485836) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235077) (lf 3244397) (lf 8707800041680603316260) (lf 117108257235077)) (node (lf 1062952877965025420) (lf 8855401009271242670104) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040730831) (lf 11006271524) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 9445732841830971326476) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521691) (lf 774702708119928856) (lf 999907975236386886) (lf 51129505521691)) (node (lf 103915996881045) (lf 9371729710346070769708) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087579) (lf 17181335680) (lf 6376087579) (lf 6376087579)) (node (lf 68727329235005) (lf 1153030364848504846) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 53330676293661) (lf 136349643374616) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 9298276029010826690656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564843680) (lf 6936714436824497684488) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358904001) (lf 8191291198819703324692) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92368171745412) (lf 3408183) (lf 7305757417884556427296) (lf 92368171745412)) (node (lf 828759099802173604) (lf 131954281152576) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9445602264933327044768) (lf 129754385448974) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192090799) (lf 6936696424625011425292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546515) (lf 3375481) (lf 103365904662576) (lf 10671546515)) (node (lf 104465417232550) (lf 7084360458003596869660) (lf 104465417232550) (lf 104465417232550)) (node (lf 102157552558725185994768402) (lf 1112519961656279088) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564565) (lf 1062930883167813646) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 837756396606275614) (lf 1062963868517236816) (lf 51131384569869)) (node (lf 1466519) (lf 9372080991117006307372) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 76974940848136) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609204256956) (lf 15972810766) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8265006124671624773784) (lf 136349911810076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557138605) (lf 1112485874110955528) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789605) (lf 7305757404690416893960) (lf 15369789605) (lf 15369789605)) (node (lf 3162371) (lf 6936696432321592819738) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 7305757414586021543962) (lf 1138823)) (node (lf 125906229436579) (lf 105564391079976) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 1112519958971924488) (lf 4228341807) (lf 4228341807)) (node (lf 1007723) (lf 1152996279988224008) (lf 1007723) (lf 1007723))) (node (node (lf 1216014783430647814) (lf 3293515) (lf 1071944679627128864) (lf 1216014783430647814)) (node (lf 3020201997) (lf 138555109113976) (lf 3020201997) (lf 3020201997)) (node (lf 663561) (lf 806241100657721370) (lf 663561) (lf 663561)) (node (lf 70926084186193) (lf 8707655913298387664908) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094446217) (lf 1138755) (lf 122057602613296) (lf 101715094446217)) (node (lf 132503030849709) (lf 7895990176750040891422) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951430) (lf 1112519963132674118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 10737680398) (lf 2023639) (lf 2023639))) (node (node (lf 18144022421519) (lf 1116998270033264704) (lf 1153051255569743964) (lf 18144022421519)) (node (lf 12416622745) (lf 9298023806540972556346) (lf 12416622745) (lf 12416622745)) (node (lf 6510338141) (lf 7674512142180183867400) (lf 6510338141) (lf 6510338141)) (node (lf 2105473) (lf 87970862596116) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 8781587012478017601562) (lf 11074084997)) (node (lf 6912548903) (lf 105564793733166) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 999897532962947084) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 9395355660) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 83418980840616371656237074) (lf 3162463) (lf 8781442902787499622436) (lf 83418980840616371656237074)) (node (lf 97318390243469) (lf 8855211858086892765208) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 98417028857888) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 114358605185036) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10404369013426366930962) (lf 12885450816) (lf 1062952873400959036) (lf 10404369013426366930962)) (node (lf 1532083) (lf 7896161319033439420456) (lf 1532083) (lf 1532083)) (node (lf 6510256153) (lf 135805524607068) (lf 6510256153) (lf 6510256153)) (node (lf 17114816731) (lf 11811553294) (lf 17114816731) (lf 17114816731))) (node (node (lf 855771900802187414) (lf 85772107743256) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138001528610971) (lf 9150666041026793046100) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838161) (lf 8707556831907562078216) (lf 8657838161) (lf 8657838161)) (node (lf 70926621089889) (lf 846758099980615700) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 6493992592248802672672) (lf 11208302727)) (node (lf 10920724719606218145828) (lf 139650057355316) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557171377) (lf 108863664209934) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 1062939679261425700) (lf 7822122132367603810436)) (node (lf 4228259887) (lf 9150666008041444212760) (lf 4228259887) (lf 4228259887)) (node (lf 1071978771065200838) (lf 1062947929356861476) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2056403) (lf 8781713105571002810380) (lf 2056403) (lf 2056403))) (node (node (lf 33537051025421) (lf 963853892469833752) (lf 1153030364848685126) (lf 33537051025421)) (node (lf 9002857885867424759956) (lf 7084387488397454164012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 1153057310265835630) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768237) (lf 1062963868517138446) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516225564) (lf 92369446043676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 9372063014101892137072) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778806307) (lf 8191093033839028895752) (lf 6778806307) (lf 6778806307)) (node (lf 141304224751809) (lf 9932865556) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1155211) (lf 3391803) (lf 8707709967489032486944) (lf 1155211)) (node (lf 828759099802157192) (lf 131955623329876) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1867988) (lf 806232304161914900) (lf 1867988) (lf 1867988)) (node (lf 140203907735727) (lf 87970325725196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 3473785) (lf 891809489417191472) (lf 14429642887)) (node (lf 130854635823270) (lf 7084387479601361141788) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698602707) (lf 1112497972228702268) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 792718200033984526) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914654638235) (lf 1116979578335592478) (lf 8707863116264642429008) (lf 103914654638235)) (node (lf 1368215) (lf 9297969756748374245422) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 693629111150690312) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 1153052355081388046) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 303139) (lf 95668115193886) (lf 303139) (lf 303139)) (node (lf 139101174472877) (lf 891787500996575240) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260004) (lf 8781496930589865377800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293443) (lf 87971265249306) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc494925f038215d44a987130e5e3eec20e87811242243c0ea83931222249444781930796113a7ddc9530e5e1c4c04081c9038215d403f80f1037e0dac20a8433024e24e47518781066e0f444928913121621fc1db8f4382a6055c74c4ea3810203c40df8415038215d44a985290e261cbc3c0888f0df7244448741a7887e0724040807f0332106c0d3879f039e498c0c9818f079602e406980d5126a25041c486fb069a33ee448844e834f02643d3898f033210fc0e4808100fe073c9318953031e161c06a81a7128533e6494898f8102261c80b819b1e79261e040819d03463bfa48fc557035204ea1dac98f0502261a176c1f108e904de053813a81db161c24940999e8633ec67c808100fe026449483b5026e24cc17682eb05de4a4449281e724be07044a985750b121e0c4a1890f122a244447e888f10f2063c294892101da0d9c1cc838d129a48f449a4529810203c406981bf126a10cc2168939236a24f20d3c529128104de04c8929076a020480e807f1d4610dc17b837f037e079c94389248133020480e8f430352066c83a81a5034e33ec03f8ea319f2026488e8161124a07bc0f88921127a0e4c2298893111e23f44888879121e0d9c11d82eb12660be417b865f08721e0c4a94099923e020480e8f43035244940cd9075033201fc75184b709664a4494a8597128a497449c83b321f6062488e8fbb006a021440b888d11420264499925109e6444a04cc099026e4a22889c5b322250ed60409297076a24f494fc42d08ee0dbc0df43b5a5223d0c94b9075124a02040e0857519f6407425b84b32502254c2c8841d01fa06fc2198437127224cc1da83b305de0a043be90fb125e243c2018911126a4a7644791b4a52f4a540f29296a53704ec94cd1cf10194a5e4a2854712414a569488924a52713e429152918102407403f92871d454a3e21b82f7251b0dfc0df528b896613b2944c28709594a1e0b0911ca50b132c02d80892507475404e5281839202040138019003e12cc93f81c10b1e10ec0df8b41128a0764490527f9252074c4a241cf9252073c490487191fa21c243ec91110f949f60e98954a4f7073c0ec897ca4f3090c17b836b04ed49de21b82f6a4c7249493189289b5b05846d65275927a25343d68952a4e7091c30652719cae054c7c9526fa49a0d32392c7190e4949b638c8726a4d71c14326876ca4a710b423b51ef8e3247ba4ddc4390d111f0e4dd92530f8549a60bb8fc0a4cf05d4733525d886a49721a6c3350699499638d87350f29498e0e6893ca47307c4040807f247123be48888f690a723bc429526188ee0db417b525f8102162c0e0525d81020cfc3a083c88f87268c3e189b8a4b7224c47dc8fd11f5496685d90c3055e3a3292bc7050ee149560e8897886c30cf41b052538f561eb44ce52518cfe0be291fc081067e48fa927c33d07360d7a926c86f11f1070e078842d037d07060e0837b0385492e0ae8e5aa4930774923c80f248b24144215233887648ca921cf8502c23efa920d0451d92054c84d523f88520f02919c08101fa48ca468c8ef11a148f638c870307421c9291dc5e10c192246448886f921621ba43ac7410f31200e401887506cd214644988fd10a123b647788ec9f0305b47c052398802064a91bc101070948d60b081531f3948ce2c781c6a4630cf41ae522f853e0a8474f50bda17a0a9c74142fb854e186431e42f985f20de417d4ac1958214f455d482b91c620aa3bbc1b30362052c19f83c30daa0e121adc33d06b51dce3bb86cd0ee548b619f873b078d48ae38f80f509f21482914c7190dfe2d0a913c7050eea489636e85fea4470cfc1e04bdd8e322f728f2c7070ee92f7e20c845306ce479444745318e3214c223cc71d049617a4305412d8d9a1b7c2884125825a0dbc092447588f20dac23a4bdd87561c043944bd597622f543e08bd884f70dac1bc827a97672ecc5ee87a717bd48860229208a43f061c90d521d81aa486e03f8043012107a61d281e902554866235845b0709024e03f82cd008a024a90bc3a70e5548560238482968b1c645a24b4780fe011c0494b4587561caa4ddc9bb13661ecc4cf460f857e024a13fc2470c1d09e613c836d04fd2d0e1d58728968303c40778593096e00aa59fc3ad0e5514c61d687288a5714ac5a38b4b0a4e2d0a295c531168a14ac5a045318a6214f459f5213849e178430552118dfe1c8a907c0370556021c906c3152417203c4828864a41301fc04952079206215a902c56f2407204c42fc8e311712006400885ea403046c06e51ff8d7213ca426c8c5109947f62ac86e8a3f7135c17f51f9920a21628fbc2e9013d21268e98848a3eb027c8e5d1cb10b147ce2ae84baa38f00dc8e38086a3e3186c171828aa3df0eac393c6fd0e4d47b61d48276912f240c44b51eb8d2e18ea8f4c6190c75479e1b3886d23cb244443a51e384de01da8f0c857120620328efc05b013d477635591db89ae13c28ecc09f23af129414551d5901a474e4818818a3a304641c251cf920620ba8e6c8312397241440d51c991b6231440a51c78426212e40880d191ea212a062c0c501a200aa8e2c71d048e0e128e1c4350e820f12113c219044e00aa8e0c3a901ea148c8db812909b246fe0308494a37b0e940f68126a377093c30851b9848e182a8dbc0f50a4146d61c483cd089d) (ReplayFast.packedGroup 6 0x472431e494184b6084249ec5b30b8242620ecc10303b201e412a831890d323144344935894615b22d4c5a9126a169c2d99194926b16a48bd859f230516a62d485bf0b6a45ca488d1c5070a125424b82410966136401585010a41243e01a8165010923be03b80750752049a450c041090521d601a808b239218ea404c8c511b519f602684848b330ea409545958b3212bc2ca46758cfa19d425d479981f214821f7c71b086a21d21e0c71b0f310d7619f83ef06be0d741e0804904361f5e056802a8fa70cf4069839f06bd1f3e35784f28f87143437447a583fe471a394c7190e511cae40c890310090ed673a816120dd071e1b7836b038d07564bc89810f6e25fa0e7c5ef090d070e45084ac834f205c44688ac813323d44044027804e253c4d180990392100423a81c3013207243e681a71681070e013894f038602640e487e303aa24a20e1c9a3131e026401381c30392069c4a784010f9a11d20e1c099004e48e44a741a7896e12cc2cb8ea30b21026601381c9096e020425981c3039e070480e81a70b221c7c1da89a1136a26f43d980990fde1ca4380853b13511c9e477890e8a53206c1dbc90511a90ed60e181c9039e40740d383b7010212dc0e084b30b2203f40df8433082a15d41da85290e4e15144cf4727839e12dc04081c90382070c25981a70b2203f480e81d703b21c9c2a289628e4f049c2a2896f01aa14ec4d34529933a26644d989b90e661c442a585410f0225844d2890f024e0364488929d13290ed60e181c9039e40740d383b7013212cc1da84b90fb61a2c4a484f3128a254c49986670b8244421dbc79f24da1f0a0d3c027129e069c0e78081039207042c4901d03860edc04c87dd129a444c49043b78f3e49b493a41a78386254c0e781c9010203c40df843312721ccc3898027129e10541be81c10aea407409381a70f02243c4c38911124a223c29441a78f3e069c93a43b581024a3a0e7c1c3076a24f404c8027096e12cc1db898f0b36254c3d6871f039e25340d3894e876f260c4c087ad12fe1c640d381ce876b070c25b84b3076a165c5a043b5927a073c3cf80270392020403f892924c6253c20d818f03260fd43ee80b901aa034c1e58939129a250449a83950dde46d40e5c8910699070e0e580270f4a070c4a787cb0769070e0e487a524be009c0e187cb0b8e263c4c041cb8f4a072492f81cf1279070e0e481c324be1c6c0138929129e263c2c381a7039625321dac1c90bb1072e29a8942838702642e192811339069e1d68726804f069c1da81c3133a4a041da81a7038626740e4802703964a2c3a484b70102007c25989b90e561e9c0e0901d01e206fc04c859106fa0de435789710fdd070e0e481a7004e072c9458081076e1f5c0e1872b876a069c25b84b312fa165c4c743b783960e940e48477085e0eda1dac3b50396009c0d38749039212dc040801f09661cac0e0901d01e206fc1be83790f1a10b467c85908e571cac01381a7096e12cc3e7859709da1abc17c89750b56448c1778f3c8f9f1cac01381a7096613b43e7854512fd1cae01381a7096e12cc0e9898f0b2e257c2a2899f0f9e13b20e5c027034e12cc39587d3246625744aa81cb076b170c04c41cb8e56069c3e9923312ba497401381c912c226644be898f039625b44bd878908ea3d0c1da497ba4ba266417c895f08ea0ed61fe83b492bf12cc4aac7d709d91f9e17791288fa7069c3e989ab0a6e25823e9c7d30a5e257a3e9c72b03b2170c2a48533013226bc3e9899a8e57069c0e484b7010212cc39585910382263c4bd897d0a662552395c72b076e009c0d381c9096e12cc7518597131e25f44aa84ed0fce15244bf4ea3810210b407e81be8e57009c0d38749039212dc040801f096625740e0901d0b221c7c07e81bf06f21cac67cc7ef0fe21abc4b8c7290da21b3c291860b09291cae38f80990e561f0a4aec95d133a49ec4b0495d92e249f44ae497183b249523d2d28112790ede0d381c9096e12cc04c81d50b2e263c4be87a51305074621787d708ed009e0d38945076e009c0e88920804f2d044d183b7034e072401389709683072404081c119f107460e4808103a224a421681bf01fa14cc4a14027874a009c06a81269347261c4924027804e006400f84b301ea2d024b8c1a7128a25042b385c122110ede0d381c9128a24f43de928124fe07640eb901d124224940788ea3024d069e1db81a712790ede4d183b70392447423b842912e248fc7a18475126624e449283fd050224ba91fc1cb124125c64c3911d076e072423b842f06f6049c1be8099247e25c43d0921712dd48fe00c912581aa120288ec3b701320e9c1d289a3131e253449087a112a6161c889c5391285268e4d189289e8710ac93043b7834e0edc49e4987810201fc7a18e5f10ff05b480a43b78fd21fac3ec879f13460724040807f1252254c4a4894d130e1c4c213872f0dda1e0448789131222242c483887f2226064c91f892512720f6419b8131076d444e1e5875d0eb618dc49783fd07d6249449c815721f70cdc1db49a3834e072404081c10b12268c4a1893d085a1fa40df894d01e214e449049a38392407492f81a7013207544d187a1133e41d638c872aa03b02047ddc36f06d606fa0eac081253d069e0e481d501321e9c0d3925f12a5069e0d3892883ab1e7c0d381c90102)) (q (ReplayFast.packedGroup 6 0x205c462888d0082236c45e895d0c7d49fe2f788a0a4fb49ec73b8e6102ae3a9a93dd27b02a605b4810527ba0f205847fb5275900e203e482880ea3870cfc8e1526380ce00aa930c53f0ae10f0639f83c0a23b173488e525f8eb218f2905d20b062d49762f782349cb7396c0b5815502de399a72dd25d02ee058c72d525d9cfa057c7fe525594fa29cc3d58a78a4a316f42b743c5867e0f12850c7510eb2428291fc4ef09e248e62e386bea467171c2775183888a0c5a3e3d1830f8d471622383e6a30712fc2658f5c90d72234435513989f21ba2478c8f10d9144d60218181015a0392898c3b31b6d44b60118232907f232441f49ab82aa399246ac8d5120a26aa405c8e31015447635784f49d47043c01880bc968315b44dec9a911491f1e3e391329347235448288a48f8f1f1c25e89bd1682268c26884cf1d4644743ac916f0f9e45b288ed15f22ba1f3e2e387ce904f2414413508d86f611c20f4c0f103d142160268482a03b204c4d781e29ff3012c2434fbd821e02f27a7c54703b520a647a88289e87029c09f43c3867e0f0a4dec7c71e8626f2417c82f120621027a1c7c7098a268a751d1570eb2458a423c88d108d39e667e84ba99ff1c7c9494cfd8c52189c3744b418ea21d4c8ad49bda2a21d648a549a39ea61d647a64999888a077a45cc859229a133c7a54859898a13047a748579032454c266914c9033130c26091648f8f129425188571e8a44d4267913110b23a943e39077243e3ef4897850b103215c445d88c511b626f431e4819a43e3ef403f814f02ba024480f801b036a26623e3c7c710ae44b47a2913510b23a9403f84d1226e1294251912f103237dc01d920901220a4c0a7863d11b2238c45c856f1d4616f489c48198536014442c8ea500fe133c89884a5094618f446988d91206238c40c88b90b6e15bc0a7816902ae3ef480f855d015a051c0cc899585c2026a4c7c29b0c792166267913109a244dc67e8cff097a1294159863d1306236c0168037006a23148608fbd102a1204241850d0a1e17dc04486e9225e05842ad8629203e020425d485790ae0a4c15482b113464884866485790ae128c42c921f132a133c5a0898f22ae3d0c7e54b4190ae2d0425e85c909e6215c42c8b41132a487c2688ff90d5e1dcc51c807f0602129416980450122053c0be8e790c7a40c48b791c5088e447273cc4d111aa241443282e1062e111c8428e789ff31294251916d22ba3f4431e8f4382ea40724cad21f094a128c7a98eed0c7a236447188b9132a3d325a0c85910ae1f1c25284a322a218f446c88e31172452c90f8fc7132b05d47a1496d8b9625b242cc7c710b22d044ca4dc98f26165a67cc03f024209c403e4b4186020b5c51a8a3916821abc3b94b4186020be44cfc2e1145126562528f53133e38e24bcc7890d15253637e877490b312948a88ead129e452a42bc2971682215c0b7816702aa11140a7894d00fe3d3426784a505c20c5c432890511aa216431e898f051a40c47e7855d076202b40a5473b8e760f0a42bcb41029e253403f87c721063c644ca88d311aa240c482881910ae21944bc8dc9007602425a0c29719f2460c22287c7097a1294251831710ca241446a88b50c7a3d4c8a884d122da456c2b785bd0b3a2d0267cc7c721063c644ca84d111aa2364846890511c6219445c8cf9211e111c7fc518385c23d42843c59d09d925e64bc8ff985c20c5a4bcc051099e421c268908d088e423c3c485c7099e421c25e82e1133a026c7fc81990aba165a4a6c94d12f205bc0b58eae929b268c4a68445230624144328317094a471431e88db118a205404482e11c7147161708f52a307129446a880f0c7a022475a5085894a45bc4ce90850c7944761d9899d07ce215c4818886a227168c2b7499d894a2672842d20711a5407646c88e311723d0a09bc4a3026d3d0e28585709e7b17242774ea3897a128c35784f30b3a15bc8974e79a0661abc81a4cf9897a128c35784f30b3a15bc8424979894a25e48424b418f9e45ba4dec293055a4884860488991c622224d1c2b1055e3ad24a6c995129a39e248ec88d102d1f1e25284c5123a1f1c7a98f450c7a234c481882f098a13047a789a31e3206d478189bd02c63d324dec4c509823d3c0da8f030332128c1d9813c9373057c04449a391b2238c45c84c513463d324dac44d03bd26ce3a184ba935f238c42249ab90ca0c5a4d4c90511691f1e26284c3123a130425e84a509461f1c7aa8f531e9e3d5c7a287890c7a3d3446c88e31172268c78c85cb0b2e157478189a782c616cc2b749a38946268a291c71f0a4526961d98a6a934716ec4d0499d87660a3248ec297053644d23e3c4a5133a18f446c88e311722354482891d098a128c7a284471e9a16e42b585410f8d26860b7856e933f253c7a6499d898a3d4a4cdc16b011126662ae8146931f12948b1898f22612656252908b20ee263e158863c930f00bc0434983894a257a4c0c71f0e36166a4bfc71f0e3616424bec3750dca182a4bdc27100f125e6845894f1cf125d60a9890f014e4a6a41ac8e3106925c6358868a92db1e242cb4963808201e23b0c7610ece1ba24b0c2f70d1d257e4a1808692bb15c44aac5ef0a0e12124a9c2bd0655253e3ac82bb02ee18f44a6d1c9011111b640488ba88bb1174236838492930d0c1a0802a9287) (q (ReplayFast.packedGroup 6 0x11404753938c424aba415c82b10254e464148832a71f0aac043538d874609da9c5c4cf0352028246fc0dd0e1e037a08cc11911bd4e2631293878c461ba29c2c0dd01be1c3c91853838e1a0d829c0c0a702b2247a9bfc29f25e54df602085fb058209bc243823104661c3c0118073023604841af52f38c3607fc979537b8532186c4c3891d03854de630d8898a6ef012c241472ba5fe1cac0365373899e4dca073c02904650386073801b01c14dd62af86e8a69318841609348a6e706a404e48f391e620329b8c37904ed4dbe0209332a6db240c03948f5902a203440091d311e94dae005809ea6d317ec4505367806e07fc0458911a3c247c208cc6ad09b6188403080412666120403b84930242046491589110f260bd434548df80c2010499988a1090201dc08d85f504d6182c46f536591e24d8e40d880f01114d863fb9358a6bf0b1c5a3535d8d2219529adc7490ca94d66406808aa6af01342fd8486a6ab4d1416853538fea1fcc3a0c7350f3910d621a87410f394d462f0860aa58f475c95c48d189a24b1a1b3c8d106cd4d3e8f0828aa68b01349a2534d89f214829a5c62126931ab432b52ff89a24bfa9a3c83509594d162fd8482a687155409f53418aa215b28e8c12123a14cfe28e8100a6471544991533d923a021246fc8df092d4cee2fc865b0e0e121a48cc83f12321e0299cc7070ee14cde005809aa66b011415f808ea667018403a5331814e057409d40f7870a03dc07d802aa65f20d440f809ca65b206c04e532b8146472c14553298e9e1a843205327804201d2992c1ff05154c8e2cf856ca64313748f94105820a01b298fc481263b1c2c2ff42178072085c4aa80c0a637018401553198d2218ea98bc74f0d4218f298ac29b26270b84988881b013d4c468fc861905c22264009828aa61f037c386822b073e48c2986c2e123ea49ca985c5ef24294c26981828aa60f22cc2b65305a53a01ca981c86103854c060238090a5ff01448fb52fd82c2022297dc79d0fd94be623781f4a5ef05ec96152f5823601ea979c2ef05154bc634785950c02144c24652ef840600aa976c5550279246e23786b106612216442891aa5d705cc01a808aa5d318f4973c4ab0add4ade0bd92b6a5cb17dc2fe86e8a5c7157446452e18f121fc296fc11912054b76285856ca5b7240c03d435580920d52965c11b25954b6602092d780c201da968d1cf0aaa4b4409d52d590ee2452969d1cf0aaa04fc968c01110f14b3e2858572a59b15547a152cb84de01ea964c3b1051d4b1e02892c585de027a961c0ad028d11a622c8468a58300bc04252bf80a2027208ec2b3130d045608a811d07094af626d8492a577013c04e52b980a2027a95bc0ad01bd4ad60438001013d4a6e17080a0a4e7186491ac2e1051947062cb91b58e8210d41e14dc985d2477a4b6c1a9123e242e004809c921318541748670920b180424a490384d609cc1c248fd80a220348e9809e91eb027c005828a91e7474c478c2e123bd238e170809e8eef02043bb48df89f24702466c03525351f3e26e87ce919313744b648c589ba372244ac295245d22360ac92348c1f01fc30746038e2a180a390c7110e411e0638987808f071c4c3c1477d8e261df23bfc7130efd123623d848c86930cd41a4434b866a0d2a1a7c335069d215e20b91b48e770cfc39d481990ae12fc40c4885912a221242ac89510a91b2647e86c890ef23f443b4861911a2182427c88d109d20e64468838905b22344164823911a208a44cc90511311fe648287f89077232441d48bf921623c2458c90b121122be48588cc9117231444544f791c613da3fdc8f50ff5227e47a88b090f3240c43c47f792061fda44ec90311bd226e48188be8d9323cc36444f7915e13da256c89d0959226644d84ac90f7227c2564879913212b21b3c87b06cd21de43c83668ffb21dc1b340158ffa00523fcc7f900291ffe3ff80148ff71fec00a47f78fee00528efc4cb23bd48ee38e92728f3314043cc52178e3a48ea59fc719167d484638c9210a4271c6490b4b438e322d0a8ddc71d242509fe38e827e829302040a44145810205120a5c08102950536040814c8f2b1c6c3ca43c9867e0f221e3c33f078d1e7638d879c8f2f1c6c3cb41478102051a04ac07f0129023e03f808e8e471c64391479b8e361e6a05bc343016d0d7e19e835e8c1b1c7430651b98e3a46ea308c71d0c21182638e8608a36f1c748dc460b8e3a182a104c3410411024603f809092fb1c7c8db451f8e3e147a290c71f0a41149638f85248db71b6c4be48c391c6230a94dc159014e4a6c04552b380c2478e01f91e286ab0e1408e835501b94ac62fe8486a55f136c25d52ad84e609ac0d992ab83620e12954c11b254f00f403a52a58a0e1202472c8c511c94a8e30c82a710e94a863bd867088d311a494ec05d25394a7e22c82f506614a7602f8384a52f1854338407d804201ca03dc07b002e01f294ac7050edd4a4e3ac856e8473044c2db81e2846308e400e8230a5231c143ba528f88e20e6c1d280dca5170e7406e528989f6158a42bc857098e13248c052878ee629ea940c46d0c7d3fee351916693573fec0b589aa9ff739ec0af8ffa929b200441b48458fe225343f94831920a20c2405c80b10894916922816302de3fea922d09102aa40da46dc1e3116b491445a4817902a) (ReplayFast.packedGroup 6 0x186415283b3095a21ec41a8801027e003ca3c54fb859e0252a7cc55502ae04eaa7bc16f0b4a154494954f585361a8c30c84e9134618eaa06c5511136474c2d293a50346013ca0654f38566021aa6cc44d29b153c625282b90c7553be24e8fd0a9db01d424994eb81ea23baa74c56f267b4cf445e54e78b8e1ad4276549da93a022aa72c7070a21538e22f832ca9c3117c1368332a9bf5274044477d8e5e1df2574c34705522ba2a6ec15f12d9536e023848680ab015440154d98b86078aa6bc37b06d604aaa6ac4d509dd4eee014823480e74eec03954d38082121aa68c1a9257d50be15a808a950714d45414e938e0e1db221dc58b08761e6a1ccc523285e148206bc711073203ac43b40c981ae032401544e789ce28c25e2d2e50cf92d8e15382a322892d760538035178a04fa5adc2a7054a3a4a5accb5916d22d741e68b6296b32d645af83d516b52d661e883dd16b1470e8e1868aa99f03cc077802aa99b131404f54cb914613a24b6d1cf23a6133c4b654c98d5251926b7c05100b635baa63c0f9005553163028498978b20d4409808a95bb12d4257871d0e361a3a56cc051013522c6458891295ab2b745e28ad50a8a2b625e2c54b0a8e2f1256ec52f0a6a14dc56e54c3860e08f45ef54c1898a028255fc05b0996028a55ecac3157e18d455e54018de25002a5fc8fb11d552f625a84af29771c7438d8684a973018c24a54b780920372a5ac067129152ce18b943523bd52c69c594afa39a247a0e7c8090a0e073aa56c50b293d52ae30a84c310f152a635184e8a507014494141cf839e18ea4b8c78912e1529e1538088a94b0acc34b863ca947242c09d54a182c2155409d549f82e64f7ca4ed2030ad9526e0308492a93315442608898a92f203ca4ac2a7010d4cde14d82e1062e219443191f923a64cdca04549382a60acc044547b901e474ca3d8084a92303ec0788074848701d403b824323d9523e01d93f6a91b1dec2bf548b858602524a1c94301155226231832ea90f15740da8592a90b4a7403b448d8a2e4c8c2cf85511166225c44d8879091a19a42bd5483a3a24db2998c555266152062859322a8ff069c274411f823e51f61a980dca8f7000404e54798c320a3a9efc03502e60212412c10d02a2029c05e882523a6473c9ef5477937a13a2428c79b0f2a0dac36687248e7315740a4424980562524124838488a7214422947378e6e1ce425d5475884a1dfaa39c017004608daa38c2e3051951be9148bdd090951b63f987f10dfa2d0aa35c73321f551a6397877ea8cf42a4856874f213551963108658a2271544889546389ba12eaa30c0370572021aa2fc0010109517621d879ca8b721e4469863c8c1f0114307545990a621ca9fed3fd2585515e28787c2a8ab1574a29c18125855146017944f82da0212964d1f9101e18641538899010e153c00292c9029551360b085550ad904d68fc880f0c320a9c44c8089010e04d4002828ea89712b4a24c85f0ad5511e0bd81b525854e1e32e86570e6e4e1a9b0c29f03fe4d829f2d3230aa24f92a22c1110179510e2378332a883208c45647f9814e1fe2a1fc19b0139213e42788dc8f4b0a7c3d2421383fe084aa1ec3b70c7550ee017863b2392021aa1cc555113150de01a8086a86b474c43154338bca17840158497092a13643cc497b823e25eaa18c00b281150be26c8494a85b15740e2542b84560382a14c29b00a249cc17088011042026aa13c29b09964c32a12c823038544d60239134a8474d1c09f49b393660f0aa10c5550c322264460941f8a2e15f29bcc4c926f150762f086e8a80b501442181dca80b20c48fc94050275506e2ad855927d55066404887aa82f156c25d54158c3221e2a09c05b09960272987c3b7108544d60569135261e023a996c1132659504630c889884971784125821d0411503e90e8480a81b15f428984929cf3136c73c540b85d20282a04c61905360a2aa03c61905154e6e0a5939b028d5016007828aa3ef13448fb54038e9e16f42b95401871e1c829ffc2ef23bd4f2e05393caa7fb10cc0a553fb85de47d497953f991621d6a9fbc2c724114fd627c8510a7e704b431553f185de4caa9f7c1a30b4a4ec29f6c5610abe4fae2fa85f90dd14fa63c4859aa7cf26a49a053e590be12b29f1d341274a208c45e53e1a5e6472c8ef53df80a204da9eec19b257d4cb602893b28ff311ec02d819b0ff24cb200ac835002917a612585e904114f6e2a78878a38f09542f791c681fb03f429251eb8c2a47aa9ecd1cf260d4f5e2668878a7ab0e7c1af482d905a22f29e9c52d03b94f462808522a68316949a053cf815a052a9e6c4bb02961d0c1e14505815e1464282421f843e00aa9e5c19d2793155c09d53c78c360a2a9e2c04d0ac2157c9728486a7874e2425d53c18aaa066c09d882f905e0772997c55503364cbc09d53bf823e4a729dec0a501794eee0118234a77333f499053b78c320a9c14791e101113ef62858fbca76b472c05053b3834616ac9d8d3a5275f07749d6c9af103d4eae01f8074a74b133c9d253a9824a26fa09bc19b026e02729d3c0a701794e960d1809ca747016c265819b02a64e8604e91d501094e7e310932181024c829cec4d909754e6e219873aa69317ec9a453998b4615aa8ecc2e103fe47629cbc03b012102ee0ff8295042202ec3fd5395859a)))) (q (q (ReplayFast.packedGroup 6 0x1694a7b88b5133158de44e8862ac6b05ac0ef56338b7a3e0622481de911b05ac0b88f9a845b2234116816502e63ff2116c88d1f023e2a10fc22d043d039e00d80e6a4f70cf41a082369cb7020c72d927aac63065cb078192ac5f15540b0856eac5b0d5c0c4962b88c6104a7cec4b50cb13e667ce817702e63e627ced07902e23e7284fd08102ee427ab14c5550aa236eab13c5a10b72389ab12d09b02e63e7ab11c71d09314f1e0ff93c6ac4305b49a0561f854637f29ebc5510c364f5ab0ec5550aa240e2b0dc557033a04f2b0cc343067e052ab0bc50729bd5856056818300920d5c07253758ac24dd2a82c5af2a09584e4529506ac2351fc042560f815a0532b06c70d2461582e205817f0791582652b866514bd4a8626692a0aad303c4093553f82c654faa61c391298550ce36b9432a6c300dc9b047f989961fe209bc151026d4cbe0ab932ea783055c9e0530d85364c32988c29b2621201614a8804a56b131495a53b585de4ed2a96c2972ad14a660b0929896bb05645ae5135a26a536aa13c05b284d4d9e14c936692131a5c484494180662502926c38f2499547e2aa951ea67f055ca9645978b96165a253c013094d2096018882493730aec4dc411f807a047a27bc063267d11f623e84f6a4e70a6c93955ed8bd657b2a88c03d2a2156561c795948e5f107439755838846560ab03c4d309dd540e3789502ab271354a7354c589b65312a35c42328d54b8e0da92e2a59b057496643fb87f6564ab02c047090133fe07a8cfe8f331c7c3cc560389621962b00c61b051d2a8e5508a7d0f6e2a8aaffc463066557f626995d2abf703c40e255f989aa17248ff55f7889a0c5aafac8d30c7d57ce2a8857cabe3018495455ef83320532af6c7430c5557ae333857eabd30a7c98444a9807a4aa408d817b25b611a425455e7807a046c95b49bb93761a12af2c5e1236d54560249514abc716e427455e18b7615b24a0c339066a250296fc17f077206cc0a252dba5b601d496f8076a5b7017c02e91d125b5577e0da855d02fe051aaeec2cf2411576e0c69396abb31544a4f55d78012210c41380bcabab16ac28b84c70af9574e35c84f0aba30ba490755cf875a1c92ae6c6a32b970accae4d549034e558aae3c1b1070957162e09540a9630ba4a5854ed8076018426994eca863228c8e988a523f20b84a1888e2ab87034442d55c180a24e92adfc5510add4f2e0a893caa74f05449d355bd89a613c2addc7010e4556e64d483b70ada12ac31d55b788f615442638878a88f1574a2355b5a6721952ad9c5510ae156c60b094deab5f133ca0655ad80821202a97c1a3099e16942a8952eab57053c9f751d9899e0272403c043011d201640291d3100e47e48ec51d785c2475c47155a989aa13caad3c4f90a3d56962a893d6ab471acc8ed53b18556022a442c1a327611a36442877e8d0f1a342588686a49b56549269400a8470ecc30d9422ab4302b40a252ef80ca4bbaacfc5cd09e541ee7fb81a920f51d76398875cab3b1be41a6527d9cb649f2acdc08100fe063a9eac70f01b24f52accc3970e411c0e2118702ab2f10c417b55958de20d2aac9c39b2b231c24918558f8fbe0e9c936558d81e206faac5c2a11d0155de04095768f031cc487d472f8f4e1cbc3c0558988621a2a9b6c1b703724db2941c4c525064b021f9c08107e648b2ac3c1572a395616489886f069554e690391cf051a0a24255800f027d4ed626893b525e5543e26895389097212c10a52998aaa543c94c8088ab071ccc3c047038e6615dc3c043a18e060e82ac0c05700b221da963c80d23a6205440092c688a70e44229825e87430e84394557f87421c0c918557d8d6e1da432c557b934618f2abcc6b30d1555de2189222aaeb003404f5573854e022a9b2c29926c9526e269949aaae31c04298478d849e0bf22cbc78d0372165aab7c37b0a4155b659f8b4500f554bea97857c918f208c463556b8352247c8e68abeaad315541d9951f129a51c2ab3c3fd08e955962d384e8a83f1544a0f556382da0222ab0c03f06a209c4117555f862a0e4418b555d855e05dc044555b8b6613a2aacc1ff23e14e3e01b938e80ab096c155831880a7014c02a555780a601b2aaac1ff051d554e0c0921aaa9b4bfc174954c9e7b135479e54d1899e5342aa8c2e12a9f238caa6d4350629550e0229542aa970b8418a55498b7613a204dc06d060e026aaa3c04505924822aa2c44502de08e2aa1c2c9011d54962239524a8e3186ca38435b873e0d6aaa0c10f03b925ee01f897aaa7354e404f553f8766186c969553d937a15baa9dc057033e0272896c017225954e641088e50ce154de0118479092954d633788e790c2239aa99c4d3237d54c62f08608aa5f231c411809ca3c30a7c9bf91e125d554b62aa819b027954ae01d9208aa530ba4a93d20d011154963a983e6895306cc0fa44a7894e0044254951f0766548e41b952190020a3aa8fc3b302c604faa8ec19b03be210c420883123a6028404d84a3001204ea0d8c0b10362051aa8dc39d06b554660c5808eaa2f05bc4cc551586ae08baa89c18908ce104aa88c0ab022e038aa87c161027554369018088aa1709bc1995509a8fe4f7aa83c5a12a0b13042745503871e0d3aa80c23f0c07176c30154ff89861a5427443598532021a118c233046208141ac86e8a9fb) (q (ReplayFast.packedGroup 6 0x18ec4aa856cacdb02b41de966caef705bcbbd57998bfa14c22f3c5e70c1519ae335889d11655e5e9018572af2b2034a4a427f84fe54c423c8232af2717ec9bb5347808659ca427c557268e586a10ac84f04295e461618b46af0707fcbc1578f893a367abc6c5072c095e2e2dd9508af131a547145361814e4d82bc3c50708fd5e161d8814caf07029c1d987fb10b65d8abbfc29d2efd5e06056966caeff0eccbb147158aaa055c38a56f78e9e5bdabbec1752ef71d642b952d58bc618aa0fec1fd280d110e22192d4aef305cc9759757aeae204abbbc04112915dd6257814caee74c0401e807501aa5812bb8c29f010d50be01b942eaedf25347a1576d89364352af4c61b03fe57a2bb5c5e30c561b342ff576989363afabb3d2d1116554d624d8eb2a78f186ca9a93c6aecb141ca69576383fe5802bb0c55702b65d7e1d9952383fe186c14e95231e855d761a38214909705c41a3884b01155d6e4d196daace70b0cb3957598542084ab88c2a52e2104e64a68138992f325c64a8384aeaf217ca405755807e5c62ba9c29d1d495d4614e8c2e86b70d6c03d502182b24082b96c16d2e595cfe0a990489f873f0c0b9973ea4bb0a7c15190c2a487490c0af81771f1507f60fe925cae9f0a7c66f574d853e3362b91c2a72e455d2e0b68fd4ae9351fc0435747874a049ab9ad7351e3605ac7a34dad9b5a05b40a98db8a27f32cc0b68cd2a04b04e409e800f09560a3a136c26d02be05dc823426da04a058489f40e784da039aba2d42d02955d0e20180e284db09b413383849217066c48594f8a0ff41fc0b58177213941fe83f816d227d5d068a38699229109361bf836d024d0926124824d070937361518dccae770db4b9d573f82e244fa7e1cfc302ee3f82b9ec16112d95cee1b582fe8eef1ddc0a35739827e003c1475737858a19743b59386ae6b05b40bb8f16ae670ec4b0757318312118c0fd572f8ea6444ab96c153208d5cae056972982f60372b93d09d02c24002b92c19b29f15c8e14f90cca91b0a7c8344dcd853e375a6d6cdad1b992d2626885570352523259ecb49169e1ec459e57218346504a9dfc03d00ee4efc03d442f885e1a2a446c88d22755c5e1799716ad7f0d0cb5f571f83064b0ab8ec5c709e95c6e2328332ae330cf41a0822eae2f0bd41c257158b3a13d2b89d24701095c461d99479001e04e2196c46506595c3e0819510a4ab1de492a87ad0f662a32b43c6cb0daa1c6cb43570d82ee057c81b570ba6a651b45a186cd0f395c262b184baae0f153c0a6570588de1aec197435582f60d52b81c7490815254e2318952ae03133c43c568b8e9e5a2ab7fc023003a01d2b7ec85f0ae15bee0308496adf3306460b8384adef18543498638adeb05c489e5269a4d23f7ab79c71b0d0d5bc62a8856aaddf3c140ac8eeead430d5cb5056ed895615aab75c4af09e137ee2a88dfa86ab02b41aa56a1ad425452b74c6930c2a5b92b73d447206d5b963a8817112855a2e349968aadc705c404554c388c6530ab70c6bb2da958b615e962cadbf1d243bc87f0adbb185434a863cadb7185434a863aadb30bbc47ac8f5010d5b5e9ba814cadab173427a536b810e2054406880123a64daca0356d38e7646d43f856ad833207e2b1fd1d12609530e15e833287cb530c1f253598766057ca9c9358a4a305b438ac74f24a11c4e38987150cd554461ab963ea4635ab429040ab8a3e1b4427c80ab2a220624918466daa021cbc33653d38b5659aa293c52727a55b460a981dcab7f1694adf56cf876654e2b66c2dd2ccd5b2e233817f03ed5b260b9874f12855b1e34b9186ad8b2054472963cad8711340f156c1840a00aab5fc33d01c557de35095f6ad7b19842bd520da41a53cab58c4c32d615aee15590ccad731a948d756b7a97a2602a8cc0452a315ad6088815d01795ace1d99470ad63185433756af88da1902b56c4f901bd54661649518ad570ac43ac8640ad530b8c30d81ff26115a9e3ac81630add5a963ac9652ad4713e44be80dc91b71694a7b816f11b55a8601494b6ad3f18542648878ad3b18542648898ac93043cb24545b85621d64a2d4867935e219ab4dc42f0f355a6625d96978e860f1a24cc60709315a560aa83b32c355a4e20280e0ad2308142f6498f8c32263ab44c4452d11373e2d08dcead1f0ec41f3568d8eb25a2e30a863ca5d30ac43ac816f25d15a261718297062d4f3e0c093cead0f1dd43f656858aa25752b41c55529555a0646980052cff481ca0454238aae508ab3ec3dd249959ee8fc9406acf302c40155677867a0d0411a5675800653e2b39c18d011d02ae01e81170156037ab38c27104d20e12b37c3b1052159b60c1814aacd7145cb2251838562460ab34c11701560402b33c61905424c92a7ec55502c653f2b32c695225159062aa9640acc71a7c89556618d3a46b2b2fc5af127958f630d963cacbb05544cc5659855a202430c965923d1596e158925ea3d30a6c8f45659900221341098309264959362aa964cacaf18641099655909e18fab29c1e3116a15cab28c2e30ce1516e30a869728b5593e00780c0ac9b055c2b6564b81620532b24c16703c5591e14b8155076651c44a6961aac8b06742ab857cac870edc432445788ae1d843f6564182aa53f2b1fc0ad030652dab07c55d2c1d58f6171866eac7710b4238563982de) (ReplayFast.packedGroup 6 0xb2cbdc430580b64caa181c37306d20cfc19e840908221da423b427584ea0c0c516830b14690c0e182830314ed09d65148a3f061e2922091c87d2a8e025c180887d06ea0dcc1bb812305ee31fc0df95db04ea32cc62d8c9d05c2066c4ff427590fa048c63f892b168e0b3c13a8c1b06ea0dcc1b48377192e346c63b87f9196131fe0c2942c9837025c494892b009e126c62f84c505c2238c5f7d1cb2ccd12860a895c484eb048c495887d168e0b3c04b930b18fe332465c8c55007223c4b2c8820824721f460d8bef094232fc04b830110fa306c5f784a106d20dd413a8c0b012e0ddc1b4887d1836048c12d89c3021a32325f7c37706d2048c04b8cb319022fcc086830106ea0dcc62d82f713370b844e344a190fa306c1b48375012e0c0413a837309422fbc12d82f71336315260dc04706d20ddc19e8343031a5ea2250d30106ee0da4091809706ea0c0413a887d168e0b3c6698929009e053c0c28d0117da2fac60d81ff0aaa029c01c86190d4616ec02392152f3617bc3fb84a129e9340612d81131385334e04b8293052a21f404a818d030a053c4948cb319a6327464085bb0aaa4b7402788b323a6473c09b8c5a999b0cfc19e8ca594a629841ea8a7a940350d48c1487d812e3314180837306d211c443e8d0493370b8450c487d812e111404b830106ea0dcc17b8a3f05c231c2141c4ab0ae1085610a863e812f21f46628283012e31c2495c07f140124a603f80471291025e262892b012e066c0a992831336329449480850002000c9978c0a994b0a4cbaa8ca3054e337a651c2b92e9d2c1e452947b1145266e495809702a6022449484c5033620348e9809d009e022440989af0b820774081804100e924a604b819b1256054c40684c523a602740278813135e4a0c1b98377025e06fc1a08343125200acae2804b17d5025e24d80972f56025c495942d029e266c40691d3160e30fe1ba837306d20ddcb7c4b07867e0d0c0289283274a06640a6855d1a91266e0a7890f258202245f58c1b03060aec5fd40979256025c406899b010250b40a78085011200b401b8293196a5d54666499b9962518464e9755057a0a4c4cd8ca2812f474c262833f0686025c04e93a503322c1c6578061187d025e0278097187e32c204bc04f0016481c495837306ee5ddc04081bf054e501c04b8928987f0204bbb4b07994a2c1c6894a03857e5d52495cc431256280c61f942d2f5530fe61f97aa9407310c4958a03285a30fe0c08be58da61b9c571c5112c092b860ff80392eb9280e03f803b196a5f024bbc2c3032124ae262819b125630ec0ab85552f865eb2495c37306ee04bc0df89771255280601d8cb492ef054405c819b025e2774bc88190925725dc03f819b098a1b843698341067e0cf41a18ae3007624ac5018a010056013c04e881b23a6228c58e8c8d2ce61dd45708d00963b26a426285bb02ae1554aa488990c5e15ba571cb1d191a2b8c5f54b1d83361314021849f181616ec0ab85552f86210445981dd0ada040c28396be95c713140cd92bf23a6228c40d89a900a216ec0ab8555265e55242b780110c5e22624bbc19b1a7a25dc64a80430dc21b4c19f833d14062804b398d070eea2b861ea8a1292ef01fc26280a712e64cbc60d805b007632d468d4973af1a20923fcc1ff00721fe2256c8a329fd0a160cd89dc8507331443e837306ee5edc61f812f037e58646118be52f7a30ac0cd84c5025e0cfc61d85bb02ae0a0c14283b3185e0b144b98ae1031e2fd424d8c32850b2c7457182c503250a0e2aa819b067e5d44142933f12ee20d440f84ad05060282142c2930aaa055c0cd833f067a0a1414092d12a3a22cc21f97030add2f96b0c8c23033613141b98377025e06fc19f8be51256280c95f83b3104630bc16289fd050a30ec2aa81c2ac3331c426297bb2c315f0e8e991cf12155eee0008003005a00dc9978cd305825ee2b0cc4c502a6021440691d3239e242c69c4c3faf6e21f466297bb2c32309461f8caeaf7f141cad64c3f921e203c452881310be05940cc80b9067e0d0ca16814d032e15741628c3f18d631b4adf97c52a0d30fe2a78165098a068c69b85bb2f165f142b74c2583320cfc1a18c23184a068c0a6855d187d5866bdd96191846309461d84c501025efc0b497c2af8b1d243488f9caf7f4afc04e8be5009e5ddab0cd7bb02ca5efaa16c37306ee0cfc1a18145285a5862bdfc90f2f7e204abe1c81f2f7f26bcae254638c42518abdec2c12ea95eee6388c912f6a310cbdd9777010232babddc4c500c25efcbdd880d23a65ef4be0c49b19495efe24d8d10af7b013c19f809d274a0664b078d48af7705b4ab18085052600dcbaa849b19995ee61a0833d0bf608dabdbc87d291e5ed61ba837306d20ddc24f96f8af670ecc99f57b18eb22a0264dc1a919355d561379754af5f0d1c1d98a50af5b16ec42088b303ba150c2b657ab893e2fb298dc49f17c9339624f8c0a996b0d041a1931a97eb0d041a1803d2635072e1e681cb10ad2c1e2ae814c95ff2c1c1ea8afe90fb32d4013887d093e2fd243ed77700c2126c672475d8dea1d721a6c6f50e62224c447887110fa0d3487d80b9025e063abd4c12b01b95e9e167808eaf4b029c99757a3a39e547abd0c0df073e03926fdcdfb1bf136beb418daeaf3f0034a55579d90820772bcdc8d31166))) (q (ReplayFast.packedGroup 6 0x28aa94dd0dd09ba4964833830127ea020c14c8089101a474c97485b921de23240cc929b1e614ba64a28a310976188416a45c989ba4964833814f06024fd42ce85cb0b9243bc86a86a509d2229440792e91d1a0a6404452e980fe062c5a384bb0c420b4a92cd0dd286a43549fa94a11d1a4964ae690eaa4b34964a508e8d286a43549fa92e921de1a94aa488a5101e2182974c62127ea1aa43b486590526558c406932123a6473c805890b1e614966a508e8d02da50d486a85bb060213749fa90c324b21114974956321d62054409880f0c4221a44d788a503c613a408186910d4a43bc3c4868b05ba0c4c12a806b00f63782974c5bb0d46552445289a9076e4ba2a50c07f286a435426e8cdd19b2528431084bb093e156c2ac8cc91bc1528686a85bb27ea43aca3dd30b29e951661678769299150d63e791dd21de43ac86e861926b23cc2928c2b32ac62054409880910be4c5c2559250a7eb3cc426790e5098a43549fa8f3d20cd4fd679884c521aa134487695a32176437426790e50f9e43bc25285bd089a0b849ac90eb0c424c84ac3900aa6b30a6c17093172c8657da9aac44d266d4cfe24f90d4a607228498e95aca5af4fac32a428199ba3364a0d413f82c21554b1788b3117a473c48e8c9d01120004001813f29424b5c86a82811e614b9e34e84c309d10a068e984c50502027a96bcf31033606a48338f3d21c94b261e387452d314b060c29542a56b066ca09528381122054409880910be18fe973863ea4ab00f496d524d852a5aa2055c0ab0a49480638093f4a3b31edcb3e51c786965164130513fa27e471c5d687b117b1471e3d787c5177544fe3e087bf0f522ec211bc04906ae08da6aecea71c9605747304d1b8f4229ea683d2551521340631185ec99a759ec40d4cc9a7d62282659c74f12bd32c665896251cfd32c66588ec902ca3f7a658c16902da394a657c187272d32760b08084992f16f4b6145018a0203e405b4c9180a2476263fca23143e0c2c50c48618532558a41cc83910c25ce262dd7b5256604ce24d8d148263131409a881b0c320a9ca4a8089000a0004003809d026204cc9819478984b203c26282a7292a0224003814f259104d64079495000e04d209dc8310275306e01e833d0686046cb94401583fe0ecc01c80a7094e00549664a45800a47c24f3c03d240109d62ae833f068609d2486c4dd12f1241e0c594fa91630a64678487d99b24dfc6a943ff867e0cf416183fe8ff3206c40783588b8b4a9404b41d39aa2074cbda41d786ea0da4bdc85c5058209f20e9c1d303ad1d76a1b80891902053c90041d7a68a33620e9cc71098a075c03886e506ea0d0419f834304161fe462180370eba5d340ff8087102a203440091d326fe354c31086ad10fa34140e98caf010200ac65a804f0c1a027c04e82dd03325dd434441d382be074c4b684dd1a9121f623182c50666471c32b41d3806e1b941ba833f03a60ecc9ac8c9112720b745fa860d0d111fe69cb95dd243e05f46828c9103a632ba3aeccf106ea0da4105827718e2075c9c7880d23a623c496b8d148eb70bfc19545c586820cf42fd823488131444a6d43ff88c6102213ac1b50299075e24f8041187d074e19f833d2f5d025e2d095d880e331c404b82e100e1074645288a3101e474c95a41239846066c612407180e2048c04b81d105360a6462441d1812e01c40e886a31aa107460918097060201c41ba837305ee28a416a820b05ae0f2c19e8a3b149209d42e2879f03a2290c3f2924d149507463fc83cb012e0c04514833f147a0cf451d83690b7616bc0e98a3f07fe07445268a4f0eba22c4ac141d38ff2218c8e98865101e048c0eb81d30112530461145c584ea1fe4432880f012e0c041ba837305ee0da423b8a3f0eb617123fcc86323a621944078123184e4ad462a475b8246025c22681d7011231422e2c071012e1d6c2268cc90b8a31523adc071012e357463d85c5898a50c42744275812e09d418b430390e2245213ac0710246025c6628d51188631c430c84c511ea50c4002800109d2074c9954071812e0cf43fc887d18fe01c413a8303102a21a42e28315149228a451d864f059629141078cd88b8b0b8c60d4275812e18b443e83cb18fe01c413a879f0ed21aa4273865f192e1fe4662833f067a28d45338a5914922a6c16587310dea316c3ad938f120e203c37d88a528ea541454e878918d9139e1708a4884eb33140388303101e229413a84c518e109d627495490b8a3512038c0970d4a355c04b869d1aa6331464e8d390b76025c180862d10fa31fc3528769121a1a443fc837506d2139c13a82cb13ce0c2c1888277143101be038806f0055279e43e8c7f0d22025c3fc83010c5a1a943b4890d09ce09d4165837506d228fc1848277143d139e31087690d220ff427396030fb21a2a486c3cb067e0cf420689f913ce27944f786f50e621fa43ad89f7121a23eca004c9d992e33140b68d388607325c43e87f90606025a64bc12318850c0e1808089271e053c89f82cb060531fe04b830106ea0dcc17b4c77a86a0c4a60dc2e118f121f604b812306024d5443e499f80a2238a43ec0970ff221f4180837506e60bdc4cf8c5c90fb025c66287f906020dcc1b48471088a28b23fcc123012e1fe414c8297185d1fe609180970ff20a542088c2a8ff30a6404b4411809a) (q (ReplayFast.packedGroup 6 0x22f4000891d289d090e24f8de10936432c020808d21ca169c270807f2392523c85d8f3105c2010403f91c9291e01849cb936f0486290c0f785d0a3ff1584b3651c991420184a1993029153068c2d085510ada22cc45e885f23a6211c45480a103be0c2ca8351c382fa4e5a66dcfa9011a439486e97bf012d335ebd188b2999317bca6d4bdf8c0a4c72540c0610bc21252531c02f2572525c40d4a2b80822284240870b13eb178c2ff49f1914217bc40a880923d125462f0868e927f0acc170936a9273189425880612b5a332427c8492926f00040b480091f7924c6b188738925f1574040939c924f063486148cb8b825472430d78d0ad91f1641891d3121506968e991f6811b02340d290d5093e378402088a10936432c37bc4d90c63018424a95e500ed06960d28e8d011a43b426a8f3d09de13c486e90670b8e1a4487785dd2176574c87582a72ac64724b4545dd85c60a64430844d241517266e490ba8807005c03293510905097632784f0834b097404693f51e620694805855d030a02449cb809529f6006c6f082c321d6052c02890bb07624c320d2cf3121da43741758fa927ea15540d2819b20ce062c9cb8907012a378487582930586014498990ba834b06948e6933085d7063490d425d811a43b4861825d243e486c0c090dd20ce402c798819b034a206c41897b284bb430c12e8f30851b185434b965a84bb09740239209052602448fc88271f5243740ba808d21da0bbc30d828b051a001400783b3201605f47de906684bb3ea486e8175011a43b49fa881b05de186c04f800b000200240288de100764e5c90482930a160a2c42d885d105220d405e951f021e402c0be9066834b4fd417780a0827f04944e0408da1ba023412e90bb027e3a340b686f720cd04fe0a7921b012a3ea416181752185023612e90bb011a568c86a408d827e3a3403f825d2176137466e8cd9011a43ac31082c70d5a4d2ca32873709761c1494d97910ee1023609f8e8d00fe097485d84dd0c5a0234348869f21de1e2486e81a5168e0b0c140d22729b61cdc8f241a5a7ea2d1c2d982c321861d64547895113f2172c8339641201606047d4850b021e2a04b2989d9087e55c43f6408d827e3a3412e90bb09ba069487786b113ea4374316807f2f22430c3ac82a5153628d439b808d2991069609f8e8d21ba4fd43a785b909d222944d483b70ade12ac2aa863d20160a4c04a82a5030a430a09fc25d21764fd409f90eb0b920fcc86a85dd101e229486e81a50d3e578a0d2c281201643742aa825d027e43ac2ee880d239e474c40a880127ea335c66d82a70c324b4c96888790766004c49389312186501c1fe84031e620bac49f8937121606941c48bde8bbb529c8754281827e0a022e4d0cb2eda0974ad190ba85034c843139303050237821f9c6b32b790a0612e90bb2b464cfa09fc4dd0c4204fc805808123e504fe12e90bb0c421ab409f8659058a430c26e812f07660a0449c957723850a0612e90bb0c421ab409f865509ba0a0209fc25d21761ab43a485dd058a430c1f987650dfa4374877939f201648b41d9813f14ce1efc53443f38c420fcc990900a87e7177412e90bb058a430c1f985c90d5a188426e83b30e6e1dc43c480890d16203416e953887e702041f989390766402a2eec7490b92097485d86ad0c42137466e8cd9269624bc4f08a350e0a12ec99087372536402c86e877121de04fc20087c51459172612e90bb0d5a188426e829328ca1d242e490ef21ba4c84805813f0b3a16e48ff90d48b931da492e425d89ba337466c925920ce43742e48a2b1d1a1bdc492825d0bba402c2aa86310c4212eca0d88cb01120a4c32d929b0e924ba487748cb8c42204c407885f114a15c4a0e935a8c6343742ee900b0aaa172492c906714563a3437b825d13d6249c18093f521d60acc04489e129be203440982db0b3a21e442f85710e9218c43a789f121de1c2c3c4846703f614c43f745dda4b2419c86e8a2b1d1a1bdc2e483010bb9097692c906721ba28ac746825d0def05840b9900b288e3ea212eca2b1d1a1724180825d20161776990862105aa0a644f0425d8b92249428390dd14563a3426e825d101a022464e82b3005a43ac243862105030a0425d425da1ba15542e48927124a28ac746925920ce13749fa8cdd19b2473c43c8613097609742f7941b21d60acc044881510124ca4877911d0b9643544f786a30ace190212ec5070602335c66d89f129a63fe437b85dd1bc209e47d485f313be4b3499888cb1e62097412c8421034a200a515d3010b93437492c9067029e17242ad855d201628ac746921f03163ea486180a729420f1c1d9951f106e222ca9290ef223a172c86a85b314c5532691391e5090d528614b90c2a86b17bcbc352e98b6a04fa970c5cb25c128ae86e80830b92153c25a814f0602337466c82990112203440788a514564ba41688407283a506c32a541da7ea1a4435586a921aa578c87752e98b9243749fa8cdd19b24a6c87792e90d221aacaf190d4a5d3336466e84b52836195a94dc5590ab612d426e87890d52532432b86850eca5072515d3f521d60b5430c893110f1172626e925920ce43740a785c914563a3414c929b0112435440a87cf09e6202487786910d5643ac3a782fa94570c0403f817d031612ec80590c30c425a5c1d9829705a6) (ReplayFast.packedGroup 6 0xc042708337083e03a45458a0f153a1c0c48a80d70a7a275490e8a7e81d3107c19b823d01d20d3e39982658cce098e3bf80eb8d4e23b448b40e98e22285452f940111ee23fc401885301d203ac13189db00d204aa12fc85f10b908ee8a483b320ad01ae021806b281e2a7a035c04301224d1c9fb860f243e01fcabf8a5d00d62894914921480d70c0403586bb0476484454a423b841e0232035c255017213c4269806b152a1bfc24085ff0a621ca406685e500f60dbc1b6926280d71be41c5820f069e21cc429826504be01a4035823b047a276452694d723f5503e2a5940f13b1201e0c68806909300cc42453c3a8364f0aa29c839117926ce2ae9453279e06f496089b2a70f14342879386acd706dc0dc9670acd3012c26a88a109021c2ca0d850d27855996267816d2819598e45e891d193959869fe93cca957012c9f58482895b52ac256565f8b4a59aab2cc0372ee158c6bad94feac4b0a84979561b8346090ab0cc4fd09f6052a403c2cf100d576e91587992bb3089caa054bfa97e1a9aae6c39d2b2149be19e839d07091d0621c874097231ec45ed43e387c60f5c5c8525b895e12c43a3522f8de249bca0050bd889e496ca004be1a45e42f21e7c3cf07be0f6c5ca4bb7a27e2ece5dc8bb317c22edaad5c36d06fe04aaab5c06100824dbc03b922b2bca5bea8e4c04123915566283856aaa8301040308078aa7337f4a94c25b01193efe0b681651f7d20be0ce882ea1f30a8c87c4bb98ef22ee24a8c7ad12a1075e02681d6aa4b1a8cb6355058d465982a7dc6a32cc953e63519662a9eb0724b2f54e1857a538289ac18122694de623d93789213134448454c9852a55621ffc18b07fd4ff605693fc8a0b156428254a589ba5ada9e8c05d2cd103e607c93d0997701c465d4d3183a634c2978c4dd25e11236266848ca79b02049e64231acee08c2a50c81b101e4e3a989c17d0121212647888492625525e2db94dea8bf0bbcab553078a0e4c1a96ec5b325b950ce03f8041057e4722a06d40d2a5e2034a2f541d8e161442a0cd1d32569502e34e9528a7eb135427853e3899e474c43c800d27494f2e03d8fa9270a088406e482fa79616bc0a8810d105d4dae34a96b0a6b7171c8a1533f88f65a7a968c16109a2066c968880d289e0004001932e92e313744b841cfa9be073c40a50f9854e0a6487c51d7800200148eb5327902a202493f96da8f8b22943e288a2a627096c14a930b04254ba630a941923d54b4e37185fea57713d492ec64f242948164dd82f687831a144dd83c0a39b005c5df8480a1df11348a450ed8c2a5292875c4d32b7a13bc872c6bb0ba5437637186cf0a21435690895bb1ff1432e268940aa187012c24050bb8b3a13ba833c2a72db12efe24894b926992b4e569854b177d402e15996ba9f53006c99341f5823606240fa4f3182e648149754e8d82ee50ba6f0c037010d19fe33f84390f2d341e00d802100ed0076011801d00ed33765f08bb317c72f845f14bb997722ecc5f08cdc97731ea43d887a317712f8e3dd8be297c31f043d68be099bb1ea43d08bb497c31edc5f04cd9aef2469a4a8c7a10f562eba3cdc3770dce14822e4c2e118ee238a121c5ab2a81023612190d50b923a340469067243e3ea43cd84d321962544798408d811a439412190d50f363cc426990cb00b64e9486e8551103611ec26b937921d9249e0b493ee8f3733646f0808d0b923a340238f3100a2249c7d4879b20ce043487280912b56437266cc9270f36419c2e48e8d0486435404690e5272e53b40a78f312c0a432c86e850719b1249e86e879b20ce02348728cdd20160674493881f1a0e3784a688f309a0f172474693f51e624aecbb949278f36419c66e8927201533762e495531d19249e0ab808d21ca06742d285510b923a340218835135e217ca7c961b03ba077c2b695bf014a040c1e88507124e037a66cc05b27c51e6e798879b21961724746921f1f52254604690e5260243740be900b0ff306a499891cd28251e6e12190d50b923a3490f8fa909de3cc43cd8de102224c042e48e8d011a43940be81e703de402c0d489c08f374e5c01d806103de01d22e4c5c91bc2497486e8f310486435404690e527ea337466c92d31f52012c24084830a0e1434287920b20ce1e6c2e687f9116622f498991d3123a43b464894d12572021426b8cfd0332402c16e814f25ee56842b083ef12a21ba23fcc24321aa023487290dd1e624b4c7d4804b0902141c90590670f361734877859f0a1a120c2a88cdd19b24c8c2b5817702c21d3c861900b21d647fc9f5479ba1ba023487292d31f52012c240859f1e62141c9059067090617246f0925d25d243b4989932302ee0584861900b015a4b7c3cd90bb0ff24bfa3cdc24321aa0234b70846321de48443cd8d06a6273cc42e48de11166474c46852e98486435426b84eea5a7437404690e524b34f7c0b997568b93437404690e50aa23cc412190d500821204283920b20ce49647d493df293e20342ce85a323a613bc87784d709a65b8487685c9219549660208481011a43942869258a4bb4374798808d21ca00b401a802f1f52378424085070a1a482c8339259823657c403d90cb0a3e51bc28b89d119b7152c54342439e62127c6f082431d1a336c24d90cb2b5a141c03090dd011a439490592a920cd482eb10816d27c6))))) (q (q (q (ReplayFast.packedGroup 6 0x14569fa84f281d71aec3598f6b21c646840ff819b099603aa279d19521c611ae1d9969503fe2534a3c441f81d201ac09e87590ea2487c02193f7268e554c90482930122053c18d860f2096402435d971d20863c1c0ff84cf034613c426b84d3209203ac815413da43e010c9fb93472aa648241498091029e01ac074831b0c1e11ac09e90470ea6107c82d413d80864fdcaa98091029e01ac074921f268e4824149831b0c1e11ac28a853d09e604f414981ff1ed2066c265805b0aee568c8ce45778c364fc209ec3b305261d4c2aa8579027a20dc40097630aed15e60cd858289e70a4c03f857909e6066c7b487530b073dbc1a78f7c8af30ecc2a7855522b6035cb4b84f10d761acc18f8327233e46742248f6905de2e02279c53d03fe0ecc03f813d106e2004bb18289051e0b74309857922b646448ce80d70d661a2c2c184f28af31d4c2bbc4f10d761acc8d9453d8c1e437c8738753069e43ca28ac0e900864fdcaa98091029e01ac90f934724120a4c18d860f08d615d40ce96950aae20c446095d50a2a43ac86645158b565a5441888c1106e20042ab819d076607fcbb18289051e0b7425286130c3a187cb22857f0e2e14543bc853d2af2467229ec7530eae51d448988bf1ab60fcc68c446b8526134c26a84d708d6003c0ff900d21e23ccc866945f21cd11ae26a853d0aee11ac0cd8f6e8aef413c0d18f0c8a7b134c26b84bd0a7a40c482c8f0d01d7186c075453d89aa135c1d9846b2322439c8d48f6f25da2534979446b8766134c26b84bd2d2a20dc4188801118258048ce965f22d90c6e307846b20d2400418d909d03fe1d4c85886bb2e3a429429e84bd09ae134c8578f212116186c02d82ef03524caa29ec6bb0aaa07fc279859d0a7a4bb441b883110022304bb1828f215e12941f9857d0a2e422a29ec1a91e4111ae3078759214241947fe86bb2e3a18640ff83b321320a3c2ab885d106a04f40d48f1a81d301ac0219553268e4fdc90f914508d641e47fb85550e9e452435d971d01d213c425e84d709a6420478b907726f2016c177881b014511ae9a3846b2279123e90e960488d74d1c021806b27ee45143a791490d7656f49a3804327ee4514aa9806b204615543a791490d765c748a1819d226611ec26395d52822230220fc6bb09e1107628794da88331b3491244178bca08221fdcb9b079a2eba07ec58901f90e2e37186dd0ac50e1e4d483b70c7d0d3e35d971c863b5bf446c431ba28a0ecc800430584121b8c36e85eb2e110996a36833083970bbc0e542638346066c82641cb964a2c843328b2281d70bbc18240e9a0f63c5a06bc4d3097501aeaa9804324124d1c9fb860f0602487c05c807f00d61dcc916879f0d76035c07581cb0eea1cd40748a99153a1cdc3ee84d51516299c0e08a0f0aee55fc8a183cd14b103a618087730f3e072c3ba86bb0526098c18d80e883971c1437e834f14d22a4c1c4831c81d31dcc39a872d0dba072c39b84d301d1072e20b8419147903a63cf84e104ca072c0748aa084cb0e1c132923b148d0e1e91d8a9684c710fc3b986bb06020cc4131834f0eea03a452d87372b220db41b591fa869f1bf43848a5a863b215c1e688912b39098e1c482dd0ee61e7c1318857079a224c8a288712b3a0d240ff94070c32481cafa426381d229a20e5c66504c503ae06b843f268e010c9fb87730d761e7caa9922d0c1e0c0405c807f01d60cc418e81cb143a500447c886f2a06083c9138a64863b02e4916831d072a0d3c20b841d14a229b438487350ee90d3e3b9879f09c20d3c1c387750da21bac367872111fe23b4353865f0c560e2c27984bb0b8e158a1c5c65f09aa134c3a091b92c110e1e27086dd0e5a1cd439b8a5f09ae134c13191b90cca295a1a7d59106da0dac8fd84f0863b1dcc3cf8a670396296438495910eea0db41b591fb0e6d072e1ca81ca81d7035c1ca934700864fdc3b986bb0f3e554c916860f060202e4ae680eb14ce29640e5c6f1039503ae30793472b9a010c904831b01ae4fdc3b986bb0f3e554c916830109c202e418e839501d60d3c91783cd14da199c51e434f9476199c52f40eb8d4e23ac47488fb0df61c84a0086c7147651d452f40d7a68e010c9fb87730d761e7c904860f0602138406b831b0646573451f8a7714a603ac53c940111fe23b4353866714fa0c763e584f481d71dcc074c7dd09e9035e9a3804327ee1dcc35d9553245a482430784e101d2035c1c383970716564452d87df14a503a63b9879f0602287c5118a1d0f9a0c745138a1908460d3a06bd34700864fdc3b986bb0f3e554c91680910c1e0c0490f84e100fe035c53b8a61066203a453c80eb11ee23fc37d88ed07f61a9c3e584390cbe56a49a943fb94ee1e7c2708a7d0fe6108c39985c704c6199453a85e92b060cdc53885790382281219bc7990056123c07f852481d750043908a530dde036c53740e994ee1dcc3cf84e10f921f7453e95a909e629cc42284d709a61b740e091b9140a29d4381866501d5035e9a3804327ee1dcc35d879f2aa648b4904860f243e1f3418e87e307f61f7c23595a909e6135c0e080d7153228445508a4b151a199c2bb8f7120a2066c85340d7ab52554c90f81c101ae28f44ff8a431476293c38187272801035e18084e101ae29b45338a510cce52fca0040d7847a56a4aa9921f0382) (ReplayFast.packedGroup 6 0x240442a8b2108e1240619f833d14760f3451e48558dc21b4c19f833d16f62e041ea8775170d1bc619f833d12020e445928b7f170a2e3c5c683cd0de22152592c391067e0cf45928b8b17062df411f83d10dea471a592c33f067a1edc8ec914907a22de2480cb31166e476459c4855847e471a11ec6ed047a1e8442a89012b312c8e23988af007e5c6432785ef0d220b246388d51164a310a239c1230c7a1b6c1b4837504fa54cc12a869119e2354c63884731a292c5617484d12a9d279e20381fa915f00fcb3b45db8bb6233c2f9c8af0be5069602d81a491ab0cf41a189e68c7b048c69581d30c5a1b02239c05b09960ba4aa7412382461aac43241239aa2048c239860f0c7911ce23981230d220dd41b4827d11aa33c460b8d2b18e201442628b1514fe554258aca750bde14a68f4852911c523563578d5719e20da41ba847304fa048c3488341067a31c431e804514ea08bc2f782c905c22354682463d8dca1b4c2ff921488e7048c2398b2302461a4458a8b9b1a5631c42658d3100e230a4501951919d6338c30c87590c7930a603886e50da617fc90f8408973724ac68a4b2382462c8c5cd88658c5a2192613c0711a552f86027894897372e6c01d8b4717c24854111848100f6123c611c6d317df1b9c2884be186020b4a5cdc6e50da6551c17585ff08112c8e09184738d5654ac37286d30dce2284b0285ff044601ec2478510824731c40918473188634ac17081d3098a186449f800500020a2c58ed1cb299921960e98d2a88e711cc09197b51a5511ce0918b1519e2048c0208d2b0dca1b4c62d85ff0905048e3598cf1163a1abc35586b30d2235442398b9b04aa048c5f082e1062a2194431880f23f2474c5914b9b8d221acc35586af163a11cc6a88341067a2e6c01f82350bde2fbc091cc511846309c091935497df2c945f0cc7b18aa49446354b9b8d562c74536c6d30dca29a2239c6e50da611cc12a8b9b14d317fc45044739aa211cc6218a6918f6351464c817317c129a637086d30eda29a440a94371bc232046468b9b0e9e22841118a3894d32024434831514d20b846354a69a4fe4ca2239c6e10da60dcc1b4833d068600f408d80dd029e06243b6847314da2f846288a69185d2f861709526973700fc36986e709022c8603d811b0a212c7635786ab163a2c846a84b25a3d2234c46e91d3240e2474591d1d729e52c8661f8c43023a205440486191aae4c5c69c4b1d8d6633c258ac62d0d5a074c6744b0990ca2a5e8fc9324952b0134b3b4a938dca4acc98144098da61b9c2044a7faa5230fa53ac0452ced29c61708c6491ab1d4422388d50c8118f623d863d11a656dc43c8cef0aaa09d464f4a6f94ba0f345354a6d98f63174534c4471999299e4d194a894cb0b4c530c18b2601297e2df912a94b70b845f788f08ebb01c419e834328c21d7252bc5f92785294e02f807693eb190c4fa4a278aba5e02474c8e905320a7c85b456796122c342b38b14942308b45088e671ca2054473e46d98db2144247dc03f11f5288e1709586942b18649ac4a119422492c7224a1182d2055c72149ab82ba397a49ec29b17c1245eb969726905700d44154915854e523247cc26f11f112e625c802a9207562c73948ff85322f8247dc269040523b692088ed1cd605b47ff48ed91da490247cc03f225a01da47bd74b1f3523b60ab81611cfd23ae475816102ba3962475cecf02b23f92474ce99052a3a22448c5b50b3e3b5a415c17327be20ac06143978fc611d2130c9f913f61e844fb423d872e08f41304873a28a0a5c74f485790ae45140b78163200121be2d3893c90af451484e8155208d214e89d817502c63e22427cdb91ae6057c6fc40c7a1ee05dc0b18e5e816f0e7c06380b68933019426d8498846739ac75481631d91080e10182328eff1dfc427924302e64082427c77f1ab91f7e0af817720891f7626887cd8c2a419a3e5c9ab22751f2648193be88f35bec24984db08f11dfe3bf87c91c86058c72847c982b6499a3bfc171248502de1af86d1016d1d5eba281448e7b0aec3ac92828e631cc46148c3d02de30c2398c7311a0605ac660473182da05dc65b424588520f0a120c2450481108e398842328d2244c14d93f88e5b00c428596b48e2f01140484711808201da384c555123e16849ec470380f63ea494593ca8dff066c4b6979c8def1bdcab546fd8c5212ea37cd3e70ddf068c2a884c50b76206c45288c1014257acaa446eb917a211c0ee462f8c5e56fa36ed2a526451b3e2aa92612c5d1b1e2da874f2c5d1a9e3a791128ccf124424985e104a21ba49a885610c524aba31fd30b2db518760d193b32bae090a2f5c4cf2819160e028952e8af347549d2453d8e46484437e86548a2b51440b6901c89e71314a1894a888d713140cd932f013a004440d91d311462c7220fc1a32195088611095cc84830904015431b8bca00aa09ec73d0f2903ae019806c81d3023488b825b1c3101ae90f804327ee4d1c904955301220a4c0a7806b01d20c6c09e87510eb2107c075853d24120a4c307846b27ea1aec8cd446b88d6455c28a84f28a7b183c87190c70a2b1aecade40eb883e03a4035813d0eb21d4490f804327ee4d1caa99209052602440a7831b0c1e11ec07585152e3a18641d9853d21b6131c427453d88d607fc7b2819b0996016c2bb95a32325)) (q (ReplayFast.packedGroup 6 0x121c2828a56846f4d5c2fd850f0a1a08dc9c482050cb61d8c37440e78162039a20dc4dd0d5225e219ac3350836479c1b243a7874e1c9207bc43701ed0d9637a83dd06950d8e1b183650dea0f743d3958528d121f638095ce90cb010412089628b23156c2c840ff81fe531a42ac4f9073104f609e92650cb121163ac96dc8edf130c34c95e28ebb0a5ca3846f18a0e3322332c0df01c60d5c0c9461189a613b2246c46f25c1070e30d84c90385102605393c08683185426881c2864f0bbc01b829f11e90c7e6788123042a102402086650266568cade84f1090212cc26a85071292013c4228341064e0c7c63c8d4d2416332a193cc5f1a26482c65c431f8266568c33281232b7a13c426a82150082120428384b31292013c422834106860cfcb75837706e607140a684f50b3a0c9c246876f0de222cc8e9831f18da4ad4656448d8a2e330a193c343067e04cc09196eb09e213541bb83730cca568cade80410902141c2598949009e21140e2814d0dc21e74373852306ea1b943088327091a315464d8cc2891b04cc09195bd0cca568c27884d5042a010424085070966252402788450ede12321a0c37706e60714370879d0dce148c1ba86e50c22048c65f8d411a220d043ae8326908b23540a7848d9a2a34e46a48d53063f11ec24641339a560c7c0994665808229fa204c66508111dbe0a7816d02a650b4655475d9a6e068c63546f182da0cfc1a196210ada153c2aa814d19591a9e15c94de8ccb048cade836906ea0ddc1b996f9093a3452204ccf1184e1994695821518b61024378849f0d4d1cb62a885a129d11a9e0e980851026217c13a833f067a302c60985510b421a9ca748c210e921d642378bfb02fe1032378c1d301020cfc1a1814f028a066424f8be917e6302c262946102e620345f591d300962f8404e466599e2309c10a8d2b0cca127c5f681611815199667886f10cca3392378cce508c6085462d8409010a204c42f833f067a1bc43a4840d0312127c5f68beb0aaa4b72378c21518b6127c20480851026217c5f685b32c5d199610a8c5b0812074c24f8bed17f615543ac85b329d111ce3c488448817029c396428582a60a12204c02f006e2fca1ffc02f20cd0d0628b8d368653210c42089a923a624d404e432796522cac3328b26842b0c9c62186d30dce011c10a806b0a22120210ac0470dc21b4c19f833d042a4d7c1ff860f243e0244698913b1a461dd46678c8902fa1d641a38ca707662e5210ac3291a1611ec494837506ee019c6328a03291e132c6678b471a6207fc14982c30c3244ec1a095531a463224204875900720d1c2f78214868332ec65396411a450ca609183292b7a348a194c04724120afc16182c70dc21b4c3ba8123067e0cf4ade913b199e34c43ac8a5d14d60d1c1d98c892aa6329a193c6d30dce01c4193921f15c50c9e24d8c3326360c7e0e9862d1525075e5dc8cdd1779048e0eb8cf102460a54046831f03ae048c149837506d209f41a0431f83ae048c14988b12a56310a0ebc12303ae1ae4193831f06520a8462443298246075c35c831f0416328a18fc32703ae1b4c35d86e10d72048c149833f067a102c66f8c4906820ca4151831f2289102e0eb86bb0d721b84369876d064e048c149833f067a1bc41a0832908160a9c239434186820cf4026822e8de30c9c3788122864f183c04683270542048a193cb3903af219409181d705262d1a0ebc1d71a62048c19386f1854e30aa193c123054234c20ebc1d7064d11ce1528c2e864f34c4091860f054e310a0ebc12305265d540eb4321805e257a18fc76d0815048e23986e50da60c843ae86b902465d54534412394ea048c1778c70824711cc1928327063e1d7419081230db61aec35c806914da082c15e86d30dc21dbc1b487251a0a1bc442a475d8eba34aa190c75d14ea2c941908c65180630dc43e8ccf16a34dfc8e588d091fb23f44c3487d88e629d43ae832118ca2c9461b8c03005e21f4091837506e60bfc54ac2ef145121f626882c11a621854b6c4321964a29d423981230dc21b4c1b98369067e0cf435c86bb0f2e1c9443e804d16f2310c54a8be918420c8418f8327057a2fec3b7875105de2e1c5bf83cd17090c8653a84732e320c8419482ef16a22d5c3d68b52952b11cc43e8a950bde29d45bc86150d2250ea5bcc47316731ae46a8487d86ea0da41b98123164a0ddc63896f91886261c40a880110f92c9623986e50da6183c59292150d7217fa592c4730c1e1d74667875d18ca29d42688929009e4fea3aec75d164a11ca54ac04d152a0c9493d4b2598b602323aec12304161d746f08815100221f4638475d8eba01c490f8be48ebb4c6c53a8473164a01040e98c4318b64c9c3ae4b25807601c46578a7f9846120253ac1231aa523862d295f2915f11b42b9463da87a2382239ccf108e6048c36d447388e618f4091869106ea0dcc1b48377115e2c9435a8d5318e25be46a882e909a24bfc028954f1036208453f880f076e21a418b8987188629d402285ef2e32190498682c907a23412592cc71115e305c457805102461a446a986bf162a4d1453f48af8c7a54cc4578b24966f49fc8f54b258246354c6388d1516470234590d4c9100220846e4490185aa28a2457c47306ea0dcc09182fd0da60da4373803f115e5c643278b231aa631c468282e90902) (q (ReplayFast.packedGroup 6 0xbf2857c14f0121429e3a283c6a14b126c84450a1a992217442f8c7aa13b129ca7e5099868e2962846d1f929912b86b2a8ae0a10322dc83cc829017d070e30d8555076620e40e150778e3a5bca832c29d15c1416e2fd865ca09705dc9494b1d85de2c7497947f78da2158a19dc17b2b410ce619c833b0fed410e1239216a04320a4b27500da63e2282804c1a9099e05849d050018e1e493a7fec62309753fde04085611cf13f9638591389f7f526ca9988a12b5a57949159540981715544ba435d8eb2302a07dd5090946527a078c0ad00864f3c0a393fd038a2da407880fb11be0d7406e4ba5a296167c8a64ba397462eb42978ba49747151429a8ba281871e9c3d68a9e817f030c00180be9f7b016c265932f00064e8a7ccd441083d10e61ce82252c19092621c82489efb0de4303879c9ee335dc0b98da490ff054c43f483b914220ecad6487fa6c64ad21dac3b502a621fa1dac3b51ffd094e02f82528807134c249840309213ccea94911e8ddb05ac15d8088872b1bb41ca4f1b805e1e160b68ce28e4f1e143f647218a2e3c6a330c1a30cc10e561ca87210e4e1cba790cf49031a3bd278dc05b2a5d3c368cb91170d2e4662783c36f21193b5e0aa8f92999f074c6674e8fa48a44ea744c1852f4d0fde23387ee87470e8c1fb822326e139de7dd95689ce70ecca134e4b83060702722c16f1151390e24591689bc30ecc8094d5d854643da6adcd5b221a54948c24d5baa0a53ec8934d579c5237f43ac8e189a930b8c1778f38909700e44254d118576344269cc2972d652dae0b68b6a891b1ac42464479858a55f20e1c47b03850f8e030847887bf0f7c1f14be38f622f8a69bc4c727a533ae01a8cea81df056492140b781de02da303c4db0c0d346603f8894869b0f541a640bb81a202ea68ac29d2f05344e26694228bbb1a6c2ee484b856a212a688c0352dc9342e01a96c89a0b0b1ca194be38d222f8a681d2bb168d33be0b48fbc99d70aecb7447198e325a1a674c47b2d3933960b796328953306c254458b83523ffa217c42b085d0fbe2c583ee86cb0e241b24ce383464e8266fc4cb0515337641891f92e2133361d99024999751fc0444cc98aaa4cfa661c3892179258638e837d07021c6c4b048ff8b7623fa660c7c52a9132fe007821099731a748d846fd83160242150c55b0df908a615096568437086c114802a996f018402e8522995b0bbca604b0380821564450941d09012bfe57f83cd07ba2c0a651c08d05720adc7544c9fa21a326e24d91029933046c02088a109021c2c27e8510991b59c4a424c8182e250ba63dc55502ba4b7263cc17f18db06d439c4b61a75a26625afc521125e148a584c55529d12b065608b0902d605bc0b38e50965f308490b868486232d84597831116bd317e5c5848298bb0e845ee80e298b7101c99c460d864601ea128c06104a21832628c4cf0aa24c5261fd605242a141c2f796af0ae12c5634b82b3162a0ba4000920c8af315e44874c37876e26a42dc874f2dda4c5a4d5c15913563a62615c0d523792db621f8691062231fa560cf99161239140ba8e7c8a932b0429f854916d930a61b5836d06d20dc41b79482984f09c401f807b003a0e7c1174b0996123efc5b58ea696133e6473b4afb81020174b3c4883ac0a20ee86e931c8e07186458444058ca64a42110c405044111c601e870287ef0e8c191847087370e6c1fb84708f031304ab241798f0205e441d888295f32bec2458af88033009400c80dc849f1c74127838498473eecb1d4c218d0a093c3454c138bf6195a5b5c16902de392a49fc2c32a55198e01b82b5010d19862a884c50b761bbca4c86630cc20284463857e91ff13143e284e885170acc170893f0c320014000828b2396238a44ac93d11fe22547474b6796ce2daa533c5b914ce4ca2605c55502c60adcb57856e98071da41ab82cb2a252fee39b876c97e717bc2d14237859608da5f6c5b317d71314ba44be98c32257a5f2cbd117a61edc5d54a73951e2a343db8a7297c351fc9c74bd9a9e6069ca544bbd88ce4b825cdc4af09dd2e56170920e971f1c7c38e8490971b1d24876415982e605648224b7797b22f6c3db8bb096eb1ab4a324b738c0a5a425b4c36f06d60712324c64909752d9e5b98b690f422d9a5b9c7ad0f4e2dca5b5cb7716d61edc5ba40dfae86037a5c5d41b28c52e1e0c695428c63134c318438f871e48ba31cc4ab0c712e162a8874f27312c26584831495270a545494b83830a522a5c0c37906d609f25bfc29f276920fe21090fb035a20fc441440d8aa21334a2543c9879210325bec2c7011d2de62ae814691f30bbc15093e08fa701fc8e4470d84de23e400e807b045e1c343e94b578c2a131415382ef11ea00140008b1d280d2d4e15991eb11a623748e9891d23ee0004a794b398b42542259bc57f05ba1de43454a69815a4e6a37bc0410ded2456156825b14d1240e48a8902965704b4a6d4b29968252a2593d4d10352155c053813b8276206a592c4d50ab212ea571d4910389181e032860709292a4e17193c694ff5b141ac4a758e0e29b627d85108b471544994874f0b4629aea2488d894d31a5caa64a5d902a202459b4a45a99e049a501c619054a497a4bcc4650fd925de5a389772601252615c8986926b22842f0930291ab0a9ca1d48b1853229141ac465b8096) (ReplayFast.packedGroup 6 0x45f401b85170f0a4254af3817b04d6569c89d817713d90a1e9bb85f50096188426e94bb165e1e3ca00422d893644320d5d45f00b60a2424d847b291252349a4822d03565e3c0b9808d26c240ea0d5c22d0512517ca44948d2692016c265849b08f64e7c2bc81c90dba00d40b993df274220544068813109a222c8e9833910be477c696808d22fa06acadb82870c420b1423c8b7519164622143d13b056a0d1cb9781ff050e0f941084c8b8e92444a36ec49b2f1d15e602d84cb0936338c84a857922f908b6144945f291252343568083063e016c265849b045a1b74645803502e64f7c9d0880d0332474c8ef82dd2796065449294970c42529420d8b8b054256d4a694c8b89363f6236ec28928be5224a46822d063e126c9cf9497273e01049a4849b19163e9c7eb826b006e0a7c89d808702ee204c42f86dc845b0a24a2f9489291a4d2402d84cb093611eca4c822d290a3e6ca578fbd207552be9b08ffe9f37126c7cd8fbd1f115266144945f291252349a4805b0996126c9cf8ce3292f49648be4ce39f4e23dc7cd8fd7006e338aa46c4cb093611ec7d793df101a474c8ef9497291a404aa4bd1cf0aaa4b341438878a91b4e7c92c910aa9130a2424d910d26be3afaa42d4851f4d09ae35682c52bfe05fc9e5934b04d609cc17a93ed2b8d520e81d900922f9519602594008513126c8ba945f290651949a28288a907126c6958d2f00b6132c4719365103605dc0b9880f22763f649c7823701190a26046849b0996016c0239483227621241448e10a90b418cbd2900685130aa447182e103fe206c40f91f9135e0a241d9903b273e470c8be909503461694a8b5483900e3d0c7448fd9212a5e9481d5473893a3842a38c50728d305b4a4b45038ac60c14281802a815f02bc05685628faf02043eb5465a3ba5da2902d2050d111fde39b87f70ee1517e24d8f5ca89302049f684baa88312747145433aa7243da53ad4331c21289653a94da9437286c512543da9b6195438387370ee1286e50d83d5143929d653a8654a86754a4886427d86d20dd413e971893770de490b89baa86302040568301063e013415e8357281a5b042fb9472909f36f40b0884ea78f05846de4d5d853235724a9c26f12a51bb6376881310be0aec9e354258ba227ba9e3c5bb278d0f661ab8189296d05e6159880f010e00148fc83b7131e51e41ec8178a84712d444b541d901e47e445851c58ea24712a0bc16d02ca3f82a07c16d02ca3f8aa06d1ff28ae5852934d26902e65bd2a04c16d02d64502a03c11b2a21175e3cf85d6a803515c24053fb8ea645129fcc5a12de14fde2aa96a6877b05fc1de8148a777006c9dd53f18c4a505a9f3c61b2ca1187e2a9861ea7c30664b6b53d9a8da510a3c8c7910d0d04ee09d9412a7a7029c0ad80c0a46f474491b53cf823e4a72396cf710e921cb29e5c2c529114f1e0b687592ef64d5494145b98b721a7c5f553c382b2584289cc0a722714f06a4c9612a73716ec0b6961085071d64141894ea7331c3c288538ba11a206a9b8c3b713521d64b2d817505051d963b28654921b5b3448653638d4a578a9acc3b128f130de1d880a52e0d268e0bb972e8837188420d489780b6474c44b809f1346504a533c5b9295222945338c3726ab17bcbb253538aa21684a9e9506a67f013c3fd532f8aaa30fa995c17d26014c9e14b9024a63f446404990b6a637016c98d4473854211ca98dc7fb0fff1ffc2559520a5e300e423d805b152e12ac3fd4cbf8b76429210bc03902ea0aa41a38cbf05520d1c10b4f4383165e9a532c1ff0072029c1d9951f068e20dc426880104220c24144483394ca2d1a3fdc15b014e07fc1d987fb10663d0a976d529203144e602d9138a5bb0ec4a13502583360ecc0aa9024a577063404a435583620d524d3c5550eb2269a150c4dd05414a963ac91488387058c0e1524b8a16492a949c8472a8918e631c86f18de25dea948d545228918e63ac863913412a5e54b88f0a51b20c48fc90248c7f481c469863ea5171114b24527ba1de44ac22490f6a4cf3cfca648f769a2b00e468a52638d3e1d3cabd9548a4bf497c0a652618b76493a92fc0f90b35493e30c82a524892a5e14a82e1152e206a925c8a5115a26a441388470ae602fc1ee81e2a48b1d6402396050906141c2f792812ef5490e0c29300a4831544a129720908b0adc42249a18eb2268291dc181015a5982500c5072c9925fe26e94bd12fd1f0e6e482e914011076a6d841d0f85226617194088c3f187c44c407d803601f2917c49d1c3148b624e8d76a44b0d1c285810f017d479e8f39192a1df1114877520d82d205bc7e051fd9bfa1d4c71651fb89ba52ec8fe84ba87d30aa41a3875307d147c60b781571b65479e0cc819b28aa41223b1c6ad0ec5476615e971aa3970af41964763858a1d8ca3251c7877205328dccb571ba5268e0cc82dd25e11dbe0b08ffe8e071e242e84565855a1c0a16fd68b13461dba0bcd1f9076e263c09a9411280e51e42b282df02f1465614e92f286b7546c1ad4ae18bde186414e8ae0a27352bc9b9414185c2050285ec6130c7505061d9855703524e2c40d883123f242f40a0512da1ba121a879c9a918f543c614b90eb914a228c8fc91d323e2002c8fb50e38d4642a286dc61b05c60a5ca968555094e003c98450bd801e0a2221bc437251a)))) (q (q (ReplayFast.packedGroup 6 0x4dba465d44911411f2e2db84a1821e1022135c4c521fe330480840978356453c04681ab1ea2232c01290a504d6025c0d587cb205e066c17094c11036207c40789af271e128475988071f99232e012826b012e02340d58f5111520204852862d03a606ac68b8eb322064e3c170880d23a6010462f94c103464582454c03b1d111f2e0d5910284d706ac8a781ab1ea206ac04b826b004a42948819133205e11140aa82e11195138e27190b3052e4302271c29d052a43da135c1ab0c4209ac9908859004a025c7a890a50c424c840d584e3226a141c8ac9103226639148b044e38c424c8485281ab22b2440c7e69161241a142c454426b804a42940d5826b011a188402088e0812f00940d5948f012e138c16287cb218a3ab48149083229600dc0b085b70aaa53a43a48b748f974294759808d053e00dc0438f51165e4562271c097291e00940d5826b09c643147a58ead227640a484187cb006e022c40a880d1002473c81244e38356523c04b8025214a09ac7598b8b006e3ca4860900509c605540444b8b810e3d44271c4e3165f131440691cf23a6242c81744e3901a473c40a8801205640948974097a91e00940d584e3058a025c0c18b2f218a3ab4841914b053e16dc0b68aeb273e1742597d0a5058a06ac31093210ba22cbc759829f01192cbea7a8aeb1d6605b48ac40978102523c01281ab011a025c7568fc72106452c14f85b7295a5de42a794632299025ea4781ab0c4201049908eb3012e4562271d48f004a06ac31084e304d62cbc8628f4b1d5a44ec841803702d6022c4068813113626bc42f932122962e948a681a3099e4c8c5a0c5272be509ae1358e8505464302597c08d004a42940d5803d0c4223869908eb3006e021c409885f0902141c8ac913322c205dc9a0488d8a4e2382425c03d29224f42271c0410356523c012808d04d618842718f4b1d5a3f1c841888d11e6022c4099321135e586c8a644e3804a023485281ab291e3f3401c8eb302ca228424085ef0a0e212c899426b853e5d4a012c02504d624ac2714503898a3b9a272c5030ac613fc24c426b804a4e5c0a7803b1e8632bc8e181ab09ca431489d902922963f1c1a380a70072142c135494592da455a272c025195e251427249659e8a3d34781845b1dd9251603f862109ba2c0c25d44e5835600948e18caf00764e5c0a784810a0e3d448ac9161205e13947e64687898a16b44b694ca81df485c3434025804a03bc03095ad11424af430385f909f21444271811b06d209dcaa047918c0e1e2e915954104ee0dbc29047098b4215445a095068d1f38d474d8e5f1c921396053870889c72284ad68061257a17d426d8b8f1fca4aa409640ef81de06ac8a740ef835645640d580250f16023468b80411d66440c2408507114217d431681d30c42317c00f868f01de2cbc3c884c509ca138c07d8eec8f234e3c40788a526c645aa347c4dd0082046ca2b80790f1e410c34740efa73e440c155862d03a603bc0ca8c5f05a22592347d2790d1d1e2e0d580251a2e1e2c0d58041012e02340d5862d03a6010401b8791053e021c40688a1090217e42fa850d0dd247fc8b0902f2e7a3d423c8d10309024e3c283881310be45842d085510ada05dc899409789023f34283809722c11e2e0d58eb28eff541c4558869052a552a059d36f25b2181c8f6402582661ab40d58621177a52ec08c915902661ab431081ab177a52ec0598791273e1ab431080410f16007c614877f058a1d8c9e5933b004a4d2a3bfc1950efe24923c5c621297612ec5c58c80816704cc356862103562ef4a5d811901661e443c540b38266188423c80b30b9e16a44a24bbd89b6456426d8d17177a1e4608d86ad0082228424092db00ea17d4a2b82f504a21e425dec4db096602cc3c5ceb3011a44cc7e6927f006e05dc285884a88b7029c5de40b38d5a0b143b193cb2bfe4d2c1798273082e02ca132c2f50f16116c1324ce38e924fe2645c62109ba4a6c25d451bac1658aa0dbc177285e480c9914101a88e3c12059c2f5008202ca012c5f505e60bd4356862109ba0a24a5d8025003e5c5c9f591d1036e146c08040b3ae2e4fac94e80b3005532062ac848729ca19525deccd718f50d861b0870f0bf2534a425c3471902212c8108810965f1aa43b48bbc8483090413b491f82c6247a3ffc55502c252723fdc03903fe0ecc14e87fb014e1ffa2d8c5b11f0126ee01c80a7076607fc14e931a91e700dc01a8fa6918b058c732434386860cf41bb83692f51090e4d78242817700cc05d458b8346162a3a5c0370af11b7601a96e28b7b16f43a5856e8d9f0584367457991e60d6219cc3391ff10f960dc88c486731cdca2b40bb84b6238c40280bb10390a2615091fa817702ec0364287889a16f40ef426b81824e44a8f422d806e4e8a0d5c1ab093645d20d5c28909361224a2f805b063e06aca44822d2f2609ac88686ad050e0ce401b94828673376c80390d3005e4022135d79326ee0c7c24d826b1a5e023470893ed25ee0664a09881b101e0a7c4c3426ba73e5e4c02d84cb093609ac01b917d0f0a4252135cddb20c63c6c869422da91206ac0258289063e517c02d86210936122411686ad269209ac697808d207600dc7de9009212a45f426e88a113764b6a135c28928be06aca44822d26920c7c02d84cb093612249cf8d2f011a) (q (ReplayFast.packedGroup 6 0x2584163860718be0dcc18f8a711252329c64482f7130a4cfa163c21300fe4e4c057823b06722cac94494da8477084c02380630512136c03f862112c208ec6958c5e8477084c03f9393015e0094144823b214e018c89d8a7504f2136c31086072c0a485427d86530c9e158c39f868b05ee0dacb068a1a815f018c012828914ea09e4011c213168e0a4c03f93930aba018c89d8023067a0cfc1b98375063e29c44948c651a4e0bdc02784cf0b922ccc1e68b308047084c5a3807f2726157c2ae820700461aa4057428984260c0418f82c726962dd438286ad00fe4e4c26d862100ca0cdc20e828880cb084c180831f00fe136c1638b750e6e4e4c03289df04260c0418f82c72696136c31086ad297601fc9f6939282830a5c0a040238046081a031c0630119107630286850b1a1242031c21300c60f0602395dc866f01fc9c984db28b20b3c31086ad0ec62dd4a5d83c10ed6181449686e880c7018c46540658c4201fc26e84bb05421ab416394bb00c9018e10980630ee2011c03f84db0c5a074c310896118bd018e01287711442018c6fe8df10552363471081411b790c160b781751b29018e109807f0ee2018c26d862d03a618844b0804718bd08ee021920880cb322c5444063804a1dc410980650d221aa411d841d144201fc9c98279060a018c2e78336883b1d945974337883a158c29086cd025a0cda20ec6d109fe13ec19bc7230a550c161098a21008e01fc182423b80ca1aa410990d50b52173c03f84db272628843fb8691004a1dc431681d30c42258419b90a704f208ec65d80e8866f0e2c39f841d0c9e2d1a182c4db0c0e125495e8305066d08ee59d8b4f169a2d2c3d0823a80cb084c032862100fe4e4c51283398bf229b4b02406589b61884a5d80250ee2084c13c807f272628841c5862d03a60ce42fc84db2976011c1c5807f09ca0194b0294570e7e1cdc3a2868b05ee0dac21587290fda173c2d48bb72256096c11d8b3a89cb136c272873f0d0a17a419b92bc99774bb4a198163165d139626d84e4965f54a40748f33286632ec8954a898cae495c7ce4a219512084c92e8b46815f193ca6d85a90b9e14443878a20804701fc9c984db0c42060489a8cbd0a1e25843279375015e18140118d008ecb54a43b240af808e157c2b0855d083a02bca62897d165e2d7a65ec0430302023a544c2130c5a074c3b8820694ab0dfc29084988ecb445c87b81751f69081e26d8621297601fc9c99449287a081c3b24a2194aa28841078a88840f136c30285ed040e4812471c5bb1b9d1dc6109807f272618b40e984db0c421ab4a5d82c71f3a1cdc32b87050ee2322c47189df8ac624b627d960491c71884a5d862d03a65122109c21301191cb615581ff05c24b1a109c72d0356084c8a742d18f3e173a109c72d1d7e009465e82790e5a29d4310803719c60b444718e0d1bd6361c6db82ab02c2327450b89df102a101c4268213172a17bc9ae48e38c42136c49684bb006e34ac6979175221a238c81d82ab010e0a842ac88111052102ca558fd886730ce432a4ce3804a1cb4708939f197a1cb4471c037221a3d748be82ab010e0144267880d23a6238a168ccbd004a09e43968a75053e0b4450b4cbd8e5a3afc39680251c221cb465e4765a8921d949ba4cbd853e45d401b84db0c421ab4a5d8301063e021c40888131052217c7ae8051197a40ec0b08555201245f42058fd90096120c62f84810bea506c28394570ae21e3c3b187491c6a1a2a65ed1750c421ab4a5d8301063e51249cf934b0caa11fc241917d058a1d24283804b24d256ca5d2c75319ca11240cc978507cd2cde01a93c28e5b0234012872d093e38621d5c3ab17491cb624f8cbd1196136c0128ce31b1a3c6c2a885a1006e18b40e986211be230649c782ab101a2fac3488b37035236f4a2484830caa012c3964f1b8b6637c478d82ab02c21554a6f94ad0a0e430c6d24ce3893e32f446584db004a36347c085510b42188435694bb006e18b40e9829f010e20344098b3710be06a46de944908fe19542838ce29f03009424f8cbd006e3e042d980371c423c6c0b0855529d21d242468b75058a47f27c0c0251b1a13146e8944f101a474c8e7890b1e37188471093211b79391644d8e449cf717445104e458a2615ea65ec49f19792cde26291d311362cdca604cbd804a35da65dc75326a52e9616294e29197009446548e180a21e12465c1ab111b127c702479185565de204bc0351f49009604b802512561e42012c02511c2025c26d8621011a34ac69791751d7e2e94ad688cb2276141c81d82b50aaa51a220dc81310be26bc406889b02da068c267888d2c41009601288e12122418c65d8cbd012e136c03086212b5a22843c888cb0a0e17d495e8e7b174a3a3c7ff8fe5227650bc2aa881310be15b42b885b50e92167c84b909308361e24150855b1c6b55dc3a34d2d9086210441891d329452386470862d03a6025c3c8c07f00761e4426d8b8f18bd1e46310807f255e523c03095ad09f61e4495e4cc180124e82640c2ab17d530a601e87d691c318b40e98ba5012e0094470862d03a630a25c5c03d171530a626d8621008224bc5c7927d0326249462f4bbda4521fb25d2c09709b60184ad688a10bea4af43038b8f1fca1d8c9b791ed25b12e2e2f487d6965f0dbc9c248e1812e0184ad692bd2456) (ReplayFast.packedGroup 6 0x42548a787211eb9288692c8fd8943b485c8218a5291b72e1c89d844511b5286e2a8859f0eb215aa4efc55128d126ce16a89c493570a2c7ac49a3904202824c2cb692ad1258628b8f4a92a338ec52d8e86927b231caf94935945e14d451b492d899e0a2a494d229114123ae77797791eb1239e4ea8537150922e645c828a91972b5c2a58bc8905f0ab41598e868f77447c8be882f0f75231667e8b72905f45f44178b47093623148b092d904462282462c49b0fa64582417d17d234620bc768486f83365972428c5e126391406030922b0a025762417cf6d1047131414547bb893e38823d8d4eb25791eae24d91608f531e64918476b825a1d92337c3152c6e4daa32cc5d110de2a2a1b3c2b30d2e185417484d116a62c548fb89091b92432caaf866f047e540402b842706cd175e9fb85d58a7615c22e4c8d3240e53221a0c823068116b6b5589550505146e0bb82b101122054409880910be5aac9aa828288931dd48f292b087570acc30c898f05c25a044af43a7aa323af47ad8cdf051645342518061295a4af47eb879905a3046c1ec420f8582416a0e9cb51011906ae8678eb717c2441a09ed0cf226e0d1c7e8411991421bdcad640af85a206ac05780230e4902be08c83ab023202bc2d6879f00461a64ba090ab0892175c09e92650b921e7c3d5923d23de563c0468b3d172e083c1068ba90ca62d9209ec5ad0f3e04f4b4d81d2827b1a648cc85ad027a13043cf85510ea605bc2b78bdb136e22cc3d4887917ae184c1d383d18bf2195208cc1190ef60f421e9c5fb2c190f4634c879f00460f449328a9c87a3008c34c879f07a22a74b4d84e487a3214454e41d390a20f4a09ec3d117222eba08cc49b0c5a074c0118d5522d2046424f8e2a815f04f405783ab8f3e17540d5c5ad151504f6011879f058a04f42d6851b0b9e118c3cf83ab035502be4628699004602bc5c1948f268e42ac82a8e2b105e3fb2057c8c50f3e175401182c5027a16b4057843f0f761ec446540af918a1e7c2ea8023058a04f432c869921561e7c76d919902da49647f690d5030602ba391cb8f1a3d1966462879f0baa008c3cf82c5027a126c39186990c5a074c3cf88ed242635548b480af093e100471589390cb11c8e3cf82c5027a16b40d583d1175e1dac39148c58f3e008c162813d118a1eec3d885cf08c616b43cf88cb83560eac5ed48c58f3e16b42e788c48f6b232c3da8e5691970564766815d1cdd2316231879f00460b1409e81ab07a22ebc1d5d26d2e760eaa432c2a31999216617187ae909f58742ab90368f5f186c3d794c88fef0be452447df806e3202347ce491d3226ac34747bf85de1eb23dcc61b05de4dfc3d7c8e70ce11ab63a986ac8cc7198c90189a28f5b13440d48b49118e028a392c7ad0f5e443228dc2c508c6197409e86590bf2018c3128725247a0dac28d47af8d36461a0a4c17f029102be05787bf0f5e2c5a3dacfe302c23e4a184cc7f0f6a2db418447b594ee0c1c52447ad8d4a1a6489447abab764d5a3d3c18902365a821a8c3510e0605647e445c98f4e172454c87ab15391e9e5488a8d0f522a2a1eed69707b916f62a985bc8f470ac48e247a18106213a3b8d5291c550ed604183b48747054c37f432386460e8a208d409213d0f463dd83d0846f104411b47658e3e3f921cac7ad072912fe25f88588ccf0204333466580921992386c62d1279108e01f870c866b0e2419a43d787ae108a3b1c05f10c91d1649a95328aef02044d9438189a215da17bc38105ed1cfe8a597791f8d1c160f7807a85ef0df417b907686130c2451f470386a205840ac8f868d5b05dca7446a99d4a407c0b0912e885f4eec0679398875f43f479b826b20d50d467578e4d02ba398a163c42f058d09c626d8061067a181c8e88078824309c41a8846102420eba272c4e50d521eec3e08a9e8d5329e43da8a7a8d1723ac73881591f2917a654c8a9d0f422a6a2e4c7bf0f5e2a8228dc4630a35163626d8061067a00fc03c92bd043203fcb38452b8fea1c0c3f644f792fa0f8a19bc33709ee1f043d88aa089ff08ec89d44f795321eb454e44e595362a643db8a76883b3c1cba343fb8a0200aa1efd1d7010d0f768da958924450f4e5f283d317ae1f045d743d38f761ee43da8bac87a31e8c3dc8bb0879f2bfc57a8afd07a22bda061caa30186346c53c43c18542515a19fcb7712a22f5c3d38bac867b1c7cb114023a68a008a19cc33907f62e8219cc33907ba0f545ce433997260f445cb433794ee29e43d48a7c858f308417b868a8513329453783d107ba2942119c2330fbe408c0b0913c8427084c89d423b84763aec0ba8e4e847705dc0b88fd484275c344628eba840f4dd40a341d78f12172c3f941aba27e2f545e887ad175502be58787a9162100960128b5907be2e641e98b9e80cb06ec27b40639772075c5d98be30f6a2eea012c43f079e2d62011c0630356453c10983c100c60094057821300fe4e4c032827914ea008c89d90a722622872011c063004a019453a8279015e008c6ed40af84260f040318289015e009453a8279042601fc9c98207200e44ec85383b31439081e03180af042601fc9c9855d21a63cac2678051051242d43168ccf2276009453a829705c2553c3488206815f08ec1098047015e00cc031913b004a0a2453a827900fe4e4c2a784db0c42))) (q (ReplayFast.packedGroup 6 0x4c7c88a911b1f6240542ab975e838743dc7da89972206070c80c499788b6406a40cc4430046206442784df272e062c657809306c2265c583869d1fbe126c8979099218d265e657803b01264e5c0c5836124120a4c0a791c3169e2e744cb849b2182428480f49978d3a126c5b98b99094e265c1a39004973b3f0424d8f8716e6129c5cc4b4fa72e062c8e18b9d169e126c89b4b9d995e126c7e84b998c360b8c9269309219240140078d1296e715542a8902c969f126c22d9032960f126c8ae484f8886137c9cb818b029e32bc04991c3004644ec5839111221642d48098faf1bc2213ca914b078886008c26f9397031644ec01d9209052632bc04991c314cb0d8453291751fb21eec81d4a65a2f23f7481f90d914ca42623ddc0a72a59137e22180230232137ca9a84df1d7d125e08d849689bf137c22187bb160e1e2c64d4b078886008c08d849709be326c3ddc49b0f762c1c3c59160960f126c011811b092e45823ddc49b0f761e2c8ac8a21a4b23f323ddc0230236125c2d387ba835713a4452880f0936347c8ae81ab2aba08dc89b47bb893645a4973941d1149137e8be84df144245d23c5c0412b5a228403085f90a2213e41f184b309251826a98912d0c11137e26f917c8caf00dc9d844df888646248ba80230236125c26f8656892f56b4450954126d2018428685f5236e125c1cc837f0f15195e2a88f5d229e40ec02d81a902c24024001813a89bf046c9b795e70a1a143c60d859f0aa2008c26f8d2f2712512432b82932bce141c287850d29be4e240bb913b0ed247fc96b45eb85d2134430d8299283a23d440d85ea8cb306a458395068c2f029c0ad94b08aff3ce40d49012888719640bc9126884b294464d4059899e16942a894f700b222cc30a93e280b3068c2a894f702de22cc45e91d311364f8c42393a52a7602842bf861703be0164a3a84250885196632c8179221a127c3dd8c9a8fa725f424c81148f7729446f8465982f23a745b9817916ca1eec0bc8b4f16e61f4c32c49b18d2a26c232cc0410b4e2e6496c86590ba251bca7d8a8d222e3cfc83884db0a6a59925ccc49b0b4e429479b81a321fe17442a894ad02da282c7d68e4b13dd1f4e3e98b7302f22d920d3d4ff034e51825cbc61915ae52523e9c7bb16e62d3c0bc87d31d39071e1d087292e56071a3e9c31f0fa6445c92c8fb49723168426095072a12229409a8f828fa7046c0c48b912a8209a6030804115020d5c13487d3257a125c5c9d35111412e4624d90ff19ce3cdc2d080ab20220584b9e880d114622cc044950716ef18dcb1740ab8312046c0409407015a02ac96f811f0ec64a74955923696eb06240fd4b7382f244325b6c59f0aa252b47d7811b1e722a041689511014a404c15381a925312d3e0bc8b4f0f752d9624f8df096b31c7424b4a81914201048e4900d09662a025a7cb591d3a43dc5a7911696b33a5c15390f7221215442cf836e969f0a9c5a6c5510b420dba5a5c75926a526c64d884ac969321a447291d306cd2cf6159943685ef00fc17b8b0bace209c24dcc53316151ea6a6e880d137116be2d787a8833b36040ce8d7e967716ac598c4cf0aae05545984b33a84e3f1a598cd2d2cb92b8e9fe8ae286ef3f648a7913920750dd61bb8375296914a629488d3001659fa4a8c9511d591ea67cc92e68bd700048fb4525892252e43d44341868237220bcc52502f217ac57ec49b22cd17ae2f58a5115f92cbe03080cd01aa5762595cda7021e374a58bc1111f412c5604a942b29b52c46af291be8bd705e476c8179232e14945888afd00c205e43dd86592a0a438c26d92bd02da144c2f58f7496232bf40bc87bb1db2465c030925925523faa587c4e92a122294407955d228a2c3c8e48d1913112c3e27488a515fe50741efc8a323a622948fc880f07be3dea57fc4e91146474c45291f9101e018495e879905a23bdc1efc29907bd238601788e095fb14940bc8af7893e38a257ac4f31e511b6636586d895af001c9e04aa389e63d420bcc1790a4a1eec2d384c128f52a465f090c682f3149454887bb02f21492550cadb0a962f420bcc1790b4e2a7e2798e3e82f30acc0e486a30982169ca548bd9114a001c01a880f02f2022254ec28b18d52a666b381251ac6043c4ea4a918d4619621aad3fd06a92a2601a8d9c94a71d640ba935287c7018427e84f907c600aa292c525230925860bb817302c245147ed9407207924b614c954a8e6b1cd422447d38f325a8c07245258a4a1f4c3dd456585c215923e9ce1122ea25840288f5c8a4b1f4c3dd8f5d125a3afc65791c31fb240ec52891750ff2453a1b7c17714a502ae292836f015524b64968f5c950b452c84e902894ef0104b0290dd2019294ea86904a8e7f1cfc7564a258da24b4a0a4c1b3077205224d5c9ab1d75262616a89889357314471d48db93563aea3e9c7bb14a61f4c7089095022616ac2e89175144a236c7089095022604944e94a2584f229d473d496198a23d723e9ca5300fe1eec4b09525144a018445095ad257a576c3e9496194a62584528d5ad11422d1c96c8a510ded258652987bb212a5814ad3896094e314d456f49618ba245d42d58bc312c21c848a74a6f834658e2529c7bb14a63afc84a8e11023a20348e995c11eb9294e75f87bb056642548ba97bf13bd294611180b2946f51cc8a74a25a2ea) (q (ReplayFast.packedGroup 6 0x41c4d3901a861f269c80840e38202070c071830f08c2467c76788231ed511868d784610ace3902230c6a30312511c08d82b31046146c788445588c211541c2430f8312046c2e5846703ee126c18786a90bae456a354c49b0236172c0c4846703ee175c337ceaf09ff208c7a6430f8236172c0c4846703ee0664a2384ff0bae126c75a90311ea6058426285b30a662c341878b0489ff046c2e5818908ce07dc0cc944709fe175e03084d92a82124c2c7946c89ff126c27f8e390acf16cc27944ff8d46126c159856709fe3c0a2b3c49b098a0b1c299c1612532000c660451b8aaa05842d98ab30a86537a27fc1610b662c32071c11b020213fc8a4849b23364dbc75c80e322dd13fe08081c3288e046c24d84ff0a3634c48a2915b208e3b2c69f8f692a82057c157834b04aa502c8ce451b89fe040424d81c302361a8c28d8c3d1d4e30ec71e8eaf056213648df95410696180412a8ecd05d219ba28dc4ff0202070c08d853300c213648df9541067a159c635851a8acf046caa084d9237e13141e4806109b20cf408d8a9d020d14ce080849b09fe1a8c7a687c7051513fe08081c309fe34c408d8afd00c213648df9541067a146e1a583c889ff040424d81c30b96511c27f851b1d4a30bc7308c310696155475585b31361146e35185cb288e046c28d95410b6624a4550451b8d46126c73187c70b6651dc9fb44ff82021a8c0e185cb288e046c01e822109fe5504a3785b3154113fe351849b0d52407c3e385b30aaa2ca42a18ada84431a8c28d40e38eb20ac4351803d2aba05dc4a78a351536204c255885f0ae2141c7d4807b0442038a23ec5b315d50b1e7818e63104640c2080c10100760b1c884847d0046470c0498f43222232bc8098853216a44ec6f0977f1f5e029c4a6934288fb2984884910f1e7244ec8e18a51168e404c87e829308f90b1e08082c7012600ec7a1913b052e32bc8e1802314c90fee249953707f50b1e08082c7231a3d8c8bd91c314a2298482091552276101623d84cb29f90b1e08081c322ea2d1c1498a61227632bc8e185cb00fe10147af903d1fb6029c1d9952d2a3e462c41b84dd0f1211cc40082c70c2648d2202cb470526298489d9397029e294465791c300fe1d6427f853329b617bc81d85550a165ec42b8840511760a8440495252d5514ce89d8759029e141c81d8555014e335c2b844ff9f8e3e24777847d89964272210d03d02ba3f6a080d10d02023afa1f2d0d102c2401a080c1011eba0f8601185eb230d0f769b291528203040488643c9abca2282188c5cb06210e363ac847b0aaa21e445985d68697172c08386070236474458183e48203040475f4311abbe06d464c96ca82e3084ca2384fe820f1e2403085cb2a824af4303946d0a3a1172080d18906220404583918a82030c440e18101020e05c47ac41af88ce511c1ab83c882e3070c1888101020e17ac8bc410789b20f747b08171107244ec233869718c6319c15985cb0aea07240448815101a20444098809239e20a487691eb0e921d543a687f10fea0f8478285550ace3bbc01a850b014e4cc496694ad018202f4210838d0a66041c0d7847d107a21c436485f10695159e08d818903ee2acc586858f13710f86a23817f290e48042b343dd87ba05cc0b083e10bd640fa1f0d4470bd63f721eec1712276119c15985cb0112205440488e5230e43b4b6f890886cf0ec4939417189b20acc0bb875901122054409880910be0a340b8903f0aaa15c4283850b1fba046c8df94d32bca55020b8c2b302ee022440a8809051a204c42f94471fba142ca92828282030f74080913b1eb2119c2e59179169e452a080c36707c2057c0b8810087c33d841598a5d01110d9e1b3815f2dce05c47ee8fc707c237221b3c2b3011220348e983671b92461a1b3c80d23a62054472886906cd0f761ee88190d9e20e60b9816102030404777481988ce172c367817302c2206481f8b4f2051206663c944707622cca367c5cb10321b3c34b899690330acc0448467109e265a367c17f05f2265c6a48af286cf454c6848d0d06cd0f7689d8177056620640444311a2ea070c3c485cb0d9e0c4423381d725c251b43b38b5c8623070c367806125c61e242e5897f09ba44ec15788391a6240f495e851d0c0e117416b83dd28da0ecc1884b5d8a62550241cd13b0eb20abc0e192e304260224409885f2076205e2aa85d68d9f4b8c3678f5f22a240f40b093648d9f4b8c159883908ce4b843a4881719be40a42aa81610112204c42f86cf0ae2141c2858fc702360624b498aa6902f119c970874905664b8c782855502c2205c0444ab982362dd240bc619102d20e615992e32276084c41c8f4b2052022440a8801150a0b844ce4839a2761d649718213056613745b98f050aaa0b5c1ee861907662d7441c8eef117a046c3678ab896e71e242e584cb250a02240cc880d284623225a7c2e90c2a1a5c02d8dc92a1e206c3bc83b7171a1fc21f0c2e90d2e0abc40d8821076e21a487683e1062d2c1e2f58f5e903320644cbd18b22a6337c7b048db8aaa0d02427c81511ca202440690ed0e921fc43bc89091e9633247824819901a474c40a8809051a3d7c6e491508aaf45dc884914b1eb2132c46d44df83324a120e1c4df14a2213c22184df0076482414993970316053c65791c3004618b440c90f70386) (ReplayFast.packedGroup 6 0xac475691c3150908ee0a79397047504060718691044244ec0b880230f8e0f7c8ba8ebf2386040481d85cb0f120c3a0b8d13b0442038c34880230f8e0f7c6578ead1c763aec3ac82831d7a172c97187891cca05c4187c5550eb20e343098897116615c429d856e850732bc187422180460a0c24d82211e8a208c8a242218936459c24d822109fd0a0e01180830aae44ec14c808301c60f7c34881770112204c42f86a50506253c3ac850709560dbc29f859f0a92142c7eb8eef16e63f1a2a4c02301c60f7c08d82d70a921f6c56146a5804646122d6c1770b5919be1e48b3c8bd30884aae8815101e21a44529507125a3dba187cebb0aa238ec267830e8baf1d443a9911882833aa476881411cd516fe1718f768b53018426d833d007e2c2a28dc77b0f5d140e3ac8a6b2cb5126615983c9010d115614d90f910e5109624c879925dd0f963bd885887bf1b1401186c2879320545a4880c86ef20bc15590d685ef046c24b954101db136458840e381c603b4011811881c7038c881849b221a038e071810705ed0cde933808c81c703b401180e305ee126c8b482e9066d0bde17b8f5c866f008c39287f685ef03b49a280ed0046038c19b91c3195e298489d82f905ed0cde1f08ebe85ef0bb4174869b14910bb686c9153207e4bc47ee40ed81da449c1bb8a5101da3dd476c80e301da0ddc1768d31232e13141f28a510d4a16fc26284e9114a203c1e4955d228a0bdc2f583de85ef1e7c03084d90926147419e860705ee11541b5879320ea0cda1f2c0e301da0bb41bb85bf0d4a465c5288b0e87933b647ba85bf0d4a1f7c046437785da03b457e42eda30a03b60768a51193e0ddc07680e30f3e54643b98a51272e1a841768a9b0e9e0f22176c6a10f3e44ec3a88447176a0bb48ba85b517a503b607180ed084a038c3cf83e50d3e2a6c28180612552146a281c0ed19360f92212c74f222d0f9688680ed86ee0104071879f0d420f9421287490e9e01cc28180610b7e03b45454503893619ba076c79f0b9e17a426c80ec884b038c3cf850300c24aa4212851bab5a1c1c096876c8a070f9424d80e30b7e2a8a1f2c0e307ca1d3c8ba43e587ca038a212c6a1153501ce59f923d168a484403943e58d423afc1d58f5c861f26ac006830e86ef20cc1bb43c98d3e126c2d4437786ee3a741e4837701c61e7c52f808d0d3e0ae401b8beb1e761d3c01b82b928c2260ca3f43c9a21a0dde04683770792038c1568ec914ce131471f437781c60f242eb837710463cb21bbc42501c60f2435082b30bae01043cf874f0a06299c28d811b06ee131477e816107c9109607183c90d420acc2eb849b00821e7c86380fb0e9e3e9428d811b06ee109480245d7a4fe4e3c40a88090d4253c42df8be08a070acc2eb850314cd1aa6465853714e10f268ba80e3079220bc75f85d78d42139c9758507102a534c40485ef26510f2641780e30792046c2eb43c9905e038c1e485d79f4e393c2da86a88793038c350882f131247241e443e5aa820624559854b12522c4a1e4c0e30d4220bc2eb879f0e9e01041bb89510b6a1aa480383e507911aa63a786a1006e4e3c4af8815102612ac404885f0ad64d5499445d78f3e44ec3a8851b85b6146a2d4ca9b0ea244ba28dc77316e1139e0b9874f25d6342c40984ab2df910960b083c9aa1a1b1a1bbc189288e02b48ff85a90b9e237c3b68bd2861f5054469898e827b1dcc8ff876c82030ddc8be40e38202038c9cb91c3195e2944530814f027a44ac8a4830f00460be465c84e71ed63c4422d8efa861f0c3c24d8f56861f131424d915f1fa640d48b781c38b66142c1e4413d827a038c0808a6114a232bc8e1851a827b038c0808425038604040718a6114a232bc24d85d70046024c17c830f06c2292452c82e90279175e24d85cb1ff62a2c2b3c5b322b1146e24d896488c31a8c8cb40e38202038c011811919360404071802308c106ae7aa915d098a16cc0d54461a68a0464a9a849b22d202349c78815100253221a5c2e90d3a4e3c907880d04aa474c03c804f23ed0c3e34e916881c70c3c893830f01c604040e18e9d22563cfc23084d919e2018419e834b16ae44a2230c49b1f5a3cdc2308b57220d118624d803525c6056480880851026217c63d90fe861f038c08081c3061e34c476c8afd235e136403091bf0c022c0c19e834b0b2e1e34a82953708c23bdc7bd8035098629fa230d5050b9601042eb91ac861f040407181c3061e118476e84d9160646fc2e585970a361e342b38e3d09b246fc3c684d900c21a8c02095371db6175e1748991171200ac2a38c991595159e71f86a30a36172c2d98b8905d23b6a28dc06109b20cf4621834a88c3126c7268e391d7213142308eb71d5e172c24d86a30b66142ca7f89b1114a15549b88e6306223a92230c49b1c9a4b8c7318eaf093616cc285870307931554594430f8202038c41186a31dea27c459e410789363d4207dc50b0b6603ea071c1010386046c071912b19e20c3c676849b020e43fa187c1010386038c895830f224e046c2e58467031207dc0cc94470bae126c79b90111d2a13141538532861f038c678912b0386046c080830f19ea126c882810789b246fcaa0810707910c3e07181c3020244aca2380c702363a7424d90f70eb233c41538089102a204c404885f2dba0c3c03084d9067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54d43c580e3014e298405580f9018e06ac1ef953502461b041418a808357031c07c80ab014e2984071812303561e2c54086c104e206bc74c8e490a161a3a0d7cec91da2168454f8ed8818f029c0c4811b01c60f7c2338123018e172c0fb81ab00c21364aa08493067a24a4b35858f0fde1da454040c7814e062408d81ab2a8209a401180c6835702ac0538a612a6a03e607181ab01f206bc36080ab0d221e2c24d90ff01f63eb20d5c0e3035e1b0406381fd01f3038c0d786c1038602ac07181af0d8206ac9a2849b0d223d4426280f922d216cc0e882ab218d03e624d80f9152106ae055849b01c606bc36083df014e298402086910236300c7a881ab069602320d7c0ab01c60f7c05381230d22008c0d78221058e018495e823b0f3209c416883111e8213141764311a22e2e4407d8fb2861f0a9cbbc42eda2323edc59c9120858f07f4110c0ab035e008c07183df014e048c348822100c24af411d879905a209c416391a30982169c59b8afe858f0b1c17688231ec90bb626085a70f022f644528035101e3e2c0988ef0858f0b1c41180fb1de50b1e26085510b42541c5ec88a5000e5042138c061257a1e6402082ed04e10886055802315fa208c08341af80462a040d781fd993602aa0d7c0ab0936008c05380e307be298434881af0b964b8c8ac81fd020e13142d980f883fb126c805818905aa0b1c0b0847c835f126c25f91670f56169c24d8be115e903e624d8be12a123e92055c0a714c23afc05580e301f243f411080f901c60f7c05590fd2212048c01181af0476443c05590fd014e2db488541af815603e487e8023150103e607180f90d8202ac0e1914e81f306bc01180ab014e038c1ef84670082048c34880f90b964b8c3c481fd047708ec14141fd85323d2c8a8914b20520eac0b082e10e920224a9387ef102a09541d08809100207f48f440f9814e008c07180ab035e0a641ef846700821a4407c806109b64af48df8679061e1e647ad917f22e60b441d58619074e3f5c3a485690b3a21d43f785ef24021212187c0ab0046038c05381af01f2018495e829902460c443cc82d111d6133c1459177061e40f2188ca610082501c39f8061257a0bb43cc8271a5be09c20d7c1af062245f21b0d1bf0c0a4c0a188c4dd004602ac020914f05ef46fc302900c835f008c0558575150203e67a588b922a102ae05580a714c23afa055d10d1eba038c05583e10d8102ae01180a701c60f7c2338123015603e417b831108ba172c3c481af1ebe3d6463496ef1e0a3bbc159855525d6142c46688130332217c46485950ae2156c2ac8bc50e9248043f741af804606bc1599184835f06bc1b0431180460c441ee42f78046020c1bb917d05ee0d869718f591faa05645b942f78046020c1bb8f5d035f4b8c0118b7319be108207cc0ab01f2020c24480230aae0a6426388eb051625849b240f98046020c1bb88eb11e615e2055c489014e038c1ef846702360624055836108ba172c3c484dd03ee06640dc82f705a203e42c881af0fb62b5217bc02301060ddc7ae84cb05ed117601183dda2fe337c7ad4361862245f2055c4c701560a647ae917520760c3e0d4853285ef3d748ba8533207502ae05380e3024615d42448d2f0155050624d9132814f050407180a704431b040e1c78b018f0bdc45040a781c60f7c0a08a51014e43dc09186910046070caf88a81050608840638e5f1d32116c724422185da4b62063d0f7018e3cec88c90150f524452063d0f921ee031c0448815101e20244529507140644820e1c0230282294405390f70082038c3489109221e3a5c3ac82a702ee070c7d780350dba250c40a88130956202442f895d0c81070eaf88141814e326c88680a7814e018411080a70282070c52880e302461a4401183df2be20d845408283061d0d867a38e3701f63baa187ce3f1ece17a412a92d88283029c03081410443088436080e2852f0184b7d88552b5905060e180a701c6048c348802307be2944af88a8108aa0a0c14b92d902820bb603092bd0f32020411388a0852f131441191a31f86169c665423b80c2046c4b184db067a4af430385cb2cd61474464845d096e2284ad68b2f03ed070e05380610386008c110c78b1142046c24b85f512c613648db91be8387038c360913b014e2944030804101c6048c348860709b64af41ef833d044208ec0e18ec122ee3f6c92c917f0a3a4b8c581859705060654138926f05b62ba486b41c383863afa141c061257a136c28e8b030b2e16a20e1c2b10476070a110d5f1014d070e0208089102a204c404885f0b5a45d2080c94f09560dba053c0e302021b0405381c304423d4424d80a68443126c89986910442470c0498b4706c2193c32882f905c2536c51d8a4d025a0f541e38a3c844354d424d82af03a2457407d8fd083a3126c17481d10ace4b9a0e1c0a701c604043608691023632bc0839535093601040d5834b02e34d1404640a79eba44ec07181010d821a440b88ebf238632bc0498b4706c2193c32894db025a0f1c0e18fc722a640a4053952d2295070e14b82ed05120ba421f94b282e345d489d81770bd60f72080c0e30d22008c3e382210202126ca9a9397238632bc0a7916709363f3481781c322b10406011918522760884071869100461f1c158817104760a0c0808f591c76470c84e8f048507) (ReplayFast.packedGroup 6 0xf7457b42a3898a0c1417882a31ada36cc8a187a10cb10c161828d6d22862ce46cd4305860a0f746d38b391c450c166bc8d7514a6358a178c4c5015a16cc27488a5054635b46129144854713142d984e9114a0edc40782a302ee02241538af68547280c6bc419d89c2008c71540af815e06741618095029e4d1c5309243098616cc6e88d8d1b7a36942aa819b021e34b40ee419d815e130c9af819d054616ccbc482f1064e13a445289a9076e0c12193cd851b8e23fc6d942f185e2363a182c639090d0bc66e988ff1b7d0a8e5a3921f05260a8c34a91451b7e116c6d342a3898616cc27484c3114a26a41518d9b18f636ca151c8a5076e228cb46953f1b7d0676057935f033a1364261932b0aba48ec2d982f12f1213a415188a51b0a363c19e8d8085e30c146e381691b350a8e4978613098613a445288ab114622b44d4882711ca474c423871305462fe46e38d9b228a130ca9d810f0a16571405f81e3280606841c4844f1126560443b82f129990a8e26184e9114a0edc4d482a30c72369c595924a854736546e98759259d0676151819d1b0a362c6bf8d8f0eb2058c34a9352833b0a8c0ce83270d2a374c6df8e2310ae1bbc0cd8661106200449e4432791c6130c27488a513520c9c8f888571b8e121e9fb8ffe864f238cb148860833b011c2618b47243e0a4c15f8091029e0c9c2d0819d0d2a45146df82c71bc50c9e8a18e23213a36ea0cec4c309d2485445285ef135247e4b18819d1bc50a8e99582a31b0a36046c58d8f02de1a545a542a3a656130caa996050a0e0a8c34a91451ba6388c6d381750df10a8e47184e9114a26a415183271b8e37ec0b495e0864f05d438485730eb2388a151cd9b1b463654a7b8da6833b0674a4081a7a32a450a0ced1951b3502be18f80af1aed039615384e6815f02bc072819d034e0a8cbc483270b7646e46c043279b5a130cb0884e90002001c45191d3064e35fcb418d8e864f0bbca6641a7864e16ccbc484c32a12069c6d38b571b19069e2ae84d92e3e06640d38b8f2861069e26184e91146474c65681a6864f157426c80810976184c6c6817109860c9a0cec0e5015e06741519789090e16cc26184ad09d2542400388a31b265a0c6d34487af1216cc26184e9090e2294b1689a90e9258bc6df8b571afd121e26184ad09d2001c01b88a31b5e378a151cd8d268a130c0f5c3d30119067623184d901021574a2395df02fe06d44c0801b016a06742d98548833b0b1425d8a572e6e4e2424386450e1e104a072c2a301ca070447184e10ba2282c710858b0339039615180af01ca060c0f5816d1ba115262618d8d0a925e24a84454996ae369a151c0af054603920d3cd8f034e360a1e9c61b064d0a8e1518d8d1b7a38841e985490352300c5bf808c8a93130c7148e210c2a1a542d98ad7095b13a4452880f193a36f21e9cdbd1c4238b40b086990d0d0a8e6c684c318323884a18814b011a2034b2c426d8c3e20fa0a5d1d305de55d49eb40af815e052c6bb8da527be204c42f8c7b1b7907ae27088e32849052e0578d77098603946d280351b1a24bc309961f2db1039671092591b4902be05780e5032649f46bb814b0c2a08846c28db325a2371a0a5cdfd04da07ac0a58dbe83d7141426c892527e23064a5540e59aee07ac0578d771bfa0204261817704da15741e98d8f01ca20348e9861b05de0a8c47a800129990f4e26c8c190a9109b647184e10ba2251c261826d1ba236343308e2084db238c0bb84e9114a203c072c2a3011102be05780e504da08843d08db30aaa16cc34a84c3095a001cb08426d9ada35942d994ff137a4fda072c0af01ca07ae1108b571b0903960bd80ad288e020434a804b17ce35b46ba8781114a26a41db8a1b108a141c6b493c525de0d52057c0af01ca35e48a28dbf04da052e2aa85b32186141c15194de81cb130c9a28d770f423734044880d1bfa54fc6de40af95ee05ec056804b0cbe0394287850d090617d46bb8559038e012c241817b288e0f4c0a580ae838f2e3c25f414b8366012c0bd80ad01ca143ca2384af029610d439d81c6815f1384b1385cf015e05dc4f741c788de5b4c3f681eb038d156605692c3040e12bc5c743d389c21adc32696270b9e47f454740e580963fe4bd083d301c9155e0898b16897f17e425f4549a7e2196c7fe94568a7f1574b3045058a1a141227fc74f254913064419214874f3a145a3932b14c20a4c1d39004897f4e24a2444b78a0e430a253cea92862394a080c2bb0201125e3a7869f26a511f6270802315ed117683c885a88530a9ca6f442184d244ca1f0c49d1d650f7e8f2922729b502be2709149015e450a1dec08d22d60ae42dc40e7836a1574aef8981077a02d497282bd0aba052407395de86df0aec1b743dd8c32253a1d5c6b11db909c613889a0874f427486043a1a6ae17ec9c34377ac9a20b49d3434b8d62472a1a0c16921025dea19ec9a9076e18e2188c50d0a1e4ee2176c55d24750b1e2aa861b2efe0a7440084a710f50abe1d893e0850715449f142718766514a134c2a5213908ee0ae8b268443185434a894e83fb1a5c14682e911ba21ac8c141d189b2070e8df80611715031e0b785a5018d06be15782b11d8106ae34b87c281f310a4216960e81c7157449840c783462d8420f40ab88f615441a040a7818e03e405580a714c2)) (q (ReplayFast.packedGroup 6 0x6b424d82a504fd06b600d826f23a61a5430a84c309c2254caff82dd0d7a4a5ca6694c10f3e003402b979f084e4f040d6855312310b7ea7f88a323a622944078695093613842aa96832f3e001c4a5894726e6327435e85cb1d6108fea7f88a5076e126c852801b05be58c4b6e87590b5208fc13fcb571d4908fe2f7826f04160c0423182bd12a609fc47d8a2d142e0bfc519823f082a114a2d4d1f90986126c2d48b571d0909ae2d685bb0b4e126c13591071eaa13cc8b6426b893616b42dd85a7098609ac8828f5325ce16bc3e288a51146458c818880f104e474c86591f703320004004944f1d6a51546778fce84d7126c2d685a70b7e3d4434a85bb29fe22941db89a90c72126c2e285db258209aa2edc4f321ed17162dd94ff114a47e424d86950bb64bcc14985c50129176e57a90b28b8b138c0c2826b89e609aa2dfc6950986126c2d685a70b7e3cdcae58e388b7f169c5ab95348b5b16b42d385b9893645a22d6c5ad0d2a169c57e4595aac6165447a45ad8b4e16b45a382c3098616ec24d84e9114a26a41db85b91ea618e47a245b9898616ec27488a523f2126c5a382c30c1e16e48669195228916e626185bb09d222941db89a9093618e489945ad8b4e126c2d684c30b7613a445191d32a6a4e6c00092c48b5b3d4c26c8e388b530bbc1e996671d69169e08c801a8b435efc905459780364da40f54595800a4d3a26cc2a7039d129690a86f72c09073eab1880f114a16ec27484a3094a073a125c5b30495073e00d80412ac605b40e7424b8b8239f2064c06109b2124c28c91bf00fe4854b02870b2bca14444b180d50192092c04a4591901e2cf2294c04b2249127e60a8d8b182219bc6d1446b85c214a48f4401b893e164400d846b09e6127c6c645918b6638622c7d16b22c24b8c210d159084240ba2b3d07d170e3e7a186c12d0a2218ac27d84ba840347a44c786f3113258f4100856684730a4c1868095029e08e22b3c5db0c050f261e4811c88d7126c446846b15ed15663238a2888d74d142c8849f0ace386427080230b1e006c2358d911bca1dc43bf8e2488d7138401180472bba163c00d846b0b2a229484685588acf138401184d91c56006c6c6808d0d3a131414a8a930ace2c722c8d345093e1384011801b060216842cb84e1004616442d0c4e10046163a2cbcd891ae6377407495d11c39164600d85b30b2a229440791f90b22165c45890eb1ac1165e6c88d7b1bca1dc45ca4595803613a497384c51b21164614c82951ad1163e00d869d1c5515e639689868adf0b842df45698a0a156c0654549822615222b3c04f1209158618084e10d2205e22accdd721e2360a2a4c1111f4514ce44d853288d716cc23541398766066c946881b287e002c0048139051d14ce2a896bd2b49099e0bb8dfe84931c6c124421f8c32087a101c267040512b6aa190f6892f04944e544878ac2032a242c7fb1b7911f615c8dd88037127c00d8e1888d7169c70b4305860a1fea22dccd3013d110e150833d8a0a032a19dc155033650fc66e881a865f25cc824432783364ebc9ee4305876624ea178d73b0e5109c638f8b5884630bbc8cc401b80362d9210fc1570aaa0a94138421ba5ca08c2067cb4705d60b4a065cbc525ca143c4629456816f086c06580b7019e2c5210dc21b043e025406d94da8547044c0888f96833b1384057c6910885006e24f801b015d04c60b7849700b102be24d8e048037127c00d4065901e20c4b3a944e803702bc00d8d8d00ca16cc09882c324864d1c04a814f1b7a37446d2855503364cc4b0291cf260d05166fe82691b7904c60328e2b08fa37f49308dd080cb38ac23e932b14c22d1c90f829300ca13146c28d7f08b635f2032cdfd213a36f200dc31f015e0a8c0ce801b1aee38ac0988af70d3e37446c68e2d0b7605b426280651b7a1554235819b000214cc31b94e880cb11946e8816d18321a4430c82a72ac620544068813109a2004141885f1c42051404682bd29c250c41979717024a02c40324145854e1864348803703fe4c949db82dd07620cc451382551b4a5d6428586350ae504c67148d8d098a0bc46e840e78c5e0a0a00dc0af054606740738d771c56363434884631c521a7c716801b1c424b8c9708dbd0e9216cc2aa81610ade480c098401b898a168400d83051b79006e2a88c1902fe1864153801b011a0af4a188da51ee24f7c4b397011019006e153861902fe1544262946103fe2054406880123a65054147800d076202740cc833b028a369400d85c4860b06a4b9e853311662dda073c31f015e0a8c0ce8d77060a363426d84c51c520c9c073833d114a556a19ec1351b79039e0739447067a03ec6cb433d806e0ae45f643279c523884a8388a5101e2e5a182c2a3033a364471784c5060a38942d980fb09d236a44529447101e26a42568dc1000e58bc97e863328710c162628c1f0b42541ca8488a5114636a4407973d28c23704a188de4854706741518dfd1aee05dc57b82bb0eb20224409885f1ba216ec941977b0bde141c33e848505b2012c0cb89e085e30a9cae442a3833a0a8c6fe82f11aee38ac714817705761a7c0448e2d10264b8c2d9885f27ee36f2178c19d1aee2bdc15d8b4d1c410a8e0ce82a31ac236141ee8d8e8547131415182f11ada45142d980fb09d2366c4529447101e04c46d942f19aee) (q (ReplayFast.packedGroup 6 0x136c8df860500c209c495e84c500e201049d580f511de50347ff81d7039e16cc12781351149075e270801b01ca029c85281b9047e092c0eb423f8262006c030800d257a01fc5c392c1242a5814099850083af138400d80e5014e13cc73a41b98036138407280a7214a018413880710262003495e81b901064eac07a92d92ce20a9c262804111de075c2d9824f114a203c044927d047e30a42ae855f09ed093e270801b014e52a4838423f829e4ff493e41d78036138407280a7037213140e7c28b20dd06e6270801b01ca029c8528131001a136c8df860500c209c495e8071008206e405bc07f242a58142fe83e30eca14441508ff7165e1e6491580b7296d06e600d84e101ca029c73f414180fe110a099c01b00c2003495e851d09c20394053804111dd04c6006801b09b646fc30284e100464c0a07dc46303ea062408d81b902824db2073c0232151039600d800d09c2008c16f849b001a0394270802322cd039600d800d09c204cc09883a701ce03ec0eb80e5057a09bc63a8f1f054e126c0e78f510d3e018426d92bd2a823de48df88a12f3208fa072c26f01ca1a44a6141d781ce3d9a07dc01b09c200340118041049e03ea083c6b108c612340eb826b0ece14c207dc10701cf006c07392b301f508fe30284e10d621194179832c81f70e9c073801b04de03ec098849b098a1384099800d0c320a9c11f90a524c6073cab18691101a474c8e7890b057a345c8b5902f065a50c416e83ab1f99039e00d84e1001a008c020824f01f60bd4852813109c20034011849b2e46558c0e7869100361a7c40a8801101a05b4409885f01ce02348b591611456243217ac13109c20034011849b2e4603ec262801b011a00dc30c88f5077a0b7448d825524fe1e92179c6830fe60f34295424f89b60bda07dc01b09c2003401182df01f504860cd96d081cb0af4137804112a61e9c12782f505e601cc090963f18fa314c28580e4847f010413782bd12a608fc3d382dd05ea0bcc03981212c7e321c30c82a7075700d447a43a7801a0e9c00d84e1004601848f18a80874f126c7a8849b2266006c09884c5093603ec00682bb0dda2d341d390a50d3e163a1d3c3dd026109fe0b2961a849f1ac4a21413189c2003401181312f22093c76c426b84da118c24685cb13cd093e00d81312f221384099800d04fe092c1d3826f0756311ca9a806109b64af4aa091bf01ea18141d7869104d6472c23282f50d06093c1d689790fe60f363b085190ba10ebe00d826f02625e44a9a95410206018400692bd0a2638fc2628e7f188e0f2c18088ff09d239ac45288a7115a50c425389a9104e227c4238cb10a1657140f1854d280602fc0d08cc2875704c4bc88ec8874f006c270800d00460a4409897912a69050601093ce82630504307800d09c2008c76c81410c1e3aa40a0860f1c7e006c13f800d0282183c1378ec91cfe54d403092bd2a8203d413886070496138409984c50262186410f82a50a32498c7358edd0756020490c844302de1d6408181971ca6049c285834106d60eb4b2983cd0a56539439d8b0082830e9c00d8b471a0a050400d8b47272e13840068023242a581453b8419244e0354aa980db0c1a0f1c14441319882311409843a7803613840068023052254d2098ce3f02623b421b0c50b068e043c1a0427f89c20034011801b04fe0b7e959829189b60d8213fc01b2a6a32bc006860f09c2008c53b4265a29209a482b419584de1ac4971846f0b96246c4bf826505e649548e8819503f509b6358846f0f12172c9ec426b8d3e3b7211fc6b123b1025e01b809683d73d440468fcd029644ca02bc0571c71052e0a59194835b1a8c15981ce8297570c83240fb89364562006c49b0b4e45642d385b90b4e041c11f801b09c2029c0d6800d0b4e126c00d937d098607ac9af8eb280af09ac752400d8b4e041c24d84e1003608fc05381ad058a118c9af84c30b4e0034348950b03d63aca006c4e1003608fc0538463098606b42d3827f05be03ec00684e90b3a4d1455c8fa4801b0f2c0e488a323a622948fc880f0986186c177814b195a027c0058001001a015c1488c9d04d90b7e270801b014e4d7c2d393451d0909fe11f83cb0392130c2d984e91146474c45588e5114a47e4261861b03fe0bbc0a58cad0ce2027c1488733001a015ca1c883e847f06b42d3823f05be0e9c24d8cbf214a3cdc7a2827f25ce22ac4349688874f4294261849b04fe552445291f905be0e9c1d790f1268a42ca1d7d34521810e9e24d820b09c64bca16fccbf214a130c16f849b1e6e318413f83a717c25e2c79482371dd90e9e00d8f371c724b9c40388a9114a3bb48798f0285bf4294261849b04fe552445191d305be54d4bc5939b000200dc8fb90b319ce08dc7d642dfa14a130c24d827f2a92228c8e988a5104e23fc00d84e1100e22a41d78f87126e47da13fc69d220509ae8ca8e84847f169c0d681070036523c26185972a6908868a3909d20a906b62d385b90b4e2bf4261849b0b4e09ac852801b09c2029c0d6808323862d1c530860f074e0a4c31f92f32ec63c0c1d98f44835b126c00d84e10b4e09ac85280a7035a38e42d9849b04423d1434a84c3003653fca8488a51dda203ca308f2904de0af43d341ad8b66169c13590a500361384053804129fe229445588a311ca08fc14982df0b52) (ReplayFast.packedGroup 6 0x12ec27580631db918063de86010f821ae4ade86dc8f831ef43008301063e1ae4ade95f90cbe2284ad680412dc2484436c812d2b4e4b6c3ca84591da23acc76e85170cd71dec5e68ba70f822f2a300c7bd1d9220ec2688ed91ca635dc30a850b07c256f434886bb1e7a1c1c76e8ed10c021dec3358b84881b1d3c20647c388da2e123dec23f07a70f4c04647b385de57a23d7c759102d1eae6f48e0717fe2ff424c40e1a47a56ec07047a982221caa3d3c4d120cd0f4e26883d28f4b12747e647a1893a459a3c6d0f702963ed23c0d5d30d72580a3bfcf9f029641f23b8c041201a1b5c96d4313888a0aa4189476b81fe1482395c03300a2096c39547678226209429d83268eb7044c08785ac8ea70f2c0e4819b13fe308c51f473f834613ca37fc5ab0dfd1cee13181c105f227fa392cdf10e3f12748814139827236f2389c64112e6154a384c3a709ee25cc1d5470789a6473424a470385de47d4b1246f98dba1bde2699085009a100c24085f709f21484379c37f0c1652e2012d29500c600948a446ed83461bb22a3c53b0a8e15144c689592ae2264a377c2d5112a2712376c19b1cd104e60aa81388dbb48b475946cf9d523b4414e81ff03460e02364c16708bb0d1c22e91948d8f016c3d6433f867e2e8c29787bd0f662f3a362c2ef23ea4652361cd9d1b6a5d846fb46bd83fe0e02298cd3909ed06be69c8530801b00340d7457f801a15fa109c00d04251ade0068a748d4b003447946a3801a44c234fc00d1a911a760068e8e8d33003447b4695801a32a2347c00d18011a1e006918a8d0700348c34679801a301a338c00d1a6519be0068d248cc3003489d465b801a3b0a32cc00d1d8119460068d268c9b00346b84647801a3992322c00d1d8919060068fd88c7f003469a4639801a34a231bc00d230918d60068e128c67003486b462f801a454230fc00d22fd185e0068fda8c1b00348884603801a44222f4c00d1d75176e00691768baf003469145c5801a45ea2e0c00d22e516fe0068ebc8b77003470745b9801a3f5a2d9c00d1fb916be0068fd48b5b00346cf45a9801a393a2d3c00d1f5d165e00691808b1f003470a458d801a45e22c5c00d22151586006906c8aa7003481d4531801a3e22295c00d20791406006903e89ef003480344f3801a40e2274c00d206d138e006904089c3003481444d9801a404a262c00d2219130e0068e10894f00348be449b801a4622232c00d1a5d1186006915288bf00347e34457801a453a229c00d1d59109e006914a8847003487e4415801a343a1fdc00d1c190f760068dca879b00346f543bd801a30121d7c00d21a50eb600690b4875700346ed43a9801a43421d3c00d1f4d0cb60068e868633003474b41d7801a30e20dcc00d1eb903160dc909a80eb01d4a9b80c4837304cc32f81b91d92487c70c849d05e645620dcc1330cbe3b2490f939723863cf4135818b03723d9c7ef9045231e185c89e41b983ae06e217bc00d21290bd60068a3685e756f4091824e84f73cf47df426b80fe134c01d806123860fea127d2150806011c240824ba1ba1daa11fc00d1d7d075e0eb90ff26be3aba0ebc62d08f63b249af8f3b20de3ec498f805b008e241c98990f71a2a40520dcd117035b183c53b413584f65c2a099c00d22e904c6a9b8c2881f70664b9940f595da400457840e782060482072d0f70bae44aa05bd335057e108a04ec50b2ef901c6180831f007a03ea00dc2bd04de0db41b5845f0eb50036006801b013a13840118f74803702740738071003606b47b3401b8036138407280a7013a3c7a038c09d09c2006c07280a7001a01c405b8131033a38fa073c0e5013a3cfa05bc49b1ea2027600d80b700c209c427080e5014e01c4098800d257a4eac07a92d92ce2040c09980e7026a136c8df8605013a008c2e0892903721a442b084612d7214643c981d708ae45120ebc16d039f111480e955c8373006c05b80e70b824b6412a8133026a131427488ab10d224b20cec4db237e181403092bd008201fc90a96050eca0f8c150922b2ade1632099c135016e04c400d806104e2003404e84e101ca029c0388023033a158409981411db106760ce80e7001a02dc00d84db237e1814098806104e24af407284e1014e0274262807100460104aa488ff114656bc0dc807f242a58142fe876507c60a847fb904e83731384006809d00463b620cec0e70b8204d400680b70036136c8df86050262018413892bd01ca1384053809d00e2008c020819d00fe4854b02823f0bfa1d941f1914505423fdc8c890470b162cc20cec09d09c200340118eca81cf0274270801b01ca029c073800c826b003407284e1013a008c89340b789c20274006802315f9027600d80b703724b6412a8135098a17040ce86a305662f64a548001114a22ac451880f10d2474c0448319039a02720cec01b09c2039405380b703724dbc96c83a900c2003495e80f5125201c41388607070a136c8df8605026a008c0e781d704961a440ce94f90a321e4c22b424b816e136409a41d781ca445a0e7c0e5222e039400d81ad0dda43da05bc1b9026a03942e080b7047e13cc74e40b7801a06e400d84db237e1814098806104e24af427080e5014e01c402080b7026a170427980e51d3906e609a85c109e6126c0729102826b06e4270801b01ca029c8528131001a)))) (q (q (ReplayFast.packedGroup 6 0xa4c15e8265067e33647f742658e0a13ac3bb806304ca46ba300c7b922d50b160f9849d0fbd07ce0f9847b058a1ee2033d4cf00cd0bc62e682f082b3056432f8f3d0dee1efa281c05b00a23672178c46f0d760bc4b8282230661103602685cd08de1aec20687f30fea0b0415e87348253533c094440d8b9a11bc35d840d2e0905669658fdf04de478c02f865f114217f42f78cf91e7a007468392cb26d2140c15e89532bfe0bfc34892df02b24a8c8cb4503809a0d7c1178293232e5b8430a82ef0a0645248a186930c7a4a82281d6e119d6466a1ffc1b101ee0ffc9a285eb014e10c426891270d3e298a218c5eb07990ffe07b9345086206c407b85030c6e134430a83ff0985140e9598456886303dc9a28489036203dc17a826f0c6e0d4497a864086a3185401a87a6836303dc11f934508623b2432f81b106a23cf437b8e951d6a3ac434b86150aa2167c2818d6f18a1140ead6811b0a0e3ea428182d11d490d4676c83510912180436e83f785a200849544351a88e3b6423d8e9d11b639aa119ce6b04663aa20d8cec9009a134432f866307ee3cf437b8c331d6a3ac461a86150dba2284ad68cf90bfa144427d835102fe05240d88c8c86a3393428583511cc64c8c0d4976687ef198c7648f3d1db211ec24484d10c2a3b4472986dd0aa2167c28b850b114233a4a258cf90bfa23043a4874f0e5215ec76e87790b9a0fda331c4311d92197c3318f3d0dee3a5475a8e4d1d623a9434b86150a1615442cf85028cff01342018481210a14642fe85108cc73b2479e8ed90c033a7423d84d11da21544a2d8ea888634d1421892cb0c0108ce119838c886310c403486018cbe3cf437c40118a16044400845719d4a09a473144318ae23cf46bb865f0dee118c15e8215114256b413791e30036254ca8596e10bfa484436c812d2b4e4a7433f84311dba1db42078705067d15c679e8d770cbe1bdc10a88a12b5a478cb7085fd0bee484436c812d2b4e007c2348edd0ee61e54186806309d60cfa008c75902ea15c445988b710f220a400880bc8ac7134438144798d72574c27a84b108f2174a07bc3d301ed146eade923909dd03de07b8e7e89cf12747d641a585d2134404682ab271e23f440681a51c090b6e27584ba84e702349c7880d034a458207bc7bd01ee09cc1e982da89331ad4b6a42db811a0b6c6bb8e9d07934e2c97f42db811a134474e82e90cbe3a74764802505b6173476e869b0a363b4216dc4f50d6a224417c8a42804b09ecad695a70082228441d841902364aa47d4807b003e017c1209229271a0dac1ce8ad50f3a0374b9585cd03120f1435f82db004909ce79e87bc846303a432f8f0d046200dc139911705565532139cded1c36303460484988463437c85b8cd519a20f246ee40f78c020c0418f87bd01ee139a0f9ce071c161f0c701413588da5bda07bc2310cbe03dc79e81f30d7256f413981350ac602345a88e048ac712742688e2d1c4216d42a885170ef615ec9bc88c0826b1ae42e6846f026a11c619882f185e21032139c5f90a1e3fe20f9cf3d009607cc238866b011a45ac8b38693006e09ca238c4d10cbe173423786bb0f5a04d419895bd05260b7447e8e04881b1fcc3a087f483e73cf4025865f09121034b7090d50f72120424184f50a1e569c20c87950eda018c0f9849d0d521a4c714440d88f63cf402586bb0902141c3dc85b5093a0b167148e210c2a1032139d16b0ff6459a07bc04b023657c479e92a72dfe01ecb70801f009e017c13985630d720b14046916108e2198c8998d1708c64f2c07b81f488e33484254903503520a7c35e42c58d723cf4af895ad2b4e046cb7095bb15aa167428384d108f602343d985510a2e1aa429988b30ad64c8c3a4814f0f020b1423847b389a2352c254904d0aaa1eca2b1cf3d2be256b4ad3811b2dc256ec56a92a7003e1434450865f0ee228ac20c837d08b21e5474984a90ac612ec275806322d62b542ce84d108f6023401b91a70a2e1aa429991af20ae203415c816101151b1e24e90c6846308c479e87c10d8d1eb62e6846f026a510a363c04b0f7e19ae2698481090621445df42318cbe046caf88f3d114256b495396e12422569c0278ad50b3a463c8cd8d3b0952411411887ac89cf0c0418f86c70cd6139c35c95f92b7a02343ef849d23c23692273d6e11e7a023401b87db0fbe56f434887f109ce3fac3fdc615057232ca273c50b24b2468c15c84e68fe3469c92c8fee8fb71ee43ed869328811f7e51091608fb71ee424e8e291b4a185415c8d0a8f731274716466b86020c7c363865f107609ec79e95ad00821ae4b70956d0db204b4ad392db0f2a116404687b90cd647847e6466b8a2e19ac8f08fee8f7347847f346c78d8e1ee23e0c6b92b7a1efa3dcc7bf2b7a1a4435d8f3d011a2d442688e171c3e1dec3dc47bfa45e4562363c65f107609ec79e88a12b5a010435c96e12ada13d42fc86d9025a167428892db0f2a13f422c918f2336018c92b93cb25be456416e86c720891806180831f0f7a18043e086b92b7a1b7435c95f902364a9cb7084f5009e16747688c471dba12a43df8e6a8f8b18541c647c180961f0436e84811e7a120c98e85e10e0d1f0e3e196f68f83012c32f811b2be23cf445095ad14561dc495396e1201a55b420c870b2b4e0df422c801f0eda1e5456a84a90716) (q (ReplayFast.packedGroup 6 0x3b2403581328013197c004814b0c1e00fc0d3c6dd02eb19fc37b403f802a197c137803f0c1e4da4ad6812d23c601ec00e801f148a0dac1cf83a50036065c56091e507860f3c754414b8012183c11f40c1813a11b45014009818200240a58d7726be2d1c16180151ba202346d285b71c520d846fe414b86020c7c00a865f00822284ad680b702321c2c86e812d0c1217fc3b295d309aa11e404693831ca600540cb80f716d63acc57c83471d510026060801500120eac32683dd0b5a1d6c2db850b028a1b24330414587ba490c2048dbc80130024a47823e8013010400a80092f224824330829305ee16dc0ba81450296185a0bac633029718549224145821e03d628586c8801303dc32c832d0b5200e4177966710b620a467780090ac503060628ec9016e36846ee8047168e043c1618df90296255436440b7a91e29da051d33d2645005600a81c904d100560a281c90146197c21081450afe072407b82f9120e487c060805100d20ce405b8047168e0bcc13c9313052603d487b801509ce08ec80c40f585d206ba00ad0b91f66005480b40c1828a072406080a38126028a060c0c101ea197c0a2857f039203dc483921f008e0bcc989808d0d8611ec02d8da5090a37f207ac65f084215fc0e480f705f205148e1865f243e09aca9593970076241c05b88a12b5a18242f7864f0c96194c0968d03093214f43ca81f103ce018c8a481cb03523e540a5900e818305140e480f70afe241c90f8421067202dc32f914305f218046ef8da31bde069c0ff850b00720d1c0ba82e90552216c42e882911124f4c06083e91b760024713817d0702173407a96ac8c0305140e480f70afe02dc32f921f2a564e5c45095ad0c9e192c329812d1a06126429e81f10f2a018c8d3457f828a15fc04986008aff18f4210823f243e0ce405b80470cc6167c34f865f05f2029c35b8279166a029c13c86b7012206bc0be81e70afe2c62331c3af0b161ea42dc463d884214c605384c288430724210860f014510860a281c926be03da19cc1c9018a09a604180a283db1a6ca594145828a07243008083018a09a490f81ed016e011c989865f05e61e847038dbf1c461fe46d3422b8316522a0a2c65f04d2180490f81c9010603141798047262629840f684d1028a1274210414589a205120f6c5310c02487c01d86fd228a470c0e48083018a54ac9cb80b7114256b441d85fd044608ac096877500f61c141e381ed0672167c8d145318392180404180c52a564e5c01d86fd243e06b430a8293029e09a405b865f114256b441d85ef0bfa088c283812d19f21c14394877500f613d40f686910d7e18ec3f788d311b21de444e885f12124c8c88f40b79e7a02da0d7d529143102de31e8601120e198c31e86010cc202dc97f881b23f206bca238093299214c20d7c663016e4bfc40d91f90cc207243008083018a06bc2a981b502fa1ce41d8875c835f4bfc40d91f9104e1984097840b035d02de330866305d20c04300863d0392020c062807f016e197c3339447030e024c6de83ab02c61a8c17c8aef0c362a5c8539697273a3812333c6610602072404180c50cbe16b428581750cce36f40da855d02fa051c9ca82f9016a0eac57883470a221c3c57646678b5a1eec33046638c0218f49af84c4863b0a343ac831c8c7b3cf4134c60114c2198431b86010392020c06284d1265609a42a946018392028a05bc1c90146180479e9519016e029a300cf3d0392028c053948f0b2332bc53b42018d2e0802140c07f05011126026844881e30604078457180625112272c175244911c62ab8b2a80e700fc0394469898e507a0afc15f10c90fa622383e885a31b7c16840e1967e03820cec92b033905e6180817888ab0c0422a42c58da60b12011d1dd004510be3558022881b05bc5d243ff971e199a078c08101e10fa60ba83e886ab05ec1aa42d18daa3fda119c1e70ba1083e27e842e83633b6430d823281bb15c475a40a381ee06c41ff80a3041e3cf49a2865f0dee03740558225ab5a569c23440dd8cbe1bdc18f82c5081a1bdc02688a12b5a4aa408d8cf92b4e008403d872905a2089456a80dd0b9a07c435f912b0ee61392055c0ab25fe206c407811d0f4102ae7108e051c5202ac70c44699142046c03d82230532271429b8a2e881b37c4017849d09a21f34882420f9e7a4d1432f86f7041e0bfc392420f841e17ac8938fb5061e447a17fc65f0dee42142f78b5305e31e84714420f914217bc88b820396a6465a0f9c05b23ee206c6d285911c51056654487aa81470ffc0d880f7009a197c180831f02b2028c79e82f103e617ec16093570d72083c60983a1040618941be933905fe4f2a0f9c65f1e7a1bdc96581f3210a17bc300849d22ce186c34988d4868b2a0c54641f38cbe1bdc0268e2d0b6a421424085ef0a0e07ca162c6cb0da21b342878bc481474d1432f81591e7a0bc4051804d0dee421424085ef0a0e1fc42da82c4865756ec908867c85e3173423786bb05e219f42068bdd0e0211c2178c5fd05e1028e026865f0dee134445095ad04de4da4683801d23c65b8403d85fd0bee4844283812d0db2569c00f804f08d2040c28887950eda4b6c18684fb0c7a08bca85832b068a4f5427582dd25be0cfc34591a7264622cc45b91d31052028c05f81a91f2918f68f1805f19f25b841378d0709a2) (ReplayFast.packedGroup 6 0x1cac48a8556873f0c9c97f881b076e097c02380ab0472031400a84830bde0e7c834828d23d6418414992ba873f0f241934383808e01fc90a84d30902100ca9b850d01fe295c29043278472002400a907084bf08e4055825e84730b0408980090cbe127411c9345064e01fc0239605242a02342fa872b19e2440c26984032a6e1d9427c80ff27e21482193c113015600241938e9c84730e7c1d292ff103e26bc40e809910360b0402684810a0e42142f7849d02260144034865f077e0e0c0ba8fcd0f7e459c01881690b6e1a5c03682392b710e0e97f882110d20ba4004865f170e0f3c1c18f0d230644f21e7cb8725fe207c4d7849d0226134432f85b72a8a0374899902309a615dc37b43bf873e0e9416090850bee127408980ab09a2197c7648c431d663b6462385b703fa05d406e8ea9281a39aa1d2c2c1093a044c055800909a2197c74e910309a605d437b91170aee16dc06e9018873f0e7c08983268743005c0f3439f80a200240468563224d0b0600a82f702260b040049345098a0c9e395808c8583044c0348009002a02ac268865f0d82356c11f832713aa554c09241d385f2271a055c2c101564d140e940ab893a01a400480830cbe02ac17c889505aa2a52055c0090cbe02ac198c4d5247d02ae004865f0dee02ac88142c18012005426882c10ac20ba414c88fc858304cc00484d128a220348e9869f2571090e0b2890f0346090c409401b8bde1cf2004c2c100360cc40049345000a38a200dc2c10012006c01788d10fba206c407945107074d148cb4351822616dc28a433b893a4582193c113064e04ca19cc5c30b6e1712198c2c106624acc1378009003613449b4801d22ce4ffc30d82ef1036203c8cb859527be0a4c5b195151fd50cc6004800589a20bbc3ee82a7000a000422d42f382ca1a6213fc9af04fd0b061e9800884d7204c4d781208497115c43f8552842b46dcaf2912c841b12cc8e441e78902092c241417782ee1d64bcb95728037002404180f7268a006a0d8c175034f1274844401b8012006c01780150fba42a200dc009010603dc180831f002a072c00d81a726d20b0435c8bf10741069e00a8dd101ea002404180f700360b140268301063e0054268826f25662284ad6801d0bee01ec06a80d9045e0af40d38cc720fa42a4844861b02720e347ff41a78106396c398813881eb005484d401b8012020c07b93450012072c00a801b1ba60d446ca401b8012020c07b804d002a197c137807b003a478c00f8a45074a006cb9d83310d221aec7cf80150c3641f48548d11215900260d38008813f1394330400981ea4d1407a823f09a2002476481b1022616dc06e821500d2027c02586dd0902120c6238e6b09a6143425f409f801206c40f38e530012134476481b102260144285816905de027c40d881d104e47e404c80bf25e6083407541e789a23b2408985b701ba014472e8e470062249c0b4861b05de3a2c0f3809f0aba066440d882723f233bc052800f2cde05320d8c25f034f4d7c07ac1a70012014400a821504d6183c0359301168e053c16181b10aae45141798339168e0b0c8a2801500d6155c307865f049e0cec07a8fea86771274866433989a21b1486f42f3802a03147d090690a1611720d8c0090c1e06c2135c637034e002426886150396044c17993470cc209ac2db816f01ba079c9968199056e0ce499a81810aa50ce627b9455075d0ade2db82b7248909ae9a3866100120144268826b266a060419d84e885e700240e58615034e04cc1799335029e0ce492186610c820d063ac85b70226142c1a0965307b6491219cc4d102260c9e2db80dd0aa50bce2db801500d20494089861505e6490c330816f0eb2581490a92450a0e04b49c1965323ca0f6c56742f380d201442b1870884d7002402885630751072e00a82f6834f072c764800900d20054268825f022616dc06e823f034e09ac735829da86254441c18371025509ae00481cb04be08fc0d384d11d92044c2db80dd042a013432f829d09a6120437b8403210a17dc3b28e6b015a24bc13587432c1d0a761f0800880cf020403387d684d715740cc81bd03ce053c9e642698aba4704b0741a780d2197c0d3425f802a39fa0f3d3af257d072e76c8009036301442b1808c81bb055c193403fa6b64522004c03f0c1e00246bb82c5042a183c7648049002a09bc95988a12b5a4da48f1807b1a0e00742fb805d01aa036411782bd01ba04e41be86d507861d5a09cd3bf26ea4ff202bc47b248100fe0048139007e01ac02b8d768297055c0cd97672c99015e10a806b01ee005432f88a12b5a046428680570296574c35c84d509ea11e4ad385d3011a212c0d88c3527d61f243af8787077e496a0d8c05b0d9d052e035804b00ae56b428388a1042a005498e86d70bca2bec3e4814b035f060c1dc93fd144e2e6c87296ea82973b6407b85b719463aa404692f304be5dea02bd5ad0cbe046407b80150296574c26a84792b4e064c93e81af00ae398c7528eb110ba20d4b4a41af802a070476882630a2e2b920a5ceb31db223e404640dd89a206c406e4139807e002400a814b075619341ee93470cc2134430d829d276a04e40cc81a328aa16ea0d4d439103650fa0a5c01509a2197c11f948f268e1294aa986610d3a0bdc2db814b0c6e1f142a9414b8c5e087c270403f8012))) (q (ReplayFast.packedGroup 6 0x16cbd286370aa606ac960866082971344317861503fa052c33092c109c108ce22b863714b60232101c2e90012005410141718cbe03220acc057046605643c593450c82043c09985b702d2142c0b8805b110a129a119c0090cbe06c43608178846316e439085ae82e3109c22f808d058245820acc0c701560054092875b0b764c042d581a313a608cc4e040c782b2031c0b8823126d21e2c22e808c8463031c1184171818e002474e40c78bd6031c0ac800905de4da40b882a9006a059417f880d27be23a404542ffa3a64ffa154c0091f6905c687f8fad23c242ca063c159018e00240b884d50156197c2018b8f0a320aa417484d508060fa4ade84ef0b0212ec17c82990ab10aa626a8cf1004e295c4508df082e3056400a8171046256b49b48507011a394c7688cb105510b060b482a9807207ca118c0ab1aed05c632f80c702b205c4ad693691f7e141c1188b23012e3f340b281f322c108c60b895ad0a0e00247da803502ca447c0f9c10f0c3905c60ac82ef090a107c40d880f271e05c20acc2a902b222842f781f307a63b620f9c5eb0551056615481590bd63b220acc231002a049400482a9018e02ac32f85b702b235e46b18697021e2a6491c89d282b3135405580090cbe07cc28d81588463002415480c705823b2417f82308583005409280ab09a20b046bc8d631aea185408781690a16248c9f242c1815611ac24f8e2285530b040048027018e197c1bd84d505520e5645095ad107617f42fb830c86f702ac00482cb2b5a141c74e920b223d0b2e6b58d9924b237ba154c0ab001235ac0028df2818f04cc0638009002a197c0d882e9040604642db83e10bf60be452185d90ba215d415487690596293432e87d50fca1fac5278a4b072a28fa154cb6b032e278a101c65f03a704943ad81d2834b093417e812786f60dac09340c780120efc0d8405780ae080c15480c7034909ce40382ec84bb02b429f40c785d2002400a865f04ba031c139939703021cea139c0ab1c31097626a82732a56097445042738156197c1399345084302ac5918e0484e701fc26a93f10086485424084030bea305c3b240c7900e0ba4004865f03da031c9cb95ad0a52569c17c89c70a6e2902063c5b701561214063845b0a2e37da0f6c4d308062e3c3cd8382834b080c154805708424d1476482e9002a197c0d2843104e6564c8ac808d03da466a139c273083e528404641a59d920ba4004865f07d20f740d24485815638820f6c2ab089a07b2210c2a90406108402b447983465a12235c16d0b6e068c20f920b08b6207c4d7852688b713440d1893d083d10869a2865f002a0ba42108431011a116c22ecb211d65116e046816d26cd10c6ad6850d1142012c269953300c23efca9b8b8f0db646ecaf2896314ae1f5c29488ed12d1108617480090cbe0fa41ee80ab034a35da1eec04b09a6120420195bd2a6e2e3c241850d01fe048c52b934c8553080c02b83dd268a04cc403866102de111417485b72a3a031c4038661011a129c2a982a928aa06649da43dd80ae080c1ee813287d30be449943dd8012005417480ab0cbe0f7408c83e126ae143417c83e908ca08da1f4c5b714861764330844502de28fc4f18f070fd230ac2918a4b138e14e452043e188ae08fc0468dc902da475432b43dd886219321edc5ef08d5080e02b820305d20f241e7952b272e0a4c0c685292ee6451403d804f088a095463b91f6879f02ac71483c98d2e1344985846a84070f2402b83cf1d920f6c101908487b70f3c764800907b6080e2f7820287b7228411843cf879e22842f783d30bd63b621e9c4d10d2e11aa1e7c3cf0b6e0ba405580090cbe0be452183d314921a5c71443d380961afc3f284810b8e292c28685350dee147c52043cf8cbe002417482628793015c00483bf85d2197c36087f70cbe356a1d2c15702da191a18cc5d10382282c0cd873e84c70be444a890080af015c18c81b100120bbca959397114256b40c08a510c9e1434bb984f1196e135400a81c10cbe002417c87e7223e098c8818517163d0c6602b8319001202ac6f68327aa562284ad6921d00f6088c067431980ae0c64193839faa562284ad68223243a01ea193c3190b6e02ac0048b8721ee493c6f943198012009c1779397114256b40c0818d243a036c06690f700f61d8c20c922704ee4e341b583c505110bbe00480ab1be1015e02b82c18012445a02bc0091d3a015c00480ab07a613449b48bf7046e357430d82ef0b29097e26a91f28473204c4d7880d113605b42db81a31682482a0e8c02719e20744b3484d519422e3c7de8ce683a356b4283920b202e3efc7de9100836302ac004865f079a046464f405780ae3b2400480052231015e2db8009004e33c405584d10cbe06c474f8319185a35ac30a88a12b5a1c2c283850d0296397c02b84d50aba12ec17c82ef0bc61ba40e8940d0e6e43dc16b8b5b0eb22d520e8ce9f1d0623e40e88e9480af00240558d6b0632134432f8e9b1f7e015c74a42018e7a43da0d8c009000a449a055c2390582005432f825f0156069c662824e8157097c16080ab0472005432f81a7198e33141c140ab84720b0400a865f040206c4100832725fe206c1db825f015608e406280150172159c14690a884030c9c97f882111ca206c8fc83b704720054268839f074a41a424e8200874b) (q (ReplayFast.packedGroup 6 0x2407b801b0d660c7c14e82030f7e135c02485b7054e558c409885f041305b424084ed0a0e482ca01977b007d080e16284d721860b445c7850d0195057e0b685b728a24cb4409885f090213b4283977b02bd006e14e8049003607f60029198803705b42db80050906006c8a340f781ee07f4004831f03861efa0fec0f70012012c18f81c303d6012c24084830a0e143c286931d24161b5c9dc8e2083d705b4996833b0902120c99086272639070e02584d721862e3c241850f0a1a4ee45ef870682bf05b42db811328a2204c4d7885f03ba15b4a0181990a9e5c7c01f40f78012001407b815f0096020400284810906141c98e920b0bc6097c0b5c33b1c49057e70e80ff893a457207bc00909a60204201804b2186120ca9b850d2ed603fc5af409da8c23794a2890e0801318dc0998009041603dc320802b82da16dc087890f0a1620ac40989af10be078c0ee809d280615cc1c48365034233ea004c0f70d4a00240418005005618342d383ad0166059448782b90846205440688111026016c9d192851002474c41489af10be4e9426c81990342162c2ae8603021e16dc285836119de078ca018573017e02940078389089e051c1a694788057002407b86a50056057c54084272746154a0afc00901ee00ac0af81371f7a154a0afc20d237e0a44020821501cd04de2db845f09421382073c00501ce1402015c133001203dc352800502da513c406881323a6217c015805702be477c09b82dd145619044b8850b2806126a0afc2a70d4a513c40989af102220a440a880102da16dc046845f021e142c05e94ad0c3207fc14781dd014a153c1d895ee80571a94a278811105205b40408041041a01848df815f0c0e1814104802b014a33bc320415f8b6654dc087850b277a00aa09bc6a5289e20348e994130332226c23c82a7102220a440a88010b6e08c41d794ad19de18640ff8c37051d03de31b8009026e131418f81c302d603dc0f5826f00c209c4aa0897b09d2040c08b815303360a9cb8b8089102a20344098801239e26bc0af81210cc20d2c19c40f7838603dc0f5c2a7049503de0b685b704de00f403084db04e2550430392bd12f6040c08b8513070a5c5cb3281cb09e60a9c28287932ac6204c4d7885f03ba078c07b8199087e198421e82bd0776086a0e5c19b00ca210c090416b82661194a1882a702d619820e1c26f000a070c280858d01cf066c00285b71f7a0194230884301ce55020e1c0050c7e50c4330858d057605ae0b581cb011104de004813302da529c02b8815101a200415381cb0cc204dc148824a826f0a9c0e1808d03fe1864a3c82830762289c09b41c3841a070a0e5c81310be03da09bd1d322c23ef4a09819922c213cc30c847b09964f6cb8f40f782d616dc39e93552ef5002600480f70c6e13143ad812501060bcc4df8197057a0a9c4e240f7801218dc26186a50eb604940418051011a252415c880d1022204c4e291d3239e20a44d795c10c82129c0b28137137e154c2ae80db026503d615c89b281b733bc05280ab8b6e065c0ee83f12bdd002618f8009098a036c31a82f507f600142c78619054e16dcab1880d10260a0c4d7885f0b7602ac2a1964d2ef636f414e8660815719e409080ab1b79036e17a81330226015c26d80510b6e05b4a2888851026129c5c789af0242154c055c0810885015e00286828013130c0048132802b0a9c4c34009822601442db816d28a2221440a88130c6e02342538801135e07fc153812103ba51e407d8552800b015c07a80db000a08cc00a8009007657740498057114217bc3bf808c8013001406d80150cbe08cc0ac81ca800b015c07b800526d2015c0558009002a37142f58d66800b07f400240db8406072c0f5823300ae00549cb81812a560a4c04988070012010c03f88a12b5a194c327921d01b60334bb984f10ec601ec02784d504824e34046836b244607fc1c0828920f508ce00a80ab00ae37420f5c20300120c9c10183cf03d501d69cb804300fe134c03080748397015c0e5420383d6015c055801501ee080c2f593691acd04c626980610261080e0f581fd8bd6005402b8e810d2e02ac6b384d107b622820f5c0570156002400a84d11b8a07ac9cb8181031a3ffc87b81fd20e6024c163905e83fb015c00a81eb015600246e2939703023ffc0c690f7029e134430a8a51071a41aa0f5c01500ae002407b80ab1b8a4da4002c01500ae002473a800520e5074e0a981651f0505c626a8272818f031c52185c724f5031e5218a3f013f171c23a405780ae002400a865f018e011c04f817103a653b4a9588a12b5a4da41678a1d0bde17e417c851109f207f41748a41148e122c0f541fd80121e3404641d3818e197c17781b1242a17ec21040018a1605a40878927000207ca0d8c047242a093c24085f917dd05c604f8057018e005432f817102b356b4450870b17de05620b8c057013e05c40558e2900ae0f2406341ab8dca4c720b8c0c70012005432f8cf105de0566ad688a10e164e5ca95804700fe29dc86e86d9025a1444164821d044613f4186819100f61354522836b16d20f0cb6b414b89aa0c3204fc057018e002400a865f029606c417481d30f1619049a28133021e16dc20484571b9202342a9881b1152209c04f414b82b2015c06381b1040605c4320813309a216dc28582330296) (ReplayFast.packedGroup 6 0x7ca004c00f0012449a00dc0051c5e006c8ce4009801e0024ad1802a813b20a44d780da809b430c025850d01d2120a015c0052359003e004809d001e00ac02088a12b5a568c385804d03a6066c0138511222e0f8c7de8c0b1f59074ead180272b5a228418f81d30bee01e488b80270a0e0c7c7de920b2202339c1e04079ab5a1434450804109ae526c0308b8f088625f43cc822700f1074ead685072b461d140ff85b703a507fe85b822d21fd074e0a98fbd0aaa1a9c859404dab4656b4283804d03a63e0c48782431026405c42f87cf2256500c80a404dab46328401395ad0a0e2284385831f09ae143480a83b519fa16dc90584bb202e153c2ad94df25ca0ae4801402b8012027426b800f03fe00ac0cd804d02ea36646058dec82eb42ec090404d8012003c04e81ff00561acc26b824b09da16746d2810f04d6243a015c1250106063c5088231041601340ba8db90056364a0bac175208908c611c8db91b2616dc118850b021e243c5588dbb1026171c42f94031b8508e6017932d010a204c42f8f8f208a413428587cf2806415a0ffc09d001207fc11c8241222e009c18f84d70b6e3ef40908de917ee56f4221825189de1abc2e942418336054c26b86b30482092c153928507e63802125d087024109062aa804b0902141c153946884730024120911702a616dc2aa81211baa08e486142418096090435984d7090612042768a250b3a03a40908ddd045a3802090c153022600bcb8981208483012c2db8fbd0aaa072c08984830902289428380e908fa51a211cc2b92c2d07fe04e800f0012568c80c40e98e16135c35984ed063e2e3c98e8cfd0bc21a14383858709210276007809d01d207fc1058083000a503c0c78239033609047dc802b2235090613789dd1cee01ea11cc0051f2600ac82441ff81d220ec04e40e9813a56b4283800501d241540a981ff223616dc2aa842883ff22842fb95ad0a1a478c13792b304a232dc03d852913da390c4f940e9813a0024ad68507000a03a480d83b5223642fc2db85550d4d03a6ad68005023228ac0a5819b01d20704ad380bd141216ac29b83a281d3066c26a84ef09e216740748103254e01ec00f83250976161415389fc81d3066c0a981cb041a0ae487040bda3263ef48b2409d8012020c00281ff024a04e4a07818f013a412470e8fe303361d9c2518974813b0014a0785b701d2072c558809d04623e4c40980ab0a16217c2e380bc8467001480d8df50036446a0ffc00503fe466411982a72ac508ce2db8083101a204c8e7885f0296072cb92964d0437040c05285070cc907fe002809d1026217c0fe85b7029606be25b964c8297001482a40bda8064172055c0051c4a464c828801b822616dc0e5400f8012006c00780ab2b46445cad1883b041600ac7da40ab801e006c0408009000a2284ad6870b015617dc05e8215048602048c980f582d6097a05ec20b0a0e0024002920b0056052c7f440ab801202040028215048628ac12f91a4801f006c00480ab01ea002418f81af043608cc087800f0d6637c2007c4d7121e204c4d78811105220544008165006a0134842848109da17f42fb85070b3a02f40ee80a5001e066460781fe8467368410dc04d041605b401582a72ac6204c20d885f1b4612043e78507280636aa0d7c009063e0134105811302ea06bc0b2890f102a20444098801105226bc84284810bfa17dc2838571014a003c88b84d70d6613b42ce81dd03321b640ffd6d7054e4d620d7c20b009a3f7c0bac11300a205b4015945127de204c7f3885f09021f3c28394031fdd03d60fe80e984160014015817529de36a2055c01b035e02ac00481250106568c0748d991baa043c07a40e984f2044c07489c28157049404180ab0dde068608782a31b3102ae00482a70156043c0898da48157086c35983cb09ae04940558231024a06846d240ab8b6e05b410681992ac6204c42f89af102220a40408083006a142ca568cef0ae6153c05287490976051c0558abd0c4e4c7455d41a1aac6204c4d7816d0b6e078c106819f0342066442f881110520264097808300a200bc0368391011a095c0ff94ad19de153c0528147015627120ffc16d1fce324c64787cf03fe21dc7f793b7110216f487d423182da133c92c8239265a51846cb421b82da16dc0928083032e0a9c16c9563154e204c08781130a86217cbbd8d9a835f006c00481af03f908560028fec841b49240444201800a503c9968e1c835f0014040809d083607ac12f976b035d07ae00291a4835f11fc0b5d0dd27e5057e002816a827315240878da88037002400d813902be568c45091170bee17bc18f85b702da1cf487b8cf32819057e09c801b0012135c01e831f015a0204ad188a12b5a143c286815f216e33b4a3093b919fa203488a84bb23a64dd49d2804f0635057e00495ad0a0e568c040920b1456097c88f4139803600140af831f114217bc2fb813919ee446ca0685b702da080209cc8a10bee0b14137807b0a52355409c415f80360c7c0408009000a2284ad6850702be446c90591232ed6097a0afd5ad0a1a143c450803d015a0204041900d0dae0c6c02e8cb7054e1f241b581af0e520b6449a401b803608340af8cf10012080c392415f841a006c88b80091be2012c26b81eb02be430c33584830a1e27d4990420d803603de00291288037))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0878009017e00840638125026e16dc0b4850b081208e43e796050352437402c91492582415a09bc7bf008e01fc26e810f242a12043e7870b0a2213ec27c8b2509224af426092110d02013c56a859b0b3a066409b823183ba07840a7954321dd04de42091d31329031e03f82a109ba0c0403493972a5613bc45095ad0f9e55b4ab38c5b107616741118b0323b6082caa384bb0cea19dc87780c714fa29e453d823d143d008605f80ef09ba043c0048137024a24840108169137e063c2ae825f033e1b7401a8b3d013b0acc4088813013a27120cfd5bd024619cc24883a10929008609b810f0f7e049449084dd2b7a13bc2ce8ec902ca0acc10689bf138a06640c7819707e2157412f964b029a19d43398021016a0e642cd4137914256b438586d921ba1f3c28886e709fa13e4a4d81370b6e043c2048169142a0a4475c8e7104820abca134137826e053c0b28a112c324b747574137821e0a6c170813729b2219cafb4137a2be337c76740bf81de043c00480bf026e4c040a7819f0b6e142c20482390cc2490caa38dbd0e120144018825b100a01b20cfc301168e049449082a107f625cc27492430cc20b4c222844905c227344ec89c7048a10ac1cd849707aa272209bc009026616dc148823e817f03bc0878009000a08c403f8027026616dc0b4850b081208e43308271026e09040cc82a302d209040cf84090d2a08e4330829b142a296c47884e309ee206c40f8789059226a441389af158a15cc05f81e306c60cd2151c05b0996137450a931509c6153c3c4859b19fe5812138d2c114ed08c6087823104e205a415289bf0546063a152c2710b6e043c204850b02d21374152818f0c8e39dc4f589ef295a33fc2ec854f27d10a9613882a38aba05a42db84dd021e285414884530c8a509c12087890762066492f4291a95a09ce251828a84e317a40bcccdf084d03be07780e502f1090e765829122b505e62ed80010c3d03be0778125021e05e412887bf0b6e090a128c4d704a256f2121c9d30ba61abc8ed41798ba2274c2d585b70b8103be087800901de01fc0728027048616ac0d18001084e09040a788a1012a17bc14981788487043c2e091610b6e05a428582390486102427942438cc24b0452d83ae81df043c0048243114256b4385851109f613f427c949b04e203bc508818f03822a940cd81a30dda337c81640efa9362284087830101021d8c139830105360b8455b8ac70a6a0b542978acd15920cac3f287d101dd09ce93b9597029909c600482432b5a2284385851109f2526c1388a1104e60a0e141916084e7043c2d581a3099e0004120828b1d5d09c64c2824d2b5a2284385851109f2526c27d84fd0dce437436c8301040e05340cb83b107e2565c14d82e124e6509c58d88010346205459e8eb0848708c413882730002090c2f4429dab7a19cc383429182ca4d92147d3650c5d0a0e66f8ed082f3016c26585ab0346145c9d2881b103e0edc461857d02f212ac98c427399be16fa138c45304864582135ca151b55095e7038a971bc508e622296a4835311343a79652833b3f3c1458e4c80b34c7490a402b88f626ea004c0090056445a004c02b00121312013c19d23910026015800900b20c9c013815901cb135c12891da804f56b4450870b0a22141c2f7952b05264e5c0a7802709aa2c9427784f10c26171c348912b224e18ec236940280b300240159127000a039402c8df52246160c24e85130806441a02cc0e500b206a46f88b8721ee05bc996911e8353009c67887250343135c0239215171e1204512870b263a39e41c585e103020ffc4be852481cb001489480590f9e0bac93d847501ca4a1a0b5c619035101660b5805881d31cdc2244059898203a43cf81a11b323ecc6428c83265a01640a784ac8343000488f416b834204940138005047237d47dc897302d2142c80d825f0c260d0487b818502d62ab211cc4c10f9e03a6895874f0b6e37c47da811312e605a4285965320324b0493d40098056002474e407980f21d12015c009005603a40998005016e568c76640e98056002400280e90c6e02dcad18ede81d300ac00480e904ae08e210fc21f0aa5095ebc886610b6e493a11cc009005603a411c4241a75e504a11cc009047d08c602080610f624dba074c0e9016f01ac30780b681d30014ad18eda805700ac31b802b01d20014980814f1c524cb4ad181ff235103a601580091db100ae01580092b4603a2116c7590e9e00fa074c0e9028a07fe03f806b008e024490482c3032207ce12f816b2c0905160028eda81d300140748ecd1c3a464c02390af265903a600285b701b6183c0358047012248240a782c301d24cb46f28da906c237fa074c5b721d23fa41b0914281b7001476a8d7b0b06127428984031d6d00ae02b82f501d2002401583fb0c9a16dc03f82a101b604943ad85ad028a19843ac836103fe0eaa06dd3470cc2074c10f8dbc805704cc11f80470056053c06d402b83e60494389807f0542044c5c1802b26421984309875906820e9c0ffc2bf08920a9456141f38b6e044c9a3866103a6154c0cd86eb27ed074e26e82ec81d300242e884a701d20fec326868f077a068c00085ad268e19840b794f700b222d42d840e98266570440d84cf0b5615444a3941081b7023c0b782c30cc100ae5c1892f0cc2184c15b400f82ca) (ReplayFast.packedGroup 6 0x84004829b0149031ead6850d0a1e02040c1942d00f2039451393b9076230d4a138c4a80cf060c01e96eb15c65c7a013c1570e2a22d414340198032009c3df800d00120944764919709ae13bc2ce87cf208a066c0a9949302ea204c0658e1e804f003400c8021030650b43df84d721862e3c1888250803300340108009004e00640338ecb22b6245c9b2406780320024010800d004e019c15980c70f9e411443f80fd0b86457a07ec2b30336054ca49887f1026457c065c9af1369031e159904502a6524c43f89451019019e7338eaf03364ad440f88c31a6e3b1c3e78ecf089a1a8499b401980120084006802700ce3b2c69e82990031019e00695ad11421c2c3a2802100c225ec394949b0012009c02583011d920acc05287cf0a3a00641b986e1195632d46a281bf08ee1db40cd81d48033526c052851d2b5a2284385874500c225ec394860709ae2e3c2868079019633f42b483850f1e0eec3a3801901aa101c033401986ae006408190450336054c4b7854504190296ad688a10e161d14030897b0e52526c3cd922b00f25504111806792ae152c4c540598d5e1d843934027ab5a1434450870b060202b40c1942d023e1ca48ff8183015a135c27791db0b3a1abc93585d3144e2de49dc925300b2351a006c0210012009c0338661001a554c5a3869d052604cc2db80a5108620c48fc80b3264e14aa059c9a90eb21bc41c340a58b6e55144378dbc801b00240338661088a009c099800d047a1962006c06700120c043308445001a04cc2db875905ae0912033c02105d6009c09985b700ce031c00480270266019c05283a50b6e154c0cd80b30242130a059c64d065a0144089825b03ba202c07540a580ce04cc1d285b7004e0084004829b0aa6066c2aa80a504360832052c19b05361934089861905c25012033c0090042009c09985b7000a019c0048021004e04cc18080a502da193419680510226090a052c18305aa22544f04067830650b48ff83cb009602e410583572c2a5444287850d2b5602940b681d725ca503467e82050bda181403340a593de0a3c2e84027801205e405286610d3a02cc03f802701fa16dc09b852b0c5e066c2aa886f099634b209bc21f0cc103f622284e9084e066c06fd2b5103e26bc7a7965c81671a740048193026e27740cd8552814b05e4010804b001202cc03f8027031a023c5c3819f0b6e037c295862f0336055c2aa80a481bf0634025808f170e08c40cd81570aaa115c052d2b50276090440d80a5020626a450080de816705e409985b70166196429581cb1f7a040c9b7862e816700240bc8301004204cc0b580b30b6e0c0416a870d046228c40cd89fd01fa28bc13585550b6e072c296946882d716dc18c83a5000a09c414d829708f6132c02d8cdf02d6191a14bc5b708a613840cd85550396086e94c821b28d10a3e2ba89e513de17643cf878913f60a3c4f4844b08820d241818782851f1e7c3f4838f13ed09c626e91bf00c24b649b785050e3a181449484930a520d5c1058575079624944f289ef13ee2fd42ec85872b2a1e7c3b089fb10da27e437d877c82f30084aa98178833f176c0cf842682f300240bc8661088a003409985b702de09c432c9563102626bc0f1810326de0a3a138c661001a11141808759048a0c0416b4245945a28c41cb8a3882f300241808021015a060ca1681790b6e091432c867102da01bc4f780b30c66174431782ab09be2de2122c00900420c040c1942d02f20914059830105aa1c344f0816d04d70cb452d8452848b544403781170e3a075c14b8cdf082905e618085e90cde176c03780b302f101be0568081009650341ab95110bee081403782348487096c40280ea847b0d4431a423189c2296c27b419f94b60ea20ced3f7116a21ba09bc3010cc21a7461180ef888a27a206ec3eb0489031e32c852b024218d2061c475017f0b5c22a8a2c80b3030c1f78a72804300240108059017e03bc0638125033a04dc2388da71fc23f3c2db84cb01ba3e4442488f11f56207c96089af252104de0ce87a50f9e04da0cec04700fe135c90a84810f9e1c2c28884fb09f22c9424884c124221a0456a859b0b3a06647f58137022608c442091d305c22b6209bc26b1b4103be0728058817f01640108009017e03bc72a8fe1282e04dc6d387cf06a211347f94137992a2284ad690dd025a1d94a4d93651f9d03be02c80bf0042002407787cf033a3f7c36e813724a212746d5419d89ae067c27793211422063c7c78925033612ec2c289dc81df2284ad6870b0f9e144427c949b01de337c09bcfc924a23f4a077ce59142a394205fc0211fd601640108009017e09447ef80ef0e4212746d140ef8a0639347e58d9d02da044c9d940bf914256b4385851109f2526c05f8cdf1ca502fe7e584cf033901660108640809f106cab140218012043c077802100b202fc09b85b702d2142c06396050f9e0bc403f84dd242a1c2c28884fb09f22c9424892bd09821a04027859b03320ca411841378042465a05fc059004203bc26e810f001202fc0b48137024a24844df818f04be067c178413782d22284ad6870b0f9e144427c949b026e325c8b793651dc104de4218841101e474c9ef88f11d6902fe26e8ecb02ca02fc0928921137e063c12f819f048502fe69e88a12b5a437409687652936090a02cc6370043)) (q (ReplayFast.packedGroup 6 0x68c0e691931daa0d4471240bb86020b84131406780b247fc0408019001a228403392d504bd019e00c8059001a002418080052b5a48ac0a880d9030650b403386bf2ae20d143f587e108260b546aa806e80b300340028fed00b2027400c800d000a02ec26a8101024e1f2c82a4127865e3872080c07f072902ee002800d021e02740e080c7027e00140068151021e00649cb94ed029e09040a1409d801a00147f6800d000a1ed40c78019021e02744df80b189aa1ed40c793a91cee2284ad6870b025a2c0c28884f90b36164c2e381270f2d027600680050f6a063c0e080c713b9016600c800d010201640f9800d000a3fb40588059003200340048005021e04ec04e843f01764ea41fe89c501ea16dc28589d303c6171c421880f27be3b7c0d48ee281eb46741598ecc813b0014006813b021e02c402c855d0032002405d93a9139a11348cc85b713a6171c7198ee3236600c404e9450816301640068125010202c400c40f38b8e1624a4d917081770204058c0f52b5901660068009000a02c40c292c1272e04e409280bb1fc63fc402c8fe881770c0417c8005017605a41708aa881770c0417c91931c3a0b8487084cf00a2256c05d40b1800a00340a880090242043c080812f08020fe41f683fd0162274c4ec89c9139627142e987d90dea1e7c1eb89da8163040409783ed001a020409291bd130a02c4079814d114256b402084af0e160c6c1864143800a4594000915c825f00240068165020204840878005079627342268441031a04b409789c1034607aa097c12f028651744e589db0e661a34a35419f9f7e228403d95a72452274429a89d6831b043c00295ad139e142c8c982011d9905960808005001a00240a8808100320c0409281a5130a3efc45095ad2b4e1c2c86e85110abe13f40a683f5086a0c340b285d310fa0d120b2c16509d655c41a24165977a0c220a8c5ab0b6e464a080c005001a0024090813b021e04049d4413ba81e05a47664121800a3f8c7f88e571fd20acc0274101a85a040445095ad0e161b6486e851109fa081a080d42d01022da44c288a12b5a010438586d90a2213f4b0c876307720714982929d15f6089c20b40f99dbe054c82c40d3800a00840878e6f0dfe3b52065c2e113fd031e0cd81a320a100860b281511cdd006600680090602001434380210b1a00642db866114de030c2cb85b3018e032c02180ad01f2060494740c78d0e19842db865b2a4a0402010c005001a1a1c00480190cc211142c685b714de1d642cb802114f6030c2d980c70197067428040c78aba060453440c382de16dc087850b047102fe0ed8cdd1085008600480190cc2111405f4019800a00342c680190a0200843e582eb0b650086002800d0d0e16dc004865b056621fc0e5812108c2040c9b7858e8033001400686870b1a002400c80590b2e1574010971f2f0206641d89429284e163c06484608043001400680090b1a0064170830105f206142d9816913c50066002800d0d0e16dc00483010cb60acc027816d0b2e031c14885b2801b0024180800d0032032c09d80090042003400c80c301961f3c0c681d300fe0a843b990ef022601a490d89cd14f6034ca6b83c5051245148a4874f227906360048019001a032c3e790ef017d030e0658019001a00840048301018601fc09d818d21de067c03f818d0ee6355c53d419fa72e14a486a89cd0a9629e20c6c6af0b8e11ca0bcc22d27f505ae03f96072a66526cade8581027b19cc06b40c381960064006800906021f3c87780c2817f0c0405f413b8f9e11d209bc19324fa27a208fd0c3242a06ac09b407997ea01e207ec19b16750286ab1841b2285016617081a3099e1544050931110350066004802100322e1c02c81130279016600c8021031a01649cb8e2880b3003400c8021031a4e5c0048b8700860d0c07e808f052618641708e190b6e285402c8a5b264a217442f8e0509ae430c28285070a1e2e3c3e7964d2772370a07ec01900420634021800d272e0d0c5c38009026e047c0b58113027603f4866872121cd05ae71182571c0e068c25595d5118e23c208fc11f02262e1c09ec0fd011904ee08980fd170e1b1a08fcb87031a4e5c021808f0526047c046413780fe068208fc61905c2296c9928e031002068c26789a281fb014412140598f9e379a00cc00d09ae008400480190b6e016408f816d01961f3c09b813b20a6066c090806501fa38c209dc3010532031a09bc16d0b6e0c0415992510112031c409885f026e05d482b4137835e370a08fced90012003400c80cb0f9e285476e40cb81ca0032063c0ad03062de44f0819905aa5c3c106405980320034010800900b205b406380ca81fb210c14340cbab5a141c0b685b70196414c2aa829929bd032ead68507056609cca3440c7ab5a143428780ad030650b4072811f27721f3c394871b027a09846ac405980420034ad68507003200240638059019639b475a819b02ae155426587211a5a3b4c14387cf1dc1032e2db80cb0f9e03f40cd80272c9a3ae4a0c88b2819716dc37680cb02ae593445991d312da504c75840cb9cc61c847344059801200840068019018e56b4286850f114216dc26b874500c22e3c2fb897b0e52032c7368c4925ca0b84ac3843f089a016477040cb801a002406587cf01fa066c0138edc81fb285473840cb801a) (q (ReplayFast.packedGroup 6 0x370203ec575088a001470e9049233a479c089808880b31114002807d02a2016406a819d013a414200cc009001a006404784d5060248fa04fc445000a41248f380df22b9023e00c803f272e053c006800100ea002400d8043009e111400281c1018e01f40a88a0b140a26642e987e31082284c8e9875928264572000c043007e006c00c800d00120c040028191272e04e4092808f088a027c0008aab08ea308c2e38aa51562066c2db9048811f00148a090270f963f12021c019007e006c05f81810086135412e4043807e02fc0218181011e034c00480bd088a0034002815101aa03c42a780d91c5e02748d440d9800a29bc4d08e25252622f205fc0d3017a00fc0068009000a02fc7f18ff11b5216dc0b782b1018755140598842817f003400291ad017a002400680d30032001401f80c31a82093c3df4001888a001405f80d50186000206ac0051c3a02748c940bf9fc602fc7f840d3803200fc006939703020562000c001235102fe5378fe8817b006c006804e81430c0417c84451b820b843a9409f82ce3b5a044c155017d01660028dc101fa3892027c005228d00fe00d8019001a00241808059011202f414c927d032603e401f85b7009e11144f780ab013e04da044c00900b2006c00c800d000a02f401f8445011246741a88e2e8113002400680190036016405e803f088a001420882990112204c4d780a101a616dc8cc40d38822022440989af102a222c0f19635022606640718e1c814300140a881e32c6a044c0d18e24807f0a640029141228a0284027925109aa00fc27740bd801a051204ec1130b56068cae093ad03c1016600d800d0012001402c80bd0532034c04e919d20b216dc0cd8065108621ba04ec009000a003400d8059017a0a640698445013a00f493e8301011220544098869135e03542db904901b2066c03081db1e1a076206ac00510de412493f873c81a7450481385552f7e51a205ec0051dbe3b347378eab0b6e067203ec005228a416407e91a880cf00140698e5680b3006c00c800d0012001402c806709aa157403e80ad017a0a6420880d5233a45142db9563102a204c44589af081a26648d981990b8e09a206ac005017a0a6401e8089102a204c4048801135e217c06a844501de06640ef92850b6e04c48ae40ef86ce583a06ac4d5010200148a085b71142082412f85ef0d2242f205ecedf1d9a3aac2db8759056205bc05e97bf0ae502f60b78445117622f4445884707ce03eca8b407d817a0a6403e919d1fe245142db9563248e4a2a03ecac1032e15d404488151026222c4d780d5088a03bc2db8fe3021e2a9c55581db11420c8c0cc807d16f103be2228ac1251626647f1819901c71d64b4780e281ab45047e285b724a2043c01f8ab0817b3b7c7668eab0186395a033c01b001a002400280670532104405080bd233a013c8d440bd800a05440448813135e217c4cc81a323265efcbbd40a1800a02848a040679dbe02f47664059803600340048005020601642db806701aa03bc76f914520fe073a077c0ad0b6e040c0778299082208340cc810116f103be2db8eab02de5efc11c40d580360034004800501aa02f476f40d58b6e006c0068009000a0a64ab1804f1026450c4d784450822078a05eceab14de3b52033c5b7003600640068009060210745b5819700ce27bc4f485c721dd019e00281210002450c06191a880b3040c00d8019001a002400280591d9a03d48a08411088a022440989af03c6076c2ce8151033213541344059803600340048301000a10748a08197158203ba00dc05905d6006a024c5b70396133c905852d2c89009e7df80bc8037019c0068049000a032c02c80190012035407c802701e6006c2aa82b3096e51a2079c5b7000a41646e0925102264cb482e89d30b8e4142013c5b7000a3b7c7378d7b0336044c996802701e6274a07cc0051d9a387482480d909a605d206ac067009201640068009000a00f499980d90b6e0014004800d009200640338059007a4ccc06c80cb01aa045c095905901f24944063905d025f1354919412b800a15547de916d2b5a0acca384117800a3b7c7378eb703361c84505802701e73b542e38ee281b33b3407a904910fe457206ac01900ce016401e9333001a012400280cb001206640e084d501aa036407c80651f7a210c14380f309dd03e682c903305664a1206cc03d2666001476f8e6f1d6e1554265805b2629035676680f5250a4572065c0cb02ae05b473740cbae7e3b32033c0670092016400c800d0012001406594d72b1a03642db8ecd2092066c142853b01aa281a06cc0050a5203e406c40cb80ce016408b80cb02030354ad640cb809200640068009000a032c07c90490b6e036207cc19b050a27740ab8ecc81b341648248e6f02da49444f785c720b9032e0248019001a00241808005086e06fc21680cb0b6e3b34824815305c2278a065c2e113c6290c51f80f90b8e11347718cdf01e5019e002800d0092031c0e08067001102ee3ec87d5140a0c2c507406786020be4065404980b2060c90d8059001a002402495110175012602c818323fe02b40408019001a002403380d9144e2de40dd81e9025616641a981010092097c31595ed0bc608d2080c30105aa22541318a2d060e285a06cc00d00120c0403394d72b560bf402c81832bf60b8400289ff13c6) (ReplayFast.packedGroup 6 0x3744854909b198a41c40288c5121461f3c0a0832b215a049401381e70d421aa2016c009001a000401689030086374473f808d0af241c2021c4d706021acc02684ed1ba239fc84d8cb11f3e167401780870a165de440990a310be1f3ca338572805b00340048001210a374473f90a90bde0a9c30c943b0d22476a013c123242a5814385804700fe135c28881e709f604f4248400980460034ad18009004e033c53b4027801a135c00484f1024603943e784ef0b3a54ac149807f054256b49cb814f0aea00b445085070bde568c000839f059217dc58187650cea166c0cc802720e2010c2b988bb116620248e9804905c22afa024d08b2652423a021c179045a42c2013c0012135002600695a30002009c3a280091cfd009e00695a3000242a473f9071213633141538009004e000414c800d024656b4283804109ae46fca4d867b03ce080c03c8fff0aaa0584a6f82e10a8d009e45085f72b5a141c020949b03ce1d9410180a50c523ffc2aa8026807f22ec4049316805b05ac07240278c224c842ce95b11ffd008626d806125664dbc24988a1144a25f200cc5e50ed5003600082f6801342a48448cdf20e1000600280010012003400c8021004e016c016857509aa41540cd803f0b6e055c0218113048202143918d530705010e9af8807000a019a01fd35f100e00146a08d43223645041c18155013d00b6002935f100e07b401f40278042000400c8009000a032c02b802709aa05140a5819b005a08cc021806502ea210c14395931c65010e00281751c3900b600480190042000402b81450296009c26a80050d72092c7154027800a032c063808901564cb46e08e1d00ca23040244021801a000400c8009000a009c03f8807291e00849cb88a126d256b4a958529019a340c03d850d0c9e194c3b182f904ee13c41b8836906d63eec26a93eb2446031c07b85d324b602ec4ff40218002009ca47800d100e006400480050a02163434e8661004218340cd85b70aaa21bc0648d2d09961182013c001001a00640048005019600b49b495ad0a0e010c013959320aa066c0a2919903a201942aa884328d20a1c15590f4804f56b42838005028a01640139050808700340008009003200b4ad6850d0a0e228402580052ba657f426a8a1d0382031c28f8145009e28342458a08805b0014280865b0b1a010c0738fbd08c203b44504021800a14042cb866101fa1832006c0090002001400c8021001a00b40d88fed000a049c3e580851b81019e6fa80a11bfd00b600285b30a0225cc2c7400d80420034004800103220b3ca954021801a00240c7400da6020032007c1b1010900360028019001a0024010808e801b002400c80050042019c000878b001a22849b495ad2a6213e4016800f2b2656ec04e8fe31f263ef47e8409d8042043c0588097956a14d45574067800a16cc2c687cb0a0100860109270801f141c00c8009000a070406380672b4e2b9c0078ae509164592047c019000a04e49d4402d800a39bc72b87cb1d99005e4b5853512dd002600080190012011c744802d03022df402d939702e2001400b803f81ee00fc04280051c121c84712402d8002002400c8005005a049409c805726be06c404282f9133637d201fc0052282111406a402d800200240238e8900320204a47805726d22284ad6952b001a17e4325864f0ca604b468184fd164a174c17c80f7005a1d8c03d827716860c8c1b592fa805b09348f6841d0611002600c80810002001401f8009005a012c02b84d504be4fc41ee83750c46012c2408d5528ad00b600c803f005a001403e8085893a45a203ec0051c5500b600c803f0012016c0a2800502720004ac984d5000a100c28c8d530806144c002940f03ce071c016847f0a0e46642db944f1022204c44f89af10be15340f185730f6e46c202dc00500321a0a004c005003200fc000807d0112002400b815f00b61c843df405b899e3824470915c802f012c26990c3171e100c241850d0f3612fa004c019007e0224002813900120014a07808500b64ecc0f54009807e006403e800108061e6c2698b8f0806079c00b8495001212d42af93ed16be11fc1bf90dd0c150026269840303ce005c24a8799171e020406b86250c46179c1bf836d06f23df429081c50da213e4103814d0e5211fc0cb83ed07ea190c3f68008811301f400280db1d990216002916880fb001432d858f0b2e014401784cf0f0a163201fc00100320204002803f0aba015c9b488a109aa097cac995d30c92184c321921100fa0214044808f012e59a41b8871b1302357c9298062812f33c454b8ce0811f347468f96688113000400c8085000a503c8b4936522510216098878a80fb184c6278c4d1d223a8449c8a971d6d00fe0008019000a010c9b488a12b5a3efc2fa85f90a0e051401f80ad009e132c02d80591a9e35348c990e928ae05b401b91ff010a4e848a1881503320ad440096d728d20ec4255955480b300149059198809f4594905915c807f56b428380191f7e00049b48005007d010e002865b0b2e16842c6403fa34a003e00281a3001e504c7f6827f103d003e0028fd1012e003a00dd4e507a2144200cc0230001003645095ad0bf21442004c5d309d900060028009001a006c01f80430002013c222801900b201f42db808914464162044c16f0b6e0014158819d0186)))) (q (q (ReplayFast.packedGroup 6 0x8601395bc803318dc008c0030002004490f84c0802b00ec9cb933303de581a008c0110006000488e84d7243e01fc307804524421c5caa393130526053c3b992c90032008401480330002487c79e8619002a3e347ca803f2e5d005682b86a1002900a68a4874f0d4216d49978f85131e142c45740218ee643dc01990188033053c88b913d208a466c1d98019110e1e8a00ac5b5018100460018001243e000c00080110052008403f82a1002a014401680290002000c010932b002201fc1508661078e154c1ef8032805b19841d485af26560f1c18284e88053000c53080008043000c03f80110542005403484dd00025464330802d01d2008401483c70aa600ce3ac89a48053183ca8c807f054213740be81b504ea1574636898116f20f0c05a92e5178a2e04107402180025464330807f0542175c3378021288e0cf42748e73084d0086330805100d200042d78111004200cc27440218cc201fc150804702fa06d49718c6d168e2de401085c507860374014844706d604a4568402d8002000ca8c801100fe1374074802d0002546430786610eb201fc150932b078e269426c402d8c1e180a00ac001002a0c04298401985c25b3a00ac00300020064530932b00fe004415083c70c1e198426e8281091a00844d2855280230054016804d0b1602bc00883af04b61592008c02d009a162c05785c10c72194400180010022061c04a8293002a551c33082e11406234c8e99207133e26743e3804309e5013602c804d0029016601684c4809b014402640118006130425384cf0006005401695470cc20144008804d98a204ca008c6030b4e1544018801080670ecc0ad930d24e6128cbb740118c320042016c0030002487c5a382bf098100863a887590b89005626180030002029c65781ac8007000c00a8f3d0001005631b80030042005411f802f005a1314099849b05661a843a78be8805b00bc02880010b964b8c26281330aa604740b0880d1022204c8e980991052217c20587af0c821984233818903f607e44f481030332026a00ac021047e00bc00a802d0266126c2a981610e9e16d4584402d802a000c00094470266126c32093df0e9e16d40b9850b2f2d0056010800300024b8c246874902660054409855310be05842aa85d52c5d00860008021005a029c00c864d19be3812016c021047e0bd40018001005a00cc026866108ae04cc2028552809b000415384650266126c2a980710e9e16d42aa8f310c8100ce0008003005a511c01986610266126c320850b0b6a00d40bb40338aba13740da898100820c0418f814925b500b6180831f04da041c0ca82d88043000429882df0985000e00191a30042000c3d0802d004201440018ed9005e35448cb900924b2414c7f582030385008600191a3000600b4ad18ed900420bc426b80010092449c112919724b23faa010c001004238a2016c0030c6d006605383cc8007000c00c802d0506447a016c02d099e0a2c0194049808220ec515900d02364aa403d801f00be09dc25d839d2e560e2a019c019005a000c38f8c9f1be2000488e912b09ae56b427885070d22445c3a78b851176202417d40198002000c010802d0032447c15984a7223a463c710811d102a204c8d3880910be16d43a79329262e17bc255955908fd006601684cf051601342cf85510092136c5c7802d00060c7c895803300a200bc80486ad24b243dc80c8fb5010247fc02590c30a1a143ca32848300320ffa019c049000644ac000831f009a00cc010802d0596430c2838b85116622f4b9e891d1b6251841018dd4809b133c001802d0516445a024c001223a00ce2678003005a0a2c26240218042029a016ced1005a1b74764823f00062284ad685ef0a0e3a74019829b0b4500ce000911d1db900b67648551099e08fc0018001004235dc02893151d390086ade8123008257c40f3949a8007568c0014009806e11ec2a884cf282a5e52001c4a7000601a417a80330b3e1544016800306de1984028802f201249642a9800102fe118c2678301063e00242e78641015a4b7c153801511fa203416e91d31922066497b81f70abe2b743e940098d62136c019859f0aa200b4001836f0cc24964267800106020c7c320804b015a47fc96f82a7002a23f440682dd23a641dc648819925ee12d42af868914aa181402440038066167c2a884cf005a000401082f50006173c004804d0c82046cb9886610ee61d6482589b7009f5054459404d82e6520445991cf2702154a004c5cf0002002408d817b2bce0384ad38ad480130c3c3204003800211bc2cf84cf054e5de40048641009a000c0fa819908ae154c23d9420800715443308213209622cc45e91cf123a022ca178003123e13da026c6b108de0c0418f826f23b24a7c38c925480130004153977900821ac4320804d08ca046c0bd92f90d6211bc0d980ad02360c0418f92ad260a0ccc00482d8809b046c0bd92f9036611bc180831f24aa501c38c40218042130a024d457022a4ada021c081009610941aa855f090d00cead18132805b568c11f400d9d1a480c8254009831251f2000c005000242ac016842f001200340008dd12b7a069a016c02d001200040d38dd0805b003401692150bde568c00480010086130408f87cf1ba20234854907128ce00cca9482288087003401695a3008e135c5c780090002) (q (ReplayFast.packedGroup 6 0x2f60008f24817700046c240b580023c9a058c0011b0502be0008ee6815b000479140ab80023c52053c0011c7d02960008ef48147000477c40a180023dfa04fc0011e8902760008f488137000478b409580023c72049c0011b15023e0008f728117000478c408980023d5a043c0011eed02160008d8c80fb00047bc407980023cd203ac0011e2501ce0008f2e80e3000463940698002315a033c00118b101960008c7080c7000462a4061899a1a6c1f240398b6e043c01c850b06ed016e3ac8ae12429016600081b880af2b4c2a0854315bd01460008f1e809b00047b6404980023d42022c0011e7d010e0008f66807f04d4a01403584b60c4a019c6e30c562c92001c075000500ae45988d32dee50d45c2401580960054a55402980023dd2012d77b08da0a32010c697062e1cbc94b401b8aaa11ec264924c80331a5c14696432d11004e14c802f099a15449bd83590026244200ac50d0901004626b8f3d0091003e31094bb289100360c29396801305b43b74005a4f629ea001c01529d9000600280030022021400d800d002200bc0048019001e012c0018001000a134c8618403268a120c28685f50de61484a239055225202348cc872d1939006e00880090032000c00286b92b7a0212008c00d000600140088021004a006c7048de50e9637d200dc011001200640078003000256b479e811b0932006a012c02100220024007800d000600149b48c1f1c1238746fa823704ce4d92010c011001200640078003000257e401095ad02365b8400dd5a7033e43542a58537150d0046007804b001a002400c800300020014269827b21864d14241801b183a3874283850d1bca38cc0e380370b6a4f1c6e085552cc615b2007c011001a003c0288009000600149a28fed022244a404691992a524f7c93a80ea8023006400486b9000256f4afc800f001a0094019400f801e0044010401b8d6a567a008c00d003200240018001000a4da479e919922523fb404687912349003e0088003000a38ac00c80090d720004ade8301063e57e40068003000a574cad680410962141c36c801b25b613f48cc800f1fda02348d287f9036e415496f9146801f3f448679165053e5de2006c003000200140158029001200640018005001e0032014c00300020014014802ba43e3b6a014c0050002000c00c8009006a00a460e8d7b1b5237940238a61049e4c4c6ff8e0900563702014c029000a00040018019001209ec45095ad1e7a1264add812d0f2a3b6c530939723862d1c681933903e2193c03191ab1fea45c43fc905c806b024c9b48d7a80234d14004c00300020014004804700221a1c90f93131fe241648ce80351c5e08ec79e91a8806b000c008800500020024343919d008e4c4c82c921f1fe2046479e916d0ff246a2008c01900023cf40018009006a0004008804724120a4c98986fd007d00460238010806b000c0028009000200d490f85b2806b000c002858d0b2e00d4004800104764cac28040358012011c000920905264c4c37e8005000600d401fc0290006001401f916522861014828403f800600142678220806b011c08c80110b1d00ce001800529dd0096001800501fe127492c9164801300640008f3d001a00640018005004a0024042801100963fb2004c009004100960128029800607f2012c00324b207aa010c00300f9004637b866a8013000c0008005003209ec79e88a12b5a569c010800922da46a47f88517023601ec0cf922919b5002601080090002000c00c827b1e7a56b4ad385071142001401a803f0052002401a80050002000c00c8f3d114256b4283827b2b4e008401f82a70e1600940198cf902361ca403d8fa915aa10e42ce85cd296e1afc0a780110aa2537a01fc5ef1daa395c7558ea11d9a046c15885a300f63b8c91485cd15a9004600180050022239a01ac0210012000400180191e7a00941fb803380060852010c0192b5a141c0008f3d000600140108edf233a46a401a802d82e6028a014d12319be4592010c019114200242f78001000609ec00680290b9a5b542778691097a00840168173254500b6001800519be446a014d5ad0002141c79e800304f6001435f84f1097a00a414591228053000c002802108f646640b9861927c9008600180050516441a006c003028900260018005235a0014000800300320084180831f2dc209ec79e95ad2b4e22840048773005220ec08d92a9145655b43b88419003e2b541be84590f2a16742549289097613ac0318ee3234246ac87a91490aa20032014d2cb1fd900260028001000600640108301063e5b84ad688a11e7a09ec23180291076046c0c481f5157255b43b8841900f610ec2198e93081e0c940318ee3234246ac87a800922e100a62318301063e5b84ad688a100824b2c13791e319f201cca618953057a04b472b8ff51a0e007c02e926b04920a9c5b3402186020c7cb70827b1e7a56b4ad388a10e1617bc02080b90db24374096851110764b6c3b6879509f613f413791e300e60de422c801f061a00a4a61802109d60cfc8d9402984de0074b70807319f202e41af822f05263b6c014833f23425de48d54029897a09948cc40218172530c0a486910f6a4a8c76d40198006015a008d11b0d424682001c0230002000c0088019243e135c01082f1004f487c41d8b472602228427782230e09) (ReplayFast.packedGroup 6 0x135c01380e4800f01340528007007601fc053403b8016167c2a8803a809f4c8c459889b099a167c2a8847b0a2e016c299857b0c2619a45e38bc1135a0b6a003c55100b2002cad68fbf0a0e001c05180d308f6131c01c804f264500e60a78173272e029a003c59f0aa2016400595ad11421c2c28884fd09f63efc00180a7000e053c0b98161017e0364674814711820664234400780b2000c0538615099a002cad6850726464f9445e8007123a55ca01ac2b323d500be2ce803509dd00ae2ee80a28027091c02f8710801b010c005c0590026002c006804d00565c7403e400d8102003405382a7010e0204349874f0c2a02140068321014d00ae03e86bb0089008603080508017004c04380810c2a00340538085005e04741598697129e257c40a88110eaa1d343a7880910d2213404c88290c7601d4010894100aa096c2f8831505ce01c40158211001601b4089811d102a21a434b805504b6204404c802f00da0e4c159831505ce1854426894100ea257c3a7894f08a2224c0858876805700bc1c4805302da00ac401803910da22fcace850901523a8a029c38908a2224c44788712b3a014c070806100d1014e43b80530209008604080870d2e003405382b30c2a021408e8815101218ec40080210bbe2262010c081010e1a5c00680a705661854042811d102a202431d802f12be1d542f9802080eb0b9412c83148043004c04380810c2a1a5c00680a7010a04741598815101218ec4728869005e257c48988cf05c6008201cc44b0ffa00ae084955680431a5c30a8021062e0c54264866c8027021c015800d014e004c042402b810e020400680a7010a01142a8849d0b3e016426680390ef601242018e45005500e601c805900fa0234b7082b900a25de403a80a4807301642ba86f7007102060148059010a021c00680a7010200e426980132ba60112040c029010a00e402c84d30102013402c800d014e02140308051008a539c1a8844d00f90206afe8058801b021c006807f803200a203ac075218501de040825e80af1aa4ad3805680eb141c4ef407385561ffa030cf3d00b1016e23d84c727c900eebdf949e806b167c02684d500b100962f788a10109006600c8023010d00669af8018803701fc0534019803254ac0428045003254ac32f934505f209e4a94856f011a0a545964019808a00640e48083018a00640e482cd059e006c99580b5015e1eec064401b80b2006479e849900fa0184026401980a2006400d864f1141006e02c801b2aa6011402182cf09e212f426a80252286436c0614025808a0b3c06396470139006e166808d00b2006416682cf06b601149cb80250d6a13c427a84b10cbe0be404e844500363c1c3f191bd0caa0c8c03d4025808a197c17c82cf08ea49ec04e801b85c62dec1a380a48033011400c82cf05c65324903808500a200d404e4019859a0232006c05900074c2c00c8003055a17248f54003808a00340e480430c2a18b432f806b000607fc00d8b4701b6035414985a52489000e00681c9003600ec32f86150006010c0068019004a05a40e4862d03fe450c2a880748077010c02d8018804b072431681ff0036024c07480ba803300340018019004a1a5c01d80b1242a17bc14d82e323d223744359529062900ee00681c900360b245c38047000609f4001865f010a093c01cc49d009100960e48045003701ac5c18976803300340e480430c2a18b432f8019003602d405e816f0eb207fc03985510049006e307804480330034021801901390036006804726260142006c0030086006c0068615007600e453080470122053c2aa90f7017601d6012874f22921aecade849d013d00ee055806b12ed00e602181630eb2155430a8025968e0a4c0238483187e58142f786910a0e5c54076400d81963ffc006860f0456032402d80ce8037031c00d8051008605742aa802514c20272012c0432f1a0c7200dc0a5243e0142006cfff243e0362001c00300b201aca9582bf0c5a20ea001c0450cbe0be402c92150bde54ac149801b23d6234c44e803b044601dc02e865f0006287410e825300f617dc1cf8697001a581438593970c5a01fc096851102b21b648de830d0dce470c8e881e5097a0f1c21e877927cd006e012800d00b248542f796050a0e4e5c0a7952b0526020c8f588d910be0344077809a801b01649cb865f000654ac164800d031624fc0128043011602ac7ff801b00e900ce349807c804b010c02c92150bde58142839397029e54ac149865f0c2a18b405b803923d6236442f9341006603c4247807b04aa0cc40398025228503c63168a768067185402c80392c0a485438585ef0a0e18b432f807f05d604b4288803301e100e602c80b72a560a4c05e85b7248a43dc00682eb019600e406b40f1a72e053ca95829323d6234c46c920710be4d04a64807281df03143ac857326461674a6a809481a318b42c840af80ea487c0574025808e0a3446b882901a2085c052921f00a216dc01240eda50215aa075c07d262e011201ac863006903a62d283608003000419b40e780023c82071c0012e6903860008c6e81bf00047a040dd80023bea06dc0011de503660008ee481af000477440d580023baa069c0011ea9033e0008f00819b000478740cb80023bfa064c0011df9031e0008f0a8187000478440c1800231d205fc0011dd9))) (q (ReplayFast.packedGroup 5 0x23401b800500ca030400a86252b5a141c45095d3289213b402280c70b3a01ca003c0230001000e0008019014e0164002800309ae10bc0248065009618449a290c30906010c2ce808d0a0e003c01b80c7193a480ca26400380920004316805900860204a998013172500060218029000e016400080a70006001490f806b017201140288087055a16dc26b8009018e055c98080e70166210caa28059004a13c4348835c8013000405395530009001e00080a7000a487c028808d0b6e2e1c927809c8003001c02c8009000a57c408d8001007a00a403095ad2596568c01792a92dc2141cad3900d1456007c86a86d715aa12a41c5800b097600cc2758056801300a40288059000e228400080050096568c31885ef2b5a141c0b680090091002e03c80cd006e0ae43ff400980b2021c30a803f00b601f41a7804c800f021424e804900b200041f9800a800300a4000800700160144022806100b20acc88e80050096430c241850700fa2fcc0264001800e0014ad688a10a0e143428785ef001a1d3c2da801100c602ac03382992652168c46988d9012a481c42f857301c6002403793b900010046ad685071142018402285ef0566168c026400d80b222842f780052b5a143c003800d225602b41598061023657c4954808f00f63ea404495a7003e154423d84c70a2e4ba405084d700222fec1ec822309fe2dba006c007000a012cad68051000a0164030811b2be2173403d8fa92b4e317456a4007808a00ec00380290bde558c40a8809006a494402c800d2b5a141c4ef9469095603ac04387cf0099003602c808500161274024807d0d5e56f2003d377000b010c002805927ea001a002c0a5000a0084003400580b2001400686b3008a05a40028085021a0014006842f00b21abc348802900fa1d3c64b930f131d0016003806100a2001400c80a700b21ad421786b9002e001402c86b9085e4d1400c80a727be20544008000802f037401580d6800b001402c812f000d0016052800700c22284028883b000a086400e4005821e01640038b0309aa0184ad68041007256ec09190dd114204b43b284ef002e12ec309870b0a2213f4935883b0db200a42f786910aea12e402e805f0036009c053952b016e551cab3822d0009009e091869100c2020c43a8197031e0a4cab08385037a471a00dc00700c24e5c05388750526309c5228096802f566c00b40078086001c052801b004e029c023921509021c2c5364027804e021402680310a1600b200dc05909ae013492c801b0976009c042849d00b20a740244027814a0134013801924b2029a013c0592b46009c053977900770a9c14c80de804f) (q (ReplayFast.packedGroup 2 0x10c001842f0d721ad4040804500fa2284ad693690b6a190c00a8507011a00dc15587ff018e01dc8ff804d036e0272001c0010032029c02180650182000c24480590c5a0014003808701022284ad693692a620054283808d001212bc26a804d2b4e06dc027809d02c247fc063400980020064053805926d2) (ReplayFast.packedGroup 0 0x400c80a700b218b400280c100ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38301 : (runProg 6 (evenMask 217) (s38301,get4 s38301 0) p38301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h71 h72 h85 h98 h102 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z7304,(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4771 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1542,Z5997,Z1542,Z1542⟩,⟨Z2594,(R Z6850 u110 110),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3593,Z7442,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1044 21),(R (R Z4874 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6178,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2843,Z6943,Z2843,Z2843⟩⟩,⟨⟨Z560,Z3864,Z7655,Z560⟩,⟨Z1201,Z5129,Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R Z6510 u110 110),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R Z7057 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z702,Z4246,Z7810,Z702⟩,⟨(R u91 Z1391 91),Z5521,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R Z6733 u71 71),Z2409,Z2409⟩,⟨Z3234,Z7173,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3388,(R Z7347 u110 110),(R u65 Z25 65)⟩,⟨Z920,(R (R Z4792 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1565 27),Z6026,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2729 101),(R (R Z6874 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3670,(R Z7478 u110 110),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1102 21),(R (R Z4902 u8 8) u72 72),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1878 37),Z6248,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2874,Z6980,Z2874,Z2874⟩⟩,⟨⟨Z608,(R (R Z3974 u8 8) u72 72),Z7679,Z608⟩,⟨Z1234,Z5230,Z1234,Z1234⟩,⟨(R Z2219 u108 108),Z6600,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3074 u52 52),(R Z7079 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z732,Z4546,(R Z7842 u110 110),Z732⟩,⟨(R u91 Z1424 91),Z5691,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R Z6758 u110 110),Z2437,Z2437⟩,⟨Z3265,Z7199,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3469,Z7376,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u91 Z964 91),(R (R Z4818 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1614,(R (R Z6085 u52 52) u116 116),Z1614,Z1614⟩,⟨(R Z2779 u38 38),(R Z6900 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z484,Z3752,Z7513,Z484⟩,⟨Z1134,Z4963,Z1134,Z1134⟩,⟨(R u37 Z1960 37),(R Z6328 u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2908 u116 116),Z7013,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4014 u8 8) u72 72),(R Z7721 u110 110),(R Z644 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5383,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6666 u110 110),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z3144 121),(R Z7115 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4734 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1494 u85 85),Z5818,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2453 44),Z6777,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3282,(R (R Z7244 u52 52) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7400,(R u65 Z118 65)⟩,⟨(R Z1013 u52 52),(R (R Z4838 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1644,(R Z6136 u71 71),Z1644,Z1644⟩,⟨Z2808,Z6921,Z2808,Z2808⟩⟩,⟨⟨Z508,Z3820,(R Z7555 u110 110),Z508⟩,⟨(R u21 Z1151 21),Z5058,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2011,Z6394,Z2011,Z2011⟩,⟨(R u121 Z2941 121),Z7035,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z680,Z4094,(R (R Z7787 u52 52) u116 116),Z680⟩,⟨Z1358,Z5450,Z1358,Z1358⟩,⟨(R u101 Z2322 101),(R Z6713 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3188,(R Z7150 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4753 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1516,Z5871,Z1516,Z1516⟩,⟨(R u121 Z2516 121),(R (R Z6802 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,(R Z7280 u110 110),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R Z7314 u110 110),(R u1 Z9 1)⟩,⟨(R Z878 u85 85),(R (R Z4776 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1547,(R Z6005 u110 110),Z1547,Z1547⟩,⟨(R Z2641 u116 116),Z6854,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3602,(R (R Z7457 u52 52) u116 116),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4883 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨Z2855,(R Z6953 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z570,Z3874,(R Z7661 u110 110),Z570⟩,⟨Z1208,Z5161,Z1208,Z1208⟩,⟨Z2124,Z6569,Z2124,Z2124⟩,⟨(R u121 Z2979 121),(R Z7063 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z709,Z4354,(R (R Z7814 u52 52) u116 116),Z709⟩,⟨(R u27 Z1395 27),Z5568,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R (R Z6742 u71 71) u110 110),Z2415,Z2415⟩,⟨Z3245,Z7180,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z7362,(R u65 Z31 65)⟩,⟨Z926,(R (R Z4799 u8 8) u72 72),Z926,Z926⟩,⟨(R u91 Z1580 91),Z6044,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2740 101),(R (R Z6878 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3692,(R (R Z7483 u52 52) u116 116),(R u1 Z415 1)⟩,⟨Z1106,Z4907,Z1106,Z1106⟩,⟨(R u37 Z1883 37),Z6263,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2887,(R (R Z6988 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3982 u8 8) u72 72),(R (R Z7683 u52 52) u116 116),(R Z615 u108 108)⟩,⟨Z1245,Z5288,Z1245,Z1245⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6612,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7086 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z739,Z4614,Z7846,Z739⟩,⟨(R u91 Z1428 91),Z5732,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2441 44),Z6762,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3269,(R (R Z7211 u52 52) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R Z7386 u110 110),(R u65 Z69 65)⟩,⟨(R u91 Z973 91),(R (R Z4822 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1622,Z6090,Z1622,Z1622⟩,⟨Z2784,Z6905,Z2784,Z2784⟩⟩,⟨⟨Z489,Z3763,Z7534,Z489⟩,⟨Z1138,Z4972,Z1138,Z1138⟩,⟨(R u37 Z1970 37),Z6338,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R (R (R Z7023 u52 52) u110 110) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z668,(R (R Z4034 u8 8) u72 72),(R (R Z7729 u52 52) u116 116),Z668⟩,⟨Z1328,Z5399,Z1328,Z1328⟩,⟨(R u44 Z2242 44),(R (R Z6674 u52 52) u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3158,(R (R (R Z7124 u52 52) u71 71) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z777,(R (R Z4738 u8 8) u72 72),Z777,Z777⟩,⟨(R Z1499 u85 85),Z5832,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2470,Z6784,Z2470,Z2470⟩,⟨Z3291,(R Z7259 u110 110),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z141,Z3550,Z7408,Z141⟩,⟨Z1018,(R (R Z4846 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1649,(R Z6140 u71 71),Z1649,Z1649⟩,⟨Z2817,Z6927,Z2817,Z2817⟩⟩,⟨⟨Z512,Z3826,Z7559,Z512⟩,⟨Z1158,Z5089,Z1158,Z1158⟩,⟨(R (R Z2035 u8 8) u38 38),Z6462,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),(R Z7041 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z684,Z4134,(R (R Z7792 u52 52) u116 116),Z684⟩,⟨(R u91 Z1378 91),Z5462,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2345,Z6717,Z2345,Z2345⟩,⟨Z3199,(R (R Z7160 u71 71) u110 110),Z3199,Z3199⟩⟩,⟨⟨Z809,(R (R Z4757 u8 8) u72 72),Z809,Z809⟩,⟨Z1526,(R Z5958 u71 71),Z1526,Z1526⟩,⟨(R u121 Z2529 121),Z6820,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,Z7285,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,Z7334,(R u1 Z16 1)⟩,⟨Z904,(R (R Z4781 u8 8) u72 72),Z904,Z904⟩,⟨Z1551,Z6009,Z1551,Z1551⟩,⟨Z2646,(R (R Z6859 u52 52) u116 116),Z2646,Z2646⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3615,(R Z7462 u110 110),(R (R Z295 u72 72) u102 102)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4888 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6218 u52 52) u116 116),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2859,Z6957,Z2859,Z2859⟩⟩,⟨⟨(R u44 Z580 44),Z3881,Z7665,(R u44 Z580 44)⟩,⟨Z1219,Z5177,Z1219,Z1219⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z6578 u110 110),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7067 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z720 u110 110),Z4406,(R Z7834 u110 110),(R Z720 u110 110)⟩,⟨(R u27 Z1399 27),Z5587,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,(R Z6746 u71 71),Z2429,Z2429⟩,⟨Z3252,Z7185,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,Z7367,(R u1 Z37 1)⟩,⟨Z931,(R (R Z4806 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1590 91),Z6060,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2758,Z6882,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z443 65),Z3727,Z7487,(R u65 Z443 65)⟩,⟨Z1110,Z4914,Z1110,Z1110⟩,⟨(R u101 Z1896 101),Z6282,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2894,Z7004,Z2894,Z2894⟩⟩,⟨⟨Z621,(R (R Z3991 u8 8) u72 72),Z7700,Z621⟩,⟨(R Z1252 u72 72),Z5327,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2229 44),Z6618,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3112 57),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z751,Z4659,(R (R Z7851 u52 52) u116 116),Z751⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨Z2445,Z6767,Z2445,Z2445⟩,⟨Z3273,(R Z7232 u110 110),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3510,Z7390,(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R (R Z4826 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1629,Z6098,Z1629,Z1629⟩,⟨Z2794,(R Z6911 u110 110),Z2794,Z2794⟩⟩,⟨⟨Z496,Z3789,(R Z7540 u110 110),Z496⟩,⟨(R Z1142 u85 85),Z5010,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1974 37),(R Z6377 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2933 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z672,(R (R Z4043 u8 8) u72 72),Z7773,Z672⟩,⟨Z1344,Z5420,Z1344,Z1344⟩,⟨(R u37 Z2278 37),(R (R Z6690 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3173,(R (R (R Z7141 u52 52) u71 71) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z784,(R (R Z4743 u8 8) u72 72),Z784,Z784⟩,⟨Z1504,Z5847,Z1504,Z1504⟩,⟨(R (R Z2483 u108 108) u110 110),(R (R Z6789 u52 52) u116 116),(R (R Z2483 u108 108) u110 110),(R (R Z2483 u108 108) u110 110)⟩,⟨Z3296,Z7263,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z181,Z3566,(R (R Z7430 u52 52) u116 116),Z181⟩,⟨Z1029,(R (R Z4851 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1653,(R (R (R Z6154 u52 52) u71 71) u116 116),Z1653,Z1653⟩,⟨Z2830,Z6931,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z544 91),Z3835,Z7564,(R u91 Z544 91)⟩,⟨Z1167,Z5106,Z1167,Z1167⟩,⟨(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R Z6478 u52 52) u116 116),(R (R (R Z2060 u72 72) u100 100) u102 102),(R (R (R Z2060 u72 72) u100 100) u102 102)⟩,⟨(R u57 Z2950 57),(R (R Z7047 u71 71) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z688,Z4186,Z7796,Z688⟩,⟨(R u91 Z1382 91),Z5504,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),Z6723,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3207 u110 110),(R Z7165 u71 71),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z819,(R (R Z4762 u8 8) u72 72),Z819,Z819⟩,⟨Z1534,Z5972,Z1534,Z1534⟩,⟨Z2548,(R (R Z6825 u52 52) u116 116),Z2548,Z2548⟩,⟨Z3314,Z7290,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,(R (R Z7339 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z913,(R (R Z4785 u8 8) u72 72),Z913,Z913⟩,⟨(R u27 Z1558 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6870 u52 52) u110 110) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z320,Z3661,(R Z7474 u110 110),Z320⟩,⟨(R u21 Z1098 21),(R (R Z4898 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1817 u97 97),Z6230,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2867,(R Z6976 u110 110),Z2867,Z2867⟩⟩,⟨⟨Z596,Z3885,(R Z7675 u110 110),Z596⟩,⟨(R Z1227 u8 8),Z5194,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2207,Z6589,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7073 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,Z4486,(R (R (R Z7838 u52 52) u110 110) u116 116),Z724⟩,⟨(R u27 Z1404 27),Z5606,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2433,Z6752,Z2433,Z2433⟩,⟨Z3260,Z7191,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3449,Z7372,(R u1 Z43 1)⟩,⟨Z935,(R (R Z4811 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1597 91),Z6072,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2774 u38 38),(R Z6892 u71 71),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z459,Z3746,Z7507,Z459⟩,⟨Z1114,Z4954,Z1114,Z1114⟩,⟨(R u101 Z1903 101),Z6314,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2901,Z7008,Z2901,Z2901⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4002 u8 8) u72 72),Z7704,(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5338,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),(R (R (R Z6658 u52 52) u110 110) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3137 121),(R Z7110 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z760,Z4670,Z760,Z760⟩,⟨Z1476,Z5750,Z1476,Z1476⟩,⟨Z2449,(R Z6773 u110 110),Z2449,Z2449⟩,⟨Z3278,Z7236,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,Z7395,(R u1 Z100 1)⟩,⟨Z995,(R (R Z4834 u8 8) u72 72),Z995,Z995⟩,⟨Z1640,(R Z6112 u71 71),Z1640,Z1640⟩,⟨(R Z2803 u102 102),Z6916,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z501,Z3814,Z7544,Z501⟩,⟨(R Z1146 u85 85),Z5033,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1995 101),(R (R Z6386 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2937 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z676,Z4066,(R (R (R Z7783 u52 52) u110 110) u116 116),Z676⟩,⟨Z1351,Z5431,Z1351,Z1351⟩,⟨(R u101 Z2313 101),(R (R Z6700 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,(R (R Z7146 u71 71) u110 110),Z3178,Z3178⟩⟩,⟨⟨Z796,(R (R Z4749 u8 8) u72 72),Z796,Z796⟩,⟨Z1510,Z5851,Z1510,Z1510⟩,⟨(R (R Z2487 u108 108) u110 110),Z6797,(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,⟨Z3300,(R (R Z7268 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3575,(R Z7438 u110 110),(R Z191 u100 100)⟩,⟨(R Z1038 u116 116),(R (R Z4856 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1658,(R Z6162 u71 71),Z1658,Z1658⟩,⟨Z2837,Z6937,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z554 91),Z3859,Z7640,(R u91 Z554 91)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5119,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2093 121),Z6489,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2955 57),(R Z7051 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z694,Z4210,(R Z7806 u110 110),Z694⟩,⟨(R u91 Z1387 91),Z5509,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z6728,Z2401,Z2401⟩,⟨Z3211,(R (R (R Z7169 u52 52) u71 71) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4766 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1538,Z5985,Z1538,Z1538⟩,⟨(R u98 Z2584 98),(R Z6833 u110 110),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3319,Z7298,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z7308,(R u1 Z5 1)⟩,⟨(R u65 Z859 65),(R (R Z4772 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5998,Z1543,Z1543⟩,⟨(R Z2618 u52 52),Z6851,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z247,Z3595,Z7453,Z247⟩,⟨(R u21 Z1046 21),(R (R Z4876 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6185,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2850,Z6947,Z2850,Z2850⟩⟩,⟨⟨Z565,Z3866,(R (R Z7656 u52 52) u116 116),Z565⟩,⟨Z1203,Z5136,Z1203,Z1203⟩,⟨(R u121 Z2109 121),(R Z6512 u110 110),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),(R Z7059 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z703,Z4250,Z7811,Z703⟩,⟨(R u91 Z1392 91),Z5529,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,(R Z6734 u71 71),Z2411,Z2411⟩,⟨Z3236,Z7176,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3390,(R (R Z7349 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z922,(R (R Z4795 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1566 27),(R Z6030 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2732 101),Z6875,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3689,(R (R Z7479 u52 52) u116 116),(R Z326 u5 5)⟩,⟨(R u21 Z1103 21),(R (R Z4903 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1879 37),Z6250,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2875,Z6981,Z2875,Z2875⟩⟩,⟨⟨Z612,(R (R Z3975 u8 8) u72 72),Z7680,Z612⟩,⟨Z1238,Z5231,Z1238,Z1238⟩,⟨(R Z2220 u108 108),(R Z6606 u110 110),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7081 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z733,Z4550,(R (R Z7843 u52 52) u116 116),Z733⟩,⟨(R u91 Z1425 91),Z5725,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6759,Z2438,Z2438⟩,⟨Z3266,Z7200,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,(R Z7383 u110 110),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),(R (R Z4819 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1618,(R (R Z6086 u52 52) u116 116),Z1618,Z1618⟩,⟨Z2780,Z6901,Z2780,Z2780⟩⟩,⟨⟨Z485,Z3754,(R (R Z7518 u52 52) u116 116),Z485⟩,⟨Z1135,Z4964,Z1135,Z1135⟩,⟨(R u37 Z1961 37),Z6330,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2910 u116 116),Z7014,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z647,(R (R Z4018 u8 8) u72 72),(R (R Z7723 u52 52) u116 116),Z647⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5387,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6668 u110 110),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z3149 121),(R Z7117 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4735 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1495 u85 85),Z5819,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2454 44),Z6778,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3283,Z7245,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,Z7403,(R u65 Z129 65)⟩,⟨(R Z1014 u52 52),(R (R Z4842 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1646,(R Z6137 u71 71),Z1646,Z1646⟩,⟨Z2810,Z6923,Z2810,Z2810⟩⟩,⟨⟨Z509,Z3823,(R Z7556 u110 110),Z509⟩,⟨(R u21 Z1152 21),Z5061,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u36 Z2016 36),Z6450,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u121 Z2942 121),Z7036,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z681,Z4110,Z7788,Z681⟩,⟨(R u27 Z1364 27),Z5452,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2325 u110 110),Z6714,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3193,(R Z7151 u71 71),Z3193,Z3193⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4754 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1518,Z5872,Z1518,Z1518⟩,⟨(R u121 Z2519 121),Z6803,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3306,(R Z7281 u110 110),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R (R Z7316 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z883,(R (R Z4777 u8 8) u72 72),Z883,Z883⟩,⟨Z1548,(R Z6006 u110 110),Z1548,Z1548⟩,⟨(R Z2642 u116 116),Z6855,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3603,Z7458,(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4885 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u36 Z1773 36),Z6204,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2856,Z6954,Z2856,Z2856⟩⟩,⟨⟨(R u44 Z574 44),Z3875,Z7662,(R u44 Z574 44)⟩,⟨Z1210,Z5168,Z1210,Z1210⟩,⟨(R u44 Z2130 44),Z6570,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7064 u52 52) u71 71) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z711,Z4358,Z7815,Z711⟩,⟨(R u27 Z1396 27),Z5578,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R Z6743 u71 71),Z2418,Z2418⟩,⟨Z3246,(R Z7182 u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3417,(R Z7364 u110 110),(R (R u65 Z34 65) u97 97)⟩,⟨Z927,(R (R Z4801 u8 8) u72 72),Z927,Z927⟩,⟨(R u91 Z1584 91),Z6046,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2748 u85 85),(R (R Z6879 u52 52) u116 116),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u65 Z434 65),Z3694,(R (R Z7484 u52 52) u116 116),(R u65 Z434 65)⟩,⟨Z1107,Z4910,Z1107,Z1107⟩,⟨(R u37 Z1885 37),(R Z6270 u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2888,Z6990,Z2888,Z2888⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3983 u8 8) u72 72),(R (R Z7684 u52 52) u116 116),(R Z616 u108 108)⟩,⟨(R Z1248 u72 72),Z5291,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2226 44),(R (R Z6614 u52 52) u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7087 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z742,Z4622,Z7848,Z742⟩,⟨(R u91 Z1429 91),Z5734,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2442 44),Z6763,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3270,Z7212,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3491,(R Z7387 u110 110),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z977 91),(R (R Z4823 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1623,Z6092,Z1623,Z1623⟩,⟨Z2786,Z6906,Z2786,Z2786⟩⟩,⟨⟨Z491,Z3775,(R (R Z7535 u52 52) u116 116),Z491⟩,⟨Z1139,Z4975,Z1139,Z1139⟩,⟨(R u37 Z1971 37),Z6342,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),(R Z7024 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z669,(R (R Z4035 u8 8) u72 72),(R Z7770 u110 110),Z669⟩,⟨Z1329,Z5400,Z1329,Z1329⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6676 u52 52) u116 116),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3161,(R Z7137 u71 71),Z3161,Z3161⟩⟩,⟨⟨Z778,(R (R Z4739 u8 8) u72 72),Z778,Z778⟩,⟨Z1500,Z5834,Z1500,Z1500⟩,⟨Z2471,Z6785,Z2471,Z2471⟩,⟨Z3293,Z7260,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3551,Z7425,(R u36 Z161 36)⟩,⟨Z1021,(R (R Z4847 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1650,(R (R Z6146 u71 71) u110 110),Z1650,Z1650⟩,⟨Z2827,(R (R Z6928 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u27 Z518 27),Z3828,(R (R Z7561 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u21 Z1160 21),Z5095,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2045,(R Z6470 u110 110),Z2045,Z2045⟩,⟨Z2946,(R Z7042 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z685,Z4158,(R (R Z7793 u52 52) u116 116),Z685⟩,⟨(R u91 Z1379 91),Z5463,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),Z6719,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3202,(R (R Z7162 u71 71) u110 110),Z3202,Z3202⟩⟩,⟨⟨Z810,(R (R Z4759 u8 8) u72 72),Z810,Z810⟩,⟨Z1528,Z5962,Z1528,Z1528⟩,⟨(R u121 Z2532 121),Z6821,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3310,(R (R Z7287 u52 52) u116 116),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,Z7335,(R u1 Z17 1)⟩,⟨Z906,(R (R Z4782 u8 8) u72 72),Z906,Z906⟩,⟨Z1552,Z6010,Z1552,Z1552⟩,⟨Z2700,Z6860,Z2700,Z2700⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3616,Z7463,(R (R Z296 u72 72) u102 102)⟩,⟨Z1095,(R (R Z4891 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6219 u52 52) u116 116),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2861,Z6971,Z2861,Z2861⟩⟩,⟨⟨(R u44 Z583 44),Z3882,Z7666,(R u44 Z583 44)⟩,⟨(R Z1222 u8 8),Z5187,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,Z6582,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7068 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z721 u110 110),Z4410,(R Z7835 u110 110),(R Z721 u110 110)⟩,⟨(R u27 Z1400 27),Z5591,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,Z6748,Z2430,Z2430⟩,⟨Z3257,Z7186,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7368,(R u1 Z38 1)⟩,⟨Z932,(R (R Z4808 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1591 91),Z6066,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2762,Z6883,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3742,Z7503,(R u65 Z447 65)⟩,⟨Z1111,Z4917,Z1111,Z1111⟩,⟨(R u101 Z1897 101),Z6294,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2895,(R (R Z7005 u52 52) u116 116),Z2895,Z2895⟩⟩,⟨⟨Z622,(R (R Z3994 u8 8) u72 72),(R (R Z7701 u52 52) u116 116),Z622⟩,⟨(R Z1253 u72 72),Z5328,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2230 44),Z6620,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3118 57),(R Z7092 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z753,Z4662,Z7852,Z753⟩,⟨(R u21 Z1455 21),Z5747,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2446 44),Z6768,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3274,Z7233,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,(R (R Z7392 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z985,(R (R Z4827 u8 8) u72 72),Z985,Z985⟩,⟨Z1631,(R Z6104 u71 71),Z1631,Z1631⟩,⟨Z2797,(R (R Z6913 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z497,Z3810,Z7541,Z497⟩,⟨(R Z1143 u85 85),Z5025,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1985 101),(R Z6378 u110 110),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2934 121),Z7028,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,(R (R Z4046 u8 8) u72 72),Z7774,Z673⟩,⟨Z1345,Z5428,Z1345,Z1345⟩,⟨(R u37 Z2284 37),(R (R Z6694 u52 52) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3174,(R Z7142 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z787,(R (R Z4744 u8 8) u72 72),Z787,Z787⟩,⟨Z1505,Z5848,Z1505,Z1505⟩,⟨(R (R Z2484 u108 108) u110 110),Z6790,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3297,Z7264,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3568,Z7431,(R Z188 u72 72)⟩,⟨Z1032,(R (R Z4852 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1654,(R (R (R Z6155 u52 52) u71 71) u116 116),Z1654,Z1654⟩,⟨Z2833,Z6932,Z2833,Z2833⟩⟩,⟨⟨(R u91 Z546 91),Z3837,Z7565,(R u91 Z546 91)⟩,⟨Z1181,Z5111,Z1181,Z1181⟩,⟨(R (R Z2061 u72 72) u102 102),(R (R Z6480 u52 52) u116 116),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨(R u57 Z2951 57),(R Z7048 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z689,Z4194,(R Z7803 u110 110),Z689⟩,⟨(R u91 Z1383 91),Z5506,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),(R Z6725 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3208 u110 110),(R Z7166 u71 71),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z822,(R (R Z4763 u8 8) u72 72),Z822,Z822⟩,⟨Z1535,Z5974,Z1535,Z1535⟩,⟨(R (R Z2565 u34 34) u52 52),Z6826,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3315,Z7291,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7341,(R u65 Z21 65)⟩,⟨Z914,(R (R Z4786 u8 8) u72 72),Z914,Z914⟩,⟨(R u27 Z1559 27),Z6018,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6871 u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3663,(R (R (R Z7475 u52 52) u110 110) u116 116),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1099 21),(R (R Z4899 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6234,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2868,Z6977,Z2868,Z2868⟩⟩,⟨⟨Z602,Z3886,(R Z7676 u110 110),Z602⟩,⟨Z1228,Z5208,Z1228,Z1228⟩,⟨Z2209,Z6590,Z2209,Z2209⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7076 u71 71) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z726,Z4522,(R (R (R Z7839 u52 52) u110 110) u116 116),Z726⟩,⟨(R u91 Z1421 91),Z5636,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2434,Z6753,Z2434,Z2434⟩,⟨Z3262,Z7194,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R (R Z7373 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z936,(R (R Z4813 u8 8) u72 72),Z936,Z936⟩,⟨(R u91 Z1598 91),(R Z6078 u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2776 u38 38),(R Z6893 u71 71),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z462,Z3747,(R (R Z7508 u52 52) u116 116),Z462⟩,⟨Z1115,Z4957,Z1115,Z1115⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6318,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2905,(R Z7010 u110 110),Z2905,Z2905⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4003 u8 8) u72 72),(R (R Z7708 u52 52) u116 116),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5356,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R (R Z6660 u52 52) u110 110) u116 116),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z3138 121),(R (R Z7112 u71 71) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z763,Z4726,Z763,Z763⟩,⟨Z1477,Z5751,Z1477,Z1477⟩,⟨Z2450,Z6774,Z2450,Z2450⟩,⟨Z3279,Z7237,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,Z7396,(R u1 Z101 1)⟩,⟨Z1001,(R (R Z4835 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1641,(R Z6114 u71 71),Z1641,Z1641⟩,⟨(R Z2804 u102 102),Z6917,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z504,Z3816,(R Z7552 u110 110),Z504⟩,⟨Z1147,Z5038,Z1147,Z1147⟩,⟨(R u101 Z1996 101),(R (R Z6387 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2938 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z677,Z4067,(R Z7784 u110 110),Z677⟩,⟨Z1354,Z5432,Z1354,Z1354⟩,⟨(R u101 Z2316 101),Z6701,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3180,(R Z7147 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4750 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1511,Z5852,Z1511,Z1511⟩,⟨(R u57 Z2490 57),Z6798,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3301,Z7269,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3577,Z7439,(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1039 u116 116),(R (R Z4857 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6166 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2839,Z6938,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z555 91),Z3860,Z7642,(R u91 Z555 91)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5122,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2096 121),Z6491,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2956 57),(R Z7052 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z698,Z4222,(R Z7807 u110 110),Z698⟩,⟨(R u91 Z1388 91),Z5510,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,Z6729,Z2403,Z2403⟩,⟨Z3219,(R Z7170 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4767 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1539,Z5986,Z1539,Z1539⟩,⟨(R u98 Z2586 98),Z6834,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3321,Z7299,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,Z7311,(R u1 Z6 1)⟩,⟨(R u65 Z866 65),(R (R Z4773 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5999,Z1544,Z1544⟩,⟨Z2632,(R (R Z6852 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3596,(R Z7455 u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1051 21),(R (R Z4879 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6187,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2853,Z6950,Z2853,Z2853⟩⟩,⟨⟨Z567,Z3868,Z7657,Z567⟩,⟨Z1205,Z5141,Z1205,Z1205⟩,⟨(R Z2112 u97 97),(R (R Z6518 u52 52) u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2977 121),(R Z7060 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,Z4259,(R (R Z7812 u52 52) u116 116),Z705⟩,⟨(R u91 Z1393 91),Z5530,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,(R Z6737 u71 71),Z2412,Z2412⟩,⟨Z3239,Z7177,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,Z7350,(R u65 Z28 65)⟩,⟨Z924,(R (R Z4797 u8 8) u72 72),Z924,Z924⟩,⟨(R u27 Z1571 27),Z6038,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2734 101),Z6876,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z406,Z3690,Z7480,Z406⟩,⟨(R u21 Z1104 21),Z4904,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1880 37),Z6258,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2879,Z6983,Z2879,Z2879⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3978 u8 8) u72 72),Z7681,(R Z613 u108 108)⟩,⟨Z1240,Z5234,Z1240,Z1240⟩,⟨(R Z2221 u108 108),(R Z6608 u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3100 u116 116),(R Z7083 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z735,Z4594,(R (R Z7844 u52 52) u116 116),Z735⟩,⟨(R u91 Z1426 91),Z5729,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,(R (R Z6760 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3267,Z7206,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R (R (R Z7384 u52 52) u110 110) u116 116),(R u65 Z67 65)⟩,⟨(R u91 Z970 91),(R (R Z4820 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1620,(R (R Z6087 u52 52) u116 116),Z1620,Z1620⟩,⟨Z2781,Z6902,Z2781,Z2781⟩⟩,⟨⟨Z486,Z3756,Z7531,Z486⟩,⟨Z1136,Z4965,Z1136,Z1136⟩,⟨(R u37 Z1962 37),(R (R Z6334 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2911 u116 116),Z7015,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z665,(R (R Z4022 u8 8) u72 72),(R (R Z7727 u52 52) u116 116),Z665⟩,⟨Z1307,Z5390,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6670 u110 110),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z3150 121),(R Z7119 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4736 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1496,Z5820,Z1496,Z1496⟩,⟨Z2455,Z6781,Z2455,Z2455⟩,⟨Z3284,Z7246,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R Z7405 u110 110),(R u65 Z130 65)⟩,⟨(R Z1015 u52 52),(R (R Z4843 u8 8) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1647,(R Z6138 u71 71),Z1647,Z1647⟩,⟨Z2811,Z6924,Z2811,Z2811⟩⟩,⟨⟨Z510,Z3824,(R (R Z7557 u52 52) u116 116),Z510⟩,⟨Z1155,Z5065,Z1155,Z1155⟩,⟨(R u36 Z2017 36),Z6458,(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u121 Z2943 121),(R Z7037 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z682,Z4130,Z7789,Z682⟩,⟨(R u27 Z1371 27),Z5457,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,⟨Z3195,(R (R Z7158 u71 71) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z804,(R (R Z4755 u8 8) u72 72),Z804,Z804⟩,⟨Z1521,Z5954,Z1521,Z1521⟩,⟨(R u121 Z2523 121),Z6804,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3307,(R Z7282 u110 110),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,Z7317,(R u1 Z11 1)⟩,⟨Z894,(R (R Z4779 u8 8) u72 72),Z894,Z894⟩,⟨Z1549,(R Z6007 u110 110),Z1549,Z1549⟩,⟨(R Z2644 u116 116),(R Z6857 u110 110),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z290,Z3613,Z7459,Z290⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1791,(R Z6210 u110 110),Z1791,Z1791⟩,⟨Z2857,(R (R Z6955 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z576,Z3876,(R (R Z7663 u52 52) u116 116),Z576⟩,⟨Z1212,Z5174,Z1212,Z1212⟩,⟨(R u98 Z2152 98),Z6571,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2981 121),(R Z7065 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z714,Z4386,Z7816,Z714⟩,⟨(R u27 Z1397 27),Z5579,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,(R (R (R Z6744 u52 52) u71 71) u116 116),Z2420,Z2420⟩,⟨Z3247,Z7183,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z7365,Z35⟩,⟨Z929,(R (R Z4802 u8 8) u72 72),Z929,Z929⟩,⟨(R u91 Z1585 91),Z6056,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,(R (R Z6880 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3696,(R (R Z7485 u52 52) u116 116),(R u65 Z437 65)⟩,⟨Z1108,Z4912,Z1108,Z1108⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6274,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2889,Z7001,Z2889,Z2889⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3986 u8 8) u72 72),Z7697,(R Z617 u108 108)⟩,⟨Z1249,Z5313,Z1249,Z1249⟩,⟨(R u44 Z2227 44),(R (R Z6615 u52 52) u116 116),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3105,(R (R Z7089 u71 71) u110 110),Z3105,Z3105⟩⟩,⟨⟨Z747,Z4630,(R (R Z7849 u52 52) u116 116),Z747⟩,⟨(R u91 Z1430 91),Z5735,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,Z6764,Z2443,Z2443⟩,⟨Z3271,Z7229,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3495,(R (R Z7388 u52 52) u116 116),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z979 91),(R (R Z4824 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1626,Z6094,Z1626,Z1626⟩,⟨Z2790,Z6908,Z2790,Z2790⟩⟩,⟨⟨Z492,Z3776,Z7536,Z492⟩,⟨Z1140,Z4976,Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z6366,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2931 121),(R Z7025 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z670,(R (R Z4038 u8 8) u72 72),Z7771,Z670⟩,⟨Z1330,Z5401,Z1330,Z1330⟩,⟨(R u44 Z2246 44),Z6682,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3166,(R (R Z7139 u71 71) u110 110),Z3166,Z3166⟩⟩,⟨⟨Z780,(R (R Z4740 u8 8) u72 72),Z780,Z780⟩,⟨Z1501,Z5836,Z1501,Z1501⟩,⟨Z2481,(R Z6787 u110 110),Z2481,Z2481⟩,⟨Z3294,(R (R Z7261 u52 52) u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3563,Z7426,(R Z162 u8 8)⟩,⟨Z1026,(R (R Z4848 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1651,(R Z6150 u71 71),Z1651,Z1651⟩,⟨Z2828,Z6929,Z2828,Z2828⟩⟩,⟨⟨(R u27 Z522 27),Z3829,(R (R Z7562 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R u21 Z1162 21),Z5102,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2058 u100 100) u102 102),(R Z6472 u110 110),(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),(R Z7044 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z686,Z4162,Z7794,Z686⟩,⟨(R u91 Z1380 91),Z5478,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),Z6720,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3205 u110 110),(R (R (R Z7163 u52 52) u71 71) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z815,(R (R Z4760 u8 8) u72 72),Z815,Z815⟩,⟨Z1529,Z5966,Z1529,Z1529⟩,⟨(R Z2537 u97 97),(R Z6823 u110 110),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3312,(R (R Z7288 u52 52) u116 116),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R Z7337 u110 110),(R (R u1 Z18 1) u5 5)⟩,⟨Z908,(R (R Z4783 u8 8) u72 72),Z908,Z908⟩,⟨Z1553,Z6011,Z1553,Z1553⟩,⟨(R u37 Z2703 37),Z6861,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3620,(R (R Z7464 u52 52) u116 116),(R (R Z297 u72 72) u102 102)⟩,⟨(R u21 Z1096 21),(R (R Z4892 u8 8) u72 72),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6222,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2862,Z6973,Z2862,Z2862⟩⟩,⟨⟨Z592,Z3883,(R Z7673 u110 110),Z592⟩,⟨(R Z1224 u8 8),Z5188,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2171 44),(R (R Z6586 u52 52) u116 116),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7070 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z722 u110 110),Z4442,(R Z7836 u110 110),(R Z722 u110 110)⟩,⟨(R u27 Z1401 27),Z5596,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,Z6749,Z2431,Z2431⟩,⟨Z3258,Z7187,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,Z7369,(R u1 Z40 1)⟩,⟨Z933,(R (R Z4809 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1592 91),Z6068,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2764,(R Z6889 u71 71),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3743,Z7504,(R u65 Z450 65)⟩,⟨Z1112,Z4918,Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z6302,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2899,Z7006,Z2899,Z2899⟩⟩,⟨⟨Z628,(R (R Z3998 u8 8) u72 72),Z7702,Z628⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5333,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6624,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z3132 121),(R Z7093 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z754,Z4666,Z754,Z754⟩,⟨(R u21 Z1467 21),Z5748,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u44 Z2447 44),Z6770,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3275,(R (R Z7234 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3515,(R (R Z7393 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z989,(R (R Z4831 u8 8) u72 72),Z989,Z989⟩,⟨Z1635,(R Z6110 u71 71),Z1635,Z1635⟩,⟨(R Z2800 u102 102),Z6914,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z498,Z3811,(R (R Z7542 u52 52) u116 116),Z498⟩,⟨(R Z1144 u85 85),Z5029,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1986 101),(R Z6379 u110 110),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2935 121),Z7029,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z674,Z4054,Z7775,Z674⟩,⟨Z1347,Z5429,Z1347,Z1347⟩,⟨(R u37 Z2285 37),(R (R Z6696 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3175,(R Z7143 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z789,(R (R Z4747 u8 8) u72 72),Z789,Z789⟩,⟨Z1507,Z5849,Z1507,Z1507⟩,⟨(R Z2485 u110 110),Z6794,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3298,(R Z7266 u110 110),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3572,Z7433,(R (R Z189 u72 72) u100 100)⟩,⟨Z1036,(R (R Z4854 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1656,(R (R (R Z6156 u52 52) u71 71) u116 116),Z1656,Z1656⟩,⟨Z2834,Z6934,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z548 91),Z3854,Z7566,(R u91 Z548 91)⟩,⟨Z1183,Z5115,Z1183,Z1183⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),Z6484,(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨(R u57 Z2953 57),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z690,Z4198,(R (R (R Z7804 u52 52) u110 110) u116 116),Z690⟩,⟨(R u91 Z1384 91),Z5507,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6726,Z2382,Z2382⟩,⟨(R Z3209 u110 110),(R (R (R Z7167 u52 52) u71 71) u116 116),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4764 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1536,Z5982,Z1536,Z1536⟩,⟨(R u98 Z2573 98),Z6827,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3316,Z7292,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7342,(R u65 Z22 65)⟩,⟨Z916,(R (R Z4787 u8 8) u72 72),Z916,Z916⟩,⟨(R u27 Z1560 27),Z6022,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6872 u110 110),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3666,(R Z7476 u110 110),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1100 21),(R (R Z4900 u8 8) u72 72),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6238,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2869,(R (R Z6978 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z603,Z3888,(R Z7677 u110 110),Z603⟩,⟨Z1229,Z5210,Z1229,Z1229⟩,⟨Z2214,Z6594,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7077 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,Z4526,(R Z7840 u110 110),Z728⟩,⟨(R u91 Z1422 91),Z5656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2435,Z6755,Z2435,Z2435⟩,⟨Z3263,(R Z7196 u110 110),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7374,(R u65 Z63 65)⟩,⟨(R u27 Z941 27),(R (R Z4814 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1603,(R Z6080 u110 110),Z1603,Z1603⟩,⟨(R Z2777 u38 38),(R (R Z6895 u71 71) u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z481,Z3749,Z7509,Z481⟩,⟨Z1132,Z4960,Z1132,Z1132⟩,⟨Z1958,Z6320,Z1958,Z1958⟩,⟨(R Z2906 u116 116),Z7011,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4006 u8 8) u72 72),(R (R (R Z7719 u52 52) u110 110) u116 116),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5366,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2235 44),(R Z6662 u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3142 121),(R Z7113 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z766,Z4730,Z766,Z766⟩,⟨Z1483,Z5752,Z1483,Z1483⟩,⟨Z2451,(R (R Z6775 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3280,Z7239,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,Z7397,(R u65 Z116 65)⟩,⟨Z1006,(R (R Z4836 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1642,(R Z6126 u71 71),Z1642,Z1642⟩,⟨(R Z2805 u102 102),Z6918,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z506,Z3817,(R (R (R Z7553 u52 52) u110 110) u116 116),Z506⟩,⟨Z1148,Z5039,Z1148,Z1148⟩,⟨(R u101 Z1998 101),(R (R Z6388 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z678,Z4078,(R Z7785 u110 110),Z678⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u101 Z2317 101),Z6706,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,(R (R (R Z7148 u52 52) u71 71) u116 116),Z3181,Z3181⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4751 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1513,Z5869,Z1513,Z1513⟩,⟨(R u57 Z2493 57),(R Z6800 u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3302,Z7270,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3589,(R (R Z7440 u52 52) u116 116),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1040 u116 116),(R (R Z4858 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6168 u71 71),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2840,(R Z6940 u110 110),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z557 91),Z3861,Z7652,(R u91 Z557 91)⟩,⟨(R Z1199 u71 71),Z5125,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2100 121),Z6498,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2973 121),(R Z7054 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z699,Z4226,(R (R Z7808 u52 52) u116 116),Z699⟩,⟨(R u91 Z1389 91),Z5518,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,(R Z6731 u71 71),Z2404,Z2404⟩,⟨Z3232,(R Z7171 u71 71),Z3232,Z3232⟩⟩,⟨⟨Z830,(R (R Z4769 u8 8) u72 72),Z830,Z830⟩,⟨Z1540,Z5993,Z1540,Z1540⟩,⟨(R u98 Z2587 98),(R (R Z6835 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3323,(R Z7301 u110 110),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z7312,(R u1 Z7 1)⟩,⟨(R u65 Z872 65),(R (R Z4775 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1546,Z6000,Z1546,Z1546⟩,⟨Z2639,Z6853,Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3598,Z7456,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1057 21),(R (R Z4880 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6200,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2854,Z6951,Z2854,Z2854⟩⟩,⟨⟨(R u44 Z569 44),Z3873,Z7658,(R u44 Z569 44)⟩,⟨Z1206,Z5146,Z1206,Z1206⟩,⟨Z2117,Z6522,Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R (R Z7062 u71 71) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z708,Z4342,(R (R Z7813 u52 52) u116 116),Z708⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨Z2414,(R Z6740 u71 71),Z2414,Z2414⟩,⟨Z3241,Z7179,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7351,(R u65 Z29 65)⟩,⟨Z925,(R (R Z4798 u8 8) u72 72),Z925,Z925⟩,⟨(R u27 Z1572 27),Z6042,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2738 101),Z6877,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3691,Z7481,(R u1 Z411 1)⟩,⟨(R u21 Z1105 21),Z4906,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1882 37),Z6262,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2884 u52 52),(R Z6986 u110 110),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3979 u8 8) u72 72),(R (R Z7682 u52 52) u116 116),(R Z614 u108 108)⟩,⟨Z1242,Z5287,Z1242,Z1242⟩,⟨(R u44 Z2224 44),Z6610,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3101 u108 108),(R Z7084 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z738,Z4610,(R (R Z7845 u52 52) u116 116),Z738⟩,⟨(R u91 Z1427 91),Z5731,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2440 44),Z6761,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3268,Z7207,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3475,(R Z7385 u110 110),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z971 91),(R (R Z4821 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1621,(R (R Z6088 u52 52) u116 116),Z1621,Z1621⟩,⟨Z2783,Z6903,Z2783,Z2783⟩⟩,⟨⟨Z488,Z3757,(R Z7533 u110 110),Z488⟩,⟨Z1137,Z4971,Z1137,Z1137⟩,⟨(R u37 Z1969 37),(R (R Z6336 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2915 57),(R Z7022 u110 110),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z666,(R (R Z4023 u8 8) u72 72),(R (R Z7728 u52 52) u116 116),Z666⟩,⟨Z1324,Z5394,Z1324,Z1324⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6672 u110 110),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3155,(R (R Z7122 u71 71) u110 110),Z3155,Z3155⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4737 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1498 u85 85),Z5828,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2469,Z6782,Z2469,Z2469⟩,⟨Z3290,Z7257,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3548,(R (R Z7407 u52 52) u116 116),(R Z139 u71 71)⟩,⟨Z1016,(R (R Z4845 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1648,(R Z6139 u71 71),Z1648,Z1648⟩,⟨Z2815,(R Z6926 u110 110),Z2815,Z2815⟩⟩,⟨⟨Z511,Z3825,Z7558,Z511⟩,⟨Z1157,Z5068,Z1157,Z1157⟩,⟨(R u36 Z2028 36),Z6460,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u121 Z2944 121),(R Z7039 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z683,Z4131,(R (R Z7791 u52 52) u116 116),Z683⟩,⟨(R u27 Z1377 27),Z5461,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6716,Z2341,Z2341⟩,⟨Z3197,(R (R (R (R Z7159 u52 52) u71 71) u110 110) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z807,(R (R Z4756 u8 8) u72 72),Z807,Z807⟩,⟨Z1524,Z5956,Z1524,Z1524⟩,⟨(R u121 Z2525 121),Z6805,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3308,(R (R Z7283 u52 52) u116 116),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,Z7319,(R u1 Z15 1)⟩,⟨Z898,(R (R Z4780 u8 8) u72 72),Z898,Z898⟩,⟨Z1550,(R Z6008 u110 110),Z1550,Z1550⟩,⟨(R Z2645 u116 116),Z6858,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3614,Z7460,(R Z294 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4887 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1811,(R (R Z6217 u52 52) u116 116),Z1811,Z1811⟩,⟨Z2858,Z6956,Z2858,Z2858⟩⟩,⟨⟨(R u44 Z578 44),Z3880,Z7664,(R u44 Z578 44)⟩,⟨Z1216,Z5175,Z1216,Z1216⟩,⟨(R u98 Z2163 98),Z6572,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2982 121),(R Z7066 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z719 u110 110),Z4394,(R (R (R Z7833 u52 52) u110 110) u116 116),(R Z719 u110 110)⟩,⟨(R u27 Z1398 27),Z5584,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2427,(R Z6745 u71 71),Z2427,Z2427⟩,⟨Z3251,(R (R Z7184 u52 52) u116 116),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R (R Z7366 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z930,(R (R Z4805 u8 8) u72 72),Z930,Z930⟩,⟨(R u91 Z1586 91),Z6058,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2755,Z6881,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),Z3703,Z7486,(R u65 Z441 65)⟩,⟨Z1109,Z4913,Z1109,Z1109⟩,⟨(R u101 Z1895 101),(R (R Z6278 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2893,(R Z7003 u110 110),Z2893,Z2893⟩⟩,⟨⟨Z618,(R (R Z3990 u8 8) u72 72),(R Z7699 u110 110),Z618⟩,⟨(R Z1251 u72 72),Z5315,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6616 u52 52) u116 116),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z3106 57),(R Z7090 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z749,Z4638,(R (R Z7850 u52 52) u116 116),Z749⟩,⟨Z1446,Z5736,Z1446,Z1446⟩,⟨Z2444,Z6765,Z2444,Z2444⟩,⟨Z3272,Z7230,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7389,Z88⟩,⟨(R u91 Z980 91),(R (R Z4825 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1628,Z6096,Z1628,Z1628⟩,⟨Z2792,Z6909,Z2792,Z2792⟩⟩,⟨⟨Z495,Z3786,Z7537,Z495⟩,⟨Z1141,Z4989,Z1141,Z1141⟩,⟨(R u37 Z1973 37),Z6370,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2932 121),(R Z7026 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,(R (R Z4042 u8 8) u72 72),(R (R Z7772 u52 52) u116 116),Z671⟩,⟨Z1331,Z5402,Z1331,Z1331⟩,⟨Z2276,Z6684,Z2276,Z2276⟩,⟨Z3172,(R Z7140 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z783,(R (R Z4742 u8 8) u72 72),Z783,Z783⟩,⟨Z1502,Z5837,Z1502,Z1502⟩,⟨(R (R Z2482 u108 108) u110 110),Z6788,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨Z3295,Z7262,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z175,Z3564,(R Z7428 u110 110),Z175⟩,⟨Z1027,(R (R Z4850 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1652,(R Z6151 u71 71),Z1652,Z1652⟩,⟨Z2829,Z6930,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R (R Z7563 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R u21 Z1164 21),Z5103,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2059 u72 72) u100 100) u102 102),Z6474,(R (R (R Z2059 u72 72) u100 100) u102 102),(R (R (R Z2059 u72 72) u100 100) u102 102)⟩,⟨(R u57 Z2949 57),(R Z7045 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z687,Z4178,Z7795,Z687⟩,⟨(R u91 Z1381 91),Z5486,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z6722,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3206,(R Z7164 u71 71),Z3206,Z3206⟩⟩,⟨⟨Z816,(R (R Z4761 u8 8) u72 72),Z816,Z816⟩,⟨Z1531,Z5970,Z1531,Z1531⟩,⟨Z2541,Z6824,Z2541,Z2541⟩,⟨Z3313,(R (R Z7289 u52 52) u116 116),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7338,(R u65 Z19 65)⟩,⟨Z909,(R (R Z4784 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1554 27),(R (R Z6014 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2708 37),(R Z6869 u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z317,Z3642,Z7467,Z317⟩,⟨(R u21 Z1097 21),(R (R Z4897 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6224,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2863,Z6974,Z2863,Z2863⟩⟩,⟨⟨Z593,Z3884,(R (R (R Z7674 u52 52) u110 110) u116 116),Z593⟩,⟨(R Z1225 u8 8),Z5191,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2175 44),(R (R Z6588 u52 52) u116 116),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7071 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z723 u110 110),Z4455,(R (R (R Z7837 u52 52) u110 110) u116 116),(R Z723 u110 110)⟩,⟨(R u27 Z1403 27),Z5601,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2432,Z6750,Z2432,Z2432⟩,⟨Z3259,Z7190,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,(R Z7371 u110 110),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4810 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1596 91),Z6070,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2768,(R Z6890 u71 71),Z2768,Z2768⟩⟩,⟨⟨Z455,Z3745,(R Z7506 u110 110),Z455⟩,⟨Z1113,Z4952,Z1113,Z1113⟩,⟨(R u101 Z1902 101),Z6308,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2900,Z7007,Z2900,Z2900⟩⟩,⟨⟨Z634,(R (R Z3999 u8 8) u72 72),Z7703,Z634⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5337,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6654 u110 110),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z3136 121),(R Z7109 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z757,Z4667,Z757,Z757⟩,⟨Z1470,Z5749,Z1470,Z1470⟩,⟨(R u44 Z2448 44),Z6771,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3277,Z7235,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,(R (R Z7394 u52 52) u116 116),(R u1 Z99 1)⟩,⟨Z992,(R (R Z4833 u8 8) u72 72),Z992,Z992⟩,⟨Z1636,(R Z6111 u71 71),Z1636,Z1636⟩,⟨(R Z2802 u102 102),Z6915,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z500,Z3813,Z7543,Z500⟩,⟨(R Z1145 u85 85),Z5032,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1987 101),(R (R Z6385 u52 52) u116 116),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2936 121),Z7030,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z675,Z4062,(R Z7782 u110 110),Z675⟩,⟨Z1350,Z5430,Z1350,Z1350⟩,⟨(R u37 Z2291 37),(R (R Z6698 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3177,(R Z7144 u71 71),Z3177,Z3177⟩⟩,⟨⟨Z793,(R (R Z4748 u8 8) u72 72),Z793,Z793⟩,⟨Z1509,Z5850,Z1509,Z1509⟩,⟨(R Z2486 u108 108),Z6795,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3299,Z7267,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3574,Z7435,(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1037 u116 116),(R (R Z4855 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1657,(R Z6158 u71 71),Z1657,Z1657⟩,⟨Z2836,Z6935,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z550 91),Z3858,(R (R Z7639 u52 52) u116 116),(R u91 Z550 91)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5116,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2086,Z6488,Z2086,Z2086⟩,⟨(R u57 Z2954 57),(R Z7050 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,Z4207,(R Z7805 u110 110),Z691⟩,⟨(R u91 Z1385 91),Z5508,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z6727 u52 52) u116 116),Z2392,Z2392⟩,⟨(R Z3210 u110 110),(R (R (R Z7168 u52 52) u71 71) u116 116),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z826,(R (R Z4765 u8 8) u72 72),Z826,Z826⟩,⟨Z1537,Z5984,Z1537,Z1537⟩,⟨(R u98 Z2577 98),Z6830,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3317,Z7296,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,Z7344,(R u65 Z24 65)⟩,⟨Z918,(R (R Z4788 u8 8) u72 72),Z918,Z918⟩,⟨(R u27 Z1564 27),Z6024,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6873 u110 110),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3668,(R Z7477 u110 110),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1101 21),(R (R Z4901 u8 8) u72 72),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6246,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2873,Z6979,Z2873,Z2873⟩⟩,⟨⟨Z605,(R (R Z3895 u8 8) u72 72),(R (R Z7678 u52 52) u116 116),Z605⟩,⟨Z1231,Z5227,Z1231,Z1231⟩,⟨(R Z2217 u108 108),Z6596,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7078 u52 52) u71 71) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z729,Z4542,(R Z7841 u110 110),Z729⟩,⟨(R u91 Z1423 91),Z5661,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2436 44),Z6756,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3264,(R (R Z7198 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z7375,(R u65 Z64 65)⟩,⟨(R u27 Z945 27),(R (R Z4815 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,Z6082,Z1606,Z1606⟩,⟨(R Z2778 u38 38),(R (R (R Z6897 u52 52) u71 71) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z482,Z3750,Z7510,Z482⟩,⟨Z1133,Z4962,Z1133,Z1133⟩,⟨(R u37 Z1959 37),(R Z6326 u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2907 u116 116),(R (R Z7012 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4007 u8 8) u72 72),(R Z7720 u110 110),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5382,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2236 44),(R Z6664 u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3143 121),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z771 u71 71),(R (R Z4733 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1489,Z5811,Z1489,Z1489⟩,⟨(R u44 Z2452 44),Z6776,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3281,(R Z7242 u110 110),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7399,(R u65 Z117 65)⟩,⟨(R Z1011 u52 52),(R (R Z4837 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1643,(R Z6134 u71 71),Z1643,Z1643⟩,⟨Z2806,Z6920,Z2806,Z2806⟩⟩,⟨⟨Z507,Z3818,(R Z7554 u110 110),Z507⟩,⟨(R u21 Z1150 21),Z5051,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R Z2009 u71 71),Z6390,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨(R u121 Z2940 121),Z7034,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z679,Z4090,(R Z7786 u110 110),Z679⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨(R u101 Z2320 101),Z6712,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3186,(R Z7149 u71 71),Z3186,Z3186⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4752 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,Z5870,Z1515,Z1515⟩,⟨(R u57 Z2497 57),Z6801,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3303,(R (R (R Z7279 u52 52) u110 110) u116 116),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3591,Z7441,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1041 u116 116),(R (R Z4872 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6174,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2841,(R (R Z6942 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),Z3862,(R Z7654 u110 110),(R u91 Z558 91)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5127,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),Z6500,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),(R Z7056 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z700,Z4242,Z7809,Z700⟩,⟨(R u91 Z1390 91),Z5519,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,(R Z6732 u71 71),Z2406,Z2406⟩,⟨Z3233,(R Z7172 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4770 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1541,Z5995,Z1541,Z1541⟩,⟨(R Z2589 u116 116),Z6837,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3325,(R (R Z7303 u52 52) u116 116),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38301 ok38301)
