import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31445 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 8191345269503022563398) (lf 57349)) (node (lf 124255955353763) (lf 139648580960286) (lf 124255955353763) (lf 124255955353763)) (node (lf 581699) (lf 108860778528776) (lf 581699) (lf 581699)) (node (lf 8121032807) (lf 8781695095570539806740) (lf 8121032807) (lf 8121032807))) (node (node (lf 1188972292462395396) (lf 3260753) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101716168319113) (lf 136354743648356) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712209) (lf 127552744914956) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 108862657576996) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626131) (lf 10470121500) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 9150539910550412492830) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555817045) (lf 6493992582353198022670) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754200461544) (lf 127556503011396) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 51131384569869) (lf 123158389325868) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 6936615357632695353352) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821457) (lf 7231817312605183361044) (lf 17248821457) (lf 17248821457)) (node (lf 1153061708313116862) (lf 8707863098672456384560) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1204363) (lf 3227941) (lf 8707908152260916215888) (lf 1204363)) (node (lf 125906229436579) (lf 1638444) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276495052932) (lf 9445732839631948070920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117020816129425576) (lf 1261594) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 9150341751067296202780) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 108861046964236) (lf 14698569875) (lf 14698569875)) (node (lf 7047094321) (lf 103365099356196) (lf 7047094321) (lf 7047094321))) (node (node (lf 5838725143) (lf 1638595) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 864790088797028396) (lf 1564839) (lf 1564839)) (node (lf 121510733455517) (lf 129751902421006) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 129756331606096) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1135012668542779456) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472861) (lf 9445399573259522048008) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328745918533) (lf 108861583835156) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658067553) (lf 129754989428796) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 140753327095916) (lf 4630683653)) (node (lf 11342766243) (lf 105565599039546) (lf 11342766243) (lf 11342766243)) (node (lf 128107132035271) (lf 6493920523659648335884) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 8707709964190497603610) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3309929) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 9297942725255005323292) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364884) (lf 8560280119092047478796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 8781587017975575740452) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 878300893584719896) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 954873084245606452) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 107761669537806) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 130856782774366) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14966579351) (lf 1135043454868357240) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 8707601867903835865096) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 7305757411287486660628) (lf 134706081079493) (lf 134706081079493)) (node (lf 141303956119745) (lf 8191291225207982391364) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 9445804952201567518828) (lf 2617319431)) (node (lf 57727112224777) (lf 15034024032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 8191048000041778364428) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 129752707727386) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 3288703017) (lf 1117002669220626460) (lf 3288703017) (lf 3288703017)) (node (lf 6241869907) (lf 6936642382528994508814) (lf 6241869907) (lf 6241869907)) (node (lf 16712114357) (lf 120958090969136) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776339) (lf 1008913529384468508) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261210) (lf 1144030867007455316) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1843297) (lf 127552879132686) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 8191246178216592326704) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15100780697) (lf 117658213859356) (lf 15100780697) (lf 15100780697)) (node (lf 11806492703664571351088) (lf 8117360100739585015816) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 131407277777123) (lf 9445669795834234535956) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227913) (lf 8707908145663846449220) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3424537) (lf 8781650087062056714310) (lf 286727)) (node (lf 55528357404707) (lf 105564391079976) (lf 55528357404707) (lf 55528357404707)) (node (lf 1859779) (lf 8560226073697495678984) (lf 1859779) (lf 1859779)) (node (lf 7047258153) (lf 9445804903823055896596) (lf 7047258153) (lf 7047258153))) (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521225897) (lf 139654620758136) (lf 128105521225897) (lf 128105521225897)) (node (lf 1712328) (lf 8117360102938608271372) (lf 1712328) (lf 1712328)) (node (lf 7449944113) (lf 122056797306916) (lf 7449944113) (lf 7449944113))) (node (node (lf 117110136316053) (lf 11275427880) (lf 117110136316053) (lf 117110136316053)) (node (lf 846777897163456660) (lf 1008916278968844328) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 68725718605853) (lf 8117306060842591354894) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754200363192) (lf 114362497499206) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12684861595) (lf 139651063988268) (lf 12684861595) (lf 12684861595)) (node (lf 33538661785629) (lf 8190993954647226564616) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181492323) (lf 8559982885914686996500) (lf 7181492323) (lf 7181492323)) (node (lf 8658083965) (lf 7305793462074738245692) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 1597587) (lf 3457321) (lf 127558113624156) (lf 1597587)) (node (lf 125906229436549) (lf 16912449580) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 9445804897225986129928) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 130852219371546) (lf 1925227) (lf 1925227))) (node (node (lf 1171595) (lf 3440993) (lf 1171595) (lf 1171595)) (node (lf 59927477723173) (lf 837755296490553372) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045637) (lf 9445624755439914237964) (lf 64327672045637) (lf 64327672045637)) (node (lf 13577380158383141290032) (lf 8781496945983028166692) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 14429659287) (lf 15033983072) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1135009369000722476) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 96766553096206) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 1818718) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 17044242358287) (lf 126457260564582) (lf 17044242358287) (lf 17044242358287)) (node (lf 1135012671898730652) (lf 7231817306008113594376) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 130307766132963) (lf 127553281785876) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658034753) (lf 8781641074365243818044) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 8781695135152958406748) (lf 11074084997)) (node (lf 11745419427) (lf 125356808634426) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 7674512144379207122956) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478821) (lf 8191237158922709663770) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 855780697969049742) (lf 9297969746852769595420) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1540282755446358038) (lf 8560289126291302236172) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389599349) (lf 129753378816036) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393365) (lf 878294296783290396) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 8486457139288823463994) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 8707745986390446866446) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653533) (lf 140753327095916) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076311) (lf 85772107743256) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 107761266884616) (lf 12819325103) (lf 12819325103)) (node (lf 9003074085041039229124) (lf 107762072190996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 1157564758855778496) (lf 122058944790596) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 89464347790445215167578120) (lf 16913072252) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1925259) (lf 7231862344203410636812) (lf 1925259) (lf 1925259)) (node (lf 7449927727) (lf 8560280126788628873242) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 105564995961000) (lf 9371909845535072895004) (lf 105564995961000) (lf 105564995961000)) (node (lf 6376087579) (lf 8559955861018387841038) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 130853695766576) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618171440365453450) (lf 1144021518205829148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 1117018065336205412) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 8560280120191559106574) (lf 70925010313297) (lf 70925010313297)) (node (lf 14093889002893577273406) (lf 8781587024572645507120) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 123155906789528) (lf 136349911810076) (lf 123155906789528) (lf 123155906789528)) (node (lf 141300197744817) (lf 8781442887394336833544) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608413863) (lf 129752305074196) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 9445795923012080205892) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 122059750096976) (lf 1138821)) (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221259480481796) (lf 127552476479496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608659657) (lf 7231862351899992031258) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 110512261111941) (lf 3490135) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123428) (lf 7895918118056491204636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107603027) (lf 7231970430594467725324) (lf 6107603027) (lf 6107603027)) (node (lf 8657936489) (lf 140748495257636) (lf 8657936489) (lf 8657936489))) (node (node (lf 7822230220957885309074) (lf 11678081070) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098981675319459988) (lf 1135017068535447592) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 68725718556701) (lf 103363622961166) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 127556637229126) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230805) (lf 1135006070465912884) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714830349899516968988) (lf 6493920521460625080328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772475619) (lf 6493992585651732906004) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808609) (lf 8781532987974186729532) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 872488965) (lf 3506479) (lf 127558247841886) (lf 872488965)) (node (lf 8412526037914533249156) (lf 116559910174766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 7231763265011608305676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8255299691) (lf 8191147086930162090010) (lf 8255299691) (lf 8255299691))) (node (node (lf 1206988890263601156) (lf 3391845) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941189316623) (lf 1008892084880769052) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785941) (lf 9445669791436188024844) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007715) (lf 7674737337554715590692) (lf 1007715) (lf 1007715))) (node (node (lf 14429708439) (lf 15436636262) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 123158724870188) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 8707655914397899292686) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419804) (lf 2097280) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882882575) (lf 1117015865977405536) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 90169080578056) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 7674638249566820237332) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304359002337) (lf 8781695117560772362300) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8707908159957497610334) (lf 13221601413)) (node (lf 15503515783) (lf 139650460008506) (lf 15503515783) (lf 15503515783)) (node (lf 936859236700815496) (lf 9445399575458545303564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429613) (lf 108861986488346) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95667109314694) (lf 3482023) (lf 95667109314694) (lf 95667109314694)) (node (lf 1071961176664227982) (lf 8264979100320919928860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976533143) (lf 8781695091172493295628) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 8781641061171104284708) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044376608787) (lf 878300893853155356) (lf 17044376608787) (lf 17044376608787)) (node (lf 9150449853405299277976) (lf 954873085050912832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612375) (lf 8191246159524894654478) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664527037) (lf 7305793455477668479024) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140077751713934) (lf 92369446043676) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 120955406614536) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 8781532965983954173972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3252619) (lf 140750642741316) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134610055) (lf 3162443) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 136353669906516) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 9445471633052583362572) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 8707908122574102265882) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995961000) (lf 9371954881531346681884) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832853147) (lf 84671925010446) (lf 14832853147) (lf 14832853147)) (node (lf 1693423836756607080) (lf 120958896275516) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 33537051025429) (lf 107213658357800) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 9150621013826612281444) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345490653) (lf 8781650056275731136526) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 129754184122416) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123158188490904) (lf 10603560990) (lf 123158188490904) (lf 123158188490904)) (node (lf 12953559217) (lf 8707709954294892953608) (lf 12953559217) (lf 12953559217)) (node (lf 1071984270166999206) (lf 8560280123490093989908) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162383) (lf 8781587036667273412678) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 8560280156475442823248) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 11677319212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276696404162) (lf 8560280116893024223240) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835899593) (lf 96767358402586) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 900812293645844612) (lf 3244381) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560118009301034107016) (lf 6862945485923151052828) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698586323) (lf 107761535320076) (lf 14698586323) (lf 14698586323)) (node (lf 8657936433) (lf 8117360116132747804708) (lf 8657936433) (lf 8657936433))) (node (node (lf 1677910035) (lf 13087752250) (lf 1677910035) (lf 1677910035)) (node (lf 1396149973103722518) (lf 9150620980841263448104) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12839492372788973043740) (lf 1163278) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 1704016) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345237) (lf 954870335869190202) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021045) (lf 8191020976244990836744) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 8707601874500905631764) (lf 1876069) (lf 1876069)) (node (lf 70927023611969) (lf 114361826410556) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 129757942218856) (lf 1409392645)) (node (lf 2751782947) (lf 105565196386356) (lf 2751782947) (lf 2751782947)) (node (lf 1035945575395639430) (lf 8559928838321111941132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 7231970438291049119770) (lf 16846266603) (lf 16846266603))) (node (node (lf 9463480452) (lf 3424615) (lf 9463480452) (lf 9463480452)) (node (lf 11142328850567662002214) (lf 1144000075715149852) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134705007206549) (lf 129751768203276) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 8117504231320823922724) (lf 2056437) (lf 2056437))) (node (node (lf 13745439023113) (lf 16913031292) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 7084387492795500675124) (lf 3825541145) (lf 3825541145)) (node (lf 53332690034719) (lf 8117414147233648443406) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224768221) (lf 130856648556636) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10671579279) (lf 1117018065000661092) (lf 10671579279) (lf 10671579279)) (node (lf 8523341883) (lf 90169080578056) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 8560081965106489327636) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358772929) (lf 8560181070686570725444) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 9445804944504986124382) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 136352327729216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249731208) (lf 7305604284502109274124) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906717924) (lf 8560226083593100328986) (lf 15906717924) (lf 15906717924))) (node (node (lf 10109185061857406386195) (lf 3252619) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 3288719405) (lf 900825489059872796) (lf 3288719405) (lf 3288719405)) (node (lf 122060220711062) (lf 5682263785514463297550) (lf 122060220711062) (lf 122060220711062)) (node (lf 112434676557187076642734132) (lf 103365904662576) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85232590957988797898440714) (lf 109964250284060) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393243) (lf 9298276011418640646208) (lf 138001394393243) (lf 138001394393243)) (node (lf 1008928926708973726) (lf 8560226076996030562318) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872513900345131196) (lf 8191237171017337569328) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12953313433) (lf 102265050841116) (lf 12953313433) (lf 12953313433)) (node (lf 96718788228421268288241712) (lf 130851011411976) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029808365639) (lf 114359142055956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 9445723865418042146884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 136354475212896) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181903) (lf 108861046964236) (lf 5302181903) (lf 5302181903)) (node (lf 139654017663150) (lf 9445804907121590779930) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 9298275991627431346204) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569883) (lf 8117261024846317568014) (lf 14698569883) (lf 14698569883)) (node (lf 1693423836756508728) (lf 108864805060676) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 51131384569883) (lf 1135014319756378152) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 76974940848136) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 9445804900524521013262) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 8560280138883256778800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1306097770557636643) (lf 117658348077086) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 17248559289) (lf 8117450172732132589576) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 8560289130689348747284) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 127556637229126) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 8560280150977884684358) (lf 155653)) (node (lf 1351717) (lf 11274649640) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 114358336749576) (lf 1614019) (lf 1614019)) (node (lf 7047274537) (lf 9445777882225291624468) (lf 7047274537) (lf 7047274537))) (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 138553766936676) (lf 128105521160357) (lf 128105521160357)) (node (lf 184724396580942) (lf 140746884644876) (lf 184724396580942) (lf 184724396580942)) (node (lf 7449976881) (lf 114360215797796) (lf 7449976881) (lf 7449976881))) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 7822257249148155150376) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 6936714440123032567822) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410180968632) (lf 129755526299716) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10478164998020038606868) (lf 125357412614188) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738221912093) (lf 7231763262812585050120) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564942032) (lf 7305604288900155785236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1148555359906676926) (lf 8781650074967428808752) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335435) (lf 3309861) (lf 8781695128555888640080) (lf 1335435)) (node (lf 99517145063557) (lf 15033172012) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8707908112678497615880) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 120956614574106) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 122891) (lf 3318163) (lf 122891) (lf 122891)) (node (lf 59927477755949) (lf 9297915703657241051164) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 8117459182130410602508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657707057) (lf 8117414159328276348964) (lf 8657707057) (lf 8657707057))) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1008905279020367916) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 130851414065166) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 130855843250256) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 1135014321366990912) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905971869) (lf 6051225685288554807304) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 114359142055956) (lf 59930162274341) (lf 59930162274341)) (node (lf 8658067521) (lf 130854501072956) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 140753461313646) (lf 4630814725)) (node (lf 11745435815) (lf 13423296570) (lf 11745435815) (lf 11745435815)) (node (lf 114912455614601) (lf 6936642381429482881036) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742821) (lf 8781496940485470027802) (lf 7315742821) (lf 7315742821))) (node (node (lf 9961593097067773902854) (lf 3441003) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221903) (lf 6862999529118679597084) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098995421161226388) (lf 8707854071681992327180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859795) (lf 120957285662756) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 954870333587488792) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1008916279774150708) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 8117450176030667472910) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 129757942218856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12819095695) (lf 1135043458626453624) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 9445471630853560107016) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 8117414150532183326740) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410592) (lf 8560226106682844512324) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 15302459492) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925315) (lf 8559982881516640485388) (lf 1925315) (lf 1925315)) (node (lf 7449960551) (lf 130852219371546) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 1135017067730141212) (lf 4362477613) (lf 4362477613)) (node (lf 8255152219) (lf 81373390077966) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 122057602613296) (lf 16980549861) (lf 16980549861))) (node (node (lf 6862900449933387776138) (lf 1035935127148740636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 137451571470490) (lf 1117015866312949856) (lf 137451571470490) (lf 137451571470490)) (node (lf 53332690051153) (lf 129751902421006) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 8560181059691454447664) (lf 2089087) (lf 2089087))) (node (node (lf 15101075613) (lf 123155772080156) (lf 15101075613) (lf 15101075613)) (node (lf 106115691421873) (lf 8191147077034557440008) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 120956211920916) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326217) (lf 8781695121958818873412) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 9445732873716808532038) (lf 286739)) (node (lf 29140078370853) (lf 13423149096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 8707800026287440527368) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 90170288537626) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 110511187370119) (lf 3408215) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289417) (lf 139654889193596) (lf 128104984289417) (lf 128104984289417)) (node (lf 1835217) (lf 8191147079233580695564) (lf 1835217) (lf 1835217)) (node (lf 8657952849) (lf 127554355527716) (lf 8657952849) (lf 8657952849))) (node (node (lf 117110136348821) (lf 13087604776) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098981675520925860) (lf 1026930677478359080) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725987057749) (lf 8707601871202370748430) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 1622086) (lf 2056315) (lf 2056315))) (node (node (lf 14832345243) (lf 954870335466537012) (lf 14832345243) (lf 14832345243)) (node (lf 68723570810925) (lf 8559928836122088685576) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 8707556838504631844884) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 107764756545596) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597603) (lf 3506473) (lf 129757136912476) (lf 1597603)) (node (lf 810740302977712260) (lf 17046683692) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217821735768159698950) (lf 78074720927756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 7231916395095520575514) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269899) (lf 3473761) (lf 1269899) (lf 1269899)) (node (lf 59926403915789) (lf 864776894657429532) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 114358605185036) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007733) (lf 107763145932836) (lf 1007733) (lf 1007733))) (node (node (lf 10671546515) (lf 15301959780) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 1008911876090232876) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 8117360104038119899150) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889492541) (lf 1900648) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 34636696870927) (lf 136352864755832) (lf 34636696870927) (lf 34636696870927)) (node (lf 1135011022429913244) (lf 84671522357256) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 128108474425541) (lf 129752305074196) (lf 128108474425541) (lf 128108474425541)) (node (lf 70926620958785) (lf 8560289152679581302844) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 9445777921807710224476) (lf 13221568645)) (node (lf 15503515811) (lf 126456320278586) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 81373255860236) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501029) (lf 8560172040397571784730) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071953480082833550) (lf 7084387479601361141788) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1540278906820018198) (lf 8707863078881247084556) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8121131109) (lf 130852890460196) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715094446217) (lf 85771235459100) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 9150539925943575281722) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862871) (lf 8781532962685419290638) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653501) (lf 140753461313646) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 105014032031887) (lf 13423018008) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 108860778528776) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229092) (lf 8117450179329202356244) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157563659344150720) (lf 127556503011396) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 17047289982) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128657491771530) (lf 90169349013516) (lf 128657491771530) (lf 128657491771530)) (node (lf 8523735087) (lf 8781641055673546145818) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944596496403) (lf 3219847) (lf 15944596496403) (lf 15944596496403)) (node (lf 105564995961000) (lf 8412724189696705167388) (lf 105564995961000) (lf 105564995961000)) (node (lf 14967087323) (lf 8707529813608332689422) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 107764756545596) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043618172539877081226) (lf 107212987269150) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 1117019164847833190) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088922204) (lf 8707854072781503954958) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 14093889002892771967038) (lf 120958090969136) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1008911880251736216) (lf 138548935098396) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 17248559295) (lf 103363220307976) (lf 17248559295) (lf 17248559295)) (node (lf 131407143526599) (lf 130851816718356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260685) (lf 9445804930211334963268) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 129756331606096) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 136350717116456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940565910645915652) (lf 129751499767816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608659625) (lf 90170288537626) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 8264852999531353325596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5704933395) (lf 7305757406889440149516) (lf 5704933395) (lf 5704933395)) (node (lf 7315726417) (lf 6936768495413189017636) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230218758660702340) (lf 13087653934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516153) (lf 1144024267790204968) (lf 516153) (lf 516153)) (node (lf 12839492374438441861204) (lf 107761669537806) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 129755660517446) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730843) (lf 1135014320561684532) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187765) (lf 6936642379230459625480) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 7231862348601457147924) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 108864268189756) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 129757271130206) (lf 1409359877)) (node (lf 1026919682161262724) (lf 123156980039726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 7674485122781442850828) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13355992209000642732130) (lf 8560081968405024210970) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1206988891270258698) (lf 3457381) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 34637904994319) (lf 1026906483658686492) (lf 34637904994319) (lf 34637904994319)) (node (lf 117112149942421) (lf 120955675049996) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007699) (lf 108862657576996) (lf 1007699) (lf 1007699))) (node (node (lf 14429642887) (lf 16644137080) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 125357748158508) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471708) (lf 8781442890692871716878) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792889672658419772) (lf 122060555403356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431759) (lf 1135030264486920288) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592287) (lf 6493992579054663139336) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 96766955749396) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304359002305) (lf 108864805060676) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 8781695136252470034526) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 13423345728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560226109437932765320) (lf 6493947545257412608012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590572) (lf 8117459189826991996954) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95668115988618) (lf 3391859) (lf 95668115988618) (lf 95668115988618)) (node (lf 1450033) (lf 8412553052910864777244) (lf 1450033) (lf 1450033)) (node (lf 122060220809414) (lf 9445777877827245113356) (lf 122060220809414) (lf 122060220809414)) (node (lf 8389566549) (lf 9445723847825856102436) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 878304192388087836) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414197357364871227) (lf 9150593972437638709312) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 122610245099679) (lf 8560181040999756775438) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664395965) (lf 7674728336952530599984) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671595673) (lf 10469343260) (lf 10671595673) (lf 10671595673)) (node (lf 17114325151) (lf 122054918258696) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 9445615752638705991700) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 8191345268403510935620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465167) (lf 96766418878476) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 8781695098869074690074) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886352040) (lf 8486529180390187106332) (lf 12886352040) (lf 12886352040)) (node (lf 14967070931) (lf 6493947546356924235790) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710125199416) (lf 127555966140476) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237069845) (lf 878300894658461736) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064504349) (lf 9298194966416557129828) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 8707908115977032499214) (lf 15101321437) (lf 15101321437)) (node (lf 141304358756543) (lf 130853695766576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 95668115193886) (lf 1335331) (lf 1335331)) (node (lf 17248559293) (lf 8781496930589865377800) (lf 17248559293) (lf 17248559293)) (node (lf 1044962122311188646) (lf 8707854076080038838292) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211535) (lf 9445669823322025230406) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 9445723872015111913552) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 12080021548) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 954873085387358340) (lf 8781641045777941495816) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835899561) (lf 103364428267546) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 900812294920142876) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 8117450174931155845132) (lf 14295916691) (lf 14295916691)) (node (lf 7315529777) (lf 8191147092427720228900) (lf 7315529777) (lf 7315529777))) (node (node (lf 2080579607) (lf 12886040640) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 9298194933431208296488) (lf 1564857) (lf 1564857)) (node (lf 123709890978005) (lf 120955809267726) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 120960238452816) (lf 17114816747) (lf 17114816747))) (node (node (lf 12684861581) (lf 1144021520219095098) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021021) (lf 8559955857719852957704) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520133) (lf 96766955749396) (lf 59930162520133) (lf 59930162520133)) (node (lf 8658067577) (lf 120958896275516) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 130857453863016) (lf 2483134469)) (node (lf 3154452519) (lf 13423247412) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614661) (lf 8707502790911056789516) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943843) (lf 7305757414586021543962) (lf 16040943843) (lf 16040943843))) (node (node (lf 10470137994) (lf 3457383) (lf 10470137994) (lf 10470137994)) (node (lf 97318524477583) (lf 6862972507520915324956) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470204565) (lf 130851279847436) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007267) (lf 8191291207615796346916) (lf 2007267) (lf 2007267))) (node (node (lf 31337759285257) (lf 17046790270) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 9297996781644673400884) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 8560136005003482988558) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768189) (lf 140752253354076) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12819095707) (lf 1135032463510175844) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 8117306057544056471560) (lf 4228243487) (lf 4228243487)) (node (lf 134705812644037) (lf 8707655917696434176020) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304224751841) (lf 9445624786226239815748) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8781713156148537688168) (lf 1105927)) (node (lf 26940786647049) (lf 138551351017536) (lf 26940786647049) (lf 26940786647049)) (node (lf 745551) (lf 7674539165976971395084) (lf 745551) (lf 745551)) (node (lf 16913375466) (lf 120956614574106) (lf 16913375466) (lf 16913375466))) (node (node (lf 10134659219) (lf 3375481) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 9298023790048298139676) (lf 3288719401) (lf 3288719401)) (node (lf 999917328870719638) (lf 6051198666989325418510) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980582645) (lf 107763951239216) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 954848892238331932) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610971) (lf 9372062987713613070400) (lf 138001528610971) (lf 138001528610971)) (node (lf 1144037465621479582) (lf 9445669792535699652622) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445872513900345000124) (lf 8560172052492199690288) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100797081) (lf 105563585773596) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664705601592) (lf 140746616209416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13208364209916567371814) (lf 8117504222524730900500) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3383707) (lf 8560289157077627813956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3178833) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222821) (lf 138553498501216) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 1146892) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630382) (lf 96768029491236) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716799950966136868) (lf 9372062967922403770396) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846119067) (lf 8559982882616152113166) (lf 16846119067) (lf 16846119067)) (node (lf 141303956283625) (lf 1605700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537050976269) (lf 107214463729708) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 8707493781512778776584) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474257) (lf 84672327663636) (lf 141302345474257) (lf 141302345474257)) (node (lf 1153061709118554334) (lf 8707854091473201627184) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 11208532131) (lf 123155906297886) (lf 11208532131) (lf 11208532131)) (node (lf 17248559281) (lf 8191237149027105013768) (lf 17248559281) (lf 17248559281)) (node (lf 7047274597) (lf 8707863083279293595668) (lf 7047274597) (lf 7047274597)) (node (lf 3358995) (lf 129755660517446) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 286725) (lf 3375385) (lf 9445723866517553774662) (lf 286725)) (node (lf 24741763391523) (lf 95668786282536) (lf 24741763391523) (lf 24741763391523)) (node (lf 1630403) (lf 8117504215927661133832) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 8781713109969049321492) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1188972293469052934) (lf 3391829) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128104447385737) (lf 136354877866086) (lf 128104447385737) (lf 128104447385737)) (node (lf 15034097864) (lf 7231916387398939181068) (lf 15034097864) (lf 15034097864)) (node (lf 8657952873) (lf 1343524) (lf 8657952873) (lf 8657952873))) (node (node (lf 117108525703317) (lf 10604339230) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 9297996775047603634216) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555816989) (lf 7231862345302922264590) (lf 53332555816989) (lf 53332555816989)) (node (lf 140754200461496) (lf 130855037943876) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537361557) (lf 136352529055788) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311917) (lf 78074452492296) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 84672327663636) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 8707908134668730171440) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3375401) (lf 9445777915210640457808) (lf 1597579)) (node (lf 125906229469349) (lf 15301640236) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504854511682) (lf 9445777875628221857800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129196200) (lf 127553684439066) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 221195) (lf 3342687) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 783712100156801052) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 8560181039900245147660) (lf 1744981) (lf 1744981)) (node (lf 13577380159482921549872) (lf 8560136017098110894116) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 10671562903) (lf 14362894422) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 1135006070465789996) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 140747018862606) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 140751448047696) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8117414155484147122316) (lf 1144019867797536832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044787683484) (lf 84671522357256) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 64328208785445) (lf 1212436) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889394241) (lf 140750105870396) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 8560289170271767347292) (lf 9463472261)) (node (lf 11342766215) (lf 116560715481146) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 7231790286609372577804) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 7674728324857902694426) (lf 8389501035) (lf 8389501035))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653250196) (lf 8781641047976964751372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 137455329886418) (lf 122056797306916) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 10268893321) (lf 878288799225069596) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 9298167918430513791028) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 8191237152325639897102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719069) (lf 130857453863016) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966579343) (lf 1144050654123114616) (lf 14966579343) (lf 14966579343)) (node (lf 12953575583) (lf 96766150443016) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 8560136008302017871892) (lf 130307497435301) (lf 130307497435301)) (node (lf 1157564759124410560) (lf 9445669822222513602628) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128457) (lf 15436677222) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925339) (lf 9445426597056309575692) (lf 1925339) (lf 1925339)) (node (lf 7449960495) (lf 140747824168986) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 4362477609) (lf 9298113862040845713436) (lf 4362477609) (lf 4362477609)) (node (lf 6241869851) (lf 8117234003248553295886) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 127555160834096) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043492070650799079562) (lf 1116999920441557020) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 137451705688218) (lf 1135030264822464608) (lf 137451705688218) (lf 137451705688218)) (node (lf 70925010329693) (lf 130851414065166) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 8117504237917893689392) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15101075609) (lf 125354795368476) (lf 15101075609) (lf 15101075609)) (node (lf 12953575613) (lf 8560081958509419560968) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777095) (lf 122055723565076) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 9445777908613570691140) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 9445777909713082318918) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221260487139394) (lf 120955406614536) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8121032745) (lf 6493992588950267789338) (lf 8121032745) (lf 8121032745))) (node (node (lf 92919001325701) (lf 3424599) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160329) (lf 900805697581842456) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034097864) (lf 8560081960708442816524) (lf 15034097864) (lf 15034097864)) (node (lf 8657952817) (lf 129753378816036) (lf 8657952817) (lf 8657952817))) (node (node (lf 6641530511650192507012) (lf 1138732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675520925844) (lf 1035937876733116456) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 53332555767837) (lf 9445471634152094990350) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 120959567364166) (lf 8523849851) (lf 8523849851))) (node (node (lf 86322065875085) (lf 1026927929504596020) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 9445372551661757775880) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772459235) (lf 9445426601454356086804) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841345) (lf 8117450201319434911804) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 130856648556636) (lf 7158066364012550996100)) (node (lf 1026919682362613922) (lf 102266258800686) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127008023060679) (lf 6493893502061884063756) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 96767358402586) (lf 7315742819) (lf 7315742819))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 109961632120860) (lf 59927477723149) (lf 59927477723149)) (node (lf 12544308438262509879316) (lf 8117504218126684389388) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958563) (lf 8117450188125295378468) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 1135012667535654956) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 8191147080333092323342) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889361469) (lf 1933420) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52228882915343) (lf 138551888470140) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671898681500) (lf 8559982879317617229832) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 128108474425509) (lf 130851816718356) (lf 128108474425509) (lf 128108474425509)) (node (lf 8657838145) (lf 8707863105269526151228) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 8781713149551467921500) (lf 10000375941)) (node (lf 11745419399) (lf 136351925076026) (lf 11745419399) (lf 11745419399)) (node (lf 128107132035209) (lf 8117234002149041668108) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693613) (lf 8707745992987516633114) (lf 7315693613) (lf 7315693613))) (node (node (lf 783713206178758790) (lf 3441009) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 900822190524940316) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976631495) (lf 9445732841830971326476) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 140748495257636) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393353) (lf 107212853051420) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 8486529196882861523002) (lf 16711622825) (lf 16711622825)) (node (lf 123710025162911) (lf 9445615749340171108366) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224522429) (lf 103365904662576) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218076303) (lf 123155503644696) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 114358336749576) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 8560172037099036901396) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162371) (lf 129755526299716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678565896) (lf 123159530176596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465223) (lf 8117306059743079727116) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 9445723842328297963546) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879694504) (lf 9150593952646429409308) (lf 11879694504) (lf 11879694504)) (node (lf 14832853203) (lf 8781316789903305113614) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 108864268189756) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 9298276029010826690656) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585337444088905808) (lf 8781641049076476379150) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304358985967) (lf 122057602613296) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123158188507292) (lf 139648446742556) (lf 123158188507292) (lf 123158188507292)) (node (lf 106115557171377) (lf 8117414143935113560072) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 140747421515796) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293453) (lf 114362497499206) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 130855843250256) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 138549740404776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377215173) (lf 130851011411976) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 8117306067439661121562) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 756688309476966532) (lf 3178845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 9371657643955939688476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6107619411) (lf 8117414146134136815628) (lf 6107619411) (lf 6107619411)) (node (lf 7315726385) (lf 7305703376888051138596) (lf 7315726385) (lf 7315726385))) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466983) (lf 8486529186987256873000) (lf 466983) (lf 466983)) (node (lf 12839366271999406669852) (lf 108861181181966) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 130855172161606) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312397) (lf 1144021519816441908) (lf 10537312397) (lf 10537312397)) (node (lf 139101174472891) (lf 7674512142180183867400) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772442787) (lf 90169885884436) (lf 15772442787) (lf 15772442787)) (node (lf 8658083937) (lf 8117459208518689669180) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 130856782774366) (lf 2483101701)) (node (lf 1026919682362613892) (lf 138550143057966) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035937878814244998) (lf 78074720927756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 8707655920994969059354) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 3359079) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 1116978477548273692) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206597) (lf 122055186694156) (lf 134705007206597) (lf 134705007206597)) (node (lf 811091) (lf 8560181053094384680996) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 16644595832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 136352864600108) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 7231970431693979353102) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 127558113624156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960982613777399830) (lf 1144037459983581280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 6936714436824497684488) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 8117360107336654782484) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358969569) (lf 8117459212916736180292) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 9445777922907221852254) (lf 13221666949)) (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (node (lf 1044945627757707400) (lf 6936669403027247153164) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639781) (lf 8191246166121964421146) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 783713206178758790) (lf 3473779) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365801) (lf 9150422815860589019164) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060220809366) (lf 9445795892225754628108) (lf 122060220809366) (lf 122060220809366)) (node (lf 8389566517) (lf 8781695104366632828964) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 864776899690758172) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091610) (lf 9298167925027583557696) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699579551) (lf 9445624756539425865742) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104127525053) (lf 107763951239216) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953313437) (lf 95667980976156) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 127552476479496) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 108861583835156) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 8560280149878373056580) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 123159664394326) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 103363488743436) (lf 6375989319) (lf 6375989319)) (node (lf 139654017663206) (lf 9445777885523826507802) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9298185919634883772444) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 6936669404126758780942) (lf 16846151899) (lf 16846151899)) (node (lf 1693423836756607032) (lf 129754989428796) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 33537051025421) (lf 1026927928699289640) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 9371981942711529554020) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490641) (lf 8781695092272004923406) (lf 141302345490641) (lf 141302345490641)) (node (lf 140204578824415) (lf 140749300564016) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 2617548835) (lf 13423067166) (lf 2617548835) (lf 2617548835)) (node (lf 12953526449) (lf 7674728314962298044424) (lf 12953526449) (lf 12953526449)) (node (lf 1071984270166769830) (lf 8781641052375011262484) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3244303) (lf 120959567364166) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3457315) (lf 8560289163674697580624) (lf 1335431)) (node (lf 99517145063587) (lf 12482723884) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 9445723832432693313544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 107762474844186) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812294652502150) (lf 3342685) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055082509) (lf 8264898035527627112476) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 8560172032700990390284) (lf 14698602707) (lf 14698602707)) (node (lf 8657903697) (lf 8707655926492527198244) (lf 8657903697) (lf 8657903697))) (node (node (lf 5838675991) (lf 13087801408) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 9371981909726180720680) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 122055320911886) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 122059750096976) (lf 17114816731) (lf 17114816731))) (node (node (lf 14832345229) (lf 1008911878976176192) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138589) (lf 8707529810309797806088) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971973) (lf 103364025614356) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590881) (lf 122058407919676) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 140753058660456) (lf 4630618117)) (node (lf 6912548903) (lf 138550545711156) (lf 6912548903) (lf 6912548903)) (node (lf 128106595147973) (lf 9445372553860781031436) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 103364428267546) (lf 16846282987) (lf 16846282987))) (node (node (lf 85771370446980) (lf 3506535) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403519221927) (lf 900815593455075356) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 140746884644876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007251) (lf 8560226089090658467876) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667218452) (lf 17047249022) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639513) (lf 8265006135112823734324) (lf 8120639513) (lf 8120639513)) (node (lf 53332690001951) (lf 8781496933888400261134) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 127558247841886) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14966579355) (lf 1117019164512288870) (lf 14966579355) (lf 14966579355)) (node (lf 8523341871) (lf 8191093033839028895752) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 8781442893991406600212) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224751809) (lf 114362363281476) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 9445795942803289505896) (lf 1006706695)) (node (lf 57727649128485) (lf 139650862661696) (lf 57727649128485) (lf 57727649128485)) (node (lf 876635) (lf 84671790792716) (lf 876635) (lf 876635)) (node (lf 138554371817700) (lf 122056126218266) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403094675) (lf 3408249) (lf 10403094675) (lf 10403094675)) (node (lf 4362477615) (lf 954873082634993692) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 81373390077966) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 108863462883376) (lf 16712114405) (lf 16712114405))) (node (node (lf 102814874558611) (lf 954870333855924252) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466222637210) (lf 1008922878186094676) (lf 104466222637210) (lf 104466222637210)) (node (lf 1144037465621446814) (lf 120955809267726) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445872513899808129212) (lf 8781532981377116962864) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15101075615) (lf 13423050780) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664705601584) (lf 7231916385199915925512) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13208364209916567142438) (lf 8191291198819703324692) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3178761) (lf 8707863109667572662340) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 139653010145376) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989263) (lf 120955675049996) (lf 6375989263) (lf 6375989263)) (node (lf 7449976937) (lf 103365099356196) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840616371454885892) (lf 10201686040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716799950966136852) (lf 9372080982320913285148) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029675162) (lf 8707556835206096961550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 120959433146436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237020685) (lf 107214866432044) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977645) (lf 9445363544462503018504) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101305041) (lf 6493947549655459119124) (lf 15101305041) (lf 15101305041)) (node (lf 1153061709118554302) (lf 8781641067768174051376) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 15235063971) (lf 136350046027806) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 8560172030501967134728) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 9445732846229017837588) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391763) (lf 130855172161606) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 155655) (lf 3408153) (lf 8560289158177139441734) (lf 155655)) (node (lf 55528088969251) (lf 102265856147496) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 8191291192222633558024) (lf 1728707) (lf 1728707)) (node (lf 8121032805) (lf 9445795896623801139220) (lf 8121032805) (lf 8121032805))) (node (node (lf 1188972293469052932) (lf 3473749) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101716705222793) (lf 138555109113976) (lf 101716705222793) (lf 101716705222793)) (node (lf 15034097864) (lf 96766418878476) (lf 15034097864) (lf 15034097864)) (node (lf 7449944145) (lf 120957285662756) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 13087522846) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 954873083440300072) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398294557) (lf 90169483231246) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905574121656) (lf 140750642741316) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10537361549) (lf 138551552344108) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311901) (lf 8117206978352254140424) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778806307) (lf 8117261028144852451348) (lf 6778806307) (lf 6778806307)) (node (lf 70927023841401) (lf 8781695110963702595632) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335443) (lf 3408169) (lf 122060555403356) (lf 1335443)) (node (lf 125905424130181) (lf 16643981356) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512300269574) (lf 8781713103371979554824) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020815994978472) (lf 129752707727386) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1155211) (lf 3375457) (lf 1155211) (lf 1155211)) (node (lf 33538124849165) (lf 810733698323677212) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 8781541968785162420236) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380159482652917808) (lf 8707709969688055742500) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10268893319) (lf 15033524320) (lf 10268893319) (lf 10268893319)) (node (lf 104465954029718) (lf 864793387331960876) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218653) (lf 7231916388498450808846) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 1802332) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 125357748936804) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730676) (lf 6493947543058389352456) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 107598678076773038304280612) (lf 122055723565076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8658034785) (lf 8560280145480326545468) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 8707908158857985982556) (lf 10000343173)) (node (lf 15503532199) (lf 123157785346106) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 7305577262904345001996) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 107762474844186) (lf 7315742765) (lf 7315742765))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 900818891990007836) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 9445723834631716569100) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 10268876937) (lf 756690508633669660) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 8412670162993851039802) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195735) (lf 8560172033800502018062) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719037) (lf 140753058660456) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14966841503) (lf 1144052853146370172) (lf 14966841503) (lf 14966841503)) (node (lf 17114341567) (lf 103363220307976) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 8781496937186935144468) (lf 134705543946405) (lf 134705543946405)) (node (lf 1157564759124213952) (lf 120959433146436) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (node (lf 89464347826477860678582308) (lf 16644636792) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794187) (lf 6493992581253686394892) (lf 1794187) (lf 1794187)) (node (lf 8523735143) (lf 8191345245313766752282) (lf 8523735143) (lf 8523735143))) (node (node (lf 945840594210685075) (lf 3539321) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 106114751783081) (lf 8265105201110486532124) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255168603) (lf 8191020979543525720078) (lf 8255168603) (lf 8255168603)) (node (lf 16980549813) (lf 129754184122416) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539944263818) (lf 1135014318951071772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 1035953272043389028) (lf 1548349) (lf 1548349)) (node (lf 70925010329681) (lf 140747018862606) (lf 70925010329681) (lf 70925010329681)) (node (lf 14093889002893577404478) (lf 8191291214212866113584) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 105563720745112) (lf 126454307012636) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575601) (lf 8707655911099364409352) (lf 12953575601) (lf 12953575601)) (node (lf 131407277777063) (lf 127553281785876) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 8781713136357328388164) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 120960238452816) (lf 1106053)) (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459212463387459588) (lf 122054918258696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196222757368004648) (lf 6936714446720102334490) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 110511187370117) (lf 3473751) (lf 110511187370117) (lf 110511187370117)) (node (lf 6789194545579406164104) (lf 900818891721572376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839167571) (lf 8707655913298387664908) (lf 5839167571) (lf 5839167571)) (node (lf 7449747505) (lf 130852890460196) (lf 7449747505) (lf 7449747505))) (node (node (lf 7822122132367603810436) (lf 1597484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476296204436) (lf 1117002670025932840) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725987057693) (lf 96766553096206) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 122059079008326) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 1116999922052169780) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570745373) (lf 81372987424776) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789603) (lf 90169885884436) (lf 15369789603) (lf 15369789603)) (node (lf 8658083961) (lf 8560172059089269456956) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1089541) (lf 3457327) (lf 140752253354076) (lf 1089541)) (node (lf 1026913085091496068) (lf 13423198254) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007083520135) (lf 6936615359831718608908) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960547) (lf 8117360110635189665818) (lf 7449960547) (lf 7449960547))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 954848888547016732) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 8560226075896518934540) (lf 121510330785989) (lf 121510330785989)) (node (lf 958547) (lf 8191237164420267802660) (lf 958547) (lf 958547))) (node (node (lf 10671546503) (lf 15436177510) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 116561655005228) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232520860) (lf 8560081961807954444302) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68726792364093) (lf 1949806) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52231030431771) (lf 1117015862219309152) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564735) (lf 8781343808202534502408) (lf 1564735) (lf 1564735)) (node (lf 130307497681093) (lf 140747421515796) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002361) (lf 8707908141265799938108) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 9445804943405474496604) (lf 11074117765)) (node (lf 15503581351) (lf 138550948364346) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 8559955859918876213260) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8389500973) (lf 9445615755937240875034) (lf 8389500973) (lf 8389500973))) (node (node (lf 86871016292486) (lf 3457393) (lf 86871016292486) (lf 86871016292486)) (node (lf 8781505959783715618958) (lf 7822257242551085383708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 8707908114877520871436) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 8707854084876131860516) (lf 8121131061) (lf 8121131061))) (node (node (lf 828746454143238280) (lf 878297595318222876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 9298194943326812946490) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 8117459183229922230286) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 8707709976285125509168) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218043535) (lf 86871887822876) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 1114120) (lf 12819226783) (lf 12819226783)) (node (lf 9003056068993060733092) (lf 8707745989688981749780) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195139) (lf 130855037943876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (node (lf 6376005711) (lf 8707601870102859120652) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 8781650062872800903194) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (node (lf 12886352046) (lf 9298167905236374257692) (lf 12886352046) (lf 12886352046)) (node (lf 16846135515) (lf 6051225688587089690638) (lf 16846135515) (lf 16846135515)) (node (lf 2039929) (lf 1540156) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 954870333990141982) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 9372063005305799114848) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025212113) (lf 8560289127390813863950) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358887647) (lf 127555160834096) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123158188507288) (lf 92369580261406) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953559225) (lf 8560136001704948105224) (lf 12953559225) (lf 12953559225)) (node (lf 1071984270166999238) (lf 8191345242015231868948) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3326221) (lf 8191291226307494019142) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 140751448047696) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 139649252048936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111478853765) (lf 140746616209416) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 8781388854094412939290) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900803497552822404) (lf 3195229) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8560118009301034123400) (lf 756690502258327580) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430150867) (lf 8560136003903971360780) (lf 14430150867) (lf 14430150867)) (node (lf 8657936465) (lf 96768029491236) (lf 8657936465) (lf 8657936465))) (node (node (lf 7822230220957885309060) (lf 12483387450) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516135) (lf 9150611973642008690728) (lf 516135) (lf 516135)) (node (lf 12839492374438441861148) (lf 114358739402766) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 140750776959046) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684861589) (lf 954865384912748602) (lf 12684861589) (lf 12684861589)) (node (lf 103916399665309) (lf 81372987424776) (lf 103916399665309) (lf 103916399665309)) (node (lf 8634112179769926238370) (lf 8117306064141126238228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658083905) (lf 8191246184813662093372) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 140752387571806) (lf 4630585349)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 8117206980551277395980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726115) (lf 8781442897289941483546) (lf 15906726115) (lf 15906726115))) (node (node (lf 85771370446980) (lf 3408231) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026049777679) (lf 1134992876326191132) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 127552744914956) (lf 121510330671253) (lf 121510330671253)) (node (lf 1666398940121808978) (lf 114360215797796) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1253401) (lf 16912572540) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 1135030259721961516) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034775) (lf 103363622961166) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224768237) (lf 129757136912476) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10671579287) (lf 1035953271707844708) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 7674584199774221926408) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132933) (lf 8191147083631627206676) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358969537) (lf 8191246189211708604484) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 8781713150650979549278) (lf 13221798021)) (node (lf 22542605918217) (lf 125357211287616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 7231817308207136849932) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 138554371817700) (lf 8117504225823265783834) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1812111379) (lf 3342709) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 9297996768450533867548) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211594469526) (lf 9445804899425009385484) (lf 118211594469526) (lf 118211594469526)) (node (lf 7852564565) (lf 9445804912619148918820) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590831888008332066826) (lf 109961632899100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 9371954901322555981888) (lf 105016045559963) (lf 105016045559963)) (node (lf 1144037465621479638) (lf 114358739402766) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131228) (lf 8117450194722365145136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100797085) (lf 98966515908636) (lf 15100797085) (lf 15100797085)) (node (lf 11806208975238779568176) (lf 129751499767816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 61029942616135) (lf 9445624759837960749076) (lf 61029942616135) (lf 61029942616135)) (node (lf 3514795) (lf 8781641078763290329156) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289447) (lf 139652339056726) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 107761535320076) (lf 7449731143) (lf 7449731143)) (node (lf 131407344877742) (lf 8781713113267584204826) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 9150620974244193681436) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070875) (lf 84671925010446) (lf 14967070875) (lf 14967070875)) (node (lf 1693419988130267192) (lf 130854501072956) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 51129237069837) (lf 1116999921246863400) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 6936606350433440595976) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321425) (lf 9445777878926756741134) (lf 15101321425) (lf 15101321425)) (node (lf 140204578824383) (lf 8191345257408394657840) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6644080675) (lf 116558836432926) (lf 6644080675) (lf 6644080675)) (node (lf 141300197695665) (lf 107761266884616) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071983720075411622) (lf 9445723839029763080212) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3260687) (lf 122059079008326) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 8781650092559614853200) (lf 1597575)) (node (lf 125905424130211) (lf 12885426220) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670170696942895236) (lf 8560289124092278980616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835670185) (lf 114359544709146) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812294652502148) (lf 3162463) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926672416805) (lf 8486258964412544385052) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134419) (lf 9445615748240659480588) (lf 14430134419) (lf 14430134419)) (node (lf 8657903665) (lf 7305757420083579682852) (lf 8657903665) (lf 8657903665))) (node (node (lf 2080563219) (lf 1638539) (lf 2080563219) (lf 2080563219)) (node (lf 1515671) (lf 837768490630152236) (lf 1515671) (lf 1515671)) (node (lf 139103053766869) (lf 127552879132686) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816699) (lf 127557308317776) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832607389) (lf 1116998270033264704) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472885) (lf 8781316786604770230280) (lf 139101174472885) (lf 139101174472885)) (node (lf 57731139018789) (lf 107762072190996) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889590849) (lf 127555966140476) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 130857722298476) (lf 2483200005)) (node (lf 6912598055) (lf 139650057355316) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 5682263784414951669772) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126030764565946594) (lf 8117414153830718210074) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 8412499009715336232988) (lf 105015240155279) (lf 105015240155279)) (node (lf 990909030104334484) (lf 8191345237617185357836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056419) (lf 8707800041680603316260) (lf 2056419) (lf 2056419))) (node (node (lf 10330428896601853558792) (lf 878287699444989976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701855) (lf 7674728318260832927758) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 129757271130206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546511) (lf 1135033563021803622) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 8560027915313891016712) (lf 8523341855) (lf 8523341855)) (node (lf 128108474179749) (lf 7231970434992514236436) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304224555201) (lf 8117504248913009967172) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3195205) (lf 9445804950002544263272) (lf 1543577607)) (node (lf 31338833158153) (lf 14228717652) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328519692063621130) (lf 8117261023746805940236) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16913375460) (lf 127553684439066) (lf 16913375460) (lf 16913375460))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 1035937875927810076) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376104027) (lf 6493920524759159963662) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 1441840) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073885339) (lf 963877533110681628) (lf 120409073885339) (lf 120409073885339)) (node (lf 137451705696443) (lf 1117009269243183188) (lf 137451705696443) (lf 137451705696443)) (node (lf 1144036915530088606) (lf 122055320911886) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9335178535360133824700) (lf 108863462883376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12953297049) (lf 116558702215196) (lf 12953297049) (lf 12953297049)) (node (lf 11806492703664705568816) (lf 96766150443016) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13208364209366475784230) (lf 8560226080294565445652) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3211529) (lf 9445732872617296904260) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104984289445) (lf 126459138850916) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731087) (lf 122055186694156) (lf 7449731087) (lf 7449731087)) (node (lf 8657952877) (lf 107763145932836) (lf 8657952877) (lf 8657952877))) (node (node (lf 99516071190675) (lf 13087473688) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 7822176178857304195102) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 90169483231246) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 122058944790596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 123154631229484) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221977629) (lf 5460875831733246869512) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821469) (lf 6936669407425293664276) (lf 17248821469) (lf 17248821469)) (node (lf 1153061709118423230) (lf 8560289146082511536176) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 15235080355) (lf 138549069316126) (lf 15235080355) (lf 15235080355)) (node (lf 565315) (lf 9445615746041636225032) (lf 565315) (lf 565315)) (node (lf 57731273498665) (lf 8707908119275567382548) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195157) (lf 140750776959046) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p31445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f423ffc89710f9021e47587fe810b021c0008084a3cf100c29584b5095e4792400c8d9100122a646f88a8901f203c474885c911b2384446519589d646528f2c46b23c718f431d86c4a3c307148d640d38152034a88cd1ab064e1bfc3e54ff1801e00741174fefa0123fc423d8feea01311c42379008910b446444251df833214b28eec57d090d476e014846aa3b304dc08751ad8af246b28ebc7790ab54756024814d0502027a8e9c76f0cf147461e591cf8e320d7a8e6c4090d89052e0a58326a397160424551c9828e025a8e3c149064d471603490d2a3871c841af51c18aea122a3f7c8510fdd46fe3b68678a37b2024416489791d6225a421c843063146ee275855aa37302ac06e8760a36f02a403480cea36b00c405851b3815e1f943f388e911d6203c3ef8157000e02028d8c19f03e11bf637e86c4a35f00c404051ad8ede156a39dc73b0e8e1b128d5c3eb07f20c9a8d4c5e5087a10d28d3c5691fa146960e28558a2df00f48b740bd8042004c05e51a3a10210d28d0c055096e106a8cfc1bf03860c9a8cec23d20c5231e45188c6883f015c20f519b88ca15624e3c12d09a920fe1e6883e9383040c4d2c343061926864e089c713421e1c4d249c78f261e7c4e3519980fe1fc63f888e90fb9465e18f831b03a144ee89d8932a32b15cc297487990f2117a8c9c85f10f9464601e918f8162463624187ef10a2220a8c5c3c707f9462605887e901021f8646c87e0a30f24cc3ce8926a27b0b24127867491ef44f447b5185869e42928c1c50b1ed546060a98354a2ff214c8bec8f911ed45ee1a68702a2f313a40d68156a2ef45b405851758fe6217e475885ea2e742243f2516fa2de02ba8b8c61f21b945be207916d8fde2144433516b802200840f8839f021945a643688d90fe9459e44f88e910f5216642c885b11e920e64708838909323e44245165879e0b228b1c225074945860bb8d80a2bf0e6487e49118dce045216bc2d71221457648d89330f2624ea8adc2470be545661128658a2a30f0c8a851578dc60d1c1cf8225061545562d486c4a2a70d34888515184860b9c164514f8c361c0a8a6c243059144a61989128a297090c16849b58d821d6a4cfc3d10ced22264cf87a90f4e2672262c9b509891bde36690850dee44f4444509b84ce0c6484d8824a2931b9c187512f8b7a08c24dad12f1369451e0c08dc4a27305fc62f483d879a44e23ecc7d910794516389877aa28723c44425141873e0cfc89fc6e7061944f647c88daa27724dc3cf891aa27302ac89bc71f06c926d64d287ab136944d642b88df91c2237a899c6e30eb544c63eb88e4a25f1e443c9899ca21702ac885512d8dee20a641488d111c544ae19f830ca2531bdc17d9127906e237245dc3d3117544966bf81771b85448e373875aa2431f6442c511f82de32fa88ec58b0b9120264708808a2170f041ae48bb815602a4098910a911f223c46888baa2371b841a28702a23323c44035117a206201288ac58b0be520de4788836907f1c7c3bf47db8fb620fc18c48b591f222d2889c13d0632426c40251118db61c0a467c8d1119d443e375830ea21b0f443c089af857a0c9a4cfc99f0f5a26ba405c135064d1f5e3eb880aa21715540e851098e3e1b124e2ce7b1dce0aac63949c1938227143c6899ea20f0ab476c5105916a23e4412510391f22222166c7130ef90b2e1658321059944060fd82529007232440150ff892e130a3b0c4f102c91d763b086b90eb943f638c8362a1f704a487cc49709a943de36e90d8a1eb1b943af50f38496164c2f845d38d721b0426045cd8b9a1aec2e950f186360c8414a50ef833212dc29650ed8f7243ae1e3877ea1d30d2c14b4195832a439e053804d016d23061fb83e9064d1f4e3e988c08173029c02780b8918b2314430c8d910c143961a3829721c70c841fe41a1809a068405b50e186921c2221ac4050869437e0538051017143761a68708898b27144d78799133d12fe25f86bd0989436e35c86c1097920be468882e8533091c2fa429385260c7414c50d9869a1c1a86bc34f0e1143561a78706a1a702a406850d1849e433e2c585f0a19b1b7438050cb89aa1b043bf50c98152033c0688099012e04c41e7834b2101431e05380b8a18b0ffc2ce803708211f4605887e90fa2218420850c38fd64306464889aa17f0ffc2d18410a17b0ffc2d18043082142ee37186c4a17300d41308080a16f18d423550b586160d0c08748239146208a859c4f30d8942c631a8658a15f0ad485150ad89ee11aa843c03b210e02c605080b0a157010c854c25b214f018c04050a58db61c12851c0a30189428600e8015213f0a2c04c509d89921adc44588f111a521a64748868906b0c6441a909b91f220fa84cc3c305a1425e15782eca12b09f404c509380ca0312848c2850131420e1e987132105423e3f2908d91d21fc2845c145064d4226474880e9023204447587f2a10f085c410c7e911b22082456c8af1159421624784c8a107153c3d8877ea103091c193507f879a1c7c1b0507d8dae1934835507b843e089c0165079869604a426b814f00de024c21a507787660f7a83ac67320e7093c2fb50718cd208fc15c4b198bf6182458c506f848e17c2836c2470c2e10b42f9506b8bf616142d3506982521352833c28904ee0c9a832c32b06d20f62831c5850bb5) (ReplayFast.packedGroup 6 0x419c1fa82f0a5af161411e85db0dae4b5645b88710b4d4b4e32b920d8e9e1cf480f920d0d894b460dc9266a59f014c1178027021d4b361e491cea50305bc94052cb853a42ac964d20f23694b1e0be84ab11a54b1642f87e1253b4a748da52c3835a030a960d08f21254afe4748094a57b1d0c36252bb8e92195a95cc43f0b8a4922945c63500de012c21f928b08360264219814d028a43ec8d18779058219e221bc06f080a012c21f928b2492106c04c81470b5e16dc13a85f1086d4ade255840ea56b1c9c32b52b380ae171421052b18f961f243898782a55f0f3438f8782a2ab16d48aa52ada54e104235bc5a710ee1ada955d19f019e034c03882bf064d4aa60678071064d49b623f926ca54f166432c52a584ca0204922840e902b13a443c881502ad45be024827d05da48bc17982bd22de422e0a6908aa547134409a52a18fde02ba94cc59f25314a7e2cf8410a53b00f4162929b841a104294cc4110bae21744348428918716e432c4437918610da94bc86b0fce02ba94ac6e50eb54a4e43487dca52316dc32c528f809e02da946c28501294a2e21f806f012d49ae8d6876f24d54a263b78556a50f035c0b98156a50b0c9c095c12b025e00b2941d08d01854a0606b8156a4ff06ec0b4835f239e1b0435c84c30a6107e62cd81f8a4fb1794218527b90ba13943fe45cb8dd2172a93cc465235949de9228410a4eb003c0675273a45a0252938c27f05e549be02880b6a4db0174857526b88ca19d2864c1fd219149a61fd81eea4cf0614927526585160bc2215c4c70855498e15f835ea4c307ec016525f89661b1292ec3fb05e1496e0be80390169496602a8420a0cb061483245c78b66171c362525789ee46b292ac4ab0825056627280d702b1494e2eb8428a4a3012413e8094a49f03740b2523787ce48da926c031015d47f60a391fca467015425b8420a3d30b0c86951c7887a46828dfc5e50ced45e602e80c2a2df48dc04a516b8282471a894c5e70c4143262d685e10b2d426e16180d2a0f30174851506581ba043a804c5e704a507e60fc83189fdf1c7c1e6835e91f30ad484948f1835a227c00380c291df009c08648eb8bca10d2474c275050e0c9a470c075019d236602e87e5211a428a46bc0312135235603490c891a702848b748d1832e45aa461c49720f11f4601e87d091670ffc8f448b18d9e44a2457c3ff2465228e31e91be913f02948bc440f87fe103a209c3ff082510361ff840c88230ffc208442b880210aa0acc0a502b110962008424885310042144157814a055a063c0a3018d030605180c08193028c06440c38146030a213c401084d216e1d89064815f028405740b3814202ca05ac0a1016921467f7846d2011213642d884c9067216c419480d90b62032421c8e110851f5642887d4902b214440a47f990a21fe2420c8eb10810036475800c903f23ac40f4891915e22420fcc8d103f121de46888b290eb23c446947cf91e21f3a439c8f111dd21c647888b0909723c442540d991f20362427c8a3109d21b646c886c8ffb23a43fe47cd91d21f32422c8e9113d1b6646b86d88d6f235435b4633918618ca22fc87508bd2106439845e903b21dc22f47fd90e2117a18cc84506311fee420831883f320740fc40d98ff603623e7c7fd01b100363e7800c8fab1f5400647cd8f9a0032925c187016d424e23c80a321254926025841c938f127c4e3514f869a453a20fc403083d1d86055876082cf02ac0b341638156058a0b4c0ab02d105ae055816a8873101421c4431880a10c206ac0a901a9059605581648947101c25140bb814e02ea21bc405086d10ce20284328b2f10242cb441988061062210c40308411076201841c819f02a406740b7814e02da921c4032485468620191a0a1ef186c87b41a1814e0682464c4a50a59228646488a0a48f17b4129524590be1f7a921c057096a171c210501f89de407a066c0a903721d840f6801b01c20f9c1fa80cd24830aec193523f8b5616ec362523d8806115c20e523b89d615cc8d25239858619da914c147245148de1fa922ca46b014c11740c580ca028c20087df0fe621ac03f808101860314213811d077608ec84d5233807a0aac2d187d0a463028c3ef87f300fe030c09b81a703d148b6035922ca45f0f9c16082f0a45b01b41935229a452043a84dd1af00fe0ce484d522b89d615cc2ac522980360252882d10504cd1f8e42887e2a44f0aac73e409f8516027604e800f013d48963718758a44715ec24542c580c646ba11ac283064d08b611a8015045903460548073058a0342910c49909f9407e27686c49fdf3fbc23a8477203d487e8398620a43b0a3419348478632216c423521b804e044a90cc6270c4a162c2fb52178df61f2a90ac4510c45484e02482850469106e201841aa3d702a427b81cd23d548461528c74a41f1f7c3f3c8eb0fcd4836203846aa417100c02b841c9137226c4648862a3d747ac0b24c61a41632fc0bc8c60a41705d40c08e66a4131c743bf52078afa122a8d9c031236548166ff84ab1fc1480e08981a4a40315dc24551ff80d247f60238094a3f71dc41638678a3f30f2c1b051f794ba29543c88a58a3eb15bc24548b991c222e28f9c5790ede1f1a8f8c4970d89234e46986b6a3df01340c680dd022947b600e822aa3d7006c067481b915e206a8f4c03d0b3a)) (q (ReplayFast.packedGroup 6 0x514601b807ea89f00f4058544d88e6428aa25c473233301748cc90a2a893067c3a6853291e34224846847d11e1511e2ce84109737097412d8b9aa88b16a480f532d807a4cb2a21c861082104b6096802ca88317ac21c543f8dda0c3a749c2ad05563a4a7a7d43f1e9e0a9c74e543f85420a74753543d853631baa1dc7450dd214caa1cc05d0181229e8be88a6a86f11cc06340c980ca11e4064536f8d9e4dba3ecc7d911e950d646f88cca86721244764b6b8c1a180c5b55177807a45dc2075431806a50be02e8080a85b05d4059542b80ee10d2a14c0530219509e06d810ca54b00dc9525425a11a424a990d321113f204444f538380a64e0c0874b0b961618243068b6896172c3c3038b0aa507017494187e4a847069c2ac415782ee13940ab542182fa4fdc861d0c30a29507e26f846f108150760328428a8374fe48da5419808a431aa0bc7650a8950561a58294a8270fc4177541183161d82a07c065084d5036916809891ab012c21f88d4a817422c95f415982b203f41ba8518a8131cbc28c528789ca4a1aa03c89b0a3150162218486a80705241fa81f0a803226c28a53ff828e011c1f383f107ea4c2c91680db257d4ff60dc80cea7f706e48db527fa4fe05929fcc03100ba41e406191af00fe0eec08d82d50476235a9fbc03902fa02ba9fac063084d4fce0bb93f1807a02ba9f7c24f0be143b6389854b21d94fb627b8166a7d700b41248326a7d31c5438b846aa7cf0ef43b353e58bfa418a9f1c00f003a08ca163c2c70386034a9f0c44500de23aa9efc7c90f8e1b6c86c47d187fe1f429eec07521a54f6e3868766a7b31b3409e91310de94f5e1d189c08a87459c2a153d58c6a196a882c7130efd21e605181ad09d221e406150bf8fd21f9c43090bf220a10429e9c4eb08d54e6602b9398a7a300ec15580b0a79f128c9bd53cd8d4a2334446c8b9111a4da62ed86b50991155e8cd855707a61df2882c0630fbe21ac03f808108520ce488244a980c6137c2544827a6d2493a2d3c267104e169a9e5c1c503dd03360c580cca793119432c53c7831613c42964871a0d6209e4388826a78b119429653c38de644d41ec53c18976497a9dfc7fb09054ef60ce80baa77713c40b453b9a5061f729dbc185037a493a9dac5b724654c1e27b9306a76716dc85853b1838a033a9d7c1c503d94eb63a4857f0a5e4eae2328656a7531b0c31f53a78c7218dc25a93a5895e1b129d1c3fb05e54e86941887a910711cc241887b211a45e23fdc7e311051f3e00687cf0ff54e7e3b7855ca7134e24214539588da4e529cec7490a554e6e2e2822ca733171491e5393a39e05aa987c46d00624c3c9c9539790da21fa9c9c0630fbe21ac9c9539580c602bc3f287e910d21f849c9c4290c060b129c8c4e51081205606b8814a71f071484d538da1360b0c8cf938b87ea09ec17453898bfe429a9c3c58b08694e1631a867890f31fe443c5175a2ea10429c1c0db064d085e208886510ce208c3f18217001202021b0c71906c14e0612a82eca6ff1f8c04041cf839e033a9bec85f08214dee9868658a6f3162c362537789ea13cc9b2481d918e20729bac0430b46104a8ecc06508f2030a84ec037081e427403f44a989c6138401b842700fe0474254509d894a4762254c40f0822109c21484a90b0a4272992c44b26494dce3b78674a6e305a48e8816491ab01bc21a88d5086542be23f90aea6df0cc4379536d8a5e14b437287150d894dae38f83cd0ef94da61e58168a56f010495b536789f613e49b2c5af0b821b129b1d0c108bd4d860d380c6902721b4409535f8496164c100535d8262136290ec27924394906067924121a54d6e98980b4a6b312c4986535780d249429aac4c7084949061e79240a6a7064406e8168a38711ac8e18168a6a31f7c3f3924ca69f1334251534d844200b29a5c4e902ad4d260388073064d4d1e02b84fb09f2171c210525388ee494a443c877110d441611e91052339450e24784c9095a450c4455345803a08c29a1c405216d4d0603c8326a67f0f2c1af533d8186423c057533b8e9e12e429853398c6a42b605590aca66f171485853358b8a48ca999c261214d4cc602e807ea65f00f42ce932da62602ba995d16d24a94ca605788030fd520064008812a64f0a7405852ef8dc24bba992c5b724914c469889092a51b01249465323816228ec1058a0aa64311f40d680c6a5170434376810ea3f31c648fc4437a51610da98fc1c5236d4c76068919f236d4c6e2bf852ea6330d041855317807a0a7498ac59f01624c4e8b68410a6231fcc987c7e701614c3631c86370d894c2e086810f0dda0c2a984c6eb06214c1e0de8164a60b035c0b7889ea60708ac11785c306194c0621482af0baa19da97fc04b0b8a09f4210822d045e1bb400e8095028e053418652fd8042043a97dd01f0d8a18e423552e7815218d42dc92e6a5f3100c23552f78be24bd636184d4a53311dc94c51bf8c6a46fa961c47d25854bc697886c4a5e707f4978c5e30b2d4bbe1a28704a5db009c11752eb8b8a482a974c29d04b64b2696482c4a46b48d41864117885245a48494111822e004c08852e7a1924b4a972c29d04b64b8e8da920f235d421e0049086a5c300c4130929f248a46ba96fc5af0b82105480f853125bb195423552db89f21b1296cd09b058603440e181bf233e) (ReplayFast.packedGroup 6 0x13dc0c48164a843137ca10555b8c6a19da8e4c047239155660a39250a12b012484a5557a2da496aaaac34f0e09554e025844b213d554632187fca643035c15a9320aa9f0abc83c523180ba48c2aa6c3bb0476552e08d88d6aa9303fc016451d8a3a11aaaa3d06705e5551623785630905550e8e7835f0c72196aaa0c2a51165473620391cca18b09949bf90c4951f03dc547553f8a2e18a495a553d88b6120aa9dc43b091154e636f8700aa6f212c3ee51e5880612bc28d91e4aa6b111c9055381855e4e02905c5bf241554ce20084df08ea1ff2931c4fb01a6498ca9155318cee19ec1e9863d0a9e1dfa91ec05524794ede27b93b6aa5f111c2db841caa5b137c28c547f8a2a11bc860947eaa57012c21f841aaa532174433908d0fc6428c16d8080aa4f11f4061537fa6fe219aa92c4490911542e03491e8a24f542c893936eaa4703740b15521830a05040db94dca4c3101403c92608e6b1c3c39a551f8a7a5252a8ec6ed02122692a8dc23f0cd2418aa8cc46703b2156aa8bc6cb0c16545619d86f2aa27237c19e9460a27b11a4054913d059545fe8bf876aaa23047409e53c391e6237c37a46cf8666183436787a92785543e1558f2caa1b1b2430686f290b31b5417e43db866e1b241b7870f07b62164399550b8d9e0beaa84c33f2a0f1b9c18555058f7a0d248524cfd815602a4675816f19f9524e3679492aa0709f411754ef815653baa80c1e505e553fe1e88780a9fb0f2433c54fb8046004497790dd04614a0e941924ca9f345f43b340f9814e03e463d54f78e9a14baa76c7110ed14d46018805d26a20202994c3410dd6089418753019dbe0a8477749338b324cb2468c6e111a123f61a2830c91a30d143834855868a1b84185484b88f24c021ebc4690cb50cd63bf867481f3234448080f908d224cc1b383a3073a0e5c48689371236245c38783b106a6212c42a8335054a0a7416f8f2d1d0a2424112865c866b23f419a83d692673bbc234890d054e0a841568e851dbe3cb446189331e554566421882d0571442e15782f0926711a4461865b0cb2442c3738225067e1c1c484860d1265442e234915905e523460558e2111a205dc79348d1a9f21bb40b680f9015602a446881f103ce148c2b9857f232e1c14a7648d1a9ee05b407c846722164ca429788d1121a245ca79c3771ddd4ca688581dd29e64ca2885c393221553e60b680f908ce0044010810f0a621b9c8a0816d08ce14c429680210022043c05580a903ce15cc2bf9083232e1c14a7c816f22ba3992a7cd15d1bd953de0558da529e305bc71040f988ce02ac05380f90212040c7108c7b120205dc793852d03b615cca788904a9eb1d2c32d54f3922e054c48254f1815234640d68f28a9df0f241ae54eda2763cc207cc0a718f602ac07c8e20a9d71d5432d53298156388207cc2f5026e369401c80d702de4ca407c54e982e63172a3bc405080e51da8c5c929124e00b23dbc3490f6e462a452c7f91149011602294cca64f00ec99347538ea61b12a34c47d28d1121e2bb84868bfb17f450954e786860c22a72c06f0131538e03292528fff1ffc28b54e185864f729dcd3b900fd537e0d3813703d5537606e926709f21d8494584bd021d536e068938ca9b300748798434a66700d499954d7888653560378434a527162c2f74083a526020aa69c1370ac207baa68c00f218d429e03190a72526494a8d8c3f12361533e07081b702c953360cd80b6a9970c1411554c9832e0fcc1d654c784e207ec11554c581b6050c08954c384fa0bcaa60c5c30b621b12a5fc1d711c152f61db8846a9770d0c084814ea81f01d42f58434a71300dc43e887b10fe217c43487e1271210428edc0ab09f60d648ed46b788f2503a318c62b0c621adaa5cc63527a6482423554b78b7242c2980c065211a21a498090a2a96b00dc20754b3807a103aa11c44b2491503e434908d00ca503c06184c7284552c602e92e0a95f018c21454ad854a02c2a55d01f0a5523260b688c8a953103ca53c89b0a25529609884d4a94716e432f52a18876106a44ec51725422272a50c13703e1527e07284a2a93b1b94260549b838a2382a4cc74b0cbd525e1f6939d84f60bca861c4eb0ae24e72059d0c3016552560909084a9270cc437a5491806252129a0c0772681523e47887e4a91b017423987e50fd242343f090a301860204a28948b82360eec11d8339222552260ba88f0a90f0144210548580ba11cc9dfd3bf00fd520e01380150225486e029921b046552068968266a8ff2204241547da31a02baa3dc40508d551e603a8432a8ef04a426b51dba3b605a2a3ac00f26894cfe0b4933f02c951ce0298113004e08c2a38c36b147151be0258420a8db11e4a07546b88e6120aa34c1ad22f1519e0bd80aea8cb0a9c05a546383460442a30c6cd0de9517e29186e50ead517602b842096730e0c1c4837716712c7e58f9455154e0da45555455963e0db41b98b2096d70ab4a2a4b0d96d62c3c3008b0c966b01749dc808096672ccc3038b34964f0ab47794b1f95522c7c1bf8b26a8b70a848838ee6a8b33d3c64752178e8a485aa2bc19f075151561538e8c965351545968b2506d22ca2a2ad455164e0dd4590545586de0e0458f51438a7a450aa1fc03724ee5142419c109287d049e41988be8247049c091802ca8a7066425b80550229))) (q (q (ReplayFast.packedGroup 6 0xb043b8867aacf334641fd857f007a02c43f2908d0fd21f8402e807f026e020412a81ef2cef0bc40d382af2871235e0d381ea856f046c1dd82b711ad5536061954d20f159d6b3187c88ca7168c32956738fce217c464564d80ba1f7c3f991af20f2442e12a910a8183069c0605647849a4faa284c03d10ce1fbc05a885d01420ffc31596470a1259320c9c4f1032614bab08cb9f0956306ab05c3052c1506460c89610ace305bc057566f837207b2935c1c524d559b614e82a51d9159ae03495c32639511e01e9446acd3062cb0454098956137ca0452c587823af61ca91ce916f066429940ed81da01fa453c59b0fa1168620481fd0059166e2d1859d1d79139e3b488a70ad5019e3498681007a02841ff87d1016245dc8c885a10b36190c3f287fd10d21244273853710ea109c21288b700ce176a8cec87d10fe4b148ce521b894a166490d4631833e14ca317c62f0c61599e19f83269cf70aac73d54cd809e5332b2fd65f249511ee23d95ccaccb037c25e51d78ae613ac8eb56638ce61882b30d2b7113659729ecc11b27b1597e00793fcacbb139425581730a29596e1818110acb3135c2af563d8d3658f2af6c06901a20b1c8458096a43b4874af6508580c64212b2bc5d524d5421601b808127ea10a4ab2811d210959561a48620aca71ecc166541183725042b28d51d061a1b9c29955c380920534ae1564f87860ff2b26c411118b2314329564b86ae0c9a254c3ff10d212a43fe5649804e50a2b23c62b08ee1ff2b22c62b08ee2102b21c891099159061e38780ac7f01fc040813704aa51cab1ec6811ee558ee157867aaba31c841b152d78bda10e28cec06308da00dc43e887b10fe574442f88690fc252d420894af25ae0202842d085111e4672b1cc1fd0b2d58de3ba8724ac6b0454013823281db03b43e652d58b0a4b542ed5633ac3a3c62b18cdd9256e403a40ac0a5102958be070802cac5b1a3c81f562b808e050c06d810eac530a041388326ac4f063c0b45625824a0c9ab11c86924a558860a180db0269587e34d8edeac3b3b7cb0dc69b1e59586634786a120b5585e3509038ac2b009c1155463860a518a11ac2730469584e070816aac2313c4298560f8bce4402463c8c70ca5583606e818d021d582e06e818f285158262788166ab9b0294ae6536da6da11aaad5c6352b554d4e2789352ac0f01a403a8454ac0b0afc06983c505dd4d36114934cac0708b48a082f2a5db004c9765601a0e611042f855ff94fe180454055fd854e3a0a0e7c071039d57ee18281972bed57e62028453124157de1f883acabeb119432d52aba55657ce1928073248157c603a88e1037e49027d4c1b902cd390e7218175030239aa721ce4302ee3ea2a00c4ab28024adaaf7c4970979579eaf38e8e83870afc0e180d4901f4adc4079286abdb422c04e55eb8d0e1a2c82555e987e20fec7d255e7854e3bdaaf2c17b1de15776aee95e385760afcaf0d19f2bbf0fd414482f2abbb434c06982ed00e2070c83351ff828e47faaedc7550cbd555eaab92b6ab7b1d54ade94eaabb3113c04c55d7982a1a2c60b55d58cae119429555d388ee4fd2ae8c46d2713018c9c455cf8c6a474aae6c4e90ff9486e182921b045a04dc12a8084ab97018c92955b384f656caae4d53d0a2d571e029822d046609540139429022a04dc2528085248a52d20e6c1cd019d571600d80ceab870a0404a55bf81ba063cadf55c181ba56fe029830502294b6e27d92daab7b119429755bba6b214c2adcc4890c3a42c2adbc24f214a1882adac017005608aaad9c2ff045956c6375830aa5530e9c0c48364a4731ae435f85cea33f467c954412f858618d491c91e90cf20bb417780d3025e0f4c1a39080ab5f21fcaa255ad8e964412ad5c5e5247156a617682ef068e0a52ad3c7cd0fb956963aa819f2329568e1fa82f2ab430fb4179559faa6621eaacec4112b37464caa254dd860a08b2a2ac18529b921e623e88788d9f0b9436743db8f3e0f6a59ccb3928a94e560189394a7b30cf49ec529980864a6284fc44d213d449e1989126a9f74334a7d550d8f365432a33c04128cd50b6156942ca8b70d9ca2d4e93854a3a4a883c2a5220d489e1569226ab33010c94f5597806a4a7a951c07725454b1e1ff92c6a4ab010492a50a1889a4282a8dc5fb2a35531602394c4a98f0124a63541d88f25072a76c3b929d951262bf9448a4af06f492b519d8bfe4672a84c39f2a115656028841a90670d0c41953d78dce4f5a864c63b2191453e36e914eab272a2452e879f151556461f882f2a12301248485235a46a08b2ac7c06f08864252ac6c4410911562614580490b7208b4858822f03f607f432f87492b1a0074ac4558d888a17dcac5d2ef0c4156268c2809aab0f11342445361a6c2493aac2c4f1031614ba8c2d1850c4d560e1e182ceab0306dc0f3557f850a0272abec4430911459e8b38544aaf719948515579894a4192abbc77f0cf155d60238096a0cb011c0a39064933f267c33a55038092540aa80c44d013e0a2ca80848caae706ec1f381ecaae3110c8ee556f8b16184c837556d8ae614b2a65c05329954cae01e932b27ed55ae8b59428919352cc46493f0aad30ffc46951b9832246e2924c43f2491559e2779364aacb018ca28556388da52baab0c4f1032614c2aafc18906ae06ec0b1555d837a) (ReplayFast.packedGroup 6 0x19fc06490150586034416388a72716467a9c6c69701920aacb3b80d1271a3a0ab3bc6970cfe3c7c33e8f22ac9b19f4745548186765202b24d2d91e453a3e1558e8e8cff032496c867f1e5d58fe3408f18a02b1a5c80a525b87e20ba2907c44d236e027c0ed848ca2db483c74750cba4b645b492a46918cfe1a4481d4ed58b46167476a50bf8bca49f4a158675133e432a593c47d0ff9295e81e8c1727c23ffa459c67d0cfe409228cc6eb1349117e22f90c10a310bd61558e8481930324459963e81930bd406482ad164e58fc85f80c914ae3464b1f803d0b3a104443387e310ba42341f890a129861a445ed563f85ea3caa93dd27b256d0ade15b80aea32b0fc42be81ed0752064c1e59194ab1f4d042688438a32b15f409281ed232a0742ac5c27d1fe25562593cfa50d222c9aa2bd23724a14ee62be852ea65f179c7d2514782f63e9a897d1471be142fe0b6932ea143017499891af026e0954b3b81e69d6b01749dc4a5781920bd452b8bbf0fa13a9626f8512977f168c5df4a5785560ab452b8ea50d223e9252bceb507e20aac320840b0b9a298c52b82f322e22a043d48e909d6b0aac5dfc59d1d152e4e182958a935f0e640b4484f804e005408a472b8fbe1fcc9fc42f5807a346417a82ab177e5404395922707e20bcc12a8bb100ba515c8d7472b855a09fc1c8d5911ddd0bd668c80c905ea0e445df45e782f606046fb439187220b4c395884f240e179c1f888af1d9611fc5dc91b50fce59322f3c6410bcd213e395828b089a123404e857d028e19fc6d695571e711cae457872b0cc217e41698bb9236a42fc759844114411fb6aab8ec28e570a2c226848d013a05140a681e5135e49921c8c8af1d990bd60648f3104fe2efcac88d1901920b4c32082f50722481c2f3c75d0cfe3e8c2fc872b182a46d453490bf08823ff21c8c27f089a4284024958f21224754036921925de44bc38242f5ac9209fcac88641240e1d7433085f905a600f45c982f517d646d484a90bf026e3ad42f28f9285eb0b4c13f95910cc2481c320875d2c922e4c917803d0e5659f402e91b5212a1f448bb8a690fda1fa409b8599094a213c3f08eb52c7e179c30a82f506064e0c543816d0f520e42b3ed649179d2e4e2fc967d172646d485f87d10c963e4c2208a6897272fb4aab8b92acfb17e43959683236a42fc53484412cf95a0e5cb967baaae3032b24c27f245e1134848809d00da422aac5d649299542fe01e90beaad713ac35b554b828e027aa39cce32aae35728d8c1372361488e1e4956aa41f168c3e850bf88f242fa5dfcbbf1e3142568da920f2661405633f90149d6b1f448bb8599094a562ca394bbf81921a5c798453980de4252064cbbf0a720fec01e954b0b0255442218d1924460aaca6182f305de024c15781f124d205b40d38eb50b3a104442e908d01923a0275ac03d1d6a02ba911c3fb0b025544221803d2cf61674208885d10ce42343f780b502da07c40f681470126069c17882af24460324b3ecf0d2aae3682b3dd1752aa2110c2c083fb007a59ec04982f1055e02c475ac7e50fd2423443090bd21263ad2b3dc3fb007a07c4934816d034e02d43f287e9211a218485e91d91d69552e29c954b2cf60aac74182ab0d263a2ab3dc8a70d2622bc763554b977e45d61fd94c281830bcc1778255055e030215bc47f00ba1f943f4908d0fc2030c85182b700fd2efe8e58bbe824b04940f84bbf8a722efc68c91750b3a00f420888670fc6217484683fb2a9615e45e6803d00ba020412a82eb055e428c23e8f1caa972f342ce803d0822219c3f1885d211a017403f932f010204dc0b682552cee07aa8bac3fb1e3e160417982ef04aa0abc5ea80c180ba4d448d7816d0fba07b484680c0935f48bc4d74125824a07b25dfc53907f659ec349967d2a960aac8ba8bbeaa9759ec29c82d3115e552ab40d08d0fc24fe2b3ec5392cfa59eab3fc381143559f634983fb2cfa45d45ea567d84060b4caa5c03d01621fa43f087e5211a11cc3498bd500ba41e4061808104760eec02e80c32a9601fab3dc5390d26347ab3cd00f0956376229cc539115e3a12475c5e511d650acb3d9066ac634b6c0b555518b021232aa6c44d0919485e3408f2e8a7314e41fd94c3179d46b618e82d0a233069c0f64eb7888a539229cd11923960fec8d69217115e59fc457805d07fe46d43e891770fca1f9c43e8eb70d0251acaa885390a023b4290bd1ad115e341a8d6d11923960fec13f92171a3246b4156917505d63c6c7cc82bd05824b1caa68da2aaa302842399550a35b01748da87e710fa45dc3e887e507fe3c6429cd08d014211cca3580c30c86069c3fe84dd0a0214e48d69026aa9b45ac90dd4cb032e0c14b24521784fe44648e583fb2cfa485c15691751f320bac157921b20f211fc791521b807a1fcc3fa885f0fc2103c208921b2c61485eb3e805d0406472c2fc82d3007a46d43f287e9211a1f8403f80811e3211ccaa645bd8b7a1b9c1165119acf20aac8e583fb2232485cb3fce8322eb017401e9175055e0bac12a808128af193493b521787f609fc17582af1e3245d601e847320f219348ba5119acf20ab4155967d19fe15fc1fd9217219209fc68882eb033e1d34a2b901f057a0b043e3871f06ca533c88c567da396345c3408d2291d717944758625285601e437f83272cf7)) (q (ReplayFast.packedGroup 6 0x3662cc93c908e603a401e80a1102e060c104820d26a22cd406c8177034e493c70d418380ba11cc01e8ea30e561f9c42f80af27e6103c707850d0306493a40bc5990b374eb48588fa50d16579a144c47300ce00f41698ea717e201741448411287e2174433908d0fc641e4061942f055e08ec1dd811b04aa097c42182eb105a57a434582b8851311cc074803d07fe0284104820d26a250bc8e880d90fc2390443f93b72a8a3eb2060c0c105120c14033803d032e57ec1f883a5102e1d2c3aa859b0e322e2cae394c105e60bbc06f826f2445166e6058c092032166c61182550fbe4d4442f8177081e396425295c09817065c182803d18161664208886710c21f8c43f946b19e2308e01e859b04aa50ba605d5c71821205e101803d184640846b995c708e616649be872a851309fcac840c1807a03046058d1f102e104499688670fc62174846816d007a0fc414490a11811302e06084928513218443f819707e251ac2b095bd0511235e998847328d6030c09b856111ad205e78f84930b320fc40cb803d2bb6302c05787e710fa51ac32f87270e96205c106935119e330642b48c249817065c2cc84932bb62f54239859901d200f47638209041a3a3459a81a72792493a249c0671e85047e3aa865c81830304249811e976f50bc5d1d38120f1124e1f882ef055e00f40cb841110ce1f8c42e908d2142218443f8bcd08e651ac06385612231072602e942f08e64e04851411f807a1044430887f1d724cb408f81c91a2d0a26430887f10ce1f8c42e803d07fe0284239946b05120abc1758255285e2f440bb95450ad214143fe866517b62e945e9925717b10a26239885d211a41e45e741c99a3605dcaa28cf1276e347208fc1972bb653ac3aa85b508ca56ea060c5991d7e030408f865f2bb61c9c3a581c9041a1694169819707e227744e889db0c3e27a419b87a90de644d41f041c9832e0fc440b411f80ce00f42498473015e1f9c9078c0a81833afc2cc80e902da047c32f93c92bb61d2c06082110412083474680dd249e05a41ab839507320bcc1778a3b04ee0a2416886170c6a3a3c33a81c92b59060ea3581a7274103060b683f12bbe0bcc1778255055e03045e18bb7177615a4239946b02ee21ec5d1908d26c10306157803d00ba030404085610fba1f84846887f20f2424ca35847f08fa3ac47608ebb0bca0b04ac78e8e823f047c106820901d2019c01e80a103063c845eb84ff08e6036275fc59900ce3afc75c95db25613afe2cc8eb92bb64f240b683f105e6346c0bb8cf101ba533caaf906698171cac5e044939d7e302c106935081b30ffc02e80d901021f7c42f800d0926103a75cc0671a41205e01e80af0fce21f440b8bc3176e2eec2b4946a902f00f405787e710fa1fac86087e90fc21f9484693512662205c12a8137034e0bac0f582af0ac241e4a35845b0a2e3ae2958c03d015e1f9c43e87eb21821664690865f0e4e1d2c68d8d172562349215bc03d056d4ac62b495c8a41f0834885d35117ad3a36907803d07fe028402e80810fbe1f8442f800d10fe103c2498e8d02ee1434a358e1e9d1b3c6c23980d8902f0174a1c910b0101060e746820d1e6e3c845eb817700ba389c04093b70fc256bc79f411f80ce3b2206cc05d01021f7c0068b3523a2047c0c180d9102d48663ee82c4a41f2e940bb8bd0a3ef11fc27481ad282d474602e8b3501020544ad351c58baa58ea447d41d28da4764849823f20c6223ca8f516d864e3a3c17890d9878e19e284bc411081e166425292ce9d1f0af4747418f831e493a7a0d09721253c5622194e49d1f0b041934793a12619a4a0e4691a3724d4c8e881908cff47a406982f1001e007403883c52cce08c22cdc03d29ba0c14a658599004e1044a148867026e1f8c998447b8d263caa064c0732c1d02d63b191f70f261e6453c40678192019c8e280c900ce01a40e182bb0d22032415d867f00ce01a40e1950b1d1e02d478a859a816b11ec05a459b9d1e19fc06480672a16166c7914f1581923a3c033950b0cfe12042cd96769d1f19fc06480672a160aacb268e8e9dab0fec93247838312079a33fc0c900ce0a2c33f950b241e4e8c3c18f4a80cf03249c580669c530b1c068919e816b032433f803d1daa104443387ef016a05b47a583fb0b0207b40f881c525620d3c8cf406780ce58fc33f91cb2085229e43493f480cf58fcb41963f0cfe019c86c827f24ba3d2a033ce290192229c86c867f2c7e3d2c90c88512c923d040338f149c53032447081b9293658fc453803d07fe59247a08e2908de1f4405886432b9a1f9286cc8a72c7e45b272bc18102ea395a3c1c681202d142695893df21b21ae43c1447b819219f431583ff240e3b1c5df90bd10ba3cd423d85091e2111eea4d88e10372389423d8f3cacfb13f4235459b8fa21a042cd48b38d0222cab1fd63f239619fc798521987f609fc20582bf057615e49e5919f08a20d3c90c48a78cfe229cb3e95e31e955a0eb3b8f22acfb0ab406482bb057e3a3c9ab8ef6acef1a4c7a255e387f60bba453c8a70cfe0ab4af482ee914f0ab415580c905760afc453964d0cfa3bcc9abd497233d229eaf180c88d23422c9ab467f819219fca8586908cff0324453867f08161a4416193dd271b1154244538b858e034416182ef202b0fd48cf46918cfe1a42453d38d0d2e) (ReplayFast.packedGroup 6 0x59ec3368b968e5700f405887e710fa51ac2b087e910c210442cc9177094a1cacaea466d807a02c43f48861082245dc1ff82090cd90fb607780c128e603bc063803d01621fa443083ed082108e63a4857f2ba9082636b80b10fd21f843f280a1047103be06080c71816345c03382d301de08247cc817b0b362f32104c0ef0182031c6058f97258e3c6a077cc0b0182031c68b80ef0411234e5e382a717610826963820917a24b1c03382d32bca166e01e83ff11a5082606382090b364cb42cc865f0e5742c43a495d68b3705ec5e3420980ce00f41ff82d311a611cc01e816d02f608242cc872b0821082606380c10cbe42c43a7859b02ab09fc11691411e420c32077cc0b0182031c68b8155258e0fc460692c7007a0ffc050805d1d8205b446b8411081e03cc077933128961f7c157800d05d6082413f8e869f5709fc2dc96032945345e68b8fab258e346c7d6932d07db166432f90b10e920fb27d6c17b1a213eae9638d5d1f2f0fc43aa95db033e528c9ea85b52bee4ca41878f2185d6389e18e8e26981703046d24155abb605546054ec188e64d4492682550fca0bac846954e9d7f197cafa81550a5d12a6236848308da00f4050887d10f621fc3f3885f0fc24a748ce8411081e12a436b84a70c5d08e684a805d285e0ce407682070471234e99688d3015e1fa43f087e50dae028402e9351266203b41068ebe8e57017401e83ff0142219c42f87e30e564cc4a17820501d61f5275fc13b0471235e02e885d10ce218484687e310fe235a75dc0f3081d3ae6037844323913ac61fd876f27bd03060608f2a9ae342d408a40c19ae2561c6b88d1901820a2c0238147012a016c75b803d01621f94846923724ca0abc84990a308e63fb2753c65f0cb242c417982ed0c6e541490f4d719ae22f3a746c56f2ad52fae0c08bea9ae335c468c80c101d2563401e9095236a1f9484687e90fc23c2c01e942f08f2124a713c31b05a135c66b88f1889270ce402e9079018608ec2494d719a320304074866d179d34ee06e818502d134de32f875126f5349627581992ad9348e0cb83f103e134862b4872d2b9133c62369563210a198c2544c23abb633c2499c4650a6122162388d70902f051ca2b93fe8b0f00f405887e910c210443f3887d0fca21a484691771c1e51aa11cc2390b0e169a336d1b5007a5232249c11b0776444a084c0671825036625688850279030679580c701820364ac381090b72562a084c2a719fe0a9c145804718463adc23c84731d610366084805304fe03640634109818e03041538d1905a6124c0c0932d0b3242c40848bb08927124c06082a7240e3a1a249c0c1054e031c68c803d092602bc3f395fd176211cc3954493854e0d9c0ba81811c163a1c9a991b90796550a1f6cd230d16349215bc5f70c4105560b6893282130adc76540c1818204240aa95011de5060e06e818502190556084849301823e7c12a803d102e09fcadc92012b1a34dc1f695e7178e0174903808103061f742088f93211a21a42cc941d21264f24336803d07fe028402e935101022cd40c1816d0fbe069c2078841249e05542838e3e892704240608067007a0ffc050849317de34ec7d7920105da481c7d582af1f4e11f426f907903061fcc20888410b3218a432c449385e60fec1f382ed055e577c01e88172b1a480468883e30b32104442e908d07da41e45f543ed88f211f47cb43e3a162197cadb82d08213030408483e32b2209d40cb814707e2079c0f8849305de0f3c16884890c6a42c49ea8443222a420c33a43e3808e0a2c84f82f307c60fb49164109832e030469081092b22102c1f882ef0486389c02983052bf609ec1d2873f07920b441b295211d1d389e1f882ef048643c414a834b060207c408895f70afa1b9425e86c305a2173c8584d218182124c084c1971a42564413b827f07e256e4177958d05a20c8c1e783c900f6079c0f683a9074a041c2bb873f0ea203fc08484d9239a3a9c2d4861d0402247c0164d21832e34840338e272b2209548854e27a40e564471380dd07e2557c13b906722d65602713c0671c4e05dc79b4d21832e564474680671a4209fc13b83f12b1a56e417782d106460f3c1e4807b03ce07b41d483a5020e15dc39f8751021203fc26c91cd1d4e16a430e820112ae00b2753d3c9279d3a360338d211d1a3a9c06e959104ee0fc4aaf95b905a20bba753cd1b02ee33da746c755232939063458fa4981700f46054cf1a39e197a5dbc3990229031e0338f2c81832edc0608cf1018e3bca707c793111d031e78f8473032e051c1f881e703e2069c2b0946b10f6423406382af05dd33c6145882d1f3211cc611c047007a051c1768095055e016c85187f30fce217c057840f02da12949144c0babb656f42cc85610822464ca354bf18b7253725dbc0c11a3e011c1458147012a48dc179482d8516564206cc5b924e20bb411783c303f642c416840c181823bcc06080d91a6e2fac13f80531f32205c2dc822f03f611cc01e8bf1105a05b405787e50fd242343f08bb6905b080c7cc803d105a425a5f8d16b07ce0bca416c47310be1caa40bc0671de90a2639b86c483072174433908d0fc62eda06cc0c11f3234441448bc708e603a401e805d01b21044a1f885d10ce42343f190790186522ca1740d988e600f406c816d015e4d443f3820d0e55)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c35d84c0ac47588c42e564d896e4a8602a92a0ac93111c8d0563f8a9a43e2b1dc44d2aa103ee02080fa944b28a43258a249c5738ac7ac81ad1a4d3d3e009801b01313a4e7498f4eac6b0a741528eceab270f0c1e781eea24b32648928fcc96b3564c3c787970f122d62b13c6c320d155867aa8f6b095636ca9c3c2e7068e593a940c493266119c6338824f28890d6627d83588b97492421f806f270e172a8b9c039250245ccb384b6f96de558298dc749263550260bf940881db00cc076525d85864972b07c4970865580e27b80ab28f557f684690aeabcb4e9c97c55d580de10d4ab78098a6f31fcc4358792a6a713cc27a84650ede4f5432c86750e864de281bc74b27a9172e92485cb2a552ede0bb924c8b27092c2c985f296df068c06e8bb726a52d6e0df809e96730d2436e87c10e092c7e0ba817b19b12b2e58f8b3915962b0c1b58ac495970df41b88aca96af2d5c5ad8b530f2e2dba76cc2a71db12d6e3ca87ad16b52d5e3d487a70f1e2d5a62ac053060a08ca621cc95188605cc62a5017a06e40bc2b19016816b02d453e50378aca159c8075011a06e40442b49026ab9b18dc2cb4cff864a33fa9a2d3652491166e7d2869d0b35026e024934501351c463888352ab93152423555c78e924f52ae0c177015d549e02e9526ab7b1b7c38255bb94120b7450255b98c6a3c1229cc43f0a7156de03a8434ab5f11cc83c55a7830e02eaac5c27f0b7208b2318c7550c6155b60cd80baa7a718d49e9556b82ee4cb2ab3c1bf2c65550e5218a3b06d2294a508c6010c1a2842a90c5b7087a1072a10c5632841547e532866714d5542e0468089005954062db8656a42716e49094a39947229041ba8a5aa9cb423c9f8529d8fce217c3f1929ca43f10f490f54d38586556aa3ec03928f92b6e56d83751595523613f85b929460e8c116548ba6f61d3c32f54738b6a4bea042c26101090d6606e83592c4d1dce3e587c70dfe1dcc193520b887a482aa32c4d50d824ea2a2bd0f90a6151162c885f0a887135409888e0a87346448bb850d2659462625984bb26f5125626e92f888ef00c4050806308ee10048c480b10fca1fa43f388690fc221f4ab195d300fe120c331811d06721ff409e84950a6e201488184c8a82f4c3494853ff8b6a51129e7c1bf17ad4eb614c929321e608ba9d0cd371ddd4e2e2e2923c91df00c4182805300c60b1403f8255026e23bca65538184fe16fca6e537da34248cc2df845697e309fc5f8536184fe16e4753532390be42f46c752f58686594290ac5b924294b3e3aa8308a56321f443f87e710be1f8492694b501e65592932c423273149063a495d4a45313b4ab352278e92197a911c1bf179d487e2db8418a41f16dcaed519d806a46728e8c06718f5467613090a68107018c130808324a5465619d8266a3271b9c188510b8d0e3fe20dfc1bf22153c4e3408f129f5b00eca3241bf837e3eb28c2d0f304024bd421c4fad9f5a1a1c78c4fad9f5a3caa8a4c97b041e260a094c12909b144961558e7ea2333bac1538e7ea227364c622803f18d1364e01d80391b25442ea858f2ea16b19f479550a1a83231ea0dfd1b7037e01a424581dd05e60a1c920509f82de38fa745c68b20811f563ea8e8a8f0706e43c149b58d7a26d284bc2a71d09421689281750302361a7d6d5df1f591d963b28a7c861300f442f830896d3525c1934b6796ce18045b450218d0e1a7476b4fad80d2033c0df8fac9f6305ac0b2818906bd3ebe1078ec68ea71d540c947418e821d4a7d6c06924813e5e1c08ab696d7489c5b54f93832e0c141d24f1b8962037c0874bcd860a014c5e64ec1a1e648d2746c6e9097a1b0c2e74b6b96d63bd26abc065253123261a091488adf3a342b787e510ba23224d7c22d25da26ba68bc69d1f4933fe18e814e981709ec1378326980706ec1ab9668979b10442078599094a58d246bd2ed21391f561538ef28e571cac6f340fba56e218c86088030956203c06b965d034e534c07d472ba58e40a204fc09f1e55166e7208fb087c701bc2218432861310442cc865e81d7067c1f88755075a576c9949590813f03acac3809e82ab4b1c79340c18d163cc204fc0eb018e030404f8da5105a3eac0aa95571e4d05569638f9b054e3b0a04fc0c701d63464060809f2b1220b4145803d2bbe0bb41f18309055e1664208885d10ce42343f7803d28ce424c7509323088a3e4a04fc0c701d6346406081551b4600f405887e910c210442cc87e710fa45dc252858728d61584aea8749013e11146ea43e3abbe197c17682f30e920f9c1f14155ab1220b4145803d02aa577c176859906120abc208885d10ce42343f790931b2a00f41539323088a370213bc46d0905027e1459185013d03be9f5824d064d03ae68c80ef181603ac104d2c7181903ae96380c700ce00f41ff80a105a60174104859b04ee05ec2cc85b90822219c3f1942f2662095407587d5040a56447514209807a0ffc05891770fd20824a214277a58e031c060806705a6166c0b7817b1f3605b4858865f2b22577c1f8827f04ee452417783a51c460d5c16840efa40e03ba0aad5db0cbe42c43a781550cdb36741538d8e87db34441538cfe81df0fb4601866d07da00f407780b10fd2218420891770182019c1ff82d304123762336cd5707db03bc06380c100ce0b4c1f6866d0e56) (ReplayFast.packedGroup 6 0xf9c07f81072a060b9cb3381fb049a08bc2d08b752699540e1a1830b07ce302c17654f3813e3c02459cccf11663342312c27f0c4929d653e8a750a8227ea312c9a90c494d7e2dc8626a2732be43c78afc95e3392c3d0878915e1392e57c87a715dd31361568f02987f392c7ea81791f1d0a562fc88d105292b7e54d89590c06425456f4b7588061722571cae3159a0de45564af7a4c217c2550c5ed0c6a270433c4a9f954218343008a9e95432a843018af696e7051c22c4b7189461c9436249c1878e599a14ac9c1052a0bb2508c0ff0b42552420285f29383270414a8a11169b0f0c12796669667180c54249c1952629344e08a269547162c84a842f0be527064e094f313d1270655189c10dd62a0214ac295044a2a8c1a183e7210257fa551c295154609bc1f39696963316643038b18963b407c2964b1b96362c7461f817918992c760b89138963705ec8424b058686053c84581fb2a052bd611781fb2ccd2bce18686bd01cd2a8e2cc8b1713530f9cb5696668bff07940a385fd8916116214ac0f906860c2c35d94e70206542442a95b10bf22a4c4d4966711820f1c5998295160a17f42ff8b4d15e62dc45b98b7506ee2a663c38fa48bff2bd454045fd95323e9455185ff0bf92a8e542860b16361e1c58e429586860c2c35d94e710aa56c42fc82951546024c5b3cb67169f17ec5324b3386862154ad885f9169e0a540498b3295470d0c14a80890be610145514b4fa9ce0d0c18586bb10aa56c42fc8b17160b17cc2028b0b085e2a8e9af954893530d0ca7380ff020e2154ad889a928b6425458b4a9995460de41c78a990c162b52551cb0506ee2a8c3058af8960b2d3c2ff8b0495eb18145074ad395ea2b4c1bc8ab2a12b092c84a49a986425ac484088e9134f100c20285f908aa269c2fd89a8ad632c5cb56c24f05d92c664bb860913712c5eb588b19162e2dc2927c343080a4d04aa4509584a25522574c03121292b9e288850f14d92a56368864b0cde4b52549c1d903be5b2c1e08a93249e0d72549c4612d592a46aa48461249e396a15dc2bb15222b9c2a08af0952314fc29e8ae885772a4c548853b152901ce03982bb01a95b3e07f81072a3a55248c5892312065b362868f9aad970d0c1e0830d0d720d7ab64d00913c6142c4ef500993d629cc2868a7a84a7094c80485ed2bb15b1e21684d6a92b236c4729103115a52544fd89cf0a1a15aa37bc33b0ded3e06397817f09562b92151c2a305420ab47c042a399160a8c66556c5a69a56c267fc343064e23a467f8245048255260839548a8b70914a2d43b990920ee2b61d3ef08714a063f487e10fca42340189280ad8305f49ca56a982ee5aa2b5fc63d08d515be275856ead7b198ca5756bb813e325a989c037262646d208bc06508f2045ab5cc701219a1b6c32b56b788e62174430908d10d221fc8ec946d0a7a120ab5ad08d0fc2124c8d7517fa2fe0f7aa2dc24100591b2e36586070de50ef6335878f077a1bcc47b876aa1871c6c3bd50b789d61d24861852f094a05b4ab442cf84860b3a2dac17719e516a605490b689b3111c24440fb82e603ea144c7492a01086e47080cf00e2136210ac215261a1d0c2da865e842b196432d85b50b520a22002c21b000a08525ddd6b51d32516c5dd56b5ad6a3de412d8c18ad6b09741308be0ad67101420184549f5f18247d7458f8976521a100c58f040159f636186bf09f9165601582010d861afc2ca967ca7bf4f7c1784b178c062c5aa1ad4350de55ac63068b158c02181c58a48fb8cce23eab57c66120e523ee3b386a7119e23eab56c35d06be037427d91c2851f0c8418d828ead5706b459a50c5806e4312b54c03d2b822cfeab4932d0fce2cfc43e8276ad4f124c03f56a584c24d4294bc031252e5072b51c63525f15a8633c8675049e17cab4fc0552a415a761e283fc90234c144089468ad3705f4a3e53bf80c64efa707c6b7158f11944254a8f80fe59cc3ef4a8d951a03cc5474a8d951a03d45634b3f8fca21a484696911c1d2cb624d849902d12c96ae08177291d2c86a1787df10be565a1c3c38716420e3c1c48b3e96430e1c596838d16410e1e1c1838706fe2c92b4cc8b9119950d6a1a86a6a86750cc1aa569786820c9a1f0c611219d0f761f0831307b92cee59d837107160e2456b4b3bad2e2b0c1c78b3aad2f0de41bb8ac8a6df0f6489a936ead170dac1c2837d16752dae5b58c74a15300d48544bb5976a586612d945b84ca3b1a5dacbef04ba2ed277ad45b1de93b6614e8ed8819309cc0644e7b854a39eab00c69b2c31475e127960087b70ec41ed48278b625a2a388c0dd104d0ee61dc87109b2700f46c941c7838e475ab10c06b2c41543619d950cac7f04c4b1f40c588f203128e1c0ab23854b7e20192dea3474d048d151b3814a46cab4ac71b08d5020e01a8082ace306e4470488fa11a21a444748a780ca1dbc08bc6790cea0abc2ea811688eb11d4274967122e61f9429e88a69deb441c77a5693a76e38e2b48c7e50fd221a4430941d0bf61042848c06f21215a3e01a825b010151ce2d494729137104444d8516ad1b0144a90568b83fa5a262f595cca6371d24afa931aa863096ca185687887a23aab42c0672c654a6e01b87e110c24a6ca175683a352003ca9053bf88da4efab3dc99f059159de33a899f24115976028952eaca3)) (q (ReplayFast.packedGroup 6 0x3e45088aa308350ee61a183b90dce273c2fe81df13ee5474557c9df0d9a27a24e7c7bd0e0919ae33593e68bfb079455781df13ee599c1e289c11526278c4e785fd13b12abe4fb81df13d11bbe4ec89cf13d217f647b89ec857714d409482ba87732b440ef89f7052a2a4c1dc85fd155e0794a8e8acf0b3214cc3779183156e31cc32f8ef4955f2a4c4d489f715a2077c14a83b90bfa2aec16c8aae91ef1e4447b4aaf93ee077c4e94aa59e9a48447d0478b93d627b43c389e88bfb3d342cc89d32422197c7d043b995a2077c4fb89a913820a5454985fd1e9a0ee442a8aaf044a1e2c5608aa4955f2afc16c8ab287733d34a8e834313ca56c411283b90f1748447d085b91de50ee655b8aaf15722aa455a8a970da61e1c1dc88db2a2917f60ef89f72cce2704549951d06862b4c56786eb061a07941f588b70dde4bbc56a878b0bfa3cc257cc61911a12b5656a8af906f22ad2560c2db152d2aee55d8ac106f22a92577c6cd0da62be2568c1df15a207940d092f495db0ceca304ad195a20d0ca8393d7251d2b464fb89c12356077ca8e89df03be07944f592ef13c61e2e285902f0f3a1e2c57d46ef95a21bbc5774aeb93ca27a430589d08547599c1e28a93054611940ef81668547077c15149cf93c6273c29f89ec91ef1bc447b94ec953b2bb4575860b15390a8e5499667078a058c1a19523061a1bac37080e5002645049f689f713820a5432b81e507d62bc405b8fa520d20aec15189d293ef07944fb452d88ce14b25b8c1fd0d892c7618380ff020e55242d0846108c651dc5b849f782da599c1e289c1152654741a189f7061a450497a86bd15ce2c740b193ed002602dc83489f91f3a32fc0bd8dee963b05b497a94e7251e2c6a573c16d15ce4022582cf4d02f636d253acce502f634e2517cf4d1b6a05ec6444a0182ea32224fdcf4d030205e462949f795260a544e089a92cce0f141f58a2f25de05b4a91951d13f654642ae9477140227dc53a8a9927d2448a54cc16d149e4024545c1531cb529d62878a7506f6293453bc79d205d29d62878fa51c7e1e740a98a4c94034bbc5238a7914fa156c27a912314f60dec54c49fb82da548c4fd819515f927ee4fc90690d7a1b043ad8a01148e29b44fd8a7b02a614441bd8e3e940327dc29f8a511516054c1bd8e3c93ef27dc4fe8a010a1a1e4481749f994ea29dc500853b13f12bf66308f9c945f05b4a8e83430a661b9ca838a2f03fa2c72579cfa51f3a159c7cc4a2faa3a034c0a38a2f23bd2ac665a81751cb929de29e853f14ed28be1a1816d2a3a14cca8382030dce310c9e292ef08ce1c5c276901f2a921d64a60859700f610bc2f18297161628bc5058a5f14ce0b6c61f49a98786599a4b1c0cf0591253e1e1824d2ccd25261a180ff15e51df680b90108ddf0de455845fd8f222bf214ac3fb0529107e03c92d6852b0f9c4d481df0dde2154a848949083e1df44b1894f017e07641a1830b0d7a2c14a8e95b124b203fc0838f81052a599c0f2814718c651dcb6390692a3217f4a2d862098c70aec2ae8ccd013e3f7a3bec3430dde0c2c35c8b052a3a56c492c8855083e0f1c4e0877d0bfe419c89449638f3644e24a7c94906861bbc582951d2b624964a84885503be3e044d48295129e0f9cb33494f83b201cc0f2894f0f36392a4a7cd4d013e30f24a4c6ef10aa33fa377cd4704062c140ef89a9052a0b4ca8e86ef044a25241f380f901fe041c6314949929225744a786cd169a520411e89628ddf03e46a386ef04062c1408381df1352107c14a82d32a3a421484f8af50786371284fc27f01260874b599548a10b3fc41f38c0a929f253c4a48c3f12b9351e5828307020e107c1a18cff11a2186430f87051f3e230267fc1df135227a2582c343061a1baca7383e71609325e07c802c987306fc61c8b5b1a8d26a6549834302da26a464b94e7061a076437583e71816421264bc9a902da2a4c0ec9522935305b47c089a901f2107c0f283e7213e041c07f81472d66318e1a1966719fe591c1764b7596ea318c64b817919812dd65ba8ef2a13f05b497a8b1aa10b548c0b192ed29cd3e7e0fd822e9887118429649a986863e7c4d486eb061a56c42df822101f2107c17683c3249e07940a38c429f3f0f9c83349a9868626a431086e110aa48d497781fb1181310e245845096372c6c621908502fa427a621cb1b18853e0694790e729cd107e07c841e9e9f289c1bb8a4c9b8b27444ef89d513d230fe11d919506761b348964b7582ea060473448b3ad763e3a312cdc5192e05f47d3441faa3a2dd4373841f29ce040c459862495cb274c4ec837913d52b3e5578acf06f22b92459c1e50a65189e3138a4f06ee28a2313c38f06f62872312cb750dd6107ca7381030dc20a5454983e703b2548c313862513b9189e83386268c4b40a472f81791f3d107e0f28b75060e0d0c1f38c0b083e3d3c0a7441faa3a2a4c14a8b750dce1b8437583072d2e18940ec83e72cce01cc60583fb091a077c947841f0d72058cb5682ed057a197c4598af11f023c02459cc3f013e22cab56c77d057a0bb27c0ce031f4a41747c0904aad2f077ca81c1e525e92dd61a1830d07f64bbc0f2848d028e0f9c07f81072a3a540c5ba55ffa9824f22a81c30b25661894b3381fb2bf209bc11796c5049a0bb25bac34306160c341fd92ef0c4a) (ReplayFast.packedGroup 6 0xe741cf834307ca051c887932904520874111808b2819088e299822926521bac04c8415098613b4297421d811a0d0c0a3910f04524ca4044821d044617c40368098843b02240f2839d073e087479345f1882a12fa2b6c2e11ef114b6570860d1535142e76d82a518ed139e10e82ba84e709cc63d43bf8f0e285a1a9c93329d50c4e20d85ce857731f4770829d1d0d0a8e1528ee085231c74859424598ae326c0b98c44811b0234a5d8089011a20cc111824180920912047c17318a502360f2808f144202241ce839f043a0a7c0478089073a0e4c1cf836714c22774534808d0ca22a045378a490f3a1b24387829111e623b446f884928c20c4c1a9408d8482023479b429f8dc202241a1829e811f02241a1808f0dc20a7e1f98704811f023c0f2829f048202241f88ee0853f02241ce839f0439023e14f8241011a02241ce839f06860794047814f020e0c1405b82ba811f02241f28093011e2bd40448045028e0f940ec81e5053e0904046839d07260e7c1a1830f0d720a8a15dc2bb06ab28a4513821d14ee288a151c2bb05461dfc9f6821d143a274c54589f08577087414a42a3843a28a45138a2b13e2288c3c383be852b58d414a429f87e6022214accc3053e31b2120c1e5048109ceb3689c4848302241ce839f0a6652ec044839d073e14cc4198049048209161388f9e84830224111c3e52115087657396c8834312ac6c24129825205dc0b98c508253331c0b78df681ff312ca748cb2811b02241cf865e81130d0c04481e503b2077c046812901fe539c138814e81ff54742998241048a03a408380ff034208745738c9721ce00946598a9102ea5b3a10ec0f928b651dc4ae894512ce25844af8aef0a1604848a141a190aa09cc4684129811202341238241048a0d0c14a832103be07640f283fd15265474a8391410f661ef48ab827104e6088c07f812901f2493ca2d82bb134e0a8a094c1d903be548c0f2852d0806122cafc408d86860a54044832103be07640f283fd15265474046821d2a0e45043d981fb020e03fca9183551e9a139c0d089f9025251dc03c852c834338c40bc81751eee068464544e79e9a548c8738d2513f628042fe4355864207640ef952303f60ff43de87b30f0a07941aa84e70a5a4d04094856d0aba135c24e855a8adb548c8738ab11f3904a629a812913f114b68c5802d014e546449d852d120a14fc57e44e792260b6c48543558642093489e93eb28ee248c49a890b124a27e4a4a8aec843b02341a182950112077c0ec81e515265474299821d0dc221543db830d2a460d5427385f115ce15b22f8c1fb0642093489e8b1c8adb15b41bd8e3f02a627cc16d89ee8adb281c16d8a2c89cf0a5476f4355852a2a4c0ec81df03ca5474299808d149e0d5480484e686ab0d0c044821d0dc20c3442a81fb06aa2852273c5fd02a627fa1aac0ff020e24e449b802d05b6253c51a421d83be0794a8e8533152608741aa8a4f152629340468a930ada281a1dfc70d0a7e0efc273456d83ca2a4c52382950686022419083fd0a221b4c3c28aed11b6237447288b510e622b42b68f6b06860a54044832107fa1e1411b8a930c1a1a6c16d868f0e6228b43588b4d0bb6292a1aac21d06860a540448321011a0ff43c281d90be21444369837b0e1e0a4447988ed11be21242ff835503b227f22ffc3b723010d56576946106260d540a989ee8be3079453d81d913fe023410e83b702a6285454981d903be0794a8e85330be2548c54c45f195260a541a18089064207640ef81e52a3a14cc28683fd046e0c3436386eb1c4614343c281630026006c06780b715062a1c30595170be20cec46d87db036229d461b45fd9c5e548c0b180bd145d0876a8e8a7303be0794a8e853314da02341a1829501120c841fe878503be0764549951d0a1e08745808b4b076e054c1bd870f06aa38fc426952311ea0c343638290843b02342878343052a022419083fd0f0a0764549951d0d92087419d85fd0c1618142ff93c3052117fea8e83431332265c5a38b490dd6425418645fd8f0a143c364951511ba21cc522829186f61cd210ecaff16060edc0a9837b0e1e50cc39a408d83be54744ef8343052a022419081df03ca547414887270a66023410e83fd0f0a2a4c57789e313d2142c37888dd11ca21cc456856d13b21c3c398869b1ed517c637883b9915215aa148c08d043a0a540448a9305210a8e4a9895d12d225844b286cd11ed0a461a1832103b20ff40ef81e52a3a27ac3d989e3155e1bba046c21d06860a54044832107fa077c11b8a932a3a1b8442a87b70f7a0c3410181fb05220a8c58e894f011a2be44f589d513da279454a89e685470c8400c913d22010a460fd825112022c7210ec5f911a208740ef8aea843b0d0c04481df0dd60c340a380f90bf2234456f8a9f2d664252044c3b90bf223441dc82a303be25244fb8295011217c2046ca9b15c62af455682d51e9902262fc8343052243a40468089012608744ab8959005917c61dc81df13ee26a4a8e83430be21bacad885fd061917c61dc85f92a3a2c2c2f894e724b217fa2f8c9f703be0ee45858a9f0bf2599c1e289a9138254741a1945d139e0c34a8186bb0be217cc216867908ca157c0a781e507d6012478a877d1539273e1dc85f90bfd17f608385f90442089454f91150b1617c4550911d080a))) (q (q (ReplayFast.packedGroup 6 0x132c02985c515ea12fc1148049009e005c01787270b322bec208886710c21fbc43f87691bc6195400b804f0092014c11487db0b8a2bd425f87172a0a1b8c2dc870706525ae43c28727005e132c3a58afb0b32104443387ef10c221fc3b48aef151a05b4659924d18192bbe57a85c500a612fc1138b070c062bba3b4c76909562d745b08b510d0e1a842b183b522fd1da65a38b2f16822d745b08b510d42158c1da837d0ed12bee7e38dc9097e2fdc64c817d2d8217f47d98fc92c06069457d471780a6171457a84bf044e2c342ea8485163a2c545938dc90e2e3f1a5a5c46b27d213cca6047178092013c00b8011001e171432a8bf719325b047d9846b0e2e10ca593c04915ea014c0278017005e19542cc841110ce21843f7887f164e2d1c6f14b4989ea53025a3cc4b172e2edc0d09545215a3792593c4ab15df01242cc802f0822219c3f7885d10d22bd40278655196630343439563249a519c8168ff502da05bc7cd8aef23b6530258ec4bf1f7a403c6ec84ab162b2c1c3068b5e96072c0c5054af5802e00442d886550dc62bd2581c60d14cd2beea788a8d15b92bd680f846a94073e941508f7492cb280c16d8a188fb71c4c1148053009e005c01780110b62171432a86e30b3253044b2846b09ba13e457a92090fb6407c41f83d10eb60e9411382eb15f52c0602785c50b72327c64e869f19092bfe02785b9198e330434f8c8895f705b4027802f0caa166457c932d196632d465e856511352be62e285b91fa23f2c34f8f5495eb1c9c3a587490f621ecc0d28b1b20fe2b2c7ce8af51f1a32442fe848b1f312bd658d932d18e92bbe008800f086612749a14965852211aa38bc71712c920e6508841c8ed31e5c19583d910ae214c41c917d05fa1aac3b44aed8582474a575c43d24f91e760c38cb086970d2c3ce408f82de023c64440f581ea21623afc7190ebd2b9e18d831d063e502a035c0ab00d658ba571cf71279e358a517c6112525146e20a86e90a36126425e439b8dd228ba17dc2fb073641aa406c7a305ca0f6237ac52921e9048e1a581232a16053a1b0c15b07960d82353c6070422449a1efc33707be44d436546698cd2546cb4c86a68d5f0cf43c8811d2a222014406910311ce132435786f495bf4d0421c4ad58dbe20ca51acd8729e2317a07fc0ff29e228d2569d34901a92166197885895a314446c340f781ee03cc4a045498a921f6a567c11b29792b1e0a08088958319d41278678957f171432c4abd80760a9c0584abb8b2617cc204802c957318d433a437586ea2a9a55ad1cd203e16a2559ca170b512ac63a5830529911e76121879c955f00f4a5643538eaa0d4a4afc4ef27d214c21a9d4eb12be0d4a551c73f0ea24acc2e284b316e23152550c57f0f952a762bf94f695330fcc8f94a958d163dd2549c4af203e4db2548d22927552a2ea56908f215d29de9d3950094eb13b4277923f083212d4232901f0bc6165c00e843494e70b64a254a6fa9be030a527c2c305dd292e02b8a49a48616fc8648421148b407c25791e325f105be0b7817d1cb528d66f181771b0928be20a90fe945b1d541a94a2780aa12dc5b74a1789da119ca394a11a6ee5a8a500c7370e86473210bc037042d200e12d803511d9056606b84e509564adc42e88632112200c860815893ff0c8418d82969137196c32c87270b32226a2a9c553294919be11f866f20c527f6a0881b9003603524fdc86310c2430443f953d0a25225643387e310ba42340e4451589560ffc28a889511321ff44308629254e49524fbc4f702c927ce01b80630102180cab149f18ac6137ca3f49efa1822204aa246b790ba2b1c35b4279851648bc13c49e7ab1a4d824f2c545055e1d8c33c49e389e203749b849d5809657524e7d3a72575271622c940e93831f9c2b092309353017423980372a51269e96881b9030a498a4ccd54510d233c22a8c49d0aa213f24cbc55311c11ade42e88610d6e21fc2b0827692d3127c21c4967899a10e24b2c49d2981258617189da92bf119499d935892b315c485b495780ba4a6c3fa944c929300dc4a4494f80ba43124a4d277285d24ee03c85ed086923f634792d52ac523d637288f389321302476c05d285e1fc485745218a4a148429491e691bb18d4a7548d9855646d2454c4b523c921de0319537010119fe22c947881930b0c064827f0cfd21ce0518b26909b274417289da909303c409e9131292520ee3d7910490670d2438147db878e48223dbc3cf25091e761e796248e6b1b541c082fa8e631b7caaa46e18f660e7c1fe430f8dc223f2099c6e1068a0c3a096c13302591bbe1cf87bd07f9132e86b90d50db61f1a1cdc877107504fe08e848f01ea132c88b813e86c30e6c1b046d3a186451432d427984f201b4035921c84f3025c04c827921151b1e1fd91f28d63181c533465184fe08b2302c84b0fc917fe0dc909a8bfb137c2b1889c8be3423ca934573889a121a273c573038a46ea1cec8d923690d5603295fc853f2c545094223833649ba10ed1a9001e10f493e863d0836107424b923e820f0eec08d87da811b017423980b125024b8a045ca7914f61e1c53e4089811a02241ce83430116533405b8107221d022e04483f307e2087404581e5053e0e741cf83432976053c18284e706a9087604581e501120e741cf94bb0a65022e0f2808d0112) (ReplayFast.packedGroup 6 0x8f44068913126224f4839866127b50c56a8688e72242238c467860d0d920cec07a87850902122c24494350d5215d4330864b125a18445b887b9255e2474199891884d303d43c282d3062a17e41068b5f0902122c24487c10f6a185448e893d106224c2106c5f91216005c00f807d0132186430a892d12621b443258269041a243a134c87104d10c562018017003e101418a88d1122a242c201802b002e007c202848908aa025486a86dd125a08c47d7480d8812101411d823d122641d4498426b867609ac414950c86670ccc1d8836f101920c638683b511f51e26204840318d9155e23285568ba31b742e84731833e2a72370c3c70dc11bbe1a286ee8423120410846df807a10422d6c5ad25e5154e026960c89971b6c26545498f7215221dbc49d0aa50dee1e3965281eb1c9c07a40c5806203121bcc479114d0bee18f958e84231904b42420f88025912105c0f51271054e105897512e608444b840f7841e0bea07ac73112f211841bc86df03c614c41bd80f50f1224f207ac3e506ce078c01486df03ca11840ee81650692007c4de8135064e08dc89b891925de00a400b810f08c2059407a896d128225444c5815301e62b4207ac029002e043c05b846102ca03d407b88310a22250c4b7832f023621641db8834906328d40a9890681eb25744a2893f076e0cbc08d883501e90dee0f18029002e079408780b708c207740b28561163620c21bcc37912f2084c798885508c6196c1bd827290ab1e844c0437984260de44bc837ba5de318a1bcc4630cb60fc44bc83490f121184014885506f63fbc1bc81df03aa05acade8461002e00a44a6437987e21e24231865b12f221541bd8fef08c214bc4d88378929b044c29581a486f726244ca838b16d50de6230802902d20de45b58b1b12990de61bc894d06f625f21bcc38f06f2254a398c731123925e649a879b1e6120c65a681e312050e4e1e0833f07260ff23c4c789127231cc79847899e6200ac00b883113464bbc3c490e1167225e44d647898f123cc24bcd1710c2a08c43b184630cea3cc43c489bb132625e44df820f0cce3b2a4d1c7890f2a26ca418c7311e621e244d1473199e224e236fc403002e101c01487310dbe56f4418834518f920c620184070a4a327240dc81b10611f5e3eb813c81ef03dc4c580f11285311662294f1192205c462b4c459b7e36040ba8c449a8f1b6c39a4d258dca33fe20184070979318e015801718c608ca624c7ad189133c63d18f30937b101c20289bc993b1b7c25e45d18812100c2e485d10c3656d24d8cf31002e00a4086811503ca1cc44d84c9b88c6325e1e190d8990b192c4c14c4d8dca04525b7cc77189a3baa58ccb1916dd142e2858fcc848b013c1224c7d821a130a18ad5d92bf109b6170890e84d309b418a826884174524105820d131931d618e90e2937b152c26949b7937a181c4db47358e264732195c32b0e6931ce3c3893498db1b742e74c63a29e08aa630c6dd0cad317e30c8920938700c48da87e7018926c64e189b10f3626ca4e1c7a10f4e270a629c797127931263d489b098871914a994c3fa2b624c23c9d08d10d21e4a61bc031233125de300860312ed2e5e12385f696e324c4333893c96df25d430689b892f70dac1b4897a8427005c863400b8016084a5b0c03d081e45dc42e82d928492cfe01e8b3f27e12d7e201840508a224825aec4032bf12d4684791b4969b00ac00b801f0052462a0acc171008205625a5cded02fa40ba5a3c0a909ea5afa5a0c063006e4adc42e8867211a21a43f1909323b25074040807f0776046c11e813b22b12c861308b2095b7316c624817319592b5e56d836907022b5a553caa71f2e2aaa597c17b1f592c9e05584f126852c7625f84a2962b2be499f4b01822259940864aff8b7232da57dc0372b391dde3bb938495f30394a604af5863a0c34a634329836e584a017c5b90b8a0ca40248459239600ba2fec05d254900be017848b0bf92a3626f85652951226e6f085651bb919566fb85671bdd05be35080ff8d3a3dd2027c16f113500be32a8af500a6013c00b801108d64fa4a6084f901fe00ba44dd1611b9500be11386e315ea005c00893e90eb61954ac8846b09ba15840178a8d15fe226c5804a8d844e1b8c57a801700224fa43ad85992b224cb457c45fd865201242e285b908b10ca611385fd06522a343dd8b0295df05b458d84f926e12a3632a85b90bfa089c505860d2d72299a3b4cac1222a19d22fec017002219545a5832915ea014c027802f0b8a16e43938599205215842fe87691fb637344fdc4df02fa22723b4d32b1bcd17f66608c4f193a332426f84ab294e4952194caf500a6013c2e285b90b320ca42fe8769091a32ba3b4c48d0ed11f6e6578769a032377c9958fc28bfb0ca457a8053009e00bc00985c50b7216642fe8cb70ed23f2c995932d02ee44bcaae8d888ed33f546608df1265a05b4983816e8bfb1c9c2fe8fd5198237c4822846f08224cb4430817b10fe3e9c241874b0ace412a2fec5fd189e327466484ab24aa158c4fd45fd8ed23f6c2fe8dcc8ed34cac208959b1bf117f60be85fc8e2f501c92a44cb8f7a20ca194caf50452014c2e285b90caa12fc38b96b92a0a1d2c19484851f32132cb3c8fbc89972cbc5a0837d16a10ca632a85b90e2e5ae43a587850dc61c1c19487db2a0a)) (q (ReplayFast.packedGroup 6 0x8362ea8409080617e44bb861b044a173a105c85322fa215c46f8131076a00a419b801f0f0a1bcc35586670ecd00ae00b80f50f6224f40988273122a04c41da8029066e007c3c28601041a4dba014c01701ea1eec49a401f802e03d43dd89350052007c498802b041604c400b80f50f6224f448a890b076a1b3c106c37d121d082e01581310f0a184c48a892d121e0df435340f784e604c2015c01701ea1ec409886e70812101c3628719062a1c2c3c284050056236c8be893d0cd61d9cb578912805703d43738409080e1b1439c8131066e1e1420186f30d9a436c491401f802e03d43d8801e8053005c07a87b10bf2007e1068930802f009448e802b002e007c014918b01ee03d410587ab04d903de79880f501ee1ce43a291cc81ef005c863802501ea102420380f705a6247417386db059e3cc43d7848b127a0ed43628a010e761c2c38c891904d624541a2830b05e609fc13e8b5c85cf00ac0148017003e462c012891d05a603d449a87ab1e620b9c48a86e70e6a1f22173c025123a24d419b87ab01ea524c473912120ee216c483891906c2240c1bf83dc84d70da442d8f991f42214c34094f881ef009448e82e71e6203d4204840704e61cec50080f70dce1d7c13540f784e6101c1738f3101ea102439d8f4d140203dc015801712f60c5c36d85d10ebe08cc199897c862f09cc20380251e6203d4204873b1e9a25ec500802b002e1f2439a86e304660c5c1998983065a0ecc1ef433386fa15d4326898c865b25f41b0896a862f263c1be8984862b0ed41d8899a85cf00941738c4912390b9e07a86db059f082c494427385c6243a135cf4d04d3243c1b589188263009448e40f781ee00ac0148017003e462c098820b1e6203d420484070e75082e012891d01ea1e6439a893c8263009448e80f50e8e1eb479840f781ea11840149371004a03d40158017003e00a40f691f912322474481918b06da3494b668922804b09a410580f50056005c00f8029124609cc012951d22820cfc37088ff01d224f413586ef07fa24d43df918b01ee1abc098892484d709a407a8025067e1b8449e914104e6082c491951d059e240c00b80b708c2101c2028323078a1c44b2c81e9120e136c29185411249009613980f50416248c37282cf120609a400b80b708c610240158025003e00a448a8cff0a46462c13582e70782483448c8373154a243a135c02b0052005c00f80f50416248c3728cff0a46462c27f89150f0a1ecc49e80f7077209aa173c27301ea082c49186e504d23cc41fe83490e6a24d43c8893c84e703d410589230dca09a400b82cf016e1024201802b06ce0e7c1f98915121e33fc3aa82730406318c11989350b9217e4458426987f603d417386e50e6a09a2173c20b12450b3e07a820b0806101c49186e50a5212f2135c0f51e62524c3de8934841b1024202832d0bdd082e07a84090056005c203801f0052082c798826b0e2608348c587a70d8a09b636d8934841b03d41359083120e43b44928121078e082c88285350e26083412a8409080e1b1437186db16321bdc49a426b841609a679880f5127a1e3ca8289348417083407a802b002e007c01487b30f7e1ef449e918b126a183419d86cd01ee0ef447b891312320f0c75e40f781ee082a106c0f50812100c0158017003e00a4485820d06f6156c49e893116e209a43c287bf0f7a462c49a86cd0c021bc446d88b522fa09ac49686e31242187450085c884d7156c49880f506f624f400f866f27ca244c18b82e707860b3c3b580f7019d09a607a8f310f1e24d48a9861f124108364858463041a0cb430b8674841b326c07a84630812007c20287b3220a4ec48a886c881ef14d429d86a9124903d613480f711a21b2c13580f5127208345af426984d609a207bc0f704d703d4136890a81ef03dc134c0f5121609ac49c4213807a4d6a0a9c869295d03de07a80f702a61b7400b801f0132025430c90d482a703dc0a984890c325aca0a9cc5f16b903de07b836702a5082e29f890682a703d401580170462118c32b8269218e0ccc10940f781ea09a4231865b2b6a174407b83330916054c74e83150f82082a196c463002e009400f8029080a2b0455d8674862b242c172891c81ef03d42018017003e10145af8099089e186449c861512162454496831512620cb436a80f6842715d448740f584d203d4231865b0426192a2bacfa11d2650f4a2c40f5927203d43c28409080a080c3688575044a24d448789150716449c2fc8601187d1b4623186570d9609a4b1946cb9272472c07a461b936e17ec30089b88a83150457e45758c3615d2364c677048e17cc30bc6171241156e2048405172d134e18f8325052d04c62308407080a134c26b81310ab51aa620384050262136a334c6eb0b9d192e139890e8aeb118c20484030dba196c2e44333866632144c343338c9e19344dd426984d224e4199828b16be17e407a878505a61204244861d0c3e185c49689351262192c33486a91226233417388df123a0cdc365433388061014199938d16b90cce202840904d2456c498827d066618042fd89350f1224b2199c1bf1272118c2018017121e431c32d864f1fc2027c66743158c9624b2134c2d3121624e4134826b926a100c202950d0c1a236c8be833304d601f45af8489062a1152199c0f50f0a102420283170476) (q (ReplayFast.packedGroup 6 0x558caa28339047a1c5e08e813d100a22d488193688c5b190423684810802108c31692b70d262174430908d10d221fc34095450c86587411f8cf7037e173496c8bae847f4764849941d28da0eec11f8121036a223440c464389560294272927b02e6191432187168c5b0654b0f8d850c5a065467181bf171d18b634084e505a606546c780a508da100485e869310ba423443487fd23b2424ca0e862d035608fc093d071024e176a35bcff12bb10de631a86b72559066e05c8f2710a600dc031819b11524adc43388610fc621fc040827704aa15a445893a31cc9066e429807d08160654240842306f212fc228889f095605cc0ac8add03363bba44fc07d081606546d9889f1bd10de603e840b0902233c95b885d10ce21a43f189f306f258ca46dd6191c65233e03e840b032a35f444f8d8a90a70654211885328323032429c40b097e1204a0c840b08a2214c52f44db80ca136a458c1592bd203ea454c1951b49229e2078f74913f1a841bc48778d463072438c69b17ad216e3508bd490b31a8c61448498d462f6a1bcc19506f221245e487471cfe3b6c85487dd0fc221a443f86a32ac655142ea8f0510ab2ae4783876f1dfd2126ab6965f032a212442a868f10b121560ca956d2cbe215442ccf4d1b36056470c4855aada597c3518855256e2174433886110d21f8c43f9563215655142ea88591d52056470b485995723a443b78e8890ab21548558d8e90ab1f743f0886910fe558caa285d51b5e36b49358da690a712ac5c74849acbe55b45c78ba502b22f1a1bcc3791a822e1469488530fbe217c4244853a156341a424d2b719b9200e35b96b717c51c2e42e92b686f31c2c73f8bc91db6200c1bc8f048e171c2c5c78bc5256e1a3cb5b8bd90d6e2f4a385c70b256e21744d4879316811c2e6cd8d8f0d1e0ef4385827690871a8476d48358d423dc2418d5451e792036acc96b7101920a63508f6a901b1a1c35095991eee1adc7be47ffacb64e0a3fdc69b20711c2e01b89a90e150de631a86610ff65514a35856906f11fee1de8e7e8fb30ef4aa2458faa02163c3df47c18ac6357a3dfc63d0dee1d6c2f093728f7b4c7414691fe86f33bfc1bc8f068f77567caa2418f81ba58c47f791092b7e12640c747b987a64e123dbc69b190d1ed679983791e751ebe0df8d5c8c7b13d431e846a8f574e647a147998d0230523c8c6cd09ca54fa3c4c0a90c951dae86f8efa8ecf18d495d475f8d1e3dba3a3c68f1ea91d163478ede8e7716dc91347398d163b3239ad5671a1517362058bbf0b9a114c531473381ba1c44309472da90e163c92f470ba96a1044854888f0fb91bde30a85528de71e4c3ee46f18bc25732377c6a3205d1b5676f86d18d1e3cba367c68f2059154e859846a8687154c8f783432a0d1b36052939086e7012c13e92b30b8a12bc9d3865d0e7a0dca365c73f27a91b2623680b1231e1f942b08e0e8d5f0a2c02585bf045d01ae551865c802f005c03546ab802e2d1a354c01725b91a9e00b895e8247005c091451d802e1472095c01702551a5600b87b681df005c077412d802e04b2348c0172d8916a600b85a88cdf005c99c466b802e5722325c01727a5187e00b94728c37005c9a64619802e4bea30bc0172971185600b93e88c27005c8e145ef802e41ea235c01708d500b600b802c8ba31d54184c30910fa09dc2b08ebe8b9321ac2bac85f0dbd156e2dc94a325da15069e493708a7f09f40df85b924e20bb412090988a77005c2d48a17279114a62cf8521854e084a206d4070819136e44f92c2897b1d247ba44638d6e42f2230c8f110f5103e31a837888131cb42b487ff28d50d8e3918362880f137c2b18516880b1284a604403802e490c054841d083616cc29088a915250fde435929d10dd0e36a6985e107190f7e01a887d10f621fc42f87e10822103c040820701d90f6629e93f4878b1e4c43d43bd814600d4031846d080221f443d887f211a21a43f0909323b2558c9fa8081047e0eec090825f1086211c40c88bf0bb61624420941f09ca06d2064c5bf01910dfe1bf8faa8773158cb4d43b580c64234434944d238a558a1d9c5c50cbd096612c88fc87631fecaa2438d802e18d40548ab325a50b3e08d82ce87131af427e437f8b8a48f413f8ea68287050c044437b82fe12ac56e4373845e08b40fe86ed0d890d860c29522848f091c309911486932fdc0df8d40868b15843a485af0b82407c29585b7095e4d941a283fb0e0e1f2a1a2c3f70f8e1db4795833f8d0e3cba19ec7491d7d0cee0d6847d02ee4cf219bc49d093e4d0c57b43338dd247c2196d3bb0732064a0c8c6910eaa0642195c38d071228a2128c341044a56c2125c0170496094401642cd8f5e0b3218bcb0d21a22c2a18ac01724125a543bf430b9616445458642e78c065072167c3bb22b109ceb0c8f7f04ca098474d426d870200aa135c03110ed09a62368277272e10a2106c33d1091082e8158f6b0d36403a098c2430ced03de07b90471ef61a2482640f781ee3de433e8f7c81ef1a0c34a904881eb365476192c718d500ae36a832b0fb21cca014c2b5004b00f4988401f8a7a3db200bc0171e62009407a891d003e1ea46a38934803f005c798802518a6247200bc01701ea102420387850f761ec4098801f00520cdc01586e701ee083449e83b504160f64362871904d1) (ReplayFast.packedGroup 6 0xaea00fc0810472321c11c801f1ee608e474b8513011a10ac11c8f6f0d023dc42db8f6b092a462492c44958b6e16ac3458f7517be125423b82a729323d3224ac0a108da10049fb969b0fca3db42b088690f2652bcae984951a5116ae23685632d3636ca2c4c08f1b69125633184c7015207143fe919b0929023611c868108563dc47b785b70d1602347ba4513885608e47b793250d023dc2215c2391ea90a263fe88692d7908e6347801f1e5d02364e78238803f3b7c046801f1df60a24289858908561fec31a85a909de13b49b2946f0a3e195a215c04b089610aa2c4d2e9179d10ae054841b08561072289c28925d22f3c99387e710fa1b348149545263e40c2144c2891d8d10ae2dd85ab14890ed634d8ec885131a6c9d98ec8803f007c68c408d803e020464c8081190e020465b83b5011a14ec040869b197102361da842b11ee023414480810a250a262c480a924d6478434d85e108ca13d427982890aa648fc3a186568b13020465a45138d4632f2215c04b089657b2046c69b276602321dac08118690a3e0e2939e851302042368b7b1876332c85481c50fba1a8c4348cd52cae52ba046c08119862dec1d890a8803f3cac00f8efb264a587200fc08d0512007c7aa93b31dcd007e00f828f00764f441558bdf0fca42348ec81a710d211b49fa918f098e14f49158f6c851f2ecc73d89c28513023400f869b05123aac9748bf685130a2497493b317ad0a263518ec91d9a18d4144408d8102321c0408c990102007c34d88f7011a2dec31a85b725761622046c69b01020194236825b215200d459a87dd034e423443490a327ea0abc263922b197218d42db9501076a4aec39e910521d60a3cadd401f9e4e1edc7b787b70336007c2898f55264a3dc4032846d1d2e4f443f2908d10d2428c8ec82af034e3db4322876f114619ec04685d50856157a322c6971ee9144e3db819b003e3d542b184df00ca028c9928e971ee200ec9e888e306761f943f58db31c5a54cc86086452af2144a471c56309be00e40be93f7113a310c3f248bda062573c81e48a7a4f2474a3dbcf2b003e3bec366d3252c35066e0408c7a811b13cc91f9422803f02345ef808d17a21b34046801f0f6e5514351819b00760a743ecc6c9181d066e5e0819b17791ede43e87e7264e2ec2366c08d0f6d16263518b7c811b0194330846d011a00c42c4816d249a4d4494b933d0fca1fa411e908d10d21f8485193f500fe0eec16d8121067245622c4c08d003e19842c486cd1ef63d5c9d98f788d9b4ba47678ead27663b1a359c2db25811626018806508da16243599545090615842b492311eea1f9cae080af0b9a06043ee8f4d00fe0fcca5046b388da21f443d887f077a1f9c84687e128351626018806508da04ec0d484830ac248c43f395c1236a17341709218835321f443f87e70fc246d417091ae827755142b1887b231e423416c90a2811b007c330808108da02346478c6719120ef424195450ad2229c645408d803e0204659866102763b1c040866102760234634413b80ca11b42009431006a096c1de87df0fba2cd4aa2908d10d2173485194af27ea06a436682b10b1204ec2ed86b32c8622f2046c081276631ba00fc08d003e1a6c5ef47b781022de200fc16d00ca11b43db8031249a1a6c99e87e50fce1a5c43483b510fa3dd4a3684830ede007a046cbcf08da02343db80310d36239c74c8e0d11c62eda046c661011a4edc23687d900621a6c4738e968fb3020447b869b19121f6464548f7810231aa046c46d011a00cc3db869b11ee239e15588e727a123de74c93f711c71f9c06247b781021eda046c8e300621a6c6c882ab0119239e4e0918e91c7020434d8c40919f13c493f4403919e100a46fc6a31acd233e524845691731a846dd48ada082495c81948a9a4ae34b244fc6412c6522363508ede90a71a846944819905e0ae23d7c6a11ee50206ad380808c87061c9378efa8c671fcc435823e8c5b1a1c5f445cda11a21a411f44638d422f12230d5991e0507de6f98e072a8a495c6fd41f5806e2c820d7c5f90526282a040d3bd010106ae3478dac810302043b5419b881e2f0a09dd08d10d2424ca0e82b10b12176c45c8632827349ac6f6412788c25512040c0b9010102963478ee0810318b40cd80811c2a1a6c34090bd0d2638bc7358e6925b233e4b5b84631ccd0206316819b024e1a040ca961f0c861a4c2408641084606ac03e85cd014a1a5c04040a59a124b64768408180c6010434980d7014a10042d190bd10ba219c430908910d21f8c43f82770ac250fcab180810f9a04dc09d8139047a07dc2ed88bd117e22b4423856b035e4d2c0b681712bd207c20d5c1ab1ad206fc60c41ab8f5e306c96c8b86824f066c340819b032a18b4b0f86430082035c1698ec300ca1a4c0528401217a217484688690f9a4764849941d03ee07d40d581268c87365c34090bd0d2637d46f892d919ca5adc2318dee8c5b066c320846d080218b445492b70d262174430908d10d221fc34b86810c865514b0e823f1cca0fec67b927129b639ca316c64108da120420084230c5a01f4031869310324adc42e886710c2423443487e310fe1a5c340864328a209dcaa281370ac2587411f8e650b9a0fec67b92d9279639ba40cc62d08da00dc3498063032a1a0499187df10d621f4a28808127ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c79786c91e510a5614a838c884b3e7467093b719e90b3615c81b5903606d2102cf27040a0b34003838d067e18d4a75846d00763bbc153918f0d3a3cc41fbc3450ecd0fce60a81bf1ac90f665f981bf1a790f1625793650eda1f0c3e383f90e0d0e364468006859b001c11cc6931e59081601d800704721a7410282cd071a566443387ef01620b3c1e2812f1a350f1631a96b70f690e367e3803b071a0b3e15382ce859b1a1c2368f052b32219c43087ef10fe2af424185611e7217e42e8833d0b350816003868704721a847aa959910ce1fbc55e8f4d0ba2081211cd61d018e00ec0038693078a0b340584205847208121c6c38d06910f163f4886108c10ef6b5b85990dbd0be623693330fc221fc241869d0fbe1f9c9ca80a108023ce45db96c12a8a1414420862929ea382482c93b71cf10b3e31a95c729d63e92144c563231d08e64068f56840b001c3508bc50d42081411c93fb1db63b8470c859f2ad508e63508d2b1a4e56642cf8861265a21fc0bb869d2a8a33cc4548f74840b34cc7be8f5d263e5664acd8f8282e34c9c76d40d781ae05c407e41cf89d602a49c781cf2476139c23584d70e364ea206cd08d10d20f648ec408d8f1e29aa006d08b1015001e0cd8007001a027c169806701b20234099944f27e205b410282391d863a8425493f307e21584b378e1284730604743420582da019c764812f0ba24c6c39c95e6826711b43f287e910d21f8443094af058a5594a5986df047a0ce42c286d70b4d0366006808d01b22af400693f102da001c04f806702663bbc1f88f2709524fcc2b0966f1c4104ce0338eef0ba23cb208cc16d00c600f495894f104ee06e4278856103d204dc54740d987ee11b40318427014210043f287e90fce1f84430887d058a5594a5986df04be081c08e8999091e169407680d8811b001c0068b5b179d00367428f2b011a04cc77d80650076028400382d308da1004793823905560a9c14482f92a8a120c7778569075e0fc435283bd119a095412f820510120bac1579093186e1fcc3f3800d27ee046409e428985560a9c5e793250516112caa58fa107e20ba415790930fe61f9c9fb8de884730b4c144803b01621f948469093055e0f141678c13089608e476a828c878b00ec05887e5211a424c15786810d2e2f3c22582391daa410a1ded351058a05dc2e687dc875f0284236840126f21f9c057850510821994331909322d252ba17cc3c507790b360409124826702340038efb052a346479383f302660a9c77782cd07e2293a166ceef1e5a3cbc2db9499018104ce031803b0142001c169846d01624b8c8c787e50fd21fbc12a825f04ae15a42b188690fc252bc9fa807f0baa04749e6866108ee007c2ec866701d2138c27085030a0213244458893112221d442388e505f20ebc37c86d90b3218840998a3d059a28fa1f9d2d9242d0a569118d18851b3a2c81f42799aee1a2c6ba408d9e56001c169803b011a09e414a920f051a0a241538eee851b4c94907846d11a602c4146918e852b09e4003808d05a60a541449119033e53ac98d95b90d163c1a14ac03b052a0e36236918f01621f9484691d910d251b429e87931f921b247e742cfa64a2f3a14ac2a7179220b47774279811a543c00382d3007611b4058918f04f20a24146c7e50f26423443491d928da14f43ec8c148513019401d80b115d24b8c3f2879304be095c8469093059e476213cc007051600ec05887e5211a3d0211cc04b04f10236003808d1a320e3477d920f04720a2415395e70e763902144c38d007611b4058918f0fca21a439d93f5098e48ec798868b0ace40d211cc38d037e1cecaeb4157854e3442046c0071a32023496c8063014211b490b903f0d1641042bf80cd1cc2055c434801f27ea13a4263923b2065055e01d87e50fba2af403f91b11f41023696c82d315c606fc3cc401f88020a22003cedf03361a8c00f868f000e055c2409633051a0a840468e911d9639f4a4c874b07e616648f98bb915f63b12046c01f000e08e40ab808d051b2ee412cd44f0fd21f843f2886922ee1f4436b869b04b20b120abc01f08da0a742c38007264e1a8c8c885610fce21f43f2886925d208e434781572a8a30545c28c17181e0714935876f0baa4d542ae4157a5d23032003c68f003e08e40038157084a0a840408b61167e1a8c16c90930fe6423442f887b0dbe09dc2cc850d051a0a52212c01f0d1e08e40038ec701023b2c68387bd01e90a3676994991d45055e00f868f0472001c763869b0902161c3e886a30e6a1664a2787e510d2422423691910856055c7664007a64e0a743f287e9211221a443086a32c3a0a348bb84a50b0e11b48c8840b0902108c2128635000e01a406882c72116113caba872a800f15842368d691aee4adc2b18ce91ade41943b78cfb000e19d2212cd7520924c7c2b19052851b0a7499386a32c3a1f443f28869211216642c3846d2322120421581570efa4c7c6b341578c6a11b48c8856102ae01a48fd80d121a6467c14686ff07f259d20abc46d232215842368d5d0f821dbc92b8ab919ee001e2ea8429084a001c2638157034e1572215cd65263e0ed68168563206908e6347801f04723b1c1da83090eaa1d243518ed7140614ec2c38d0c84731a3c00f829d0fa21a8cb0e801f0b3211b48c88561067a42c4821408d8102) (ReplayFast.packedGroup 6 0x66c9f887e90fc2001c1018063272a46bc17081328a7b2f843508c1888c3066c9f887e710fa09dc9968599014a4b1c2b482f9173a52645d042f983364fc43f287e710fa1fa443087e1265a55a40508998814b14f4003846105f2066c05284610ab7019c77d453d9e561a4c052451383023e2a271c305032e50a2230cedf081f1a6c052c0a51e590906823817d1bfd07f6675817d1ad503feb0e80a5800e07f407f86610a7e001c0fe827d014a09049cd830525fd09060fe80ff0ab6090214acfd503023e3a120c24101fd07f62898007014a07f499a80ff040a3b6a0fec585014a03fc0fe8295000e16e414294dd03361a3c2718f4c852b1d1c003828503362cfc34791ff1a5107f60fe80a5000e066c28985a71ef205dc0c0840f1c6507f607f86871e021a1c0cd8b3f27e21a3c3f38f791a5e21f4aa2806927623dfa052c0ff0cc2001c2408423014a11840fe85a5052a108c003866103fa09f4024819b090214f40b694f109e2576400d8761037603ac30945a58846001c07f866108c207f405284810ab60a543438dcc8ab7066c3438b5a8a7b198434385a488c3029407f84610a26001c95985c50d164e9c95d8f74897b4e9c32c4461814a03fc102855a84831a1c7e5420583360c24347868b0979029607f8661000e01240cd842308c205b4052827d03fa4eb429e939b0b8a4acc37688d11fe209042608499040a53c459694cf25fe2b9cb254205800e09f41028de68a7b108c00380ff0cc202940fe8461033616ec0be853d0d0e3f522ddc423000e03fc33080a503fa066c3438b5b1b9916ae0be8f268b4f1a1c07f40a588c2066c6d2817d014a03fa230c0ff0cc2066c00384230d0e11840df81fd1bce00e405787e50f2635822d2c423000e07f40cd808118722cfc78041fd837e09f402485b92b16528c11782410b7a45040fe82eb0bee0b44310831b061e5264382446188c2161699280ff0d0e1d7a230c0ff08c2156e76d85138d1e03fa230c19b2ad21a3cab042398b72526207fc0ff1e5a001c13e823900924cdc2119325275a4e6c2e288d1162e40ea11cc00708c2562411c44618a2611840b6800704fa066c2c2823917e2156c7214585833614f42b5cfd702fa374229ec00704fa066c5ad869d2b224e8c997451388c2066c2898b3f1f9d144e0df819b000e352c5ad869d22ea35e2230d16f000d03fe07f84611e59140e1ac93c12b7d13a677b81811e71139e3518fa489c706047b544d78d463d1a25cd12f02fa451a230c4b908c23dca035d2b3097612cc98685c500d512e699284610d4240ea212c1811a7205dc212449589821b9432b44618c6a2afc0034151a9e251f207fcefb1e5a054407f85f90336001c2dc85d106121d242308587140642c43518ee888c3066c184874f0e7a001c2308ee921922ad4694446183360c243a484610d46410a230c19b06121d3c3a4873d000e432455a88de885705f40bb8dcf276e39320a8c1511df507ce0c0817d02ee3e74b498dbe82a31204b19819b007a001c07f82850092028420085b90856019459f816d25da08bc0f98461092a423443487cd21264764a0e82af034e05442ea93c902ca556c71b449583362cfc42e887b296609dc2868ee088c317e40cd8587167e2d8416c9093211a21ec13b850d1e4d10ae00380ff050a066c230842b1efa34cc96391ff1b7910ae0cd846d092a10ac1508ef6885710ac8c84495800e16e4142819b08da484ca4c94dd1fe212546b692c719d912561428481251a4c7c0a280890efa160c8c88a0d05be2952230c0072cd634621dec2a11de103fe77d80ff08c20ef47a180ff08c220d41dec19b0ba20c243a483bd0b0e280c3518ee488c303fcb0e8007077a1184697966b1f0d11860cd83090e92001c23086a32cd635da230c6a320bd0ef60cd83090e9205ba07fc0ff10863c0207fc461033603fc1de8b610d42129482396a9240a419473843bd83362cfc0038f7b2d524b1c0c08e35081e36ea07fc19b167e001c1de80ff0d423df4b5492c7030238dc2078dbc877b066c59f8007077a3de4b5492c7030238cc6dc840f9e9a051cb0543bd8336161c59f8b6105421a8c16c90930fe6423442f887b0dbe09dc2cc850d0cbe3e9c3a5904a81ff1a8477080ff000e066c59f81811e9a4b1c2078ab129320ef46db448fad6e1b7a230c4610f5e3d12230c48f08c2347a247c85308c359ac003444b89724d62214c02301f208aa213c0ab09e211aa1c6c0a908050dce2b18ea4867f13ec96842f9aaa60074357429f895e4aca14ac373273108e600384810846012413e95d9246e530a102c5d7053e29fc3058a84836b18dcb1c41af84962aea06cc7490ece15fc2e085af082a52aa003c19b1d0a001c236803b0d4208149ca933304c21f743f0908d10d221fca5793f501b213fc0bb9545071a06bc59a909302420eec0da9070835f11b499987dd10d252bc2ea86931e5a06bca698d18835f4c3c1538eef0d0e0be206cc007040a098423693330fba1f8443f84830d3a4c3c21184810bf201f422b86870d421a4c0d7846d10d252bc2ea908d007608e406c8b35212615ac1dd9071105e22aa11ccf2d1e5e0b3ca698d5c840b001c102838d052a00ec11c8427054e3bbc19f863508521814ae0442987e22f3c710959103120bbc143827505820c9c8459580884f1a1c01d846d231e)) (q (ReplayFast.packedGroup 6 0x13c052819b02a607b404f95dd17a907b60f680a50d0e2f620f6c19b06121d3c3a4873d014a001c31a90b1118616c455a8b8d0d3a2e2a0a9c04f014a054c0f6820517d107b60cd83090e920294347885882a7013c0528bc503360c243a480a5000e1a843518c2525ce2e32027c04f047207b47e381530d1e07ca0a9c19b02a6031c00382031ef61a4c2c380c50c9a15d20f9c06503361a844d48b610352161c36f827705c2223c90c4153817e066c23681f3013e08fc16289490fba17ec0a9423f83360b9c30485c883e7066c59f816d00ca001c2b681f3047e014c3678f7d26f21bcc42f82c5213a0954976423f83e6066c2b68b3f047e36d47be817b0d163d34a4c8f74847f066c59f80310d421a3c5b085871bea03cc53941f3833615b459f816d00ca001c040863503e6014c135884b04aa1f7442e88d683e708fc59f81f3160908fe31a86a10b0e0b8413541f38c6a2cfc0b694992792197c302826b0bf209542c389af05c216220f6c239009e066c00381ed051205b40bb81f3051e0d2414a88ef0fba1f84379908d10d221fc7f395450d2608fa1a4c00703e60a3c0cd804f04720a240bb816d03da11b4330829511de1f743f0908d10d221fc24195450ac208fc70786931fb90a560cd804f04720a240be81ed1b3d07ce0cd804f04720a240be81ed08da01940f985632a8a524443d96b510fd0a3e0278239051205b40f686450b490a260cd924d06961acc9a841ed88da066c59f96a90b4e07b4846909305121a4c340864d091e1732144c4a905b20a3a11cc5e1009e02945fb819b167e060496380a5171e184c5e341ed8336217443d94b30a1a09da027c2891f8e0a246a0819b04720b4c1a4834b02fa05b414a846d0062018c1448007010207b443f83d90fc211dc8d7807f04aa04dc5b783f117261e0c02741ed82ee05b424195450ac207cc1f893af03da06e472443d984720d240cd82d30696060414a80630512020443e887f0fce1f848da91af04aa0f64161925b16dd0d2e0cd803100c60284003820308da4e5492687e50fd21f9c43487e110fa4fd4a5791af00fe551411e8339023a099c41288b52206132435a84e1003e176a14ac2891a8208e41a4819b05125774097834b02da060414a86870ad619147c84295833608e414483492bba0d2c0be816d052a19146e643d982da0d24144819b000e15ac4778f908697066c9ca8fca86930a241a48238851308e40cd8289018d0a46003868729b64132144c23905220a2468d82d30336019c17c816d2bba04bc1ec82770ac23cd4343869d209e0fec9d181ed03e20d2c17743d988da4e2479a42f98336001c10193f1272a04ca148c5e1051308e40cd806705a60a24254828f833611b417c80a10a0a14342b48563296621744338869003e1f8c9fa94af058a55944f9811d047a4f32144c19b258e08e403380a505120604148828f173a184c7d042918336060496380a516fe184c5c0428f833608e414480a502ee2eac0b68423090257740dc812f23d6114c03985f514ca0a3caa2819b0142001c101846d080221f443d885f29661b7c36b8507094e1ff414885d70c5d0a460cd8181014a0f643099610851f066c0c092c7014a3e743098b988513066c03380a51826066c050840108da4fc43f295690fce21f413b85010ffa4cb425386d7014a0a245c2812f07e50a2600382030d0e18ba11cc2891f8e0a240cd82390a26120444f82891f8e066c285846d249a1f9c43e84830ac2018c3f487e1235e09543f28869295e17549fa84c7272a0a2405095450ad20a441478fe91a923f749358fe6852311b443493f5098e1a3c00f8d271eb213748d2428f814a001c24084231a82485414741c5838a1564148855c851f3f6c7f2828f1fc5142e1448461814a2fda144c19b042211841448239090258cc0cd850b0ada16147a68d2b02f605d46da8e2f27924b422c2c19b000e080c35083bd04b1142e0cd846d0302169c2548f4d05c214341629245296511861448239033602945f58c0c8513587c0cd93f1014a001c101846105123032230c2f9085702945e74289a72a16142dd4239ac3e118411c85a51dfa05b4052819b000e020423681770bb200c4322842b1fba142c14446458336001c2368ab111de1f8443f91a7090517660298b83175202a40dc80dd2c16557c0a0814901de2b4a2d2cefd033605f46cf423988c205b4052819b000e120401e85d90c2658cc5e688670fc623bc29e82390b49184e0cd803d02da02940038177179a219c43087e310fe23bcaa28bab276e303a2ecc46102da066c00384810bb258cc2f0856d0cbe4f243a586050dde36d469594f1135e533c7d48357046918163028f750d3a3de2302c6a10d46412a2b6c0630336001c2cc85b90dbe217443388690fde1f8c4f991b50ada46ba2f0c0a517a117662409633000e066c05292c708da169c5c78063095214342b494b310ce17643f185b9293246bc1708f748953066c2368277271212a22ecc0630336217443388690fc627cc8d782e11b71169e8bb850d23211186052846117ee066c00393951f9a3d547e586a30b7252647e84461814a1204211845108c2065c4ee4461800e066c05293f1265a166410184810b4e1184b19865f0e96169498785bb84b204ca2d3c19b014a4cb42cc848108c258cc32f874b0b0a169643b8be08b0b) (ReplayFast.packedGroup 6 0x12042118133000e013c03180a5090203de211837f1ed50336035819b019a06a407b811902f653c47d084f10e6204e482d868b20b904e6343869d20c1046606681fc81ef018c823815301ed01fe035807f2c5a001c02785bf00c64acc34786a3205a273c82140cd809e02940da800680d701ac064811925b2358a064c007266e013a035c13900c610ac02780a50336001c2408423036a03240358cfd29e203340d58d63058627f2066c0571ef6100c698406b806211b49ca947d1f0a411c6b98561271e033403590508193015c2408423019106d624092648357018c0cd824102a70a446b54139800e013c16993370233001c027806300ae0294240842304160e346b140c99be60e34675407f8d42013c05280070902108c3d5406b88ea39c2031c19b085600c402780a1000e11b4200807f00c6042414491b501e64fdcae08181090655141d785690a0a01ac3498647027101ae03580c90b8a4acc25993a08193415c9db8e7680d738146e38e090b8a5262031c07f0856066c27f804f000e018c34d834b00d60324b1e93810d0213a2064c06b033610ac031869b069606040bb804f084602940038481047201fc031842b03361a6c1a5806b02ee013c211800700ae1a4c34093ad1aea0464739406b833610ac031869b069605dc0be816d00fe028466e8d7b1b5a47ac31587bb1b4d018e027819b000e018c0c080c902a601ac9c08eee80d706ac02780c9000e066c03181811e9a01ac7b841ab80fe58b402780c9000e066c031818100fe1a3c0358fa282a703240cd8063030205dc03f8423009e0294003848127163e84b008d6304760fc4afd8f9302a61c6410883648193066c031818102ee05f40b6804f000e03240d58dab04fe16fcaee929129463bbc66c8465135d06ae0cd806302fa01fc211804f014a001c2409399035338143438dfe8193066c031818102fa01fc0278007019236f46dd8f4d0b8a526454a40c98336018c0be807f0355018e03f842b08da066c27f8063009e001c9ca924d06961f943f481a90d1e1a8c43487e109064fd4a5791af0ac2131c2ea8255207616fc3108d65207e410c1da86fb036a071203fc42b08da066c05084010cc201fc34d834b02ee032408491b501e61a4c24195450c8e141409cc8410c6503260cd842b00fe1a6c1a5818102ee05f40278423014a001c240813903ee08f468880c9047108f603f842b03361a6c1a58177030205f409c81f707e2293c68c42399a22084470d41f7809e1a6c0038f4d0d263b9486485031c3104e66cd8cdd0bfe35ea03fc42b08da066c018804f000e01fc08480f32b82120caa28569266e08fa03fc42b0336013c003807f05a64cdc1a581811f420fc45278d6280ff04e407486610856066c031804f000e08e42fc90c900fe05dc0c081f71f4208f40d486a32a8a08fe4568e60847b140c71a407f885611b40cd803100c649341a587e50fd206a443487e12a8a4fd4a5791af00fe08f41318716847304e4211819b009e02940038481271608e40bb8d632c2e08ee9c582111c6908e609c84230902001c052804f271607f6215819b272a40e209cc42b08da066c0fe823902724fdc1dc969b0fca15a443494af0baa07dc6b1904124d640ca0fbc007009e16fc858413983fa08e409c8007009e16fc215819b09fe018c0bb90b11b76362c0d486a303ed04e6215846d0336018c926834b0fca06a435188692a8a52bc2ea8ce3027237920fec42b033613fc027800705a64cdc1a581fd02fa05dc84d81b91b1508e6211842b0336013c0528007090208e4b6087aa8473001c0279337117237fa08ec0ab02390846968833f268e12642e3923c82a70afc1774133a4864e6414f9416823b037402b83050a0616842d993e282334b4428184650b6658e2084c19b00c6001c101846d0fca1fa43f3908d10d21f8484994af235e0b6c30180c481e7066c8da803100c6001c101846d10f621fc84687e1212647648d7807f05aa08ec08d83bb27f20ce418c86871031013e77d819b04220424027819b000e080c236813305a60be407987df10d60b14ab289f327ea52bc19c823d013e0474133811904b103ce084813305a60be40cd80c70212066c42f86df0b3252cc36b87e7289e00c4031804f09fe0284003820308da10049e486592ce618a42b08841277e09a424880f320fa221c256413382a604242408133047258cc084819b02661f9ca27804f06121d2450186a30d163ba2099c19b000e080c23687df10d60b14ab289f327ea52bc08e8339047a08fc7a6813304ce519c12cc7d7105508fe0cd886b0fbe27cc162800704060b8412c4239890258cc0cd820590be07ce36f81ed8b3242c20a9c1530336013c2e880c682a7066c02785d12c39042623080a50336054c063810903da1a3c3408be683db309c34d8be88213066c0848153018e02940f6858703e62f9c32688030dbd07ce052887083db066c0a980c7014a1a4c3508be682a7066c0848b3f02da02fc02780a50ba20c243a48153013e1a1c0f68bf302f605d45cf89e3175507b60cd80bf013e00f405290b106f2166434e848f1841054e027819b06121d242e88109014a054c0f6858714061a8c3458be883db0294350862c82a7013c0cd83090e92174408480a5000e054c2c38a030d4652dc5f24153814a118a084c1532c3a0294084819a82a7))) (q (q (ReplayFast.packedGroup 6 0x31ec1bc804b038a0fcc07a8182842738cc7bf81b782ee523c9f94183a7c201f40c1846104263b1c7b78e5f264e1a8c0bb87e514ae23c40db42138846167c350932d02ee38b20c1d3e100fa03f40c190290d42558415d91768307060c7b78de70d4612ac52b9421036f0a3c8184183a58e100a07ec189008e051ca2a818320ca037494581bb036e0c04af7841f064d03d69f094132b220ce415e908b11d203f4ac8828707e20b4c1b382e70efa160c3848d2314f2273452a84bf0f520f74536951310ad024663d83790096024407a82a127c235841098d0919f234e42cf81750a41084e16a93e11ac2341c0ab82128543012c1bc8c7b1a8203d69f08efb01ea0a82184ce7511e24152150c2a1087e513c3f48861205200f4350929f1d310a862398f2b08463b642cf943881eb4f8403780f520523b0c01e929f10ce1fbc55e8ef081eb00f47778181015e1fa43f3886110fa2d6c07a869d253e51acaa291fd1d9a15847588ec4847f3b6468182a11a010246025837918f60fcc04893e1047e35746b0830901d2419425294b310c221fcab4954508490c2618492c71db2336a11fd3e11ac23574037823f07da0c26aab8cdb06123382048d3e100de024421b86050856135c7b74437847e10dc8148eef1d86378c0bd852888db0a9c68b4437807a3bbc0c080af0fd21fac3f38861218221f407a8d21207902469f09257012210dc230c829205110fe76c8e9905423a8a21bc47327c210ac76390311db2158c8c8442ba58e100c83284a522ee3b64211c6a11d2d100e3508db281eb566407a43f380963bea100d5451f9103f631a82fb038213442f586732546157c01095f50ea208ea048c0ab06724f8403793a304ea23a40db80e101fa48e4100835f1f6200b4afa80910e8653542f5963085cf0ce4ac8949905ce3a3499481972c5508fe023814715ce08fa1f4ced91d2a0a8474f43c583da10421bcc1c51e15012e1bc804b2a5612bc9a2873d27a9012e1bc81c51e12012c99280d91ffe1a747fc40d98ece03642bf87490b820f1420d43b5854e3bb21bcc3b506f10f6618f84d4876b4924a95843f00de10cc2d783332392174a1bcc379075f07147f64379838a0de4992838d9ebe1a847fc4389838a31e21bfc1a51636240214fc63525f2284414f4379838a10dc785437388de11cc6a8434b85821dc41f493de86932be4148433f80a60c140cb8141284d0ce616083e705dd0cb62b284df28010c8643e889706e50c660ba82128613060410942f98c6a4d4c23542e787e252643a5923905b74aa4afb42d5830205dc67a42c5828e011c40b81e70d2a1ee495f42a3a472007c3bf876881c748b4071802c853f13cc24a8420852b0a7c14a8d06853f53c458f8ce0852b055c1098d128523062c46742138b3e084a147c74b153103f632f93c92725002e25582f7001603f2144c4f103162c5213bc1fd02d50846032800704ee39145fa82111f8109de2fc80bf013d091e279824684cf027c7df41f78bf2099a06ac2c3270a16a4054863503ee1d9c32b83150a3e0f4c210800f01a909a605482c329a603441639385222a1d9c30b42679866027c69f425982f2316a123c63d22aa42c211ec23d24b109060dc8360847f03740c2930a847b18549e0423b8c7a154a11cc5b7290e12642db9501293a521a108c0310675082e04f8fc283fb3fbc9c241f785864e1431a85a929a602a4508801f048e497490441cf93fe45320e2c0071e3106d691c81a8835713f42ca84a1005906a6b3e84fd0d7a173a0cdc0df01ba13f20a9c7130f621d6a09cc90905ca246a099c0ab01ba00b208cc7b122090426b3d867681ef18541c4875a81e702ac9b3846a819b200494340c98c1a2cca052cbb51e9902862298a0a8103521c47a865680ff283c3038a1280c7165401684a101cd013e01b937f0821007e1909115133d001e2118481000e0294027819b0856007c03f80a102124df48da806301020a8c9c082ad1de101fe027819b0856007c34d8007040611b403f80810bf216fc05081091386493407982ad02da120c34086970c9a193c2b0892b019209fc3288eef25da0cb452594f11b5903267ba91070e9a2a0a050c01f0d023cbc003804f010201fc68c80a91495020623d801e80ff018c793401f80c6108c2408007014a013c00f937d205601ae2e291892565007e236842b0336007c084924d01e6120c2b0816d009e001c035807f014216fc040817b29e23e8460184f10326533c11a89ae8143013c03f806b033610ac236801f021203cc2418561249a001c02b80a50902108c22b841d083616cc257808102f653c47d08741032502060358de880ff018c79b806b809e001c9598abf274e001c02792b30856066c00f81090b8a11b4079865f0dca2afc31c86350906158492680810902130424b849b15de52642ab877c803f013c05280070902108c00f937d0272007c031804f014a001c2408423266a4e2c06480f7000e013c99a80630d9d007e003804f00ae066c06685bf023204cc0a9807f04fe007c0b6817b29e23e8460184f12b66533c7cf8326803f01fc0a984230856066c099811900d60284236924d28fa1f944348d63207e4fd40e7801f0a6e40ca03fc11900fe3dc20a9c1190273018c81541338232001c066807f00d638146dd868b04fe4e8c7034119800e013c066807f014a) (ReplayFast.packedGroup 6 0x3d6a17ec5a909da13bc29d90b105cf16649b282b904b63d6a16ac6350cc2002416a94eb1db10b5623791910ac2159c19e8f4684af03c42d484ed09de02a4325853b020e18d40d98257059f0a7476c8f59057b4d9408f425781e2041c29d80a90c9609cc81881cd857216643b3816e836702a43258157262e3b8a0abcf7f053a4c4c2cc87670d464152083c8dd29c204f40d98107237e5a0c157911905aa46d2083c8dd0cc2041c130815700ba0af4971415784c2055c15c869d0b321d9c6b3410788de0b4c01a86410faa46d48c787e50fd2159c84687e10d4a232c6b095af285e4cc4a93825f04ae041a0d9c04b29c206cc32580190046083412985990366192c00c8023041a23740e6826105720af634e82ce8573421c97142a184a6192c00c802109d618d49c286770eea17ac10c874f0b821ba422c852b0a9610ca129c64b0046006401086350cae1d3c39e9689043313ac36284cd0866128c2578458841b46fc2f282c115720bec21c877520ce3a3c26691550c421bc437e41cd89d6192c31a87d5236a1f943f3908d10fa3584239805d28d656bc0618561055e069cae786770ab25ae421689ab0f4e3d1a0d9c13d11ba3e7455e87e90fc200d40d98261285e34720d9cabd0fca42340d895af055e46fc79e41b19a8a5a0c6b7413d91ba094c04f413b8b324f24933411b88e60174018813a81e3046c74240858d423d32030d5ab013d017e237916709050026130803b2b2e167c970886510ce085c996800900be018441187d30fc60a9c34e8219010a0cbc078820d027a183c4028807116a20dc2ef86ad05f9046e793811b00962f3a0b8c05b2145046e0e68c7b009619840b885f904c206c4149885300ba4d4403492e302de046c76c850f0e9628520d8c17104c217e463d803b06f2012c31a81b1285e1f7484695af055e19dc2f695a88363073468c417198f607341bc817108de158c0d891bf055e06cc1509079211a21ec24142a180760c248c741b38ac6137c8df82af0bca2ae43b1803b0c6a267cb41846f0a6a027c689805d20f20cec3f987f71c3a1f9c45093f7157a15146cf8eeb034e499cad695f4836305c42b1846f18f60734025863503620a4c0d98d611f963dbc12d9327121228343f292f9211a56bc15793850a9256ea0d9c03b0906463c43f829d253634ba0d8c63505a6358426f856308de00ec33083b92a8a524443d887f211a0af43f095af036206cca17825f04ae04f48de82b882e331ec0e6837905420d2c8df96830bca0abc55c817105ce56bc4ab8b508697358402e92e51edd0c6612d829d00ba4b8a0b8cd412b5e1fcc3f3817086130a7468742e79abe1dbc46f8d28823711cc01d811b053a463a16ac7e5211a56bc6a042a1839a31ec1bc82a10ad2027c16a96830bca215216ac6350076358423988bd055e41e43f987e701621f54a7a8f4685430de40e68c7b0cc23cacb4182a0859b13348aa42a185a6027c689811b807611cc02e948528d621f443d887f0fce42343f095c10186428ca17811b0776095c16641d18f3629e20e6c379009607340e882e709be158c16a804b182107460e684df0ac611bc1bc8c7b007618d416a8f2b03a21a8415083b9231e120c76c887d10fe1f9c3f095c1015e02140b681371b363b6c70c805525a2090406e80f3021a0e649d542d588de01d42f28ab908721d8c263854309050b1630a8656839b0de402582c5039a53846078c110bca2ae43b7884917bd07361bc8c7b058a5384794807511c207342f28ab90aaa10e20e6c8e1034e01d40e68ee51c4a096c16a42e7a9c2118a16ac17709ca46ca162c37929c22232103c28f040d0af6239908d108a2794a1b42bb80962de2150c06900b647a214dc3b128610a5602e8068851f06b42b18882840f0ffc01a805d0146158caa2888310fa21fc1ef81b10366217c3f094b5082250bc253825f04ae081c3e74069876242e2025cf1900d2012c147829527c21a847634295838a01a4759428f837e3a5a034d41900964c7c14a8c7b0076012c1bc829b264e1fa43f3886110fa4a7c9f08069015246dc147883120510a6e02581bf1dbd0a3e9a183b7051d0a561bc804b052a1a849f088d51f950a560df88d51db50a3e31a9441241a4f5213ac1c51ff1094e01e95c704a504ce02181d0808f011c099423f804616520e8d59b253d071e3b3900c835707147af40fd9d023bb414d8edc81eb3a041da8c78809750640254091835613f424e841e80973c6404888dd01fa0de40488b2727c2012c0e380f51ac235040e893171a0d074611f8f4d1a020c6467940f5838e03f41bc8091164e4f8402580f5052a35820e3cc3501fb024446e80fc830739d418481751f4903f61bc809101fa571c9f0816f1e5503f602583790122060c07a8b2727c203f40e381d11b262d6c742825388da4c520e8ccb70d3a320a0e3d113188a326405787e51f9223c4723418380de18d432581c7004200440118183028a0704951418395ce23a48b68e8f04a503f63b3857f0e920fec07e87cb063e1b7438340fd8ece15fc3a483fb06961f2c0e886dd21aa49a207ac06f008e051c0cc91fd15ce09d49858021004e036c162409186f2012c63d8091030603d407e428782fa0cb207ecd5d27c235846a092c7050e03f4683859f262e16d4996428799be4c5c66d40f586f2012c07a41838122)) (q (ReplayFast.packedGroup 6 0x4f249a141078c6a029c9a184f900a203cc21086570dca13040c68106827b17ac2cb81ff0211041e96d85eb0b2e005405b40438012012c08380bb02da029c31a93432bea185432c86e30eb60be409781870086437c5fd8b8317f2049c5d4404389fa12742cc840b008606a48df85e5055e10e402d841110ba4234a268b84820f002405d816d0012029c31a93432bea185432c86e30eb60be4393812f09ba041c09e84fd093a055c8df96830bca0abc21c805b02a251348468fc710f608020a8c1511a85055e00480a7268618d4afa86150cb21b8c3ad82f9025e1c9c083813d21be06d20a8c7c10a2e226486087e1110242e4aa281b0827b18d407984f925b645542c58677055e04f4239805d21461fcc3fa88970fc242e47ed84071fa904f66a18d4513de101a083c0a70c6a4d0cafa86150cb21b8c3ad82f90816041c0d485e511d62ae409dc61d0f660bca083c6350cb2166401a841110ba423405393432bea1854371875b05f204bc26e84f925b645542c58677055e041cad78d1a820f00d4208886321821c9c2068407094a12ac1a18df91642339a07ac3d32209013e02e8b35009e069c09d40f1a5b64d0a06cca1b143a0da450f40d5a9e2368a058c23d0cad018602e833a80133c640e280091d66002463580f100c2179455c8635133e0d2c00c84392b8e42c49ea873d059a4412030c00900962ee400480f100c20b9c7634061809618d446e80d501b2571c9ea90b10e9e1cf488c80610b5e4d94058901f095e00840088313094610b44cf833481b3538476391b50fca1f9c846887d01ea0364a35869d07ee3b3206ccec70d3a036468640f581aa012ca708b271a0a3844ad79469055e0a8475740d5a9c22374593863508164f54858874f0b32173c36f932d0b16217433b908d055e56bc67781751a0500ee0e2804b1801002602581c50012300401d8009057502c631a934325a6170480f406191ba18d432584eb04a60a8401080190b8216bca77815080770024078804b0c6a00ec2f28ab9133e0d2c03094eb01610186b4185f900c22f2201dc0f10012012c07a81070076035432588dd01633b64486403b91ba00ec5938ed901621f9423181c6820f03d401d80f10012012c46e813d02ae234c08388dd164e02c43f28bab170a23c40ba8eee838f2e2c5d6948917dd055e31a864b09d6094c1508021003253bc5e485c10b5e054610c873d2c6d041e46e8b89183e2fec4698473231e1a741fb8c2081eb03c45938009009602a42d494e10c9613bc27680d501ea11bc08386a117ba4d943b392331eea2e442b38150820f2ff45f293650ece1a8c61240f581e2012ca708009164e03d431a810717ca167c996817529d63d32083c29d03da1f4207acba70d422eb206acbe30d42307a004c00907120024078863501aa17e48df96830a76179455c899f0696006441e84391176041c07a8c76820f0abc01a81c50c6a1984084892f120a245c11b82430bba242445f825b04be2b3ca258c2c81eb179455c8635133e0d2c00c8023237e0abc01a820d18fe11bc61a805d289a423442e887b0822120c2cc85670ece32f206ac10701ea0354078800908de2c9c01a8c8104c2055c06c869d187a5aac63240d98ece17042d7901f2686004406c415798625aac62b40f58012041c07a8cb6820f002407894e105ce3234ae386a319a5035606a800901e2012c6408261185611cc02e8035285e1f7484690a3055e0a8463f40f584c2167c4a48c2a81ab002407880a90c9632d2004c0f1020e002429d80d5038a18d42fc80f5006a11bc46e81c702ae463a0e3c5671f6606ce39d8ffe81eb11bc01a809f29d63b648da918f0fd215842b387e1067a3554a188f7481ab071407881070012035407a4157854e4ecc7c440f58c6a3fdc325801100463be4a8085b70e9e1cf421086f12749035629d85f9006a18d404f82fc8013041c07881c501aa002407a81570b520b9c0d9415782ae073435083e91ea21d54548415789da13bc7dc8f6326ca071a07ac46f006a237407a91b5231e1fa42b387e104d23fe413082b9285e16643b38d548013198400481571ec60a749898599038f1a8c0e3415784d2027a06ac10701e2012c0e280d50526055c0d982611212192c3508f6083673d8c18c8d5282af0714054864b1ec21a8480340d582ae041c01a80f1038a237407a91b50fd21f8406a827504c250bc68a40d58152192c06a8fb682af041c07881c504ae06cc0ab425791ba03d48da87e910c2565c8038789013d041e078804b038a18d4593810704ae0b3c29a82bd237e5a0c2f28ab9133e0d2c00c82c90872090c45d8909065e241412d8e2a857b0a4c16a82bd05cf571c0b742bd964e0af41849342857b13b42778635057a13b4277846f006a46d4173918f0fca1d9c2b3908d1aee51a473a42cf81e2041c12b8635059e46fcb4185e51572267c197834b0592090c484825b1db50d2e31a846b0c2e4ffc3b3432f806a18d417ed4eb1db246d43f4886107890b3e07881070096095c31a829302ae0bf4130890908d6192c27784ed059e073217ec2fd0613242412d8ee485fb192c8184157809600d417e815716424c5c69642fd8816192c22c891e84af03c40e2810704ae16a429d82d505fa1a840e68ed90eaa2a4476d41cd84c2073217ec5a909da13bc29d863505fa0af614e8ed9057a) (q (ReplayFast.packedGroup 6 0x2dc055809101fb09ec9a085ee812302ac004882701ca170c96d86a9016e02448b7933701fa4e8c17981e308b21df40834133826604ec5a2837d16a902c605885670ac63f649968cc6816302c465f932d1fa504ee1c58385167904ce5918b3707022caa083cb4316620e2c5b240fd9f3a4e8c1798fa51066078c2b3845916ca1e6c5b1400190fa21ec3f3908d289a000402e80af16ed039605b865f279208b406880e1858206ec13b40d19816473c19440b78026009c07080e5045608cca60827b18163a3c3bb4091801218d441380910b864b6c58a94cf02d23fbc1ad8ac1064e302cad140b18ad237f4666932b1fbd029669c8d3519c24cac617404380124cdc41380dd030a010c04882c10376170c0c793848143170c112912b05e502462a0865e80770b0401d4087a90653140a5408187aa5a2c594404b88b2288451d838b06e229a48e78a4280870374029800b022a043422c90fb0866007403b8c0b045500ee9c283c705d500d61609385078e0bba005c0dd01560c1c18192db0e224dc49a0861b0cbd002600583af0012012c00480a7268600d40219037007501e602e847d285e1fc48514035801255b400480a727aa18548589343006a01e486f81a880f3569c004400b80124ef4005404b814e4d0c325863527aa571c90685eb2ced00ee025803a80170024ab6800a80c71d4432e400b838a002c0218e80809b1c8c1af4043808600d400440438012029c9a180430bca00ec55c804d21624f5409d88ea809b013405280d0809b029c9a18075031a06c2021c0430012029c9a180bb2162061c0da404b8c6a029c123846a8087437c004400b801255b4005403b8c6a1794b3b400b808600ec004800b006b18d4053846b0c7a0242005c00b0086071401a804b1e1a00240e28635009a16dca8094870e4e1294787805b86425512026c1c51a2a3c3c14d82071ea1012e0268f0c806b0714021800b06e600d400490b10b32012c8008d4f00b6400c9d98fb5112a104202dc03504c22cd40d695a71ca5012e021800b0012071486f804a809b345478882951e1d012e68a8ef9040e3c3a005c1c50086012c5e580090016014402685a90086029c0258635142220e422b858f0471002e0e280431e1a018c12d81c50012010c09780fd009a3bb401a85a909e6029c31e804b0c6a01e48aa86570f7e1d0c0ca93b1001e016c05b8ef902da5a3c3ef87e1112e021c40f887f001634846eb407985260282031c1c5008604bc7af404d809a002402181c5038e16a4b3e8063025e0e32031c5a9014e18d411c85b7016101360e2804300962f2c31a81c50012010c2d4812f01fa071c0258edd04b601341b180a7032a38a403186570b32085c77c406381ee1d0c1fc831108a2550a026c4dd014e3e547c48f9d1c76085c2b195450b32598443e86571b82225c393804d0a2e05b40f6404382ae002403180790086012c33780d1020d018e02580430012018c04080d100f2041e42d8bde81a3029c9a18635039902060318043001202940838080814b029c9a184f909f618d42f2967722aa04f432b408180c601e4021804b01a2012c052800908b2061c5e880810d4604ca040cbd112760a4c05393430c6a04242f592db0e864eac74686eb010247bc5cd825d06f62ff2052c0a517c104ce5ff8c2502663082100cfef29fa0d7a09ec743027a4b6a068c08517dd018e00481c70402014403a80a72686065471480d1063e018a100c009014e4d0c03a81b100961164a3c83b711c1071eb2f8008831b029c9a184f909f645549e4415188b22982052cbdd17ca04cc5f14081960e2a6c58885110a7901e60528009014e01e40408051053d029600480a72686010c0ab807909e618f431a808126ca04f4396409185f20632040c04302a2055c03c8009014e4d0c26e804b0c6a02440e6829308b20204b5c8b0f02de18147a385690f1e2c243358b12812318d4053934309e618f4ae7876f0cea2b042f582c90d8a0f0c3a18c610f890206b0c8bbb04c2236c0528f7502f2102469740798012010c0a88157038e01441008635014e4d0c04085c12d1a024403c8109085e23ccaca42018c6a010c004968d014e4d0c0a8967d02ae02c42e080512cfa029c0488079021210bcaca93c10e3a1854100409181221c7430a8ac1040319e4164831b07861c1c3e2858316ae05bc81e41c782ae05440218009014e4d0c31a81cd0c6a055c0a880430012029c9a1804b036a195c30a84fd093a071c00781ff88b210ca0f6c61501ee13f40cd8743093235c20e3c0a7268618d40e381cda37e17940d8824d0211071e05393430c6a0a4c0da86570c2a024403c8109085e282cb0c8bbb04c2236c139828f1a5d055e00480a702ae01440e3829f02ae002405381c714221aac9a180750e5a265ca2041c782ae071c00480a72686054403a805101221c7431a8ac100c60c7c71441c7832a00220abc009014e4d0c0a88075036218d40ab80a7268601d40d881b5279106c62f28ab908721c742a841578d56055c0c6c659226657d20abc009014e4d0c02586350ede2ae42f5823b0e86195c36e87c30a8e19fa0a8c63502a206340ab8009014e4d0c0a8804325b6162c053934309ee18d427c8109064a135420f41578c6a05440ab818d8dc6196a0abc0090096029c9a184fb09f205448aa8107138a4b6a0a8c009014e) (ReplayFast.packedGroup 6 0x2c5210cc00100560a4c00490b10b86209c11e82190d5203c41b1421985363e647a6821904d31a84134423d8012000401590b10b86209c5658f4d01e22c6c10cc96113a500ae8588001001200ac10c81ef860618d464b8ac71c524d042e193d50dc208f40f74219801242c40158225000209dc10c915f016e094e12982b907060ddc52042b9943a0db450f425393b2274c1b589da843342c4004802b044a000413b863504be02dc31389d913b60dbc4f540b79f323d3415c884c8057000400480530c6a42c42e28827005604c4115801d016e213a098c9ff068e04c2015c0092162000402985c500560aeca6087370c2a1c4c10c94fb04a50aee06f811508b2126448f86a880570004015818d05370e1c14d89db06fa275a015c001001242c413b8635040619043c2825f159600aa13bc5c30b8a209c96d800a81fb02a431a85c3104e4b6c0dc8fa90d52533c0b28fef04ee004c01382bb061e08948958b590f8a3dd407e81eb152e0b9455542bb84560d341a38b590f8a03f40f58aa71f4900ae0158f991e9a0ae63508b7481e302ac07841bb82d60ca40dd962885430a0402480172c5209dc0d48166847708ec3d4879715110a7e0f5829b943e59fc514429793b627ac1c289d284b7291c52a836f14f509660d2816d04b2096c30580d0849b093450a4295943e1e7c514429381560dfa07ec0fd1f4909de100871f06b62b04193423d9582459433c4085894a021206cc23d01b109d6560829684e71ac4531426f8f961f0c0ea8fef2c2646aa134c6250972313c0bf8cc083fb49840b58fef040219e41ad82c882d305940b4926122ca07f212fcfef29fa0d7212ec25d16da1ea45aa425d8f461e843cd8b5284b71e747e2901b2aae378212cce031fca334caab904a84af2b5c5618ac906de2b12129d0e5121a45740f5424d940e0f6c50441f1949a2a1c1b78a5883d307a4b4e81f0848f28541df8a12821b0f4c18a410580120414959810c848713d4b1b421794d2299c3c38a6a841b3e940a5821683d7280c63d41338efa2d5c0998fa4821359ac03791fd239209c4084842d2c4258a2042c1eb010a08f41068f98847b08f41b89470847b28dc1be8a40841b3d347ce89f10419021606c80851f3108ee52c878f14b908e63c2845913ea299c4e593d914bd08de0d4963106b608020f7c1ef1582258c33c41ef8dc2054c0f7418d831a3e6203fc07f042718343048a80839b3e647a686a1039908361de8c9484172b04164867883db1f2c3b692bc83d7073465795691f8507360e695691fb627c47ea41cd999227c466041c79ef232347ad82131a5d04960928f988263134c0988296836b0facb2783c7270900ae4eb89d913d6276c56b870f005506a61e983cf0cf1063e0a58fa482634204098414b831e052c663418f830205d4736418d89ce3d3209ec459161904ee658901b1bc24cac7e241259cae0964656410f841632ba086cb73036900060008f1880874b6c0b240018012010c8588001034a04340808225060600ec9a080f90d21043619c8009008600040d28053216245bc99b88270276043c1fa81df26820432087c009008600040d2813b00a64cdc858916f104e0bcc13d826f268245ac086c113016f436c052c33303fd0006004810d014a0b041f380b7270a3fbc00040a58086043458d8009266e42c48b794e1014a0894187813d08b214b2052c04300120d74052810d163642c48b794e1266e00041fd83f5268206a40e64001814a010c0868b1b001242c42e1916f29c24cdc56588b3000209ec0928703031d000600493370b3245bc17582af0002158434e8fa50d8e4d4c9448737099a5302052c043021a2c6c00493372162170c2cc916f29c20294112912b134a0c341759197055e07ac2b0845900022b34556836b15b104360048053216204341108225007604ec1819341005a0f5c99b818d07f62b1c89190db021d063600490b1021a089417940a5a1621664004916f0086538499b810d1636063416083e7270a3fbc5658f9d014a071c09389f11c7212ac6bf418d808642c40868b1b001245bca70933706ba063410683f52682073410f822718164e1c9c2910507ae07b20e6d337039a086601791330c2a008c11541cd839a085e59d8ab706ea2aa2106cacb039b3e9434e88b2831b010c004835d216204348b794e1266e209c1fd8acb1f3a08340e6827b18164d040c641cd8b320732106c3fb21621664004916f0086538499b83d7039a09ec10f822718164d040f6c12d03fd073658d82eb055e02940008563038f2fb46e18c95102238fa086c00922de4cdc19c80530276043422c81b5927645aa0d8c76f0af21f220d4cc0b09a207fa0c7cacb1f4a11640c741258c6a2bb42bc83fb024a302a0c7cad90f522b820c6c7430e6e1b140abc4cf03fd052e0bc8c64827b53cc57f413b80a6006c01380db181608ac18183271d1e491a021c66f008503f62f38c5102fe331a050c0fd05e5021e0438105012902060408a38812357bc219400b81ba014c0058b1521b60452021c00922de010c04880b701410346068932d1fbe3f646e9810788de0ee2000c0a5000251aa070c0e501c22a7a072ccd3013e3f92070c5e701a3333464f8cc715f62df205bc31b007644fc112865e8143028432f93c92282034417940918012209c05b80e50b864b6c070800901ca))))) (q (q (q (ReplayFast.packedGroup 6 0x166401d863507ca0fbc0318091062a09d4050813915e2056c04540a1860a0292048c021124e24040ad83050121018e00c800107de0f9402f8009206e170c41985c50b3200ec31a816d032e03440318315011609d40a180b1048e05a4132819a80c7461c49b405f80320fc40004019800240dc2c18018806b00d47a98e2b00be3d6201ad32d19124cb4a008c408033006401d8009000218d401a80630cba1cfc05086350012197481b947b0022008c0538c55046604a41d1890080c700640048001206e00ec01a85990b8a170c03193d50e7e00bc27e84a1218e04e418281970121018e0048001206e17142cc80191eea00ec31a947b0b52008c053813912362434a6581cf05ad00ee0048001104e18d4055934309f213ec96d94c100c500d600c8009000240dc31a80350cba1d4439f815d00764d0c050c4fd093a1264959845908664f8c03b8ff105fe27fc8d1403b8022008c262822f13fe441201ac0190012000481b86350b8a00ec39f803529824d0c24e96770cfe002401785c50c6a431c05091110636040ead6820a814308ec882867313fe04fc0e38143020500ee00485c508b229a453087a514a500d6a7d88888033000481b8583000255b400488270c6a42c42e180f127aa00043659037036200640b680350cf20b041b2803b074a0c14094403b801207348584035a20a20fc8b1803a80330024858859900021b2ca609037266e074406880df00124cdc01a82f30142302c00c815683a306c400490b10002073636594c111124d0c25080a1801200d405041b1801242c42e18001206e1c020cdcbf5180e30141968b9482d3407472c8d591bbe30244088cae82bb446c8bd822c82b7056c56d94f11136376a0adc1290ad2159c51a911f0ca904a60948c6529e236320a1c1430aca15a47b34047808e2592047c08f038e05bc6d841439eee159c7b2413fab760b844b2413981a209140948a3518ca4cac6c6402b821200aa085c3f1074e0f3438f808482131e9c3ca8a88820729e43068a0c810b0fc416d404785c20b64502402b83a229ea000c009017242c400485c30056012408180470c6a00048958c97010a0416a63908a810b002403780490b8644ac2e281c5012a087cb148017034a2c6c1bf84bf00fa04b44eb89e91392277c4f08331027d0006858802b008e00040424103a1aa01bc87b8094810b00242e18827021204140a28009009201bc2e2810b043e024c04284330246127c08180e68217041400485c300de570c18688270c6a531c009908b046e2c6c12f884d15963d32082c00900de01242e185c5104e18d404a821f020a042607881a4820b01240f38085035204acb144103843e170c413863525b60a82043c06f009200b42029342810b12fc0558b1b129625544ad82e32ac1011e015806f001201248588047010a050c1128094810b00ac02380092162000402485c30b8a18d464b8147160207540844047805601bc00490b1008e08948fe4047801200ac85880490b8a051c9ea80472266185486d80210225011e004802b00de040c31a88272162170ca638047000247f49ea90fd21ee051c0b685c503621cdc042802103364d0a042c049010a044a023c06f0092011c06e821f046e021a081c0090056012485885c30b8a051c58040b78c4e2b92052c0130123014c08a8459285224ec874822b003a0242015c0092162170c00088270c6a00ac05b8c97014a0694895813103aa004c47081032c610296000802b016e18d40ef90b10012014c09893d503de08ac00e8023014904060808012816f00ac31a80092162170c2e28001104e190405b8293034a4b6c3548eef020a0c3c112810b02ba2be412187250eda07c4126813903d61e6c3d48a5a82730a5412c410b816e42c408280090452209c31a80010b8600ac0d292db0526186c03a810b037a07f2085c001001242c408280b70526186c03a85c3061a0c6c18e830f1dde209c31a802b034a4b6c354810302150346068813a821705ac0eb826f0efa096a082ceef2162000405b82930012209c31a85c30056069496d86a90102056c0ae88e1046e040e7f7820a816f00ac31a80092162170c000882701d202dc18181030202042c08293d501e2097c09c891712360dac4864139801218d441390b10b8603c42e2861b0d521bdc9a080f703521c1c11c41058012089431a8f4d0272186c9a0899f085e28841708a0a816f002431a90b10b86209c078825f01b242c49ea8001001200ac2e188270c6a3d3407e86a90dee18540cd80b681fb246c171890c816f002441390b10b8618d4078805302da171400086a90dee185407b8f9d039a5304252849d0226074c0f081050ee227e2052c00900a618d42e185c5104e1aa437b861503360294089402b8c6a002485885c30b8a00040158293016e44ac09880fd005e1aa430a822b2982007424e81fe81fb002401590b10b8602dc8958635000204c407e816182c20cac51e838f143505864eb89d3071627aa07ecf991e9a09a407e40138026585207ec9d305c2274205bc02b0526002431a90b10b8617144138219061a146405b86a90dee03c430a94c103ce127422c9479232d02de01590b1043214640048229044a0c3c00082932bea08f405b829703ce2c6c07e816102d108f601590b104320024112830f0002094c05bd5f50012063405b87c50eda) (ReplayFast.packedGroup 6 0x2ea61865f0b8616c42e2800105d653fc9f7800b06361c0c5ac813d01c9002e000865f0b620bac9f794ff29860f5c2e185c50b3257d4009808516b23e9400b808f0b621714005818f153e0392047c0e10275005e0b680d100a6040493082d08027004c32f85c30b8a000400b94eb033e24cc3698469261a54e4227808f07ca0fc401a80e30131023e32f85c5089e000494983ad16b208940da40178026533432f85c50b32023c01a80a507ca0224058962901aa005c78b8f75081e04ea06ac0db09c5005e05283e5299a004c0478035016258a4024865f043e005c2e1883300025904320802b0f1603c407f80d515b500ae0f1802a816302941f78013011e00d41f2922d0cbe01242e295d8814b5334009808f006a197c2e185c50b320004052917b044a0e9c1d6936b032e2d6432080b0814b5334009808f006a197c2e185c50b321904052831b0e06040c04880b181623c5a081c197028e2e4a052c013011e00d4024865f0b8a02940828102816303fc09d40a58cbe170c38040358cbe000494985c30b8a114c0998a69014a294c4199641006a04a4a8f8007204502963d180b0811f197c0009293299a170c2e285992bf60fc4a61845302721e04047917b044a2d640d883ac811f1e041f8808f16b22c34072408f87e20ba4042d1ad0e05004ea66865f0b8657d4000801329d6067c499819b0da611a498686390a5e126ca9c80eb059602141f783e503ba3ec49a083650c360eaa042c3ad16b2089409f8f748027197c2e185b10002196c234930d010a0b2c05283ef07ca4d04047801282a3022493940a5810a000432d90c30cbe170c98684690b6217142cc87010efa160c5ac81511eea01bc052808fa0de25a42f740858cb618e432f85c3261a11a42d885c5000257ec1f894c3027204b404282e904520bfc9f782d1268210e424f926080270004b20865f0b8620cc2e295f5008e3dd401581dd03c607943c5921b011e05940b38393002506d6586903c82730fc432f859906361c0c0da82eb2652042c1d38b5906ae04e20dac31b06460fc41e4910d07522d640d8c189027104b610f827b20de302c113812d15bd04260848a7d0f1e29e2046c08d14cd06a62fc831680bf433402f41a3814e0a4a0cdc1a306a505ce21e8a7482d30fec550415b882a27520abc7ad0f2a29720a6d2ef214a0a0c11641459952027c7dd4143868e024c0f4413388a62882000c1c500023c2a098c04922364444a3a834f012904a6533860114c90466a3a95c2820748b4aec40e380920a0410f80e32c510266024809923aa48b204dd11b089e437486b809a81fb012435b40f181e2328c623817318b103c6a788da0810f160c099406394d228ec5358a530e1a1e34136400d874e0204006403594d2299c3cd8ff3201a1a847ba40238102089458682eb049e0c2a00ccca5013e3ee2006cf9919263e547ce8f89001300f4ace40018012000400685e515721c4c31a899f0b72209c00c82fb0ede08d431092ef0db651d44b386c4803318d42f2899f157216e48df8827220a046441d87b32cc607b41418235099e2b7a006c0010c6a00242dc865680030064006806f0012000401180350e921d5404340358002571c004800d00de000401180190c6a00d49a1802100c6021eae181b507f9018e024811f033e0f94298852f011207742718095012e0e6c09a9628806b002400086350089008e0788035010e006431a865900021d24004800d29f62c9c87e802300de022c11280631112149c56580fd1e9903c600095c70c6a195c00485c3010e0064380913b01433dd47a386a11e49022eae1804923fa4c0a043c0090002209c31a920d28f6011627784ed2982195a01ac8dd00010066006916f0011003685880090b86171400088270c6a116448f901f28f5000685880090032170c000903702621c0c01a800d07ca011431a8089011658a4a3d81c100424a8a022c3e502850036004916f008a209c2e1804901e24ae4043810304e201bcb358635011651ec01093d50e7e530426680a1001a153c1054103a06e18d4045947b0042008c11594cb097e4d3ca60873f04861dd41cb89a11eea04a44a3894b05be2552043c0090092040c10f916f206e18d432d873f010e222403141038c6a022c214947a806b000400c8035001245bcb3583e50205050e024806f01120252081c6350206196a01ac001206e160c0048001206e00643be85c302621c0c8b786350cb61cfc01a821f010e25fc4ce888901630b8c7ba4035800218d4004865b0e7e40dc00c877d0b8604c4381966b22de011441380f10b324ae40a18889016a4d0c0438763107e13741108f93074a05b40588034828701140528f7482634334082c28105fe0fbc0a68350807700ec7ba4089828a022408240b18d3e1a8c3ed40a58162051c05240b1a436029609d86a12079006685880190012171422c891f01164d0a050c1a90ef2157a048c0910f461ea4543409194b21e6c52d408b89e62d22031c0fd1ee9017e88d90dd045900ee51182d91465006600090370b06002405c805f0032002400090370c6a00ec32e873f073e43ac031822c80770024000805f003240dc41386350b8a170c01d873f005e0e7c8758131045619d4362801d00460cdc0ff403b8002006401d83ef1c51018e1a382748077017c0048001206e00642e188330b8a)) (q (ReplayFast.packedGroup 6 0x16e400b40278016004c006800100c500360068027050a42949778118804f454c098400d809216e48a7911122360032011caf50cb2006631b85f6802f00d40218f1e80273cc4000802300260064029800b0e9e1cf4004802b004e005c98686c50b5a06aa013c00b0012004c00c802b0b7200048a2802680571d54029874f0e7a00048a2802b0996005c87294c100fe3dba015c7010475006679880190b72002c00987550002451401392c5029a04242938eef012a3d3c3c78a2b06ee294200cc0130096002c009800900020b2c8a2875500323dd40f580471432439416e8a1e80331d3c3aa801902ba08ec8a090e5045900663aa804f0032132c22c808c803308ec8a9911b027e03647a640138026002400082cb0032002a013c14d047500662dc8001228a160c3be814d021200ea009c0090002002c8a280130122017c11d401783323c6c06f84b1158e0452004c00b001216e4ac58017291649c48a0819900a62b1c78d4017801216e413f800b0b7a000400b80572566482c7cf937b09660534b2882b6802f002c004827f0b724f24ac580010a7e17e401582eb004e389c00c92cd227e3e9469d814b1e4a005c6638c3d199a2df41478c64802f027c00b40198002002c00485b90056009c13f92ed0b7a4f2429f85f90e7e2fc4a4689af003205140a6862126be178c2168b1d0d8900660038019196100ae13f85bd07e20fd41f3923503f60b441764027801216e4000800b228a053401540198bf207dc10882668013002c00080090eaa1d3c0258027005e057432c863700320fd404380e5013641bc22c81288033196431b874f02ba012c3aa80012986039400c906f00b500be005802f0012012c0138001008a132c04580e508b22c0cab78128808b002c004804f0eaa012c0138fa500020114072808504a20362042d4c30096000417584590351012e2e284bd2565009e00580850996012c0438027021e1164139404b8016021426583e700121d54017808b004e3e6404491570095022608784591605009e0008026810b002c0009145008a08ea02dc45916cd0066a6182eb0112389c91a845929b20062027c7550e7a0a2487e40098002002c8a280092566023c55f8715252a0fc40158f250002002c8a280092566023c55f8715252a0fc401584a50e4e013caf5868700b64152027d05900b6413a004c085009e0264004808784fa021c07e409b845a2c5c3738ec08133000404c8f2481170f9c1fa808a809f530c004c0011e4a03943438cd720b235e48278feb1852002401e846f020e0a3c3048e09009e39e204cc59901ca1a1c004ccd720b2413c0048fea8123160c2658108810b002c0428001012102564f4878f13d902462658063a28a018a044c2eb27de2c5a042c00b000245140158045a2a63c84888402b8efa160c05a40278d3a1a2c668809f1fc5002ea51800a80471a8c3468f2280273dd4792868f19ae41646bc904f023630a2005c00b0026067494740138016004c2e292b3095e490c98686568027008c005802701122b540008013010a59042278216804f119402240138026008c01580012c82002c8708c750002560c32f95f50cb616c4867863901360224199843900de439401380471ee9022629581e30a6100ae00080230cbe170c419802b089e4a4c09480188057008c32f85b107ce0fd41eb800100561164043c3e700de0224928402ba68204b40684027805602dc2cd8f988047009c01180a0810b3c5c0038f24804f024410180010c82446c04c8085219a009a042c0010132029488d82030c820212011c00b00260004a61865f0da6196c2e285c3010e114c04a8fa50e02026c01180e4813718e42e2835f079657448dc8348812b017c5ac40878016196c32f85c500021b4cafa94c30026017c5ac8fa508b2021c17581a901c9021eab78251086250ac040945703165742005c0b9001500368f695c28017000400696410016004c32f85c31066021a045c27d02a1021e32f85c50b32018c7d280871fe640946ad8cb11f8a406c01e81812d2202ba043c007200a32a47dd80092015018e2c18108801b02e400640438d0a1a7c7b440358d4605bc3458f86804f026c2298062801b002c009805f001a00d404886411e2e03fc792400d8cbe1714a61845300be0004949859900322c341288087255e003404080071f31006600c8007021d002e05c80d500924ae403780010026002c870865f2bea170caea95c30b06009c13e956f04a2024c0a183fd08720f044e395ef0376480a013c65f0b8616c402480012c82004c0458095004e08840ef81d90112010c1e0820d15e2049434e8b7481ab197c2d8800b0026000406a90e507ae0f9c09640d58002004c00590e12c82035463a9583008e3dd47a6802b016e0e4c0b040d58cbe16c42e2800100160fd41f3934108b2034621a93ef05d902c6026835d015611aa052d0cd21ba446c024806f046243cc380870908721af41ec40998f021dec18d86b90e05023ea9c92b2810b1164031400b8016197c2e18013031a02148bd825101220a7a042c65f0b8602143808090810b002c0008f750596011a005c65f0b8616c42e2801300020f5ca61800b04aa45ec128812d010a2d64957808115e6160c12e40858cbe1664afa8fa501020e1c1e580d124ce3c9400b932d16fa252461e40179a9a3f7c7ec81271c9d) (ReplayFast.packedGroup 6 0x57c41fa831f00ea070c00580950816011a04cc0071e1a57c41fa831f00ea070c04a840b0902011eaa38046812b53449d84085800e004490b94e10d264b6478840119a323c9c042804f001602640ca80110172120400080951d09004605e8481000203c46f480fb02b2004204ccf27009e065400580370d26013c04c8895256e36a204cc0370166533444a8099082102ce7428037112a42f204cc5992bbe194489f864d14490216793804f0016021404c8d64814b0ffc241887d112e1e4204cc1950176061c671868b116233da042c00b009e02147934095840e3cfa042c037032a225495b8da4809f1204005804f18f60004063404f810a013c005408f88161204023404f800e3c2c0278007005e3c2a027c40b0902013a042cf2f001631ec343809e80d34744005405b84c23a5a005c00b1dbd013ea4d804680172f3c3b58efb0016021c083869301f9011e22c95f12b6e51e418f831d25ed002e0058efa80230fc47d0400b808e002c0528011000e013c0818ffc809f001c7fe80070d1606ca00ac48100563ffa008c0071ffa001c789400b8016011c79392170022005463d8085009601d405495f12ce24f74470831f07ea016c05981a700d2023c04a8099009e043c01a81571e95026622d846f1bd645cc737409588e2013c087868b0129023eadb90d1083101a603a80a9095e039c26a802d082e51e202dc055096e48cc0cc81491e361a9c9b2401580220054042404fa56600c48c7848310fa1f9c926816d29e24b7caed866c802b02a427592f9274e18dc275807501524f744708671087213342a686190e9e14aa008c0a9087a05cc02795b728f24be42f18011015205cc97c843d2b6e178c2f49479009e134431f8615051a15c44608772802318fc36094428017021c023800b242e3c9c79784eb02323cb4a90921f00225792005c087008e002c68c8c7b1e4e3ca434080150d2e1a4c81d805b2085005604c86970d2640ec905904307f615fc0188eef1d96023c46c8e630316049a005c00b002a01a4146806900b60212034d4eb274e067c5164015a056042404c8069002a120a034c4810ac21df41f8874b0f961f1c468810a802b04a400a812480173c9c04c812d00163e8404285f92416471c068856102621f948468d6300ba04cc03480c307f64f1c0c59585034e12d43ac87192c1104ce09885610062049c0c580688263493455e817b1b310346018918f09060a9c43d887f2d02342a042d0390d0e40fa00ac87f0fc221ec84680310391002e005804b013204cc09c805d010a00c40988abd054e1f943f4918f211a1f842b080c3034e005409d80d1031659a4962812682770054ac280d0827309e4343869d1af10346844805d2172060c34580d082671d24087865b2bea4e9c298816d231a4932098d0211d8d04b665c800b023632ea094cd6d0d0e35a2093c7e90fc21f94846805d14de4cc2092ccc50d0e3302087c561068a4aec9d39240802b48cc91490ee8017548490f85b7021e005425a84af0e7a002a087ca77243d01a67308d631bd2204481940479dbe2f3c77d804700d1037e39080de8203170408040b186be1c8405840b3863e0c748c24047a1be1a0463d810f010e0464092843d016604a421e84ff0d16011c09341299d124bac79f40b3887a02cc9758f2c824b080c0598f2909fe1a2c798804787f615e4796843d2a42003c219843509a213342f480470ee502ce2b184df1e5a487cb4f84a5024a508433680b2824f3a449758f48824b05f40c08d9c82371a1c65b410f8d02043c08cc6871e550456878914a821f021c7968109887a487ca9085b7001e583c69b4103800e442a080d30d01e501a60348f2e81ef015492c841b0b6e115a034c06929c2021a072d4e1000e120407240699df634640348f2e810b12040158fa480d3120400080ff01ee04240458085021e04040818ec900ba01a4819410f8902000481c4109800e1a4c78580fd9e56021607e808481ef03dc083c481020b000479641038902000492b8e61006201742398177176e4cf43f281a7211a553c45341018d3a410207bc6931e5603dc04340ffa1be31ea07ec43d15d6179426884cd043a19d44cf877520ce48fc3114085887a5a1c04240f7887a17942df827f0c4503c60008e6081cb00047fd40e387ea4e7205ec187037a02f44fb40e186ae45aa06fc72308d5036639785a326ea0364432845d118d0366a03937481ab4f842e5409988de0262068ce011ce64c1482940b7895628c205ac75d06b21d5a057d63300021b5478c40a5800e3fd2050c4e509be395204dc007194d02662398884812b1a1c81e40918afe0cf2047d4890fca50b2046c7e50fd621cc86086492a59022e0038ffa81130e840b14087800e3c2a042c21d217d01fe9ae821a80c71114848405b82e61cc2027c1732bca487a023d69f293a487a022d24902b654aa021c5c10cad00eeaf9919e806b430c3bd871d08d500ae0158f18805f577caf8402b8d16009e0008f2e804717c48da400585ee2cbc4108004802711fc846957b10e50036a3488a523ed002e98692f0801302e400580090026012479280a1000e0a1475b8f168017004c024800b001a051c013873d03323c6ca60948a802f03dc235400d8016004c00680490002009c3aa874f0056005c14286211d6e008a00bc0090002005a015c0090002))) (q (q (ReplayFast.packedGroup 6 0x563465b8eb916f20614029804081e303c407a405381564d0c27c84fb01ba18d4029882729824b6c32b86e7189903b603792070209029e0378f2c811b1fcc42f83c480df002401780452b1a01bc75c808c812f1a64798408d811a2f3a020c1f518d500be77d8f0b005e3c2c04b8041001203a423c806f054a2abc3f28bcf211a4b242498ae8812f01040228009115e01bcaa08f2b012e3a12037c04100ce3b7a017c041005e3cb2020c009032a31ea001c17700ca0cec00184da805f18d409c40099df6002400092011b4a0104004802f014e04b440892c701da017431a8f6b1cb602ac23592e500de3b0a076c635017e4b1c04f8e5b296202ac761806f08d5029e0998008805f01040048001240e12fc0538037196a32cc01784df01da328400086350916472cac68561197a5ae4a54879b14e104e6425813590ba07ca020cda5001200049008009008204cc1048009000255f4ac391cb027242c2099d2070001010602080090002481c09980a7814e4f52099c0010c6a2de465a802f196655f4ac391cb197a2a3409c92b4825b4b1c813400980123bea095c2650bfa4d4425293c729e1002679680090243480402240099b4a0484963800900d2409a090c00900d2409c65a80b92ada3b140238f9c811b253c7954009801201a404680371e4e12ac26f91cb0916158409694a881db02d43854009ad0a02640488069004e002404a81ad101d0026ad38008804b00dca5687e90fc21f94434908d054a0174051802523b251b415982b102420ffc15292cb25924c4c8bb80ed04c607e2046cbcf1df6369409a90a102563c2c79680c7011a15bc09d8aaf0fd22184a238573238204ca09dd2c71ed50236063920702762abc2d587e910c2511c90383ff2b0e40a4046903082770ffc7b595611eda05f409d408d89560234995413ba6564fdc046c4df011904d6095837882671a6481e412d8e523cc2095cbcf020755f402240638206018a04bc147012d04560838635000215dc2c0843b088e04ca053c0012ada481c8e580a70c2a44cc85840dba402000203bc107000216042be811508aa01dc91c913327a901de08386350b8616c49ea815305e604b433a906d01b601dc09a40f1a162041c08a845503ca00042c0857d025603c491c90ea8257014c2e18b01060a4f5489990db25fa185207ac12b03ce42c40008489022a11542c080f101ea4f52095c14102923a3c17740f1800216042be8635270a2b0433a82c122d617ac09590db0dd23a3436293d501e226d2095c7ff0cd2044208ac0010b023ae48b78635054642c205ac4790802028c3fe8629109501ee055818501ba02d4afd873308ca13ec08a82010b2606bc1259523025601ea05ac0ab030a037405a861528be2442084d0f1245d03c61f8833f0259007e0008109087604940788635246612dc2d7901f0a561d2400f41398c6a007c9ea4133803e42c2094c7490af614bc09493aa80871264021413184ae3e92096c2ef05e60b04605401f8ed2007c88241298a5e14cca1d84990985040602a843b254210742598100824f13c4055846b08960642021d49d00861302092c0552a5d0466a2787e51cfa3a24a448e0a80df13e427d95fe80db4c2418886ed290d017ea0c805e809302fc13e959129860bb41fa83e70092556403682d0809309f402481192605018e024806300dd02ce0329622812f1134abf406f888601bc1f194d71e2a02cc04b411b8b464dd415488c482330924168411588ca59da087c31d2be5042e27c949e82131214000410789120002081c0af0aee501207ec6150ead03eea9c90cd28b903c62e084bb24b1039e23f80311746429a072c0311d690386ab880ae81b3062c278857d27724f1cab9874f09861b0c59685cf184503567b786832071034633e8f70818742d479640c1a44a02065ac80811f4902ceb13906e814b3c9c9de8c7a814356149e3874f0986126c1484007800e3e6204dc007202502660038dd8812b001c70f4091800e3c72047c0071e3d022e0038f24810f001c7914085800e3a0a034d2070089017e05c80bb0916078c179811505dd01160038f18804f001c80740099956001e24080af001206fc68c80270e8a017c34380bf013e001a013c0270089017e8508008808b0114796404f835a2052023c2a9095605fc06c4045a42e002404393e108f5001e77d8481015e00240038539010d001e24080070002002406a8086800f001c7858045001100ce2e984c10c7e1264235401584ca00cc4764009979e0024b0d8015179d00be62584ab1965009e2408026802b0054004402ba05a4b1c6f5401589020004368401181c20d82005c19702920c04a01963f0221002676f8011277a0024008800b008e00bc015800701220052015c481000200bc04d8481023600ac641874902d21bfc955402f809e1204000802f011d013e63d8481000225640608f2e808f01a4796400980224ef4008800b008e31ec24080c70002027c2fc80910272027c24080c7000207d4048868700123b2a023c0110016120463d80c7013e00044ac85f90272027c06389590902000401b88950d0e00dc208859903ea17e4205848108b23b2c02f82728023004404280e50902002c0278011010a026404a965f008e214400380a10116065405d816d1e1e001c01b85632b3a50042cc80a51b05011e02780110902) (ReplayFast.packedGroup 6 0x1d92010c02100063bea010c00100420114794803100ba11fc00280250876008c7638eb3004f572c853886f0fc61fe4b5340238002011479480250876008a012c001003e4684010800d008a040474280239e564674785402180d6007a001c00500063692006c0310041000e0018031000211fc006926d056a1fcc1ce87e710be0a749f8816d26022f34742400d9dbe000e794800300620034010cf27164a3882009c031004e2c9404a400d8006000406e8f2709be0ffc02e8661017e0034777818127e2004c3f2400daabe56448a5941280073ca40028da50002000c23f82b5073a00c402e8a8b05a600347108f2d26021d4c2be8044801b49b43f9847f056a0e7442f803100ba2a2c1698f2d00624c0402e83ff10f218a43aa811f0b32104c25288b7289215842be800d0115000e00181a7035a00848dc92070129008600292070131000e001801f800a3692001c00108fe4a0c01180031dde198401287f3259e031c76f4003855a05d4903809b024e0252000cbcf1e5e00c4002802f0006007c0108de51cba000481395c109ca1f94083802b005e10ec05a8ff68043007c0158031000a00846c28b25240e378a010c01f000618d4015802f0062049402092f9004203e4a29806100a63884a348b250fea3fd43f080368083000c017802b024a007c31a803100ba016c27f833b00c259f402996a11ca21c74135922104c24acc020405b800600bc0158125003e00c400080611cb651a43fa87e1006e54ec7fa4037a6664cdc761401f805e00ac0018635006e195c08a848a800300042be801e80a710ec083404b805e3cba001c0031e5900e6043802b80060412002c045000a1222012d1792a4e11fc81a4005800a012c00ac4471e5500162458025002a00142b0857d0b0215dc01c843b005640ac7fd903302fa4fdc94b84df0fca175c05a903e8057000c015817d0cfa40b2015c0030bf25a949a8802b01f63b2c3428ecc807300e47e88fcd1f8e3f2439489fa80973bec012c015000a102c00480c7009615f4012805301a23ba2029c12b00090096063840b0012014c02d84411ee640fc0128ffc80b7102c004903a80a7012c063847f00d20ad406a80c7014611047b88f5f115e031410784dd2ce5012e06392c708160024816847f00d20ad47b5402b842628bc064401581d20054025802f1f9e481c015404b802a10ec223804b00a63cba025c04b1e164804002807d01d2016c31a92072396042408b877f062a1b2c0d1405b800a00e481d8ecb206a4ccc13080790fbe0abc3f39413165e3e8a025c00500ba012c031806f00b63cbc31a826a80b7099402d406f9d664b947af4063a66e3cba025cff91ede40ec31a826b266e586200ac00500c610ec2238015000a0174795804b01ce3c2a025c7f30fea1f9c3f0886d27ee42e4ae58eb300963fd2034c03920f230dc3f987e710be3aec9f840159e56005476f4063a40e055477d4005800a01145e7806300d20114aa8806f0d0a3cc2037c045179e561c7954069808a2f3c033cf2f2a4a00ba031c4491df5001e0018f2e800b2f3c0348005015e001c031963b1dbe1a0c346904080c7001c057840b001203543448f710b3a019c7af80e100c63dac73d90ca80cf02cca2340079dbe001c15a840b01d212fc00480bf059602dc7934007815e102c07480e10afa553400391f5014253c40338f5f1fee4c847284067a9e201940248f6f1eda38b4929881326090126a7288f8800f15f4205800901d21d54ad2819f032618c4094852f29e254e4233803515e23cc2002c06901d2019c0248255051609f4037809b011e0214002800701d601bc024828b011e09f4042859f2656009a037c04904fa0a2c03b844301262d6c03792010816002403d80730b020fecaf195930a1101ee7fa8d571d8501ce95b885d10d2538c039407780920a2c23f840b0012028caa880c7240255f424691dd0532158403b90312052137c0be851480ef2d3c03985c929c501ce3428ffe80930114024809d2aa2102c00480bf091a561c0f290d705e206a404f4049808a102c004844d018e2d6c024806f072205ec84b85290fd901be2058009018e01249008b5b01d203ac06c8eef29e2425c2948118800b167c153800480d3102c0048f2e802306e403989a7030a0fc400881e680af01d4a4d93dd11c259f41db96c280a7000c01793371e590106762833b1c25000e0018041005e014c0228e85179e23643f487e12a76136478593331e55000e00180af2396025c76f4003805e015c0208641017e014c03480451e4e2f3ca9a953b006248048e58f0b09163ca479880030ac2137c3948e21113a01ec0be8da480a700bca928044808303fc01740378c6a03ca017cefb0013002406d80a6801300bc037810500123ae405380ed2b1a00dc0298041007a018403b8135211a03d47b694691c5901de6078bab036e3032030cc112062397c030902880830024017806f020a029cac6848b0082065c0f181d703c201dc8584053801200bc0378105014e56340c28041006e00f404680f12962014c07ac265285e08143ef405380a63a5a078c08d001200bc0378105014e56340c28041006e3ae45ef8053262e2ee2046c02f00de0414ac68f2a808303c42454037801200bc0378105014e3ae40ca8b79196a010462e8037011a51a2020c00900de04140ca802f014e)) (q (ReplayFast.packedGroup 6 0x400a810f233e00ac00080110016011408781bf091211540048015004a472c179941521ba0d0400183a5032e3692001c00f001a18dc31c80032782004a001c02b008a002400a8025240e004400380ad034a000c00d400d800200ac02291cb240e002400c967d001a004c00b801b805601149038009000e02b458d81a5002a00948e580270261004e000804509160154088811303ae5712006c0010056011400780190912122c021851b058a4f02005c00100560114087800f0012481c11f91cb002a1224245812f000e02b40df80752a765634af894bf27ba238402b831f07ea004c0ed846b087218dc31c89c721f2135401686bd00b2173c380800b02221d6c98c802700190046000801101c657c2008c0010056003c02289e70912122c0df845525660ecc01186150022472c94a4011800258140879356801f0114008800f1e5900460088f2f09b2030a003c001008a31ec003848a802700ac1f094450052004a007c00f002b5814000400f8c8201149038489002a0c7c01a80010022048400481bf2c0e115486980570026003c00c401580760002008c001058e4b64090848b23960042009c00123ae1644b3e80188013002402240118002043ca7082c301a654c42f986bf0c7655da004d1cb000217fc004400f800201d4a328438801300242fc8030801300040df801311c2033c00d800f091600440048761271a14942104009805600040088013019e122c00e800f0036043c47085f5006e04843c0800900421084a9c801508ca13ec2cb945f003e058c120818903c600cc3768080803f000400980cf09160044007803700421084004801b002a13eca2f8071037e057c02683f10f0652ec1d64015805605ac06f8fb0802300040048013019e006c00a90cd0916238401b81210f0206fc244801908aa13ec28d801102c609040c481e3268e4c240604011800200ac0908013019e002400d8015084e597c47081bf0912115400c90cd021e17d401b8bcf02be01341f88783026e007c35d85b3002203f4a0a802e803f000400880010056048400980cf0012006c00a8427003200dc02683f10f0604dc0af965f09f24334038801d001e043c47085f5037e2f3c0a78123292e007c017c027005e00c45a58a9e806300240184015805611942c6816b01be18fa009c1b90001003658b903c801300040dc8001006e005424481bf11c2033c00d800f001a004c0b5845500124d9c210400d8002033c0388037021e2da400080390cb618e40064039800200dc00a80cf037e006c087803905e650543c14039872a022201bc001057e072c069401580024ff400080710036122c087832720ce568400a8013239606e41fa816b02c6119427c84fb03c2455432b91230eb61b6c1a84015800200acad0801300360484ac6807f0916043c21384f1277600540b585250196042c178861f2ca900d6000810f2bc100c6000802b006240e49fe81b90036003c03880d3057e577c07740318062136479540318002597c2ad8c7a80070bcc00188c90749000e0018eee805f32a46698c710106335a015c0a9000100a628e8656804f2d6489d8314804b037c1b240238766148c9594021ac0e122200fc61521750066054846a802b18d400c40138162072c1e480d2801b11949fe81b90036034c0b583c91f6100262328489082a1962003c0bb218e075c93a400587a20c52000c0011a31000e8c98aca8003000c00080a48007000c0068045032a001400380512cba088ca9a8447249637a47d08ec9090e565473082f7007e40cc2528008800f00340228195017255b490080071c423bbc7428da51df63ca401f82f709560022003d5a7001900160098f2a8007001c315847f001a01140ca80130146000cab68eef0e5e02e47638d952b1a05fc759920108023b1426f800508be3aac252802080070034001956d1ddd000e00182030c5611fc0068045032a190400984ff01460d9c397801f002a129425f85d324de01b437a816d0046117c27284df1cbe39742238486804710044c882f71bce56346ea40158c5611fc0068045032a004c0118179002a3f2c6e4958d1f664804200804f1f91005600a95948047391c72f8021888e565200fc6430019000e315847f001a0654051801f1dde1cbc02380030236137c27281a1017a379200fd56d0019004e009804b21be0032009c6890cc217e40068045017e017c76f400d800231ea004c1ad019a035a002c4df07fe18ac002400387fe20740014005a6c65022001c2a90ca50006022800324020002001c00300ce00e2001c04500060114ac3800900ca003484982af000a3cac176929904fa3a12006c7f510da494c795400982063c2a002c0451dbe001420580091e5e001400f803d1d7200347858e85009223e4014816d0fe64c0442f8bcc801b007c0a38eb9056a11fc993800d0fca113484681712ae9003699386890fca0d547fc4005808a000ea928efa80032f3c000800308fe00c400291b515d21f943f4908d0fc2124ca1740039e5200040018013008a007c018805d08fe00140068efb2c9259340109039004e3fea010c4b708fe0ab41558eef144e3a14a31813701ca06b4710400d80063bec009801f001a008479682ad023a3bba010c2f51e59004e0008003003e19840108efb024a5a7c9da809101ee004c25980ab042a022c80b8583006a) (q (ReplayFast.packedGroup 2 0x1c7978121239600047958489157218448584007a3961a3479840059e5a000c34c91cb1e6100060158001021a001406940039dbe001c0228003001204848e5800d1e623ca41438efb09b2002a006c001001e04bc797400b8d0a3caa004c045091615f479340038242000c00a80348007000400a810f202a) (ReplayFast.packedGroup 0 0x228003000a472c798869f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31445 : (runProg 6 (evenMask 217) (s31445,get4 s31445 0) p31445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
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
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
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
  intro h8 h21 h36 h38 h44 h56 h72 h80 h85 h86 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s31445 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,Z7782,(R u1 Z3 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z4783 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6849 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2652 56),Z7288,(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3692,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1029,(R (R Z4891 u8 8) u72 72),Z1029,Z1029⟩,⟨Z2011,(R (R Z6967 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u56 Z2862 56),(R (R Z7492 u21 21) u85 85),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z491,(R (R Z3978 u8 8) u72 72),Z491,Z491⟩,⟨Z1345,Z5282,Z1345,Z1345⟩,⟨Z2330,Z7083,Z2330,Z2330⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7593 u21 21) u85 85),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z691,(R Z4344 u86 86),Z691,Z691⟩,⟨Z1513,Z6737,Z1513,Z1513⟩,⟨(R u80 Z2481 80),Z7178,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3262 u123 123),Z7679,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,Z7812,(R u65 Z28 65)⟩,⟨Z918,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z918,Z918⟩,⟨(R Z1763 u102 102),Z6877,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2695 u120 120),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3754,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,Z5085,Z1109,Z1109⟩,⟨(R u121 Z2109 121),(R (R Z7002 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2878 56),(R (R Z7515 u44 44) u108 108),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z5432 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2362,(R (R Z7104 u21 21) u85 85),Z2362,Z2362⟩,⟨(R u121 Z3149 121),(R (R Z7609 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z715,Z4546,Z715,Z715⟩,⟨Z1542,Z6763,Z1542,Z1542⟩,⟨Z2558,(R (R Z7218 u21 21) u85 85),Z2558,Z2558⟩,⟨(R u56 Z3278 56),(R (R Z7715 u44 44) u108 108),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R (R Z7831 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u91 Z964 91),(R (R Z4838 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1850,Z6905,Z1850,Z1850⟩,⟨Z2753,Z7350,Z2753,Z2753⟩⟩,⟨⟨(R Z321 u8 8),Z3799,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1183,Z5113,Z1183,Z1183⟩,⟨(R Z2166 u108 108),Z7023,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2940 121),Z7544,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4072,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1422 91),(R Z5608 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R (R Z7130 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3194,(R (R Z7625 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z757 80),Z4722,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1580 91),Z6803,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,Z7239,Z2584,Z2584⟩,⟨Z3309,Z7743,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,Z7852,(R u1 Z91 1)⟩,⟨Z1005,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1005,Z1005⟩,⟨(R u101 Z1898 101),Z6927,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R (R Z7380 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1214 56),(R Z5154 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z2281 37),Z7042,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2976 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,⟨(R Z1496 u89 89),(R Z5760 u36 36),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2435,(R (R Z7154 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3210,Z7655,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z816 80),(R (R Z4760 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R Z1632 u16 16),Z6823,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2621,Z7271,Z2621,Z2621⟩,⟨Z3353,Z7763,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3434,Z7789,(R u1 Z10 1)⟩,⟨Z890,(R (R Z4788 u8 8) u72 72),Z890,Z890⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6859,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2660 56),Z7292,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z175,Z3716,Z175,Z175⟩,⟨Z1033,(R (R Z4902 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6976,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2866 56),(R (R Z7496 u21 21) u85 85),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z501,(R (R Z3986 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1354 u89 89),(R Z5375 u36 36),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2339,Z7089,Z2339,Z2339⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7597 u21 21) u85 85),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4368 u86 86),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1517,Z6743,Z1517,Z1517⟩,⟨(R u57 Z2499 57),Z7184,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u56 Z3266 56),Z7688,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R (R Z7819 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z929,(R (R (R Z4811 u8 8) u72 72) u86 86),Z929,Z929⟩,⟨(R Z1788 u36 36),Z6883,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R (R Z7330 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3760,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1113,(R Z5090 u86 86),Z1113,Z1113⟩,⟨Z2134,Z7008,Z2134,Z2134⟩,⟨(R u56 Z2885 56),Z7520,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4024 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,(R Z5452 u86 86),Z1394,Z1394⟩,⟨Z2374,(R (R Z7111 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3172,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z735,(R Z4572 u36 36),Z735,Z735⟩,⟨(R Z1550 u86 86),Z6769,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2568,(R (R Z7223 u21 21) u85 85),Z2568,Z2568⟩,⟨(R u56 Z3282 56),Z7721,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,Z7838,(R u65 Z64 65)⟩,⟨(R u91 Z973 91),(R (R Z4843 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1857,Z6909,Z1857,Z1857⟩,⟨Z2758,Z7357,Z2758,Z2758⟩⟩,⟨⟨Z326,Z3823,Z326,Z326⟩,⟨(R Z1195 u85 85),Z5125,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7027,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2947 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z603 80),Z4128,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1427 91),Z5675,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z7134,Z2411,Z2411⟩,⟨Z3198,(R (R Z7631 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z763,(R (R Z4733 u8 8) u72 72),Z763,Z763⟩,⟨(R u91 Z1590 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2588,(R (R Z7250 u44 44) u108 108),Z2588,Z2588⟩,⟨(R Z3315 u120 120),(R (R Z7749 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1012,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1012,Z1012⟩,⟨(R u101 Z1903 101),Z6949,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2813 56),Z7384,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R (R Z1248 u72 72) u86 86),Z5171,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u37 Z2291 37),Z7049,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z669,Z4188,Z669,Z669⟩,⟨Z1501,(R Z5776 u36 36),Z1501,Z1501⟩,⟨Z2449,Z7159,Z2449,Z2449⟩,⟨(R Z3234 u59 59),Z7665,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4765 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1641,Z6827,Z1641,Z1641⟩,⟨Z2630,(R (R Z7275 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3375,Z7767,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,(R (R Z7798 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z901,(R (R Z4794 u8 8) u72 72),Z901,Z901⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6865 u44 44) u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2676,Z7310,Z2676,Z2676⟩⟩,⟨⟨Z183,Z3722,Z183,Z183⟩,⟨Z1037,Z5065,Z1037,Z1037⟩,⟨(R u57 Z2070 57),Z6982,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2870 56),(R (R Z7500 u21 21) u85 85),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z508,(R (R Z3994 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1358 u89 89),(R Z5380 u36 36),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2348,(R (R Z7096 u21 21) u85 85),Z2348,Z2348⟩,⟨(R u57 Z3118 57),(R (R Z7601 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z704,Z4463,Z704,Z704⟩,⟨Z1526,Z6752,Z1526,Z1526⟩,⟨(R u121 Z2525 121),Z7203,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3270,Z7695,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R (R Z7823 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z933,(R (R Z4817 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1812 u103 103),Z6891,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 Z2714 37),Z7338,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3776,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1154,(R Z5095 u86 86),Z1154,Z1154⟩,⟨Z2150,Z7015,Z2150,Z2150⟩,⟨(R u57 Z2923 57),Z7531,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4032 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R (R Z5466 u36 36) u86 86),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),Z7115,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3179,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z3179,Z3179⟩⟩,⟨⟨Z742,Z4664,Z742,Z742⟩,⟨(R u27 Z1554 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,Z7230,Z2574,Z2574⟩,⟨Z3293,Z7728,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7843,(R u65 Z68 65)⟩,⟨(R u91 Z982 91),(R (R Z4848 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1866 u108 108),Z6916,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2771,(R (R Z7363 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3830,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1200 u85 85),Z5131,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2214,Z7032,Z2214,Z2214⟩,⟨(R u57 Z2951 57),Z7555,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z619,Z4140,Z619,Z619⟩,⟨Z1446,(R Z5708 u36 36),Z1446,Z1446⟩,⟨Z2420,Z7140,Z2420,Z2420⟩,⟨Z3202,Z7643,Z3202,Z3202⟩⟩,⟨⟨Z776,(R (R Z4752 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1597 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2592,Z7255,Z2592,Z2592⟩,⟨Z3322,(R (R Z7753 u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R (R Z4873 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u37 Z1961 37),Z6958,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,Z7392,Z2845,Z2845⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨(R (R Z1252 u72 72) u120 120),Z5177,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u101 Z2311 101),(R (R Z7055 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3073 u44 44) u59 59),(R (R Z7582 u21 21) u85 85),(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z677,(R Z4256 u86 86),Z677,Z677⟩,⟨Z1505,Z5854,Z1505,Z1505⟩,⟨Z2464,Z7165,Z2464,Z2464⟩,⟨Z3246,(R (R Z7670 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R (R Z4769 u8 8) u72 72) u86 86),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u80 Z1646 80),Z6836,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2642 u123 123),Z7279,(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3382,Z7774,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7804,(R u65 Z24 65)⟩,⟨Z907,(R (R (R Z4799 u8 8) u72 72) u86 86),Z907,Z907⟩,⟨(R Z1759 u102 102),Z6870,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2687,(R (R Z7320 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨(R Z190 u72 72),Z3745,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1041,Z5076,Z1041,Z1041⟩,⟨(R u121 Z2096 121),(R (R Z6994 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2874 56),Z7506,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4004 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5409,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2354 u38 38),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4480,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1533,Z6759,Z1533,Z1533⟩,⟨Z2541,Z7212,Z2541,Z2541⟩,⟨Z3274,(R (R Z7705 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R (R Z7827 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u27 Z938 27),(R (R Z4827 u8 8) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1817 u103 103),Z6897,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2734 101),Z7343,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3787,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1170 u21 21),(R Z5101 u86 86),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2162,(R (R Z7019 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2931 121),Z7540,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z567,(R (R Z4044 u8 8) u72 72),Z567,Z567⟩,⟨(R u27 Z1402 27),Z5587,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2386,Z7122,Z2386,Z2386⟩,⟨Z3187,(R (R Z7621 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨(R u80 Z752 80),Z4684,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1566 27),(R (R Z6799 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2580,Z7234,Z2580,Z2580⟩,⟨Z3300,Z7737,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z87,Z3619,Z7848,Z87⟩,⟨Z995,(R (R Z4856 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1870 u108 108),Z6923,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7373,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z429 u25 25),Z3854,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u56 Z1205 56),(R Z5138 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7037,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2972,(R (R Z7567 u21 21) u85 85),Z2972,Z2972⟩⟩,⟨⟨Z643,(R Z4152 u36 36),Z643,Z643⟩,⟨Z1483,Z5750,Z1483,Z1483⟩,⟨(R Z2430 u103 103),Z7148,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3206,Z7647,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4756 u8 8) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1628,(R (R Z6816 u21 21) u85 85),Z1628,Z1628⟩,⟨Z2606,(R (R Z7265 u44 44) u108 108),Z2606,Z2606⟩,⟨Z3339,Z7758,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R (R Z4886 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u37 Z1971 37),(R (R Z6962 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7397,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨Z1327,Z5190,Z1327,Z1327⟩,⟨(R u101 Z2320 101),Z7062,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3077 u44 44) u59 59),(R (R Z7588 u21 21) u85 85),(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z681,Z4308,Z681,Z681⟩,⟨Z1509,(R (R Z6724 u44 44) u108 108),Z1509,Z1509⟩,⟨(R u80 Z2471 80),Z7172,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3257,Z7674,Z3257,Z3257⟩⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R (R Z4776 u8 8) u72 72),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R u80 Z1651 80),Z6842,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2647,Z7283,Z2647,Z2647⟩,⟨Z3390,(R (R Z7778 u44 44) u108 108),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7783,(R u1 Z5 1)⟩,⟨Z883,(R (R (R Z4784 u8 8) u72 72) u86 86),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6856 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 Z2654 56),Z7289,(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z165 u36 36),Z3696,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1030,(R (R Z4892 u8 8) u72 72),Z1030,Z1030⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6970 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2863 56),(R (R Z7493 u21 21) u85 85),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z497,(R (R Z3980 u8 8) u72 72),Z497,Z497⟩,⟨Z1347,Z5354,Z1347,Z1347⟩,⟨Z2332,Z7084,Z2332,Z2332⟩,⟨(R Z3100 u123 123),(R (R Z7594 u21 21) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4348 u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1514,Z6738,Z1514,Z1514⟩,⟨(R Z2482 u108 108),Z7179,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3263 u123 123),Z7680,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7813,(R u65 Z29 65)⟩,⟨Z923,(R (R (R Z4806 u8 8) u72 72) u86 86),Z923,Z923⟩,⟨Z1765,Z6878,Z1765,Z1765⟩,⟨(R Z2696 u120 120),(R (R Z7326 u21 21) u85 85),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3756,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1110,Z5086,Z1110,Z1110⟩,⟨Z2112,Z7003,Z2112,Z2112⟩,⟨(R u56 Z2879 56),Z7516,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4016 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z5436 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,(R (R Z7105 u21 21) u85 85),Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R (R Z7610 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z716,Z4548,Z716,Z716⟩,⟨Z1545,Z6765,Z1545,Z1545⟩,⟨Z2560,(R (R Z7219 u21 21) u85 85),Z2560,Z2560⟩,⟨(R u56 Z3279 56),(R (R Z7716 u44 44) u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R (R Z7832 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u91 Z967 91),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1851,Z6906,Z1851,Z1851⟩,⟨(R u56 Z2754 56),Z7351,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3805,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1184,Z5115,Z1184,Z1184⟩,⟨(R Z2167 u108 108),Z7024,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,⟨(R u91 Z1423 91),(R Z5610 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z7131,Z2403,Z2403⟩,⟨Z3195,(R (R Z7627 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z758 80),Z4724,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1584 91),Z6805,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z7242,Z2585,Z2585⟩,⟨(R Z3311 u120 120),Z7744,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1006,Z1006⟩,⟨(R u101 Z1899 101),Z6928,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2807 56),(R (R Z7381 u44 44) u108 108),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1216 56),(R Z5155 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 Z2284 37),(R (R Z7046 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z665,Z4172,Z665,Z665⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5771 u36 36),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2437,(R (R Z7155 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3211,Z7656,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4761 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1634,Z6824,Z1634,Z1634⟩,⟨Z2623,(R (R Z7272 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,Z7790,(R u1 Z15 1)⟩,⟨Z894,(R (R (R Z4789 u8 8) u36 36) u72 72),Z894,Z894⟩,⟨Z1712,Z6860,Z1712,Z1712⟩,⟨Z2662,(R (R Z7307 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨Z176,Z3718,Z176,Z176⟩,⟨Z1034,(R (R Z4903 u8 8) u72 72),Z1034,Z1034⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6977,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2867 56),(R (R Z7497 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z504,(R (R Z3988 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1355 u89 89),(R Z5376 u36 36),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2341,Z7092,Z2341,Z2341⟩,⟨Z3105,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z701 80),Z4436,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1518,Z6744,Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z7185,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,(R (R Z7690 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3514,(R (R Z7820 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R Z930 u86 86),(R (R (R Z4812 u8 8) u72 72) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1791,(R (R Z6888 u21 21) u85 85),Z1791,Z1791⟩,⟨(R u37 Z2703 37),Z7333,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3761,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1114,(R Z5091 u86 86),Z1114,Z1114⟩,⟨Z2135,(R (R Z7009 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u57 Z2915 57),(R (R Z7524 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4026 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R Z5457 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),Z7112,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3173,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z738,(R Z4578 u36 36),Z738,Z738⟩,⟨(R Z1551 u86 86),(R (R Z6772 u44 44) u108 108),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2570,(R (R Z7224 u21 21) u85 85),Z2570,Z2570⟩,⟨Z3283,Z7723,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,Z7839,(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R (R Z4844 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1860,(R (R Z6910 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u56 Z2764 56),Z7358,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,⟨(R Z1197 u85 85),Z5127,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7028,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2948 57),(R (R Z7550 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,(R Z4130 u86 86),Z605,Z605⟩,⟨(R u91 Z1428 91),Z5677,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2414,Z7135,Z2414,Z2414⟩,⟨Z3199,(R (R Z7632 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z764,(R (R (R Z4741 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z6809 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2589,Z7251,Z2589,Z2589⟩,⟨(R Z3316 u120 120),(R (R Z7750 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1014,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1014,Z1014⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6952 u44 44) u108 108),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u56 Z2815 56),Z7386,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,⟨(R (R Z1249 u86 86) u120 120),Z5172,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u101 Z2304 101),Z7050,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z670,(R Z4196 u86 86),Z670,Z670⟩,⟨Z1502,(R Z5780 u36 36),Z1502,Z1502⟩,⟨(R (R Z2458 u16 16) u44 44),Z7160,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R Z3236 u59 59),(R (R Z7667 u44 44) u108 108),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4766 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1642 80),(R (R Z6832 u44 44) u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2632,(R (R Z7276 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3376,Z7768,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R (R Z7800 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z904,(R (R Z4796 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1737 u38 38),(R (R Z6866 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2677,(R (R Z7313 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z187,Z3724,Z187,Z187⟩,⟨Z1038,Z5066,Z1038,Z1038⟩,⟨(R u57 Z2074 57),Z6983,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 Z2871 56),Z7501,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z509,(R (R Z3996 u8 8) u72 72),Z509,Z509⟩,⟨(R u27 Z1363 27),(R Z5381 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2350 u38 38),(R (R Z7097 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7602 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z707,Z4464,Z707,Z707⟩,⟨Z1527,Z6753,Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z7205,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,(R (R Z7698 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R (R Z7824 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z934 u86 86),(R (R Z4819 u8 8) u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1813 u103 103),Z6893,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2722 u21 21),Z7339,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3780,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1156,(R Z5096 u86 86),Z1156,Z1156⟩,⟨Z2152,(R (R Z7016 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2924 57),(R (R Z7532 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4038 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1399 27),(R (R Z5467 u36 36) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2381 u102 102),Z7116,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3180,(R (R Z7618 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z744,Z4668,Z744,Z744⟩,⟨(R u27 Z1559 27),Z6794,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2577,(R (R Z7231 u44 44) u108 108),Z2577,Z2577⟩,⟨Z3294,(R (R Z7734 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7844,(R u65 Z69 65)⟩,⟨Z985,(R (R (R Z4849 u8 8) u36 36) u72 72),Z985,Z985⟩,⟨Z1867,Z6920,Z1867,Z1867⟩,⟨(R Z2778 u38 38),Z7364,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3835,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1201,Z5132,Z1201,Z1201⟩,⟨(R (R Z2217 u108 108) u123 123),Z7033,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2952 57),Z7556,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,⟨(R (R Z1469 u21 21) u25 25),Z5735,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2421,Z7141,Z2421,Z2421⟩,⟨Z3203,Z7644,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4753 u8 8) u72 72) u86 86),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1598 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2593,Z7256,Z2593,Z2593⟩,⟨Z3326,Z7754,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,(R (R Z4874 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u37 Z1962 37),(R (R Z6959 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,Z7393,Z2850,Z2850⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z5178,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z2313 101),Z7056,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3074 u59 59),(R (R Z7584 u21 21) u85 85),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z678,Z4264,Z678,Z678⟩,⟨Z1506,Z5855,Z1506,Z1506⟩,⟨(R u80 Z2465 80),Z7167,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3247,(R (R Z7671 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z830,(R (R Z4770 u8 8) u72 72),Z830,Z830⟩,⟨(R u80 Z1648 80),Z6837,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2644 u123 123),Z7280,(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3384,Z7775,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7807,(R u65 Z25 65)⟩,⟨Z909,(R (R (R Z4800 u8 8) u72 72) u86 86),Z909,Z909⟩,⟨(R Z1760 u102 102),Z6872,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2688,(R (R Z7321 u21 21) u85 85),Z2688,Z2688⟩⟩,⟨⟨Z191,Z3746,Z191,Z191⟩,⟨Z1106,(R Z5078 u36 36),Z1106,Z1106⟩,⟨(R u121 Z2100 121),Z6995,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2875 56),Z7507,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4006 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z5410,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2356,(R (R Z7101 u21 21) u85 85),Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R (R Z7606 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4512,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1536,Z6760,Z1536,Z1536⟩,⟨Z2547,(R (R Z7215 u21 21) u85 85),Z2547,Z2547⟩,⟨(R u56 Z3275 56),(R (R Z7712 u44 44) u108 108),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R (R Z7828 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1845,Z6898,Z1845,Z1845⟩,⟨(R u101 Z2738 101),Z7344,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3789,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1180,Z5103,Z1180,Z1180⟩,⟨Z2163,(R (R Z7020 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u121 Z2932 121),Z7541,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z579,(R (R Z4046 u8 8) u72 72),Z579,Z579⟩,⟨(R u27 Z1403 27),Z5596,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2388,Z7124,Z2388,Z2388⟩,⟨Z3188,(R (R Z7622 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u80 Z753 80),Z4688,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1570 27),Z6800,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2581,Z7235,Z2581,Z2581⟩,⟨Z3302,Z7740,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7849,Z88⟩,⟨Z1001,(R (R Z4857 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 Z1879 37),Z6924,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7377 u44 44) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1208 56),Z5146,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2222 u123 123),Z7039,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2973 121),(R (R Z7568 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,Z4154,Z647,Z647⟩,⟨Z1489,Z5751,Z1489,Z1489⟩,⟨(R Z2432 u103 103),Z7151,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3207,Z7648,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z810 80),(R (R Z4757 u8 8) u72 72),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1629 u16 16),(R (R Z6817 u21 21) u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2616 u59 59),Z7266,(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3341,Z7759,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3689,Z139,Z139⟩,⟨Z1026,(R (R Z4887 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u37 Z1972 37),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7489 u21 21) u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z481,Z3884,Z481,Z481⟩,⟨(R Z1329 u25 25),Z5191,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2322 101),Z7064,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3089,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z688,(R Z4320 u86 86),Z688,Z688⟩,⟨Z1510,Z6728,Z1510,Z1510⟩,⟨Z2475,(R (R Z7175 u21 21) u85 85),Z2475,Z2475⟩,⟨(R Z3258 u123 123),Z7675,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4777 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1652 80),Z6843,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u56 Z2648 56),Z7284,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3401,(R (R Z7779 u44 44) u108 108),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3432,Z7786,(R u1 Z6 1)⟩,⟨Z884,(R (R Z4785 u8 8) u72 72),Z884,Z884⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6857,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2656,Z7290,Z2656,Z2656⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3708,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1031,(R (R Z4895 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6972,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2864 56),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z498,(R (R Z3982 u8 8) u72 72),Z498,Z498⟩,⟨Z1350,Z5361,Z1350,Z1350⟩,⟨Z2333,Z7085,Z2333,Z2333⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7595 u21 21) u85 85),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z698 80),(R Z4360 u86 86),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1515,(R (R Z6741 u44 44) u108 108),Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R (R Z7181 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,Z7682,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3508,Z7814,(R u65 Z30 65)⟩,⟨Z924,(R (R (R Z4807 u8 8) u72 72) u86 86),Z924,Z924⟩,⟨(R Z1786 u36 36),Z6880,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2698 u120 120),(R (R Z7328 u21 21) u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3757,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,(R Z5088 u86 86),Z1111,Z1111⟩,⟨Z2117,Z7005,Z2117,Z2117⟩,⟨(R u56 Z2881 56),Z7518,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4020 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z5441 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R (R Z7106 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3155,(R (R Z7611 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z722,Z4550,Z722,Z722⟩,⟨(R Z1547 u86 86),(R (R Z6766 u21 21) u85 85),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2561,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2561,Z2561⟩,⟨Z3280,(R (R Z7717 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,Z7833,(R u65 Z62 65)⟩,⟨(R u91 Z970 91),(R (R Z4840 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1854,Z6907,Z1854,Z1854⟩,⟨(R u56 Z2755 56),Z7354,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R Z2169 u108 108),Z7025,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7547 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u80 Z596 80),Z4124,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1424 91),Z5636,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,Z7132,Z2406,Z2406⟩,⟨Z3196,(R (R Z7628 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u80 Z759 80),Z4726,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1585 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,Z7244,Z2586,Z2586⟩,⟨(R Z3312 u120 120),Z7747,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1008,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1008,Z1008⟩,⟨(R u101 Z1901 101),Z6931,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2810 56),(R (R Z7382 u44 44) u108 108),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u56 Z1219 56),Z5163,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 Z2285 37),Z7047,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),(R (R Z7574 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z666,Z4180,Z666,Z666⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5772 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2438,(R (R Z7156 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3219,Z7661,Z3219,Z3219⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4762 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1635 80),Z6825,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2626,(R (R Z7273 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3372,Z7765,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,Z7793,(R u1 Z18 1)⟩,⟨Z896,(R (R Z4792 u8 8) u72 72),Z896,Z896⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6863 u44 44) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),Z7308,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z181,Z3719,Z181,Z181⟩,⟨Z1035,(R Z4911 u36 36),Z1035,Z1035⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6978,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u56 Z2868 56),(R (R Z7498 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z506,(R (R (R Z3990 u8 8) u72 72) u86 86),Z506,Z506⟩,⟨(R Z1356 u89 89),(R Z5377 u36 36),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2342,Z7094,Z2342,Z2342⟩,⟨(R u57 Z3106 57),(R (R Z7599 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z702,Z4448,Z702,Z702⟩,⟨Z1519,Z6747,Z1519,Z1519⟩,⟨(R u121 Z2519 121),Z7187,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3268,Z7691,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R (R Z7821 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z931 u86 86),(R (R Z4814 u8 8) u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1799,Z6889,Z1799,Z1799⟩,⟨(R u37 Z2706 37),(R (R Z7336 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1115,(R (R Z5092 u36 36) u86 86),Z1115,Z1115⟩,⟨(R Z2140 u44 44),Z7010,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2916 57),Z7525,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4028 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),(R Z5462 u86 86),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),Z7113,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3174,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z739,(R Z4584 u36 36),Z739,Z739⟩,⟨(R Z1552 u86 86),Z6775,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2571,(R (R Z7225 u21 21) u85 85),Z2571,Z2571⟩,⟨(R u56 Z3284 56),Z7724,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7840,(R u65 Z66 65)⟩,⟨(R u91 Z979 91),(R (R Z4846 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1863,Z6911,Z1863,Z1863⟩,⟨(R u56 Z2766 56),Z7359,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3828,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),(R Z5128 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2207,Z7030,Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R (R Z7551 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4132 u86 86),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1429 91),Z5693,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2415,Z7136,Z2415,Z2415⟩,⟨Z3200,(R (R Z7636 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z765,(R (R Z4744 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R Z6810 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2590,Z7253,Z2590,Z2590⟩,⟨Z3317,(R (R Z7751 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1015,(R (R Z4869 u8 8) u72 72),Z1015,Z1015⟩,⟨(R u37 Z1959 37),Z6953,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2819,Z7387,Z2819,Z2819⟩⟩,⟨⟨Z463,Z3873,Z463,Z463⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z5175,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z2307 101),Z7051,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨Z1503,Z5850,Z1503,Z1503⟩,⟨(R (R Z2461 u16 16) u44 44),Z7161,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3239,(R (R Z7668 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4767 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1643,Z6833,Z1643,Z1643⟩,⟨Z2639,(R (R Z7277 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3378,(R (R Z7769 u44 44) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R (R Z7801 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z905,(R (R Z4797 u8 8) u72 72),Z905,Z905⟩,⟨Z1752,(R (R Z6867 u44 44) u108 108),Z1752,Z1752⟩,⟨Z2681,Z7314,Z2681,Z2681⟩⟩,⟨⟨(R Z188 u72 72),Z3742,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1039,Z5072,Z1039,Z1039⟩,⟨(R u57 Z2076 57),Z6986,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u56 Z2872 56),Z7503,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z510,(R (R Z4000 u8 8) u72 72),Z510,Z510⟩,⟨(R u27 Z1364 27),Z5403,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2351 u38 38),(R (R Z7098 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7603 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4468,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1530,Z6756,Z1530,Z1530⟩,⟨(R u121 Z2532 121),(R (R Z7208 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3272 56),Z7699,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R (R Z7825 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z935 u86 86),(R (R Z4824 u8 8) u72 72),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R Z1814 u103 103),(R (R Z6894 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2729 101),Z7340,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3784,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1158,(R Z5099 u86 86),Z1158,Z1158⟩,⟨Z2160,(R (R Z7017 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2926 57),Z7535,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z560,(R (R Z4040 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1400 27),(R (R Z5470 u36 36) u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,Z7118,Z2382,Z2382⟩,⟨Z3181,(R (R Z7619 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R Z747 u16 16),Z4670,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1560 27),Z6795,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z7232,Z2578,Z2578⟩,⟨Z3296,Z7735,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7845,(R u65 Z70 65)⟩,⟨Z989,(R (R Z4852 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1868 u108 108),Z6921,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2784,Z7365,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),Z3839,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1202,Z5135,Z1202,Z1202⟩,⟨(R (R Z2219 u108 108) u123 123),Z7035,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2953 57),Z7562,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,⟨(R Z1470 u25 25),Z5736,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2427,Z7144,Z2427,Z2427⟩,⟨Z3204,(R (R Z7645 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4754 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,(R (R Z6814 u21 21) u85 85),Z1606,Z1606⟩,⟨Z2594,(R (R Z7258 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3327,Z7755,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,(R (R Z4876 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1969 37),(R (R Z6960 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7394,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z7057,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7585 u21 21) u85 85),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z679,Z4292,Z679,Z679⟩,⟨Z1507,Z5856,Z1507,Z1507⟩,⟨Z2469,Z7168,Z2469,Z2469⟩,⟨Z3251,(R (R Z7672 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u1 Z833 1),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u80 Z1649 80),Z6840,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2645 u123 123),Z7281,(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3385,(R (R Z7776 u44 44) u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3483,Z7808,(R u65 Z26 65)⟩,⟨Z911,(R (R (R Z4801 u8 8) u72 72) u86 86),Z911,Z911⟩,⟨(R Z1761 u102 102),Z6873,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2689,(R (R Z7322 u21 21) u85 85),Z2689,Z2689⟩⟩,⟨⟨(R Z192 u72 72),Z3749,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1107,Z5081,Z1107,Z1107⟩,⟨(R u121 Z2102 121),Z6997,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2876 56),Z7509,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4008 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),Z5411,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,(R (R Z7102 u21 21) u85 85),Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R (R Z7607 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4526,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1538,Z6761,Z1538,Z1538⟩,⟨Z2553,(R (R Z7216 u21 21) u85 85),Z2553,Z2553⟩,⟨Z3276,(R (R Z7713 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R (R Z7829 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u27 Z945 27),(R (R Z4836 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1847,Z6900,Z1847,Z1847⟩,⟨(R u101 Z2740 101),(R (R Z7346 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3791,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1181,(R Z5105 u36 36),Z1181,Z1181⟩,⟨(R Z2164 u108 108),(R (R Z7021 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2933 121),Z7542,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4048 u8 8) u72 72),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z5601,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2389,Z7126,Z2389,Z2389⟩,⟨Z3192,(R (R Z7623 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R u80 Z754 80),Z4700,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1571 27),Z6801,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,Z7236,Z2582,Z2582⟩,⟨Z3303,(R (R Z7741 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,Z7850,(R u1 Z89 1)⟩,⟨Z1002,(R (R Z4858 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u37 Z1885 37),(R (R Z6925 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7378 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3859,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1210 56),(R Z5148 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2276,(R (R Z7040 u21 21) u85 85),Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R (R Z7569 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z650,Z4156,Z650,Z650⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5754 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2433 u103 103),(R (R Z7152 u44 44) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3208,Z7650,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1630 u16 16),Z6819,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2619 u59 59),Z7267,(R Z2619 u59 59),(R Z2619 u59 59)⟩,⟨Z3351,Z7760,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z1027,(R (R Z4888 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u37 Z1973 37),(R (R Z6965 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2860 56),(R (R Z7490 u21 21) u85 85),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z484,(R (R Z3974 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1330 u25 25),Z5192,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2325,Z7065,Z2325,Z2325⟩,⟨Z3093,(R (R Z7591 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨Z689,(R Z4324 u86 86),Z689,Z689⟩,⟨Z1511,Z6730,Z1511,Z1511⟩,⟨(R u80 Z2476 80),Z7176,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3259 u123 123),Z7676,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4781 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1654,Z6844,Z1654,Z1654⟩,⟨Z2649,Z7286,Z2649,Z2649⟩,⟨Z3403,(R (R Z7780 u44 44) u108 108),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z7787,(R u1 Z9 1)⟩,⟨Z887,(R (R Z4787 u8 8) u72 72),Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6858,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2658 56),Z7291,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3712,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1032,(R (R Z4901 u8 8) u72 72),Z1032,Z1032⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z6975 u44 44) u108 108),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 Z2865 56),(R (R Z7495 u21 21) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z499,(R (R Z3984 u8 8) u72 72),Z499,Z499⟩,⟨Z1353,(R Z5373 u36 36),Z1353,Z1353⟩,⟨Z2336,(R (R Z7088 u44 44) u108 108),Z2336,Z2336⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7596 u21 21) u85 85),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4364 u86 86),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1516,Z6742,Z1516,Z1516⟩,⟨(R u57 Z2497 57),Z7182,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3265,Z7683,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R (R Z7818 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z925,(R (R (R Z4810 u8 8) u72 72) u86 86),Z925,Z925⟩,⟨(R Z1787 u36 36),Z6881,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2699 u120 120),(R (R Z7329 u21 21) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3758,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1112,(R Z5089 u86 86),Z1112,Z1112⟩,⟨Z2122,Z7007,Z2122,Z2122⟩,⟨(R u56 Z2884 56),Z7519,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4022 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5443 u86 86),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2371,Z7108,Z2371,Z2371⟩,⟨Z3158,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4568 u36 36),Z724,Z724⟩,⟨(R Z1548 u86 86),Z6767,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2563,(R (R Z7222 u21 21) u85 85),Z2563,Z2563⟩,⟨(R u56 Z3281 56),Z7719,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,Z7837,(R u65 Z63 65)⟩,⟨(R u91 Z971 91),(R (R Z4842 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1856,Z6908,Z1856,Z1856⟩,⟨(R u56 Z2757 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3816,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1194,(R Z5117 u36 36),Z1194,Z1194⟩,⟨Z2170,Z7026,Z2170,Z2170⟩,⟨Z2946,(R (R Z7548 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z602 80),Z4126,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1425 91),Z5674,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2409,Z7133,Z2409,Z2409⟩,⟨Z3197,(R (R Z7629 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z760 80),Z4730,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1586 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,Z7246,Z2587,Z2587⟩,⟨(R Z3314 u120 120),(R (R Z7748 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1011,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1011,Z1011⟩,⟨(R u101 Z1902 101),Z6947,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2811 56),Z7383,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z455 u89 89),Z3864,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1232,Z5165,Z1232,Z1232⟩,⟨(R u37 Z2290 37),Z7048,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2979 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z668,Z4184,Z668,Z668⟩,⟨Z1500,(R Z5774 u36 36),Z1500,Z1500⟩,⟨Z2443,(R (R Z7157 u44 44) u108 108),Z2443,Z2443⟩,⟨(R Z3233 u59 59),Z7662,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4763 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u80 Z1640 80),Z6826,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2627,(R (R Z7274 u44 44) u108 108),Z2627,Z2627⟩,⟨Z3373,Z7766,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,(R (R Z7797 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z898,(R (R Z4793 u8 8) u72 72),Z898,Z898⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6864 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),Z7309,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z182,Z3721,Z182,Z182⟩,⟨Z1036,(R Z4981 u36 36),Z1036,Z1036⟩,⟨(R u57 Z2067 57),Z6979,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2869 56),(R (R Z7499 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z507,(R (R (R Z3992 u8 8) u72 72) u86 86),Z507,Z507⟩,⟨(R Z1357 u89 89),(R Z5379 u36 36),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2345,(R (R Z7095 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R (R Z7600 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z703,Z4460,Z703,Z703⟩,⟨Z1520,(R (R Z6751 u21 21) u85 85),Z1520,Z1520⟩,⟨(R u121 Z2523 121),(R (R Z7202 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u56 Z3269 56),Z7693,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R (R Z7822 u44 44) u108 108),Z35⟩,⟨(R Z932 u86 86),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1801,Z6890,Z1801,Z1801⟩,⟨(R u37 Z2712 37),Z7337,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3763,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1148,(R Z5093 u86 86),Z1148,Z1148⟩,⟨Z2148,Z7012,Z2148,Z2148⟩,⟨(R u57 Z2917 57),Z7526,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4030 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),(R (R Z5464 u36 36) u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2379 u102 102),Z7114,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3178,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z740,Z4662,Z740,Z740⟩,⟨Z1553,Z6777,Z1553,Z1553⟩,⟨Z2573,(R (R Z7226 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3291,Z7727,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,Z7842,(R u65 Z67 65)⟩,⟨(R u91 Z980 91),(R (R Z4847 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1865 u108 108),Z6913,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2768 56),Z7361,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3829,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1199,Z5129,Z1199,Z1199⟩,⟨Z2211,Z7031,Z2211,Z2211⟩,⟨(R u57 Z2950 57),Z7554,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4136,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1430 91),Z5700,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2418,Z7139,Z2418,Z2418⟩,⟨Z3201,Z7640,Z3201,Z3201⟩⟩,⟨⟨Z768,(R (R Z4751 u8 8) u72 72),Z768,Z768⟩,⟨(R u91 Z1596 91),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2591,Z7254,Z2591,Z2591⟩,⟨Z3319,(R (R Z7752 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R (R Z4870 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1960 37),Z6956,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,Z7390,Z2824,Z2824⟩⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z5176,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u101 Z2310 101),Z7054,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3052,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z676,Z4220,Z676,Z676⟩,⟨Z1504,Z5851,Z1504,Z1504⟩,⟨Z2463,Z7163,Z2463,Z2463⟩,⟨Z3245,(R (R Z7669 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4768 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1644 80),Z6835,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2641 u123 123),Z7278,(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3380,Z7771,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R (R Z7802 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z906,(R (R Z4798 u8 8) u72 72),Z906,Z906⟩,⟨Z1753,(R (R Z6868 u44 44) u108 108),Z1753,Z1753⟩,⟨Z2683,Z7318,Z2683,Z2683⟩⟩,⟨⟨(R Z189 u72 72),Z3743,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1040,(R Z5073 u86 86),Z1040,Z1040⟩,⟨(R u121 Z2093 121),Z6988,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2873 56),(R (R Z7505 u44 44) u108 108),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z511,(R (R Z4002 u8 8) u72 72),Z511,Z511⟩,⟨(R u27 Z1371 27),Z5405,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2353 u38 38),(R (R Z7099 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7604 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4478,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1532,(R (R Z6757 u44 44) u108 108),Z1532,Z1532⟩,⟨Z2537,Z7209,Z2537,Z2537⟩,⟨(R u56 Z3273 56),Z7700,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7826 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z936,(R (R Z4826 u8 8) u72 72),Z936,Z936⟩,⟨Z1815,Z6895,Z1815,Z1815⟩,⟨(R u101 Z2732 101),Z7341,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3786,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1167,(R Z5100 u86 86),Z1167,Z1167⟩,⟨Z2161,(R (R Z7018 u44 44) u108 108),Z2161,Z2161⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7539 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z565,(R (R Z4042 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z5492 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2383,(R (R Z7121 u44 44) u108 108),Z2383,Z2383⟩,⟨Z3186,(R (R Z7620 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z751 80),Z4676,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1565 27),Z6798,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2579,Z7233,Z2579,Z2579⟩,⟨Z3297,Z7736,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7846,(R u65 Z71 65)⟩,⟨Z992,(R (R Z4853 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1869 u108 108),Z6922,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7371,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3849,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1203,Z5136,Z1203,Z1203⟩,⟨(R (R Z2220 u108 108) u123 123),Z7036,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2954 57),Z7566,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z640,(R Z4150 u36 36),Z640,Z640⟩,⟨Z1476,Z5737,Z1476,Z1476⟩,⟨(R Z2429 u103 103),(R (R Z7145 u44 44) u108 108),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3205,Z7646,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4755 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1627 u16 16),(R (R Z6815 u21 21) u85 85),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2600,Z7264,Z2600,Z2600⟩,⟨Z3337,Z7757,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1022,(R (R Z4882 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u37 Z1970 37),(R (R Z6961 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7395,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨Z1324,Z5184,Z1324,Z1324⟩,⟨(R u101 Z2317 101),(R (R Z7061 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7586 u21 21) u85 85),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z680,Z4304,Z680,Z680⟩,⟨Z1508,Z6720,Z1508,Z1508⟩,⟨(R u80 Z2470 80),Z7169,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3252,Z7673,Z3252,Z3252⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4775 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1650,(R (R Z6841 u44 44) u108 108),Z1650,Z1650⟩,⟨(R Z2646 u123 123),Z7282,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3386,(R (R Z7777 u44 44) u108 108),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7810,(R u65 Z27 65)⟩,⟨Z913,(R (R (R Z4802 u8 8) u72 72) u86 86),Z913,Z913⟩,⟨Z1762,Z6874,Z1762,Z1762⟩,⟨Z2693,(R (R Z7324 u21 21) u85 85),Z2693,Z2693⟩⟩,⟨⟨(R Z193 u72 72),Z3750,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1108,Z5083,Z1108,Z1108⟩,⟨(R u121 Z2106 121),Z7000,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2877 56),Z7513,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1381 91),(R Z5431 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2361,(R (R Z7103 u21 21) u85 85),Z2361,Z2361⟩,⟨(R u121 Z3144 121),(R (R Z7608 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4542,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1539,Z6762,Z1539,Z1539⟩,⟨Z2557,(R (R Z7217 u21 21) u85 85),Z2557,Z2557⟩,⟨Z3277,(R (R Z7714 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R (R Z7830 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u27 Z954 27),(R (R Z4837 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,Z6901,Z1848,Z1848⟩,⟨(R Z2748 u85 85),Z7347,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z300,Z3792,Z300,Z300⟩,⟨Z1182,Z5109,Z1182,Z1182⟩,⟨(R Z2165 u108 108),Z7022,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2939 121),Z7543,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4052,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2392,Z7129,Z2392,Z2392⟩,⟨Z3193,(R (R Z7624 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u80 Z755 80),Z4704,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1572 27),Z6802,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2583,Z7238,Z2583,Z2583⟩,⟨Z3306,Z7742,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3633,Z7851,(R u1 Z90 1)⟩,⟨Z1003,(R (R (R Z4859 u8 8) u36 36) u72 72),Z1003,Z1003⟩,⟨(R (R u37 Z1888 37) u38 38),Z6926,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7379 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1212,(R Z5152 u36 36),Z1212,Z1212⟩,⟨(R u37 Z2278 37),Z7041,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z654,Z4160,Z654,Z654⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5758 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2434 u103 103),(R (R Z7153 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3209,(R (R Z7653 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z815 80),(R (R Z4759 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1631 u16 16),(R (R Z6822 u44 44) u108 108),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2620 u59 59),Z7268,(R Z2620 u59 59),(R Z2620 u59 59)⟩,⟨Z3352,Z7762,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3691,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1028,(R (R Z4889 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u37 Z1974 37),(R (R Z6966 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2861 56),(R (R Z7491 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z488,(R (R Z3976 u8 8) u72 72),Z488,Z488⟩,⟨Z1344,Z5199,Z1344,Z1344⟩,⟨Z2329,(R (R Z7082 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3096,(R (R Z7592 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z690,(R Z4342 u86 86),Z690,Z690⟩,⟨Z1512,Z6731,Z1512,Z1512⟩,⟨(R u80 Z2477 80),Z7177,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3260 u123 123),Z7678,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4782 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6847,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2651,Z7287,Z2651,Z2651⟩,⟨Z3413,(R (R Z7781 u44 44) u108 108),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31445 ok31445)
