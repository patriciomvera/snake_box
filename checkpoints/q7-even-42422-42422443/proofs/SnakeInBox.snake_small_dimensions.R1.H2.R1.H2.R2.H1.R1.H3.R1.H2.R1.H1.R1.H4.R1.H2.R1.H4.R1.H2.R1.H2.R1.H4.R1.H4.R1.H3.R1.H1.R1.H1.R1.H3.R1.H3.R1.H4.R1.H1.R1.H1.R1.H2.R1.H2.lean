import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s32111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300894658461736) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 6862999535715749363752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430150867) (lf 1153019921904435236) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 107762474844186) (lf 8121131061) (lf 8121131061))) (node (node (lf 17985536004) (lf 1035951072684589152) (lf 17985536004) (lf 17985536004)) (node (lf 97318524477583) (lf 1035937877135769646) (lf 97318524477583) (lf 97318524477583)) (node (lf 139103322218653) (lf 16577708126) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634616894) (lf 8560289137286418513952) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426366930962) (lf 138550008840236) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 806222407751811080) (lf 8120639541) (lf 8120639541)) (node (lf 107598678076773038304280612) (lf 8707601867903835865096) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195163) (lf 8781650074967428808752) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225560) (lf 7895981166252251250712) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862583857) (lf 135800021286938) (lf 70922862583857) (lf 70922862583857)) (node (lf 68726792429613) (lf 8560027918612425900046) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178861) (lf 9445804944504986124382) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1597575) (lf 1035935128222482476) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 8265105207707556298792) (lf 101716705222821) (lf 101716705222821)) (node (lf 16443482325) (lf 1044931877552939056) (lf 16443482325) (lf 16443482325)) (node (lf 991351) (lf 9445723842328297963546) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 94568200896536) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430828) (lf 9150539925943575281722) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 140202833862871) (lf 1112516666074136668) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590849) (lf 990882084149493796) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4093878299) (lf 116560715481146) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 12013600776) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229092) (lf 1071931485487333384) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 1062970465587003452) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453079192) (lf 7895918118056491204636) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1153027620231119008) (lf 806234503990509600) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 69826438291535) (lf 8560172033800502018062) (lf 69826438291535) (lf 69826438291535)) (lf 3187075))) (node (node (node (lf 1613957) (lf 1144021519816441908) (lf 1613957) (lf 1613957)) (node (lf 12550774947) (lf 8265006130714777223212) (lf 12550774947) (lf 12550774947)) (node (lf 8120967193) (lf 127550328635443) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 8707601881097975398432) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848893111255172) (lf 123155772080156) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1482931) (lf 1117010368754810966) (lf 1482931) (lf 1482931)) (node (lf 6510338081) (lf 1153051258992459884) (lf 6510338081) (lf 6510338081)) (node (lf 17249050849) (lf 8707854084876131860516) (lf 17249050849) (lf 17249050849))) (node (node (lf 52228882915343) (lf 15302459492) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 1112519958971924488) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500738601) (lf 8707854069482969071624) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 9445723865418042146884) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 900822190524940316) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 954873085387358340) (lf 990879886938439712) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2105583) (lf 8781695092272004923406) (lf 2105583) (lf 2105583)) (lf 11677491246))) (node (node (node (lf 1188963496369373188) (lf 116561655914580) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4094009381) (lf 8486529189186280128556) (lf 4094009381) (lf 4094009381)) (node (lf 68725718605853) (lf 1044942872669356083) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 8191237162221244547104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 13423149096) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 9150593984532266614870) (lf 1515687) (lf 1515687)) (node (lf 17248821409) (lf 8117261021547782684680) (lf 17248821409) (lf 17248821409)) (node (lf 3211529) (lf 8191237171017337569328) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592719) (lf 138553498501216) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 1044933529370951694) (lf 8523358271) (lf 8523358271)) (node (lf 9150634525732254580904) (lf 8117261024846317568014) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178845) (lf 140752387571806) (lf 3178845) (lf 3178845))) (node (node (lf 8412526040113757855906) (lf 7822176178857304195102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 135800692375588) (lf 1925315) (lf 1925315)) (node (lf 2007267) (lf 8117306067439661121562) (lf 2007267) (lf 2007267)) (lf 954870333587488792)))) (node (node (node (node (lf 155655) (lf 963877533915988008) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 7822257249148155150376) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430134419) (lf 882803945067020336) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8707745992987516633114) (lf 7852564533) (lf 7852564533))) (node (node (lf 1215997190170861574) (lf 1035953271707844708) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12819226767) (lf 9298276001523035996206) (lf 12819226767) (lf 12819226767)) (node (lf 1135030266232520860) (lf 16577790056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445881521099734106302) (lf 8781713116566119088160) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073885339) (lf 105564793733166) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 738665113665699848) (lf 8120639529) (lf 8120639529)) (node (lf 130307497681061) (lf 96766150443016) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178785) (lf 1044942872669356092) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 1117002668952191000) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862469153) (lf 990876586591281178) (lf 70922862469153) (lf 70922862469153)) (node (lf 13429788191944845590572) (lf 8117360104038119899150) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309933))) (node (node (node (lf 873787397950718084) (lf 878307492130979886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447385737) (lf 9371954888128416448552) (lf 128104447385737) (lf 128104447385737)) (node (lf 1108007568553951382) (lf 1112518862144634928) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089207) (lf 8707908122574102265882) (lf 2089207) (lf 2089207))) (node (node (lf 14295441555) (lf 116558433779736) (lf 14295441555) (lf 14295441555)) (node (lf 11879702697) (lf 9298194943326812946490) (lf 11879702697) (lf 11879702697)) (node (lf 140202699579551) (lf 1112519964609069148) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421270592) (lf 107763145932836) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 51131384602653) (lf 13423345728) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845856923) (lf 990866692798906376) (lf 16845856923) (lf 16845856923)) (node (lf 9003074085041038983332) (lf 8560172030501967134728) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 1071978764487606332) (lf 3424565) (lf 3424565))) (node (node (lf 1351843) (lf 8486258964412544385052) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 87964957171744) (lf 565315) (lf 565315)) (node (lf 13503584176538449985582) (lf 127552879132686) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3416479))) (node (node (node (lf 1543577607) (lf 1116999922454822970) (lf 1543577607) (lf 1543577607)) (node (lf 102266259734690) (lf 9371810775139363586092) (lf 102266259734690) (lf 102266259734690)) (node (lf 6376087579) (lf 135805524607036) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 8117360113933724549152) (lf 16980599019) (lf 16980599019))) (node (node (lf 954862087519273092) (lf 94568603549726) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1482805) (lf 1144037464077221984) (lf 1482805) (lf 1482805)) (node (lf 70925010313249) (lf 6493893499862860808200) (lf 70925010313249) (lf 70925010313249)) (node (lf 17249018049) (lf 8781650068370359042084) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521357615247) (lf 17047289982) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311901) (lf 806234502782550030) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016103) (lf 8707863076682223829000) (lf 16712016103) (lf 16712016103)) (node (lf 3178821) (lf 9445732872617296904260) (lf 3178821) (lf 3178821))) (node (node (lf 95119098552483) (lf 9371810766343270563868) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490495625) (lf 1044923082466983968) (lf 13490495625) (lf 13490495625)) (node (lf 15906709681) (lf 9445804900524521013262) (lf 15906709681) (lf 15906709681)) (lf 14228676692))) (node (node (node (lf 92919001325703) (lf 126457260564582) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686309) (lf 9372062976718496792620) (lf 11879686309) (lf 11879686309)) (node (lf 68725718556701) (lf 1062957276212330564) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 9445615759235775758368) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88520954929289) (lf 125355600674856) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 9298276029010826690656) (lf 1466535) (lf 1466535)) (node (lf 15504023779) (lf 8781343808202534502408) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 120958090969136) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104910) (lf 139653278580836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 1062927585371848718) (lf 8523341855) (lf 8523341855)) (node (lf 7449960547) (lf 720654009731645454) (lf 7449960547) (lf 7449960547)) (node (lf 3293533) (lf 130857722298476) (lf 3293533) (lf 3293533))) (node (node (lf 8412526040113757855876) (lf 9371720695450234617886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6375989263) (lf 1112496871106445348) (lf 6375989263) (lf 6375989263)) (node (lf 2023651) (lf 7231916395095520575514) (lf 2023651) (lf 2023651)) (lf 1116999920173121560)))) (node (node (node (node (lf 548883) (lf 1116999921246863400) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 9298023796645367906344) (lf 57727649128457) (lf 57727649128457)) (node (lf 5704933445) (lf 12013928496) (lf 5704933445) (lf 5704933445)) (node (lf 16712114357) (lf 122056126218266) (lf 16712114357) (lf 16712114357))) (node (node (lf 96217938911367) (lf 1117019164512288870) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 9371810779537410097204) (lf 131404458745999) (lf 131404458745999)) (node (lf 69825498701911) (lf 15973376110) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 7231916400593078714404) (lf 2105473) (lf 2105473))) (node (node (lf 837756402579759250) (lf 125356003328046) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 74770817638408) (lf 16711622837) (lf 16711622837)) (node (lf 134705812644037) (lf 8707655911099364409352) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227941) (lf 14764703804) (lf 3227941) (lf 3227941))) (node (node (lf 106113677893785) (lf 8412670144302153367576) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 1112518860668239898) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906726061) (lf 882783596854083598) (lf 15906726061) (lf 15906726061)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 878307492533633076) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 9372062974519473537064) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8120885333) (lf 135802839924796) (lf 8120885333) (lf 8120885333)) (node (lf 8121032761) (lf 9445804907121590779930) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537345157) (lf 138548666662936) (lf 10537345157) (lf 10537345157)) (node (lf 12953460909) (lf 9298167925027583557696) (lf 12953460909) (lf 12953460909)) (node (lf 9371954918371161129118) (lf 1062977067421630568) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249067261) (lf 9445615761434799013924) (lf 17249067261) (lf 17249067261))) (node (node (lf 121506840682651) (lf 125357211287616) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 1112511162878771208) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266394278) (lf 120955406614536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 127556503011396) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 900814493943431196) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 882803943993278496) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 8560280120191559106574) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 954870336271843392) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124066) (lf 8265105209906579554348) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832853147) (lf 13153894451) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 882793492458733600) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671562903) (lf 123155906297886) (lf 10671562903) (lf 10671562903)) (node (lf 12416622757) (lf 1135043458961997944) (lf 12416622757) (lf 12416622757)) (node (lf 141302345490653) (lf 8190993954647226564616) (lf 141302345490653) (lf 141302345490653)) (node (lf 3162371) (lf 8781713118765142343716) (lf 3162371) (lf 3162371))) (node (node (lf 122606352326807) (lf 138552693194836) (lf 122606352326807) (lf 122606352326807)) (node (lf 95507501207548606221221916) (lf 135799215980558) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638241481) (lf 8781695088973470040072) (lf 15638241481) (lf 15638241481)) (node (lf 3293509) (lf 122060555403356) (lf 3293509) (lf 3293509))) (node (node (lf 125906229436579) (lf 9371909845535072895004) (lf 125906229436579) (lf 125906229436579)) (node (lf 745551) (lf 1112519960582537248) (lf 745551) (lf 745551)) (node (lf 1908913) (lf 8117288053041151606810) (lf 1908913) (lf 1908913)) (lf 15436636262))) (node (node (node (lf 110512261243017) (lf 963886881576763476) (lf 110512261243017) (lf 110512261243017)) (node (lf 129754184655012) (lf 9150395804158429397038) (lf 129754184655012) (lf 129754184655012)) (node (lf 12839492372788973043740) (lf 1153029268759904324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513900345131228) (lf 129753110380576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101715631349897) (lf 139649252048936) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023615) (lf 9298194966416557129828) (lf 2023615) (lf 2023615)) (node (lf 8634112179769926238370) (lf 8117288043145546956808) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 130853695766576) (lf 3326221) (lf 3326221))) (node (node (lf 18144022470681) (lf 139654620758136) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114341567) (lf 1153019920428040206) (lf 17114341567) (lf 17114341567)) (node (lf 1941739) (lf 8191075022739054264334) (lf 1941739) (lf 1941739)) (node (lf 3342687) (lf 8781650099156684619868) (lf 3342687) (lf 3342687))) (node (node (lf 11745435815) (lf 8412490009113151242280) (lf 11745435815) (lf 11745435815)) (node (lf 1695887) (lf 990882084149420068) (lf 1695887) (lf 1695887)) (node (lf 2056403) (lf 8560081968405024210970) (lf 2056403) (lf 2056403)) (lf 963877533110681628)))) (node (node (node (node (lf 1335429) (lf 878307491996762156) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 1117002670025932840) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832804051) (lf 990888683031461936) (lf 14832804051) (lf 14832804051)) (node (lf 16443547861) (lf 140747824168986) (lf 16443547861) (lf 16443547861))) (node (node (lf 927837191354310790) (lf 1144050657881211000) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622121) (lf 9150449853951027707962) (lf 35737416622121) (lf 35737416622121)) (node (lf 69825364418591) (lf 999920075568562268) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 8707655926492527198244) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 882780298319126536) (lf 12416524441) (lf 12416524441)) (node (lf 134706081079461) (lf 990866690986704904) (lf 134706081079461) (lf 134706081079461)) (node (lf 3457321) (lf 15972810812) (lf 3457321) (lf 3457321))) (node (node (lf 864779649745649816) (lf 9150548914451132366872) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695649) (lf 1153006175592538138) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980484269) (lf 1071934784022216718) (lf 16980484269) (lf 16980484269)) (lf 3252619))) (node (node (node (lf 1122437) (lf 1008913530995081268) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 7084360466799689891884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8120885273) (lf 120952453562419) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284664) (lf 90170691190816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295441541) (lf 105563585773596) (lf 14295441541) (lf 14295441541)) (node (lf 434227) (lf 9372062987713613070400) (lf 434227) (lf 434227)) (node (lf 6510338141) (lf 1153049059969204328) (lf 6510338141) (lf 6510338141)) (node (lf 17249067201) (lf 129753378816036) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 1112516660436992008) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908841) (lf 130851011411976) (lf 1908841) (lf 1908841)) (node (lf 3178813) (lf 8191345268403510935620) (lf 3178813) (lf 3178813))) (node (node (lf 29139809902597) (lf 9150359765465805717532) (lf 29139809902597) (lf 29139809902597)) (node (lf 11953940565910645915652) (lf 10738393120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9372022478413690945710) (lf 8707863079980758712334) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 1035935129564659776) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 8412724198492798189612) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569883) (lf 990899682174271556) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 1062937480237908000) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 94569274638376) (lf 14429642899) (lf 14429642899)) (node (lf 417815) (lf 9150548947436481200212) (lf 417815) (lf 417815)) (node (lf 141302345490593) (lf 9445372551661757775880) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 11811651632) (lf 3318163) (lf 3318163))) (node (node (lf 105014032031887) (lf 139652339056726) (lf 105014032031887) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 9530433550) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16712016073) (lf 6493947546356924235790) (lf 16712016073) (lf 16712016073)) (node (lf 3244363) (lf 140752253354076) (lf 3244363) (lf 3244363))) (node (node (lf 125905424130181) (lf 8486529180390187106332) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695939) (lf 806241101328810020) (lf 1695939) (lf 1695939)) (node (lf 1007667) (lf 6493992588950267789338) (lf 1007667) (lf 1007667)) (lf 878294296514854936))) (node (node (node (lf 7379454317793297612932) (lf 1008923977362178134) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879702695) (lf 9297996778346138517550) (lf 11879702695) (lf 11879702695)) (node (lf 139103053766869) (lf 14764925020) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054703836) (lf 8560280130087163756576) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 50029859676187) (lf 117659287601196) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361316282518) (lf 9372081021903331885156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 57731139018789) (lf 7231862342004387381256) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 8707854091473201627184) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 7822176175558769311768) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226783) (lf 792718200235491354) (lf 12819226783) (lf 12819226783)) (node (lf 1925347) (lf 738668408241160206) (lf 1925347) (lf 1925347)) (node (lf 3408231) (lf 8781713149551467921500) (lf 3408231) (lf 3408231))) (node (node (lf 15503515811) (lf 6641611585233067819048) (lf 15503515811) (lf 15503515811)) (node (lf 1695945) (lf 1062939679261089828) (lf 1695945) (lf 1695945)) (node (lf 1728691) (lf 990876586591354906) (lf 1728691) (lf 1728691)) (lf 1116999920575774750))))) (node (node (node (node (node (lf 155653) (lf 878307491728326696) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 14698586323) (lf 1153057305299779620) (lf 14698586323) (lf 14698586323)) (node (lf 8389566565) (lf 8117450182627737239578) (lf 8389566565) (lf 8389566565))) (node (node (lf 17985536028) (lf 1117015865977405536) (lf 17985536028) (lf 17985536028)) (node (lf 105015240155279) (lf 1117002670428586030) (lf 105015240155279) (lf 105015240155279)) (node (lf 139103053717661) (lf 15570108467) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358756543) (lf 8707863089876363362336) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404369013426501148690) (lf 139649520484396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543145) (lf 806232303356608520) (lf 4362543145) (lf 4362543145)) (node (lf 107598678058756990325784612) (lf 8781388844198808289288) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277083) (lf 8707908134668730171440) (lf 3277083) (lf 3277083))) (node (node (lf 10625756967207516209176) (lf 9150359763266782461976) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 1112496870435356698) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399517284) (lf 8707601871202370748430) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195245) (lf 9445795942803289505896) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1335443) (lf 1116999921515298860) (lf 1335443) (lf 1335443)) (node (lf 97318121808009) (lf 9150548923247225389096) (lf 97318121808009) (lf 97318121808009)) (node (lf 16443416773) (lf 1044933531652653104) (lf 16443416773) (lf 16443416773)) (node (lf 1040503) (lf 8560289133987883630618) (lf 1040503) (lf 1040503))) (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381414440) (lf 9298167921729048674362) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 140202833862815) (lf 1062970470351863900) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889394241) (lf 1044925280483246116) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6241361947) (lf 123157785346106) (lf 6241361947) (lf 6241361947)) (node (lf 11585104751533025091634) (lf 9127780360) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8707908163813707907236) (lf 107761266884616) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326257) (lf 1071977664975962172) (lf 3326257) (lf 3326257))) (node (node (lf 1008911880453062808) (lf 8264852999531353325596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1153027620231053472) (lf 738678307805233184) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 69826438291503) (lf 8707745986390446866446) (lf 69826438291503) (lf 69826438291503)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 878307492936286266) (lf 13221798021) (lf 13221798021)) (node (lf 15772115117) (lf 8412580083304722071596) (lf 15772115117) (lf 15772115117)) (node (lf 1794139) (lf 127555362160700) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 9445471644047699640352) (lf 8523833435) (lf 8523833435))) (node (node (lf 954862087519273106) (lf 125354795368476) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1532083) (lf 1144031966519083094) (lf 1532083) (lf 1532083)) (node (lf 70925010329633) (lf 1153052358504087662) (lf 70925010329633) (lf 70925010329633)) (node (lf 17249050817) (lf 8781641061171104284708) (lf 17249050817) (lf 17249050817))) (node (node (lf 52228882882575) (lf 15436677222) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311925) (lf 1153019920025387016) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621353597059760168) (lf 8781641045777941495816) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3375425) (lf 8560289157077627813956) (lf 3375425) (lf 3375425))) (node (node (lf 88255274378863047984037892) (lf 7822257242551085383708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1112510064977739808) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248936113) (lf 9445777878926756741134) (lf 17248936113) (lf 17248936113)) (lf 13087653934))) (node (node (node (lf 1188972292462395396) (lf 117661167542358) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477723173) (lf 9150611975841031946284) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725987057749) (lf 1044942877702815812) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 8560172043696106668064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214797321) (lf 116559507521576) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 9371954913417183887446) (lf 1515671) (lf 1515671)) (node (lf 1153045214564941984) (lf 8191047997842755108872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 8560172052492199690288) (lf 3227913) (lf 3227913))) (node (node (lf 7010483411371519295630) (lf 139653010145376) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 1112516660839645198) (lf 4228341791) (lf 4228341791)) (node (lf 1925227) (lf 8559982882616152113166) (lf 1925227) (lf 1925227)) (node (lf 3195229) (lf 129757942218856) (lf 3195229) (lf 3195229))) (node (node (lf 8412490009117514285188) (lf 7084324430306089467934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 882795691481915428) (lf 1925339) (lf 1925339)) (node (lf 2007251) (lf 8191093043734633545754) (lf 2007251) (lf 2007251)) (lf 963877532842246168)))) (node (node (node (node (lf 286727) (lf 1008913530189774888) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 9297996775047603634216) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698569875) (lf 882802291974373424) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 8781532969282489057306) (lf 16980582645) (lf 16980582645))) (node (node (lf 1216014782356905990) (lf 1117018065000661092) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16040583343) (lf 8264979113515059462196) (lf 16040583343) (lf 16040583343)) (node (lf 1135028616763703452) (lf 15838576691) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099733975230) (lf 9445795903220870905888) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008776339) (lf 13423198254) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 1112479277041090568) (lf 12953526453) (lf 12953526453)) (node (lf 125909316706469) (lf 8117360100739585015816) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211553) (lf 1062957271447273532) (lf 3211553) (lf 3211553))) (node (node (lf 106113677910169) (lf 1144024266716463128) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241712) (lf 1112510064575086618) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639378441399468076) (lf 8560081961807954444302) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342701))) (node (node (node (lf 1089541) (lf 1116999921649516590) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 9298194933431208296488) (lf 101716705222793) (lf 101716705222793)) (node (lf 135254360342678) (lf 1112519961656279088) (lf 135254360342678) (lf 135254360342678)) (node (lf 2023655) (lf 8781695098869074690074) (lf 2023655) (lf 2023655))) (node (node (lf 12147990675) (lf 117657945423896) (lf 12147990675) (lf 12147990675)) (node (lf 12953460911) (lf 1117002671636545600) (lf 12953460911) (lf 12953460911)) (node (lf 9371954918371161194702) (lf 1044957166320730163) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14167680482238152835136) (lf 8117450188125295378468) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 6241624093) (lf 116561118134336) (lf 6241624093) (lf 6241624093)) (node (lf 1126004372998078618) (lf 1112510063367127048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 8707745983091911983112) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 1071984262045827132) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 9297915703657241051164) (lf 15235063971) (lf 15235063971)) (node (lf 1614019) (lf 98417028595744) (lf 1614019) (lf 1614019)) (node (lf 13503584176538181550126) (lf 129751902421006) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3441021))) (node (node (node (lf 2617319431) (lf 1135014320964337722) (lf 2617319431) (lf 2617319431)) (node (lf 128654538801314) (lf 1026930677746794540) (lf 128654538801314) (lf 128654538801314)) (node (lf 14967087323) (lf 130849266171955) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 8191147090228696973344) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080579607) (lf 13423067166) (lf 2080579607) (lf 2080579607)) (node (lf 93091568025198314593337380) (lf 1035953272043389028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838113) (lf 639585917903945736) (lf 8657838113) (lf 8657838113)) (node (lf 141303956119745) (lf 9445732855025110859812) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 105014166282395) (lf 117661971955796) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 792711603165724686) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257865) (lf 8781650052977196253192) (lf 15638257865) (lf 15638257865)) (node (lf 3195205) (lf 8707908145663846449220) (lf 3195205) (lf 3195205))) (node (node (lf 99517145063587) (lf 1135017067730141212) (lf 99517145063587) (lf 99517145063587)) (node (lf 128106595131529) (lf 1112516662047604768) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105581) (lf 720660606801412122) (lf 2105581) (lf 2105581)) (lf 14362894422))) (node (node (node (lf 110511187370119) (lf 136352865214584) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906250925) (lf 9372080991117006307372) (lf 15906250925) (lf 15906250925)) (node (lf 12839492374438441861204) (lf 1112518863486812228) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 120957017227296) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805780617) (lf 126455112319016) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 9372063005305799114848) (lf 1466519) (lf 1466519)) (node (lf 15772459235) (lf 6051252706886319079432) (lf 15772459235) (lf 15772459235)) (node (lf 3244301) (lf 122057602613296) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627843072142) (lf 136354877866086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575611) (lf 1112518859862933518) (lf 12953575611) (lf 12953575611)) (node (lf 8255299691) (lf 7231844330904412749838) (lf 8255299691) (lf 8255299691)) (node (lf 3342685) (lf 140753327095916) (lf 3342685) (lf 3342685))) (node (node (lf 3154452519) (lf 9150539910550412492830) (lf 3154452519) (lf 3154452519)) (node (lf 7449731087) (lf 11006271524) (lf 7449731087) (lf 7449731087)) (node (lf 2023635) (lf 96767358402586) (lf 2023635) (lf 2023635)) (lf 878304192388087836)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135014319756378152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57728185999369) (lf 9371810772940340330536) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241820741) (lf 11812134960) (lf 6241820741) (lf 6241820741)) (node (lf 16980549861) (lf 127553684439066) (lf 16980549861) (lf 16980549861))) (node (node (lf 113260302033030) (lf 1135033563021803622) (lf 113260302033030) (lf 113260302033030)) (node (lf 8781505959783715618958) (lf 9298167918430513791028) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332690001951) (lf 16577839214) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 96768029491236) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 981871590655615122) (lf 126455514972206) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 98415417982984) (lf 12953526441) (lf 12953526441)) (node (lf 134705812644005) (lf 8781442887394336833544) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309861) (lf 14898937916) (lf 3309861) (lf 3309861))) (node (node (lf 123705863938201) (lf 9150539907251877609496) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744801) (lf 1071941381091909658) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127639781) (lf 9529950222) (lf 139104127639781) (lf 139104127639781)) (lf 3342703))) (node (node (node (lf 303109) (lf 109964250480692) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 9372080988917983051816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839167513) (lf 491571) (lf 5839167513) (lf 5839167513)) (node (lf 113643749955258445950943288) (lf 6493992592248802672672) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147990681) (lf 139648178307096) (lf 12147990681) (lf 12147990681)) (node (lf 12953460905) (lf 9371954901322555981888) (lf 12953460905) (lf 12953460905)) (node (lf 9371954918370892693662) (lf 1071984266676387944) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002305) (lf 120957285662756) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14832345243) (lf 126456722931776) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311931) (lf 1044909887320383496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108013067185963174) (lf 122054918258696) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473719) (lf 129755526299716) (lf 3473719) (lf 3473719))) (node (node (lf 29139809902627) (lf 7822194192156302082076) (lf 29139809902627) (lf 29139809902627)) (node (lf 1459221260487139394) (lf 882793495881351200) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911023) (lf 8707854072781503954958) (lf 16040911023) (lf 16040911023)) (lf 3178881))) (node (node (node (lf 10134560903) (lf 963877535526600768) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 8412679162496524402732) (lf 1417261) (lf 1417261)) (node (lf 14967070931) (lf 13154803780) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 10737909792) (lf 17114816699) (lf 17114816699))) (node (node (lf 10268893319) (lf 136350046027806) (lf 10268893319) (lf 10268893319)) (node (lf 16443154597) (lf 1144050658216755320) (lf 16443154597) (lf 16443154597)) (node (lf 123710025212065) (lf 8559928836122088685576) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 9445795905419894161444) (lf 3195139) (lf 3195139))) (node (node (lf 105014166282383) (lf 139652204838996) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919687708) (lf 882803942785318926) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15638241449) (lf 9445777875628221857800) (lf 15638241449) (lf 15638241449)) (node (lf 3342661) (lf 127558113624156) (lf 3342661) (lf 3342661))) (node (node (lf 99517413531813) (lf 9150593952646429409308) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 1153009474127421472) (lf 876623) (lf 876623)) (node (lf 2105521) (lf 8560009910810986151962) (lf 2105521) (lf 2105521)) (lf 16644595832))) (node (node (node (lf 756688309476966532) (lf 1008922877850550356) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441811996) (lf 1153057307447263300) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606975724) (lf 130852622024736) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 828750302635278472) (lf 98967589650476) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 9371981942711529554020) (lf 1368215) (lf 1368215)) (node (lf 1876069) (lf 8707583853505326350344) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 140749300564016) (lf 3162383) (lf 3162383))) (node (node (lf 35736342749213) (lf 139654889193596) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 720660606197432346) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 8560009904213916385294) (lf 16040943843) (lf 16040943843)) (node (lf 3375457) (lf 8707908158857985982556) (lf 3375457) (lf 3375457))) (node (node (lf 11342766215) (lf 8486276985408123666472) (lf 11342766215) (lf 11342766215)) (node (lf 16040845519) (lf 990890335318802468) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 8781442897289941483546) (lf 2056371) (lf 2056371)) (lf 1008913529384468508)))) (node (node (node (node (lf 1597573) (lf 109964250415148) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 7896161319033439420456) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295916741) (lf 1112510066051481648) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 8191345245313766752282) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237139) (lf 1144052856904466556) (lf 1237139) (lf 1237139)) (node (lf 35737416605737) (lf 9298023806540972556346) (lf 35737416605737) (lf 35737416605737)) (node (lf 105784551419033653416149022) (lf 1112511168515915868) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808577) (lf 8781442902787499622436) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2214830107) (lf 105565196386356) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 882803942382665736) (lf 16711622825) (lf 16711622825)) (node (lf 130307497435301) (lf 999873890375663624) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522857) (lf 17180917820) (lf 3522857) (lf 3522857))) (node (node (lf 1008894837821505688) (lf 8412724187497681911832) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197630113) (lf 1153019921233346586) (lf 141300197630113) (lf 141300197630113)) (node (lf 1135037413930598572) (lf 107761669537806) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 1026927929504596020) (lf 11074084997) (lf 11074084997)) (node (lf 11745468579) (lf 8264952087519248678956) (lf 11745468579) (lf 11745468579)) (node (lf 8120967253) (lf 120958292295740) (lf 8120967253) (lf 8120967253)) (node (lf 1121531563521933496) (lf 8117306070738196004896) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295670937) (lf 13423050780) (lf 14295670937) (lf 14295670937)) (node (lf 483379) (lf 9372081002112122585152) (lf 483379) (lf 483379)) (node (lf 70925010329693) (lf 1153049056546578536) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358772929) (lf 130852890460196) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 18144022454287) (lf 14228717652) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 1062947927477813256) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755045) (lf 140746616209416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277117) (lf 8560280149878373056580) (lf 3277117) (lf 3277117))) (node (node (lf 55528894308389) (lf 9297933718055750565916) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377215173) (lf 16577200160) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960233) (lf 8781650056275731136526) (lf 16040960233) (lf 16040960233)) (lf 13087506460))) (node (node (node (lf 747680011046158471) (lf 1116999922857476160) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 4094042157) (lf 9150593961442522431532) (lf 4094042157) (lf 4094042157)) (node (lf 16846119067) (lf 990899678147739716) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 1071944679626866720) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546503) (lf 95668786282536) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 8412724220483030745172) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248821469) (lf 5903651732698609958920) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 1062946276330930224) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076303) (lf 125359358771296) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 16577052686) (lf 4362592315) (lf 4362592315)) (node (lf 16712016041) (lf 693632411967373326) (lf 16712016041) (lf 16712016041)) (node (lf 3260747) (lf 127558247841886) (lf 3260747) (lf 3260747))) (node (node (lf 125906229502117) (lf 9298275991627431346204) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794255) (lf 792723702357032996) (lf 1794255) (lf 1794255)) (node (lf 111830139851395718072385586) (lf 738675005310926874) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 878300893584719896))) (node (node (node (lf 900812294652502150) (lf 1026938375871692886) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12819243183) (lf 8486367060699206123566) (lf 12819243183) (lf 12819243183)) (node (lf 121510733455517) (lf 16577691740) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609204256988) (lf 8707854082677108604960) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10404224882845128286226) (lf 123156845821996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515577) (lf 135800021213210) (lf 1515577) (lf 1515577)) (node (lf 64328745918533) (lf 90169080578056) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293455) (lf 8781641067768174051376) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976808796184) (lf 7895963151853741735960) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325167) (lf 1112485875318915098) (lf 17114325167) (lf 17114325167)) (node (lf 2056427) (lf 7231862345302922264590) (lf 2056427) (lf 2056427)) (node (lf 3457383) (lf 9445804943405474496604) (lf 3457383) (lf 3457383))) (node (node (lf 11745419399) (lf 7084333443002902364200) (lf 11745419399) (lf 11745419399)) (node (lf 1843407) (lf 1062947929356861476) (lf 1843407) (lf 1843407)) (node (lf 9224480056518695862450) (lf 1044919782925107226) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1135014319085289502))))) (node (node (node (node (node (lf 286725) (lf 109964250382376) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 9297969753449839362088) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 96761050193968) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 8191237158922709663770) (lf 8389566549) (lf 8389566549))) (node (node (lf 147337511141380) (lf 1135030264486920288) (lf 147337511141380) (lf 147337511141380)) (node (lf 11745419407) (lf 9150620984139798331438) (lf 11745419407) (lf 11745419407)) (node (lf 1135030266232520916) (lf 15570722920) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140203773386943) (lf 8707908125872637149216) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008792731) (lf 98967723868206) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 738665109102297096) (lf 4362543129) (lf 4362543129)) (node (lf 128108474425541) (lf 9445471630853560107016) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522845) (lf 13153894460) (lf 3522845) (lf 3522845))) (node (node (lf 88521357631641) (lf 963880281621315608) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 10335182874) (lf 70922862567473) (lf 70922862567473)) (node (lf 1639370194860933164) (lf 7231916388498450808846) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3244397) (lf 9445804950002544263272) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597587) (lf 1135014320024813612) (lf 1597587) (lf 1597587)) (node (lf 128104984289445) (lf 9150593959243499175976) (lf 128104984289445) (lf 128104984289445)) (node (lf 1098999269653364932) (lf 1044931878560006192) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974951) (lf 8707863086577828479002) (lf 974951) (lf 974951))) (node (node (lf 10537345171) (lf 105563317338136) (lf 10537345171) (lf 10537345171)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 122610245099679) (lf 1112518865097424988) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926620958785) (lf 1062939679261163556) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 4093911069) (lf 136351925076026) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665754) (lf 16577003528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003056068993060733092) (lf 8117450172732132589576) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 1044957166320730172) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 9371657643955939688476) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 792721498770374688) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13503584176538450182222) (lf 120955809267726) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3375485))) (node (node (node (lf 1105927) (lf 954870335869190202) (lf 1105927) (lf 1105927)) (node (lf 15772016803) (lf 9150449846254446313516) (lf 15772016803) (lf 15772016803)) (node (lf 6376104027) (lf 127551335628860) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 7231916398394055458848) (lf 8523833403) (lf 8523833403))) (node (node (lf 954862087250788484) (lf 136349911810076) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1466531) (lf 1117015866312949856) (lf 1466531) (lf 1466531)) (node (lf 8657838173) (lf 5682236760618164142088) (lf 8657838173) (lf 8657838173)) (node (lf 141304224555201) (lf 9445723847825856102436) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 86441664369572614550765582) (lf 16644636792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738221912093) (lf 1153057303420731400) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361843598295080) (lf 9445723832432693313544) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3408193) (lf 8707863109667572662340) (lf 3408193) (lf 3408193))) (node (node (lf 88255274414894044026257412) (lf 8264979100320919928860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276495052932) (lf 1044923081459916832) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958065) (lf 8781713106670514438158) (lf 1958065) (lf 1958065)) (lf 13087801408))) (node (node (node (lf 1188972293469052934) (lf 123158725681248) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315234853) (lf 9371972904725949218860) (lf 7315234853) (lf 7315234853)) (node (lf 53332555767837) (lf 1044942873676283972) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 8707745996286051516448) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805780631) (lf 117659019165736) (lf 10805780631) (lf 10805780631)) (node (lf 2023609) (lf 9150612004428334268512) (lf 2023609) (lf 2023609)) (node (lf 6913040483) (lf 8559982879317617229832) (lf 6913040483) (lf 6913040483)) (node (lf 3326217) (lf 8707746005082144538672) (lf 3326217) (lf 3326217))) (node (node (lf 8191075032088930599054) (lf 126459138850916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 1062927584633184270) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 8707556835206096961550) (lf 7449976939) (lf 7449976939)) (node (lf 3244381) (lf 130857453863016) (lf 3244381) (lf 3244381))) (node (node (lf 8412526037914533249156) (lf 7895981169550786134046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128657491869890) (lf 882803944261713956) (lf 128657491869890) (lf 128657491869890)) (node (lf 2007219) (lf 8707601877799440515098) (lf 2007219) (lf 2007219)) (lf 1008913529116033048)))) (node (node (node (node (lf 548871) (lf 1026927928699289640) (lf 548871) (lf 548871)) (node (lf 57728185999397) (lf 8265006128515753967656) (lf 57728185999397) (lf 57728185999397)) (node (lf 8043744303020015894674) (lf 1112496871911751728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114405) (lf 9445615755937240875034) (lf 16712114405) (lf 16712114405))) (node (node (lf 1216014783430647814) (lf 1135032463510175844) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16040452239) (lf 8265006135112823734324) (lf 16040452239) (lf 16040452239)) (node (lf 1135030266232471708) (lf 15839158380) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445881518900173848766) (lf 9445804910420125663264) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 120407194820755) (lf 117659421818926) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 806241099449761800) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132933) (lf 8191147077034557440008) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277089) (lf 1071964470836232252) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954585) (lf 7896161310237346398232) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268288241696) (lf 999883785980239898) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726117) (lf 8707655914397899292686) (lf 15906726117) (lf 15906726117)) (lf 3211631))) (node (node (node (lf 73733) (lf 1135014320159031342) (lf 73733) (lf 73733)) (node (lf 128104984289417) (lf 9371981909726180720680) (lf 128104984289417) (lf 128104984289417)) (node (lf 135254830145686) (lf 1153018270220443696) (lf 135254830145686) (lf 135254830145686)) (node (lf 2023639) (lf 8781713113267584204826) (lf 2023639) (lf 2023639))) (node (node (lf 14295474323) (lf 123155503644696) (lf 14295474323) (lf 14295474323)) (node (lf 106114751766697) (lf 8412724209487914467392) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265145767599913156766) (lf 1112516666208354398) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14167680481138641207360) (lf 8191237164420267802660) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10478164998020239958042) (lf 117660629778496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738222026805) (lf 999873890375589896) (lf 35738222026805) (lf 35738222026805)) (node (lf 13208400238713586335782) (lf 8781532959386884407304) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3522869) (lf 120959433146436) (lf 3522869) (lf 3522869))) (node (node (lf 1368227) (lf 6862963500321660567580) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 135800423940128) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 130851414065166) (lf 17114718443) (lf 17114718443)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 1144021520219095098) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124076) (lf 7896161321232462676012) (lf 128655344124076) (lf 128655344124076)) (node (lf 14832853203) (lf 130853897093180) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 8560081971703559094304) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 116558836432926) (lf 5838659603) (lf 5838659603)) (node (lf 11363716799950966136882) (lf 1117018065336205412) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12987084341976450695200) (lf 78074452492296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248821441) (lf 8781695104366632828964) (lf 17248821441) (lf 17248821441))) (node (node (lf 122606352326811) (lf 123159530176596) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 806241099852414990) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257833) (lf 9445732839631948070920) (lf 15638257833) (lf 15638257833)) (node (lf 3227973) (lf 8781695121958818873412) (lf 3227973) (lf 3227973))) (node (node (lf 125905424130211) (lf 9298113862040845713436) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012041) (lf 1112518861070893088) (lf 15638012041) (lf 15638012041)) (node (lf 1941681) (lf 7231844337501482516506) (lf 1941681) (lf 1941681)) (lf 15033983072))) (node (node (node (lf 110512261111943) (lf 138551888470140) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218149) (lf 6862999539014284247086) (lf 15906218149) (lf 15906218149)) (node (lf 12839366271999406669852) (lf 1071964475467087940) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 122056528871456) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416458905) (lf 136350717116456) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 9372081019704308629600) (lf 1564839) (lf 1564839)) (node (lf 15369789603) (lf 6493974564656153624584) (lf 15369789603) (lf 15369789603)) (node (lf 3260685) (lf 127555160834096) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140077751713934) (lf 139653412798566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 1071955127135223822) (lf 12953575599) (lf 12953575599)) (node (lf 15906726115) (lf 87970459942926) (lf 15906726115) (lf 15906726115)) (node (lf 3162463) (lf 140753461313646) (lf 3162463) (lf 3162463))) (node (node (lf 6912548903) (lf 900814494748737576) (lf 6912548903) (lf 6912548903)) (node (lf 1827023) (lf 12013830180) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8117360110635189665818) (lf 2023603) (lf 2023603)) (lf 878307490923020316)))) (node (node (node (node (lf 1106053) (lf 1144021519011135528) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 1026930677478359080) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7852433477) (lf 16577331248) (lf 7852433477) (lf 7852433477)) (node (lf 16980549845) (lf 129752707727386) (lf 16980549845) (lf 16980549845))) (node (node (lf 113261375774854) (lf 1144040762276560998) (lf 113261375774854) (lf 113261375774854)) (node (lf 1450033) (lf 9298185932829023305780) (lf 1450033) (lf 1450033)) (node (lf 69825498701855) (lf 17181335680) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 8117360116132747804708) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 981886983818403986) (lf 136351119769646) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 74774777135112) (lf 12953526425) (lf 12953526425)) (node (lf 128108474179749) (lf 882780298319200264) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375401) (lf 15570108476) (lf 3375401) (lf 3375401))) (node (node (lf 123708011454621) (lf 8265105198911463276568) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 1071955127940530202) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980484325) (lf 990869989521588238) (lf 16980484325) (lf 16980484325)) (lf 3482023))) (node (node (node (lf 565253) (lf 954870335466537012) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 900815594528817196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8120967255) (lf 1466428) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284712) (lf 738678303845810208) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14295474329) (lf 86871887822876) (lf 14295474329) (lf 14295474329)) (node (lf 864788446912544936) (lf 9298185939426093072448) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9371950412022486253726) (lf 1112519965414375528) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17249067257) (lf 122056797306916) (lf 17249067257) (lf 17249067257))) (node (node (lf 14832378013) (lf 136352327729216) (lf 14832378013) (lf 14832378013)) (node (lf 33539064504349) (lf 1044933528968298504) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365787996326) (lf 127552476479496) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359035) (lf 130855037943876) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 8264916049926136627228) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463387459588) (lf 1112496870838009888) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 17114718415) (lf 9445723835731228196878) (lf 17114718415) (lf 17114718415)) (lf 3309953))) (node (node (node (lf 11208302727) (lf 1008913531800387648) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 9150548925446248644652) (lf 33538393350181) (lf 33538393350181)) (node (lf 16846151899) (lf 16577495108) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 990879885126238240) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 138549069316126) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 8265105231896812109908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 17248821471) (lf 8707502788712033533960) (lf 17248821471) (lf 17248821471)) (node (lf 3227907) (lf 9445804912619148918820) (lf 3227907) (lf 3227907))) (node (node (lf 122606352326799) (lf 123159664394326) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919622172) (lf 9529876494) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904835899593) (lf 9445795890026731372552) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162443) (lf 129757136912476) (lf 3162443) (lf 3162443))) (node (node (lf 95119098552453) (lf 9298167905236374257692) (lf 95119098552453) (lf 95119098552453)) (node (lf 876635) (lf 1153057305031344160) (lf 876635) (lf 876635)) (node (lf 1153052362330144944) (lf 8707583863400931000346) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 16913031292))) (node (node (node (lf 900803497552822404) (lf 1026937276360065108) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 7084387489496965791790) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709890978005) (lf 14764703795) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975708) (lf 140748226822176) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 105564659515436) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 9298276031209849946212) (lf 2023591) (lf 2023591)) (node (lf 59930430971973) (lf 6493992579054663139336) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211535) (lf 8191345257408394657840) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 7895909108658213191704) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 806232304564568090) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 8707583856803861233678) (lf 16846282987) (lf 16846282987)) (node (lf 3457381) (lf 8781695135152958406748) (lf 3457381) (lf 3457381))) (node (node (lf 15503532199) (lf 9150359772062875484200) (lf 15503532199) (lf 15503532199)) (node (lf 14966972559) (lf 990882085961695268) (lf 14966972559) (lf 14966972559)) (node (lf 1859795) (lf 882790193923850266) (lf 1859795) (lf 1859795)) (lf 1116999920441557020)))) (node (node (node (node (lf 1204359) (lf 1008913530458210348) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 8265096200508301541416) (lf 97318121824393) (lf 97318121824393)) (node (lf 134705007206597) (lf 999895880608145456) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443416757) (lf 8707854079378573721626) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269907) (lf 85772107743256) (lf 1269907) (lf 1269907)) (node (lf 11215908654132681343016) (lf 9371810782835944980538) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 105785658228184424664121374) (lf 1044956066809086003) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023611969) (lf 882795691481989156) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 33537319477275) (lf 138550545711156) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 882780301741817864) (lf 16711622809) (lf 16711622809)) (node (lf 134705543946405) (lf 1044909887320457224) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178801) (lf 999920069864292412) (lf 3178801) (lf 3178801))) (node (node (lf 8265006124671624773784) (lf 9150593950447406153752) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 869299194036617376) (lf 1153057304628690970) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1957999) (lf 8117450176030667472910) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 1116999922052169780) (lf 13221568645) (lf 13221568645)) (node (lf 12550791341) (lf 8412553061706957799468) (lf 12550791341) (lf 12550791341)) (node (lf 6510256153) (lf 135804450734140) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410315186360) (lf 8191093047033168429088) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14295670941) (lf 116558702215196) (lf 14295670941) (lf 14295670941)) (node (lf 417827) (lf 1144030867007455316) (lf 417827) (lf 417827)) (node (lf 53332690051105) (lf 1071986465699643500) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050873) (lf 140748495257636) (lf 17249050873) (lf 17249050873))) (node (node (lf 52229017165851) (lf 14362935382) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860061) (lf 1112518859460280328) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273498665) (lf 8191345235418162102280) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309885) (lf 8707854102468317904964) (lf 3309885) (lf 3309885))) (node (node (lf 55528894341157) (lf 9371720694350722990108) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 990879885126164512) (lf 117111478853765) (lf 117111478853765)) (node (lf 1958125) (lf 9445732842930482954254) (lf 1958125) (lf 1958125)) (lf 13087604776))) (node (node (node (lf 1122313) (lf 1135014321366990912) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 9298167914032467279916) (lf 59927477755949) (lf 59927477755949)) (node (lf 9224371956933029675162) (lf 1112510067393658948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 107762877497376) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429708439) (lf 98967321215016) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 9150593983432754987092) (lf 1515699) (lf 1515699)) (node (lf 15101304993) (lf 6493947543058389352456) (lf 15101304993) (lf 15101304993)) (node (lf 3383707) (lf 107763951239216) (lf 3383707) (lf 3383707))) (node (node (lf 122608365592731) (lf 126458870415456) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 1112510063769780238) (lf 4362592303) (lf 4362592303)) (node (lf 15638012073) (lf 7231817309306648477710) (lf 15638012073) (lf 15638012073)) (node (lf 3293515) (lf 129757271130206) (lf 3293515) (lf 3293515))) (node (node (lf 125906229436549) (lf 9372062967922403770396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925327) (lf 90163980427300) (lf 1925327) (lf 1925327)) (node (lf 2023669) (lf 7231862351899992031258) (lf 2023669) (lf 2023669)) (lf 878307490654584856))) (node (node (node (lf 900812294652502148) (lf 1117010368419266646) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702671) (lf 9298023799943902789678) (lf 11879702671) (lf 11879702671)) (node (lf 139103322218709) (lf 14898937907) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 8781641058972081029152) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033204142098) (lf 125355869110316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 16576380979) (lf 4362543157) (lf 4362543157)) (node (lf 59930162274341) (lf 8117306057544056471560) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326223) (lf 8560289146082511536176) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884652056) (lf 8264898033328603856920) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325151) (lf 84666422288410) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 8707908159957497610334) (lf 3228009) (lf 3228009))) (node (node (lf 15503581351) (lf 9150368779262130241576) (lf 15503581351) (lf 15503581351)) (node (lf 1843401) (lf 1112518861339328548) (lf 1843401) (lf 1843401)) (node (lf 2007157) (lf 1062934181703024666) (lf 2007157) (lf 2007157)) (lf 1144021518340046878))))) (node (node (node (node (node (lf 548869) (lf 954870334661230632) (lf 548869) (lf 548869)) (node (lf 31339370061861) (lf 7084387486198430908456) (lf 31339370061861) (lf 31339370061861)) (node (lf 14698602707) (lf 882802288551682096) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 8560172040397571784730) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 1144037463741677664) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 9298194936729743179822) (lf 16040452263) (lf 16040452263)) (node (lf 1008927827197329564) (lf 15570231400) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881521099734106334) (lf 8781695102167609573408) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 120407194837147) (lf 102266258800686) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825541145) (lf 806234502379896840) (lf 3825541145) (lf 3825541145)) (node (lf 130307497681093) (lf 7231916385199915925512) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408159) (lf 990899676335603772) (lf 3408159) (lf 3408159))) (node (node (lf 106113677910173) (lf 1008916277895102488) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862567457) (lf 16577151002) (lf 70922862567457) (lf 70922862567457)) (node (lf 1639378441399517228) (lf 96766553096206) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3260781) (lf 9445804952201567518828) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1597603) (lf 1144021519279570988) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 9298167911833444024360) (lf 101716168319113) (lf 101716168319113)) (node (lf 135254830145746) (lf 1062947930162167856) (lf 135254830145746) (lf 135254830145746)) (node (lf 2040055) (lf 8781650062872800903194) (lf 2040055) (lf 2040055))) (node (node (lf 12147957907) (lf 13423018008) (lf 12147957907) (lf 12147957907)) (node (lf 106114751783081) (lf 9298185936127558189114) (lf 106114751783081) (lf 106114751783081)) (node (lf 140202699612319) (lf 1071977669606621276) (lf 140202699612319) (lf 140202699612319)) (node (lf 14167680482238421467232) (lf 1071946878650122276) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 6241394717) (lf 138550948364346) (lf 6241394717) (lf 6241394717)) (node (lf 12819325083) (lf 990866690986631176) (lf 12819325083) (lf 12819325083)) (node (lf 9003074083391570215076) (lf 8191237149027105013768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 1062971565098647612) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 6862945485923151052828) (lf 11208532131) (lf 11208532131)) (node (lf 1153027619828400288) (lf 1112485875721568288) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13503516619794991923246) (lf 122055320911886) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391869))) (node (node (node (lf 1006706695) (lf 1008913531397734458) (lf 1006706695) (lf 1006706695)) (node (lf 15772115119) (lf 9298023798844391161900) (lf 15772115119) (lf 15772115119)) (node (lf 6241869851) (lf 135805256138812) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 96767761055776) (lf 17114833147) (lf 17114833147))) (node (node (lf 954862087519223940) (lf 138548935098396) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1466515) (lf 1135030264822464608) (lf 1466515) (lf 1466515)) (node (lf 6510321697) (lf 6051171642093026263048) (lf 6510321697) (lf 6510321697)) (node (lf 17249018081) (lf 8707863092075386617892) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521357615255) (lf 16913072252) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311917) (lf 738668407637180430) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608659625) (lf 8560289124092278980616) (lf 128108608659625) (lf 128108608659625)) (node (lf 3547567) (lf 8781650085962545086532) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608580) (lf 9150422815860589019164) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 1044933530578911264) (lf 15638012101) (lf 15638012101)) (node (lf 1941737) (lf 9445795893325266255886) (lf 1941737) (lf 1941737)) (lf 1638595))) (node (node (node (lf 1188972293469052932) (lf 125357748936804) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7315365933) (lf 9298276000423524368428) (lf 7315365933) (lf 7315365933)) (node (lf 68725987057693) (lf 1112516664463523908) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 8781532972581023940640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893321) (lf 123156577386536) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 9298185957018279116896) (lf 1564851) (lf 1564851)) (node (lf 7181492323) (lf 8707556831907562078216) (lf 7181492323) (lf 7181492323)) (node (lf 3178765) (lf 8781532981377116962864) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 136354743648356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243487) (lf 1062947927880466446) (lf 4228243487) (lf 4228243487)) (node (lf 8255283307) (lf 6493974567954688507918) (lf 8255283307) (lf 8255283307)) (node (lf 3277149) (lf 140753058660456) (lf 3277149) (lf 3277149))) (node (node (lf 8412526040113556504708) (lf 8264916051025648255006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 882795694904606756) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 8781388854094412939290) (lf 2056439) (lf 2056439)) (lf 1026927927625547800)))) (node (node (node (node (lf 286739) (lf 1035935127954047016) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 9150449844055423057960) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 11811577904) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 120956614574106) (lf 16712114389) (lf 16712114389))) (node (node (lf 1216014783430770703) (lf 1144039662764933220) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403384938639) (lf 9150449850652492824628) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826911) (lf 16577822828) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 792723698397610020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120409073901723) (lf 123156980039726) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 1112485874110955528) (lf 12416622745) (lf 12416622745)) (node (lf 130307766132901) (lf 8560081958509419560968) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195173) (lf 1153029265336860732) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 8265096191712208519192) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691323553) (lf 1044919782925033498) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980484331) (lf 8781442890692871716878) (lf 16980484331) (lf 16980484331)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 1144021519413788718) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 9298275998224501112872) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510272597) (lf 107764152565820) (lf 6510272597) (lf 6510272597)) (node (lf 8658034793) (lf 9445795899922336022554) (lf 8658034793) (lf 8658034793))) (node (node (lf 14295670931) (lf 136349643374616) (lf 14295670931) (lf 14295670931)) (node (lf 11879686313) (lf 9150593972437638709312) (lf 11879686313) (lf 11879686313)) (node (lf 9371954918371161194654) (lf 1112518865231642718) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002361) (lf 8707745998485074772004) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10805813403) (lf 123158187999296) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026797) (lf 999873892053663752) (lf 35738222026797) (lf 35738222026797)) (node (lf 1108016365787996386) (lf 9445615746041636225032) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3359031) (lf 122058944790596) (lf 3359031) (lf 3359031))) (node (node (lf 1859747) (lf 7084324429206577840156) (lf 1859747) (lf 1859747)) (node (lf 1859779) (lf 882793492458659872) (lf 1859779) (lf 1859779)) (node (lf 16040943791) (lf 140747018862606) (lf 16040943791) (lf 16040943791)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 109964250579008) (lf 2617368583) (lf 2617368583)) (node (lf 128655344107682) (lf 9150539918246993887276) (lf 128655344107682) (lf 128655344107682)) (node (lf 16846135515) (lf 135805658841148) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 8707655924293503942688) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893331) (lf 117658348077086) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741530148) (lf 1117019164847833190) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101321437) (lf 8117206978352254140424) (lf 15101321437) (lf 15101321437)) (node (lf 9482770506747171569856) (lf 9445777891021384646692) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88521357582479) (lf 136353669906516) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 98415820636174) (lf 68723570745373) (lf 68723570745373)) (node (lf 16712016101) (lf 8707908112678497615880) (lf 16712016101) (lf 16712016101)) (node (lf 3260741) (lf 9445804930211334963268) (lf 3260741) (lf 3260741))) (node (node (lf 99517413499043) (lf 8265105201110486532124) (lf 99517413499043) (lf 99517413499043)) (node (lf 127556839309448) (lf 1071955128343183392) (lf 127556839309448) (lf 127556839309448)) (node (lf 2105577) (lf 87971265249306) (lf 2105577) (lf 2105577)) (lf 15302418532))) (node (node (node (lf 92919001325701) (lf 139651400097918) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577765) (lf 7084360467899201519662) (lf 130304007577765) (lf 130304007577765)) (node (lf 12839492374438441861148) (lf 1112519962998456388) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527069) (lf 127554087092256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393353) (lf 138549740404776) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 9150621013826612281444) (lf 1564823) (lf 1564823)) (node (lf 15504007331) (lf 87970057289736) (lf 15504007331) (lf 15504007331)) (node (lf 3293453) (lf 129754184122416) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 1112519959374577678) (lf 12953575583) (lf 12953575583)) (node (lf 16846266603) (lf 8117288046444081840142) (lf 16846266603) (lf 16846266603)) (node (lf 3318163) (lf 8707863122861712195676) (lf 3318163) (lf 3318163))) (node (node (lf 11342766243) (lf 8264916056523206393896) (lf 11342766243) (lf 11342766243)) (node (lf 1958095) (lf 16577232932) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 8191147086930162090010) (lf 2056419) (lf 2056419)) (lf 954870333855924252)))) (node (node (node (node (lf 1204357) (lf 878297596391964716) (lf 1204357) (lf 1204357)) (node (lf 89464347826474012186542088) (lf 1035937876733116456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 121510330785989) (lf 990888681219186736) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549813) (lf 130852219371546) (lf 16980549813) (lf 16980549813))) (node (node (lf 113261375897743) (lf 1135043458626453624) (lf 113261375897743) (lf 113261375897743)) (node (lf 26941189365801) (lf 8265006138411358617658) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825364451359) (lf 17181892736) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841345) (lf 8191147092427720228900) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 981886983952621714) (lf 139649654702126) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 135798813327368) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079493) (lf 9127297032) (lf 134706081079493) (lf 134706081079493)) (node (lf 3424553) (lf 15838576700) (lf 3424553) (lf 3424553))) (node (node (lf 123708011454617) (lf 8412679151501408124952) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695665) (lf 1112519960179884058) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676909) (lf 1044913185855340558) (lf 15906676909) (lf 15906676909)) (lf 3473779))) (node (node (node (lf 4630814725) (lf 963877534721294388) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 8412499018511429255212) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6510272537) (lf 2023484) (lf 6510272537) (lf 6510272537)) (node (lf 9445854497302812360888) (lf 7231862355198526914592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12147957893) (lf 94568469331996) (lf 12147957893) (lf 12147957893)) (node (lf 1466419) (lf 9371981922920320254016) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 1153049056546455603) (lf 1843297) (lf 1843297)) (node (lf 141304358969537) (lf 127554355527716) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 120957017759898) (lf 138551351017536) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570860085) (lf 1044909888327450632) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365720846502) (lf 129751499767816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440955) (lf 140750642741316) (lf 3440955) (lf 3440955))) (node (node (lf 55528357437477) (lf 8486276978811053899804) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 10737836064) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17114718383) (lf 8560289127390813863950) (lf 17114718383) (lf 17114718383)) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 1026927930309902400) (lf 10134610055) (lf 10134610055)) (node (lf 3288703013) (lf 9371909854331165917228) (lf 3288703013) (lf 3288703013)) (node (lf 14967070875) (lf 990899676335603763) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 1044923081459990560) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546515) (lf 139648580960286) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 8412679184486756958292) (lf 516147) (lf 516147)) (node (lf 15101321377) (lf 8781289765007005958152) (lf 15101321377) (lf 15101321377)) (node (lf 3252619) (lf 882802288551755824) (lf 3252619) (lf 3252619))) (node (node (lf 87421577519247) (lf 136353804124246) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714816837451367415836) (lf 12013649934) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 136904835899561) (lf 9445804897225986129928) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195211) (lf 130856648556636) (lf 3195211) (lf 3195211))) (node (node (lf 125905692598437) (lf 9371954881531346681884) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486246157188972610) (lf 792723697793630244) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 958515) (lf 8781370839695903424538) (lf 958515) (lf 958515)) (lf 17047249022))) (node (node (node (lf 900812293645844612) (lf 1117009268907638868) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 9150422825756193669166) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709890977949) (lf 14765416540) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606910172) (lf 8191345248612301635616) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 32437673631771) (lf 13423181868) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 9372063007504822370404) (lf 2023575) (lf 2023575)) (node (lf 59930430971941) (lf 738665109706276872) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244303) (lf 8560280138883256778800) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 6346436649659320827928) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 738675004706947098) (lf 17114325179) (lf 17114325179)) (node (lf 1958123) (lf 8781370833098833657870) (lf 1958123) (lf 1958123)) (node (lf 3539301) (lf 9445777921807710224476) (lf 3539301) (lf 3539301))) (node (node (lf 11745419427) (lf 9371720700947792756776) (lf 11745419427) (lf 11745419427)) (node (lf 16040714383) (lf 1112510065246175268) (lf 16040714383) (lf 16040714383)) (node (lf 1859763) (lf 10335256602) (lf 1859763) (lf 1859763)) (lf 878307491057238046)))) (node (node (node (node (lf 1335431) (lf 1026927928967725100) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 9150539916047970631720) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832804037) (lf 999895882286219312) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040562678857908) (lf 8781641055673546145818) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1728659) (lf 92369177608216) (lf 1728659) (lf 1728659)) (node (lf 1369121227842879528) (lf 8486457139288823463994) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 123710025195679) (lf 1044956071842349148) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889590881) (lf 11006345252) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 51129505521691) (lf 105565599039546) (lf 51129505521691) (lf 51129505521691)) (node (lf 9150449853405299277976) (lf 9127223304) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9003074085041039229124) (lf 1062924286098374664) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 1044956066809086012) (lf 3211569) (lf 3211569))) (node (node (lf 1008911880453079196) (lf 900806797361922076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1153027620231119024) (lf 738678303241830432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 69826438324327) (lf 8191237152325639897102) (lf 69826438324327) (lf 69826438324327)) (lf 3539321))) (node (node (node (lf 1351813) (lf 1135014320561684532) (lf 1351813) (lf 1351813)) (node (lf 15772016813) (lf 9150422824656682041388) (lf 15772016813) (lf 15772016813)) (node (lf 8120868889) (lf 122052099407923) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 8560027928508030550048) (lf 8523849851) (lf 8523849851))) (node (node (lf 810733705035399300) (lf 117658213859356) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 417811) (lf 1008923977697722454) (lf 417811) (lf 417811)) (node (lf 8657838175) (lf 1112519965682810988) (lf 8657838175) (lf 8657838175)) (node (lf 141304224751809) (lf 8191345250811324891172) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 52229017165839) (lf 15034024032) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 1071955126732570632) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500754985) (lf 8560280116893024223240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326269) (lf 8781641078763290329156) (lf 3326269) (lf 3326269))) (node (node (lf 88253503491431971867082756) (lf 7084333436405832597532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276696404162) (lf 990890335050367008) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958121) (lf 8707908115977032499214) (lf 1958121) (lf 1958121)) (lf 13087637548))) (node (node (node (lf 9740061028098481635332) (lf 1144021520621748288) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315267629) (lf 9371954890327439704108) (lf 7315267629) (lf 7315267629)) (node (lf 1810525) (lf 1112511166905303108) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 8117450185926272122912) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429642887) (lf 105564391079976) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 8412724221582542372950) (lf 1564857) (lf 1564857)) (node (lf 141302345474209) (lf 84671522357256) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178761) (lf 8117450194722365145136) (lf 3178761) (lf 3178761))) (node (node (lf 122606218043535) (lf 136354475212896) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 1044913185855266830) (lf 4362592287) (lf 4362592287)) (node (lf 136904835670185) (lf 84671925010446) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342667) (lf 130856782774366) (lf 3342667) (lf 3342667))) (node (node (lf 6641602578041397330052) (lf 9372080982320913285148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 98417297031204) (lf 1794243) (lf 1794243)) (node (lf 2056437) (lf 90170288537626) (lf 2056437) (lf 2056437)) (lf 109964250251288))) (node (node (node (lf 17985404932) (lf 1026943873429831776) (lf 17985404932) (lf 17985404932)) (node (lf 16040468655) (lf 1026930677881012270) (lf 16040468655) (lf 16040468655)) (node (lf 123709890928797) (lf 14899634270) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 9445723845626832846880) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10404369013426501156891) (lf 136350985551916) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639465) (lf 2023475) (lf 3825639465) (lf 3825639465)) (node (lf 107598678076773038304280644) (lf 8191093033839028895752) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162395) (lf 8707863098672456384560) (lf 3162395) (lf 3162395))) (node (node (lf 10625756967207516225564) (lf 7822194189957278826520) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1581121) (lf 98416625942554) (lf 1581121) (lf 1581121)) (node (lf 68726792478821) (lf 8117306060842591354894) (lf 68726792478821) (lf 68726792478821)) (node (lf 3309929) (lf 8781713150650979549278) (lf 3309929) (lf 3309929))) (node (node (lf 15503515783) (lf 9297942731852075089960) (lf 15503515783) (lf 15503515783)) (node (lf 15034073288) (lf 1071955128611618852) (lf 15034073288) (lf 15034073288)) (node (lf 8389599349) (lf 1071941381091983386) (lf 8389599349) (lf 8389599349)) (lf 878296496611885096))))))
set_option maxRecDepth 524288 in
private def p32111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28be5178a270d3228ca889cfcd0541444614482f8a21f0144886c03900e5442e3708060a21318b402b842ca1bf1224243864d0c2a437a87ec36f21fa05aa195c2c306ea0caa6e8c125025604846e851078cc624da2bac5ef0aea14cc2dc5105927224bc34c8934a2071324237510185860caa87fc28d0aee092a87ec2e3073910ae316842aa1f704cc24450f987060a8287bc6e90f461b8487ac0e300c143ce2bd85faa1e3090c1f250ef870a0d52876c1a9049d43ae2bb824c8e471d0439150e9833e066c18a839ea1cf0b440ef50e5880217ea871c22701de01ca870c01f03c5422e00f81de8f071e0c3d1908aa1bf106486ed0b90bf5436e01a84f50dad43661d583c4a1af131c23650d5899605fa869c3fd1251434610890cf81c60192866c13d098241de071817c8dc7056c83b40678f321b8c032c06700020192865c41320514326177839ca18f107c861c3ab21850e5e0688396a18b1bb43868182a18701041e250c1808642f285fc4ab0c5a037421550bd8352079285dc74b0e1542e61d7857907c942de2bd85790bf542d600f8248a08b112c82250278c5a409a859c5750ae617ea858c38302fd42be09a8488a15b13741ff50ab835e0942854c03b01e2089c03e50a789a63faa852c3af0bf5428e2259086a14306a4124509f8982038c0c1509d8352077a84dc42120992816505832d1409426618a839ca12f12ec237509581d601d2849c3e304a142461d583c920a9423e0288f8e8e771e3c39d46f18e821bc2846c2c901c202fa386c78f0e19422e38f82a0a0d315dc1289069049942263d18762a10f15dc1f25085889612c2841c28d0aee3fca840c6150ce541fe094846ea0fb027433d507b80a2024a83cc57704a141de04e907588ae044a839c02d010112d63168629096941c63168629095541be0d48028a0db0ba42fb85308a87150c1db506b805a018a381c78f0e0541a60d48270a0cf06a4128506584163f4a831d05b0101418633182670256161c7c98082a0bf1e243b4439987260e6417c505d858e0b14014505b9f26161a82cc209037d3f4601682111fa1415e14680948e431dbc39050558082107c1e05053829e054c17c50519f2616123c4c76f0f1112ce18c80f2895f12cc1ed84ae8b6b0f741f184ac8b5b16d42d683e4a09f0364214472f8c520ddc397468b8c521a2a826c64d0ce5412e03086f38de61e8436f504982463922823c2e305be05b2822c4d309111d7e3af83d6a0870dc41cf4fd98c4e3f62820c047010240fe3758063207b1e64371463d8c4e0c5c2ac863ca077189c31e50398f461e0a7d6c6271f59400e80182cca06f0c747d650338ab640ca81ac1271bd90c9615d83248f631d0c3d7c7b10f5d40ce313831b0c6d40c6224814101f940be0ca83a2a05b408c040474b8f461d2a815c6ff0dcd40a61d49025806a409403f4fd98abe3f62813c401085540961da90238de21d043a947298f3a1ca239ac7b10e6940862a6901e99b7048c66d501f83ea14ca80ec1690599406e31385570c6d3ffe3138ffea02317c433a4f9f8c264042396c31306e20acc1cf4715842a0b6c7cf87148db71b6c39642cd85720b3280cc6290c8e1a1a38cc7950e31405e2cc8676a02b184c33a50138c8e19ca808c5950ce505a6393879a82cb05941778168a01f05f4806c6e920171e8c38550098c2e19d23bdc7950ef5401e3138611062218da802c4e90a65400e3a287278f521c9a397c6530d151b7636e872f05b51c5e3ce8716a00307f42d985349fff182c31b4ffd8be60be27fdc2c30c52194c2fd42d585820b52191c2bb06453fe632386889fef15c47f94ff5826a068a7f9c1a9049519ee22881128cef19ec2ef86769fe3189c30689929fdb17bc2904a238c4e3fb2294c6150cf1148e3138a2289df18ac0fc84ef0a610e9e29185e10a510e8e1d382df07453fbe5098a0d0d32283a7f6c31b0c1e18ea7f5c135083e121a7f4c14d1fcf02740894a5394a610d452c4fe58c32147a35dc6bb06e21a2a3bfc319046d0e5e18a818b01e50e461cb839105f1150e3a885430db31b643bf4fe39f923f2c7f0c7850e9b1e643a64fdf85da0e7a7eec3170c793f6e3138fd9863618f24cec313063206824ccc5df0be2109211cc1f50a6908d611a82e10471264e18d863a931f263c4c98999085e26727ebc31d0c79288e18e863a943f26545118a25085e287a4cac995144210c450e4995886a10ec50d498f931a2654218898e931b10d421d898c9fab183431a4fd38066095c7e8c0811f9f0a7c7e6c6e90f461c7a7e5c3a909ea00c41db46d781021bac36b874d076d3f2627a85849f8f1bb47e2c78f0ecd3f0e1d484fd006e0eda7e0c4030bf53efe30985fa9f7b00bc10780629f7715c41f24fb9835e17ea7dbc0eb017d3ed63a887138ede1c4a7d9c27501193ec622b83e49f2300cc7c880809f5f198c2c44fad8c1618e27d5c037041613e40e14fa987e23e9e13e80949f4b007c00c822d00ed3e8e03b8075063208ca7d0c31507493e7e3d8872e9f3b088c03b4f9b845201da7ccc6e71f2f1e843794f9581d20be237fc7a10dfd3e4e3c4876f0ddd3e460e186eb0e231e643884f8f87e202527c6c3dd07fd02c623186050ccd029605280b100513e2e1bb8653065507660e681d900513e2606a842883ab0bf4196838a83930f840e481d50051) (ReplayFast.packedGroup 6 0x45860d49160a4730c3c079523781c61ea291ac03509ea48ce909807ea46315dc7d8522f897611aa379c6f300c548b612b8080a45706bc27851f58c2247d2914c50d22d9489e1898232a44b09e4125522388264092910c3e90282023a90fc09d017e072c014521d817e1874060521b82aa0fd483d505787ee415a90cc30d05a9485e1538198a41b00d412b920ca42b0204909d023076d484637a91310101483e2b7856d0bf5483681691c0a41702fc06092098c3a0b52903c0eb22d548160d78524a4071b642a252018de21d7a8ffd13d0bf615bc1f251fd851a09428fdc3ab07c947e622d8329022947de02083c2a3af0fa48eb51f5862218e28f9c09f081947c601181e2a3df146c89340c9805a095c10490730dde1bac389903d0e9a41ac03283b50016038420781bf0592030e0648017018547b613681e2a3d7113c2289100a3d3095c1049073226641aa8f3c57104d6092a8f2c02d041e47048b1906aa3c7141c28b83bb227a122c8f0c59307c9477e22c85faa3bb19bc894c669227a44a42fd51db8292463a8ecc03f03c6008c06051d78282022a8eac51b218d474e3ca80728ef7011c03145db86ee194c34745018a021dbc2ed42db8ef60b6a81fd03f01094746049805705f1473e38886eb010946461f59190a39b084403191630769472e13e8ff0a393111c08051c7888a11b27cac0f11f29466e222919aa38b1bc403f51c38dce01fa8e0c4f9076d46fe05a83c0a37b0dcc8804fb98212116422d8fb9049d46ee30a8674a37300c48dbc74d230546d62c287850e9a0eda8d9c657065546c617c91af81ae46b606d8028a3573e5c04547038e061be404551a98cb216228d3c65b0b15469600e8074a347111c3984fb187e63ec28d0c6d10dbe018a8cfc3c1233b1864290519b897211b28ccc65b0b0d465e017820900c546563b0846ca3271c540395191808e3eca846c20f00be42340e3518f825e3f9a8c6c5f10855462e20983b8a31309f404b5187888a1d7a8c2c0352307104c1da5181825e45928bfc44701fd45f620d85faa2f70f542375179825e1e8a8bbc50b0a3a17ea074c0e90f29459601f9164a2eb1e442d351718dfe111c8b880fca2e711143aa517180221cc28b5c03b22d545be1018062a2d7088c039514f871e453a886c02d00fd437e075910ca1b700d41da5031808e022a4c6c25f20e51ed607280ed05f11ea602380608f4f011c04647a3813a03023d0c44d089e142c2fd479d828240c43ccc00901151e5e2b282750b511e5610e822b05f11df602386e71f2e02323bcc7790eda199a183c02d060d1dd616190de8a870ea42a145758bce15d23a3c3a921b51d06134916a8daf0ea436b463388822632296c6250a590ed61d483b487730ea41dc43b387520eca1dbc3a9076d188631086328d03188c34042cb85720b2a167c2b9059d07561ad81d48e371d1c38d47058e8e1c12369c79d0da51cfe3a0873e8dfb1d0437e47558f461d52009c7a300251c3e3d1870e8edf1e543ba476d8f521e9a3aec76f0f691cf63b7873c8dab1e6436a475b8f321df2398c7a10e611b463d086d08eb31e843b645db8f2e176a1ebc75b07ad1d5e3ac83d68eab1d5c1eb47338eba0f5a398c75507ad0b6e39982da8da71cc416d40138da6004a36ac6d500251b463688012a2db00f41e150378c4e40da31ec6c90c79407e315901ea04318ac810504f8812413a7fcc6291ff1406e18d901aa00318ac80050058c564012396c6b90e591aee31486ba9faf189c7eb4fd58c4e3f527eec6271fb9264e3138992847318ac11c46878c521a1a347c6290d1d1a263148688881b0eb4206463b8c4e18ea31bc6270c6d18d631386348d1b18a434646398c4e18e2299c62b0a6514de31585368a5f18ac29745318c5614c229ac62b0a6913c61d784f0877f0eac1df43c387560f0a7c4c62d1f11109e3168426885318b4214442d8c5a10b21e2c3ab07890a3e1fb828ea0db17b48364ff787e241ea7f8c26d1fed155e2ab8ff0a2d709f40a4809707ba3fca8b4c2691fe5459e3178544a2cb0be407682d1017d458e3a586e0a2c309a40f1510b81021ba637487a322150f16021841d0a3a0f1289ec44f2279457e13d83272015457613481dea2b713b4014515987b6121a140c28105f11e463b78790a2af141428885faa2ab09a413e81a904923fcc1ee857b0656025a8a9c67f0b51454609a80eb0345453e1ca8714a29b00fc0f146d7806a099427e86d6a297193412751498dc21bd4030808b01c204e40cd471580a6015417c4307a0d601841838714a28f0edc7f08584a0ab0eac82a46e58e821b92116c1310cf501f6116807b80f6005403e51458c2619ca8a1c66308dd07a607184c7030507860f4801903c10a3e02c828f01294506201845ca27f055c17c513d889a17ea89dc0350dad44e609b88b6a15708bc17c47018f461c02805c57921551d8e805876287830eac1e05137a26e046c0938df8a26f39540918dcaa26b084403251338dc244c63d186e8a25f0e24494512d987630f417c512b8712196c49b5129875a0f92893c3ab00860f0a787cf070cb63c3a892c2511f170b0c7c5478f90aa217c34c885a8ecf1d9c3c7874ea247112c2435121887a11c288fc3130345447600e80929c3704840958e1aa237194434551198cc6161a88bc02d0422020488acfcd0545)) (q (ReplayFast.packedGroup 6 0x46ac030538b81d601ea9c4c47d018d4e1e04e918f08b219ec90e842501812aae34e8aaaa1c300548705385807645829c1c52f0a6a17bc80590b905da115c880538187fa257a274c4e90a5d4dfe33f862f15a54df63178944a6f7111c09d80fea6f33f3c04153778cbe0d529bac14b03314dce1a886a306ad4dc600480fca6df02840a38112a6db04a4858536b824603f29b4cfc701054d9e28c85090bf54d961fa8092a6c7198c2b2905aa6c307b4272852ca6bf04fc98950ed84da43b29aed35d05be09ec1b9823304da093a9aec795052515ae2b2856b0a014d6e223811f01f94d6609484bd088a450a9abc12501094a8e09c92a2a3cb011c8f25355899e0ffa9a9c25f01014d461c49336a69f0ed43b3846aa69b024c0d0805700b20e629a5c0dd08514d26093934788de47168e2876aa68b028c20652eda5da02129a1c12321954a7e815807e89a3112c268929ea6834bb40414989931205aa36ec1210f39012e02586dca67f008c00c80c4a67b42f4138533b806248da99cc4cb097e3a0a99bc4cb03050b3e95b82cea66b046c9645333862a0e82998c0d508554cbe17782df01e54cb60db81bb06b122fe46288bd086222fa885c04722154cae462843b11814ca601f80c5264f008c0f25243a48601ca992c275053d019e03386eaa6470504818532184c2021298fc3f101254c7623e86150ce14c6e251837d0d19360698d8d7b1b0213d46c1531ba63613e427e8dbea637368c27b8da0817302e40548028a63310a44c75317a2ee4c5602190d8a627011c8d58062a21700b4885531181a205b2987cda90282384a067c0d3019e00a2986c71500514c2e09a841f0082031a825c03501010a2e023904b01190a1e143828b05f14c2609a848ca60f097c76d479d8dfe3e5c1f4879ca60b13cc919c03524654c0e06c8028a60314fc4a252ff858a06bc89e4e8f84ce09947474edb95823b6c1308e989583096c12b8ea491f323ec47c843511fd2afe023808893130de41ba9078930f183c31d4985930a2afc4c3843513112afe21c84371589261655f898508822b0297ec53314294bee12d902ca50b180494252f98e6a1e92816c035205a0ed297bc12101054bd601f80bea39b00c48e652f39b161d1c6c24ae187be2b76175805b20b92b6627a84f717c9263e4c7863315ab2b5421b843315b92b5656c843d15c118ce21f863308722b52978c25f0b0d4a2e94586eca5df1e6407e51b7a36e1baa976cfc708d91c76150871f0e3a44c47cb808100020222975c11b04be020a974c3e3021e0942973c32706521a22972c0db01a201d2971c035255d4b861f883fe893b19fc24e505ba0b6021296fc457029a12b296ec571049d4b6e3b38470a5b303b41ca81a2a5af104c96ac3b50ece11b2969c0eb00720e3c1ca920b0e2a026c8e952d18292024a967c02d008e1e9c045906b00c20d9c065829703d60c1a966c6ef0df60204000808aa597048c964c03500fd1aee0ef81e30a9e401a2afc55f1325128632384a10d7507de014905d03ee0be2325c6490c960f92963c015003e079a148c291258b054c04b529b806613dc94d513b875244ea7fcc57722d12b3e1b59100959b1ac41bd85b71ff12b2e30b864d22020b7c1b98ff105a9286634b83610719285e2d68688942b2b2c50c8a170a762852565cacd0a8214fc5654acd959e14f45665097888a425a961c44b07e60f92960c03322ab099404047418e82455295fc26903520f8c228844f1fe6093c13d9100a57b0df434752bb808a024a95cc487091a110c32c87310f02161a2dac3dd0b6a12ac1be8688a56f1c643955279a4f23f9a95ac13108a2121a959c3e3090d45f6211917ca56300b4957c12700fd4ab632c8488a557110c24351aba3561b7a954cfc508d53fa60978fe8a54f1b5437552a587ea05540495275a336111493a52a384e6025a950c13b01154a7e3368484a53b00b494dc5851f2602020b9c17305414a667cb871ca28f0ea427a9146a3fb115c0b551838062460a8bac57723f91cce8ba8732a52f002c0315283806e4a0a7dacfb503854a5601480ab03cd435e018841321ae1d9c1da52938dca018a948c15f012549c622a9270a51f11542299276a51b00dc27e83b8a5173f1486b4765a1ae1d843b286ff0e9a03f400183b4a4530f2c914408f84ea023a944d28907693ece1f58fb2a5131d9c8e352878cb61324239528586021882941d1c11f6a3eaa940c489090e185432485faa4ff121c93ec40f076949ee32983770d1149e61ba8114a4ef141c28b85faa4eb3f141eb5273a38e48f437e876aa4e315ec1f250d78826435a937c74d076949b617c80ef221d49ae06e842ca4d315942c2526780a23e9a855c21f21554656223924d097a1bfc8ca52658c261482931c44b1f7549861f387308503024c1408094a4bf484c04251ed835247b2888c28522214976219817ca4b7057c0b082f885030de41404409881210aa8e3c4bd238d4966099809d0229495e2258484a4ab1b84898910ca4a71924339525183a200a2927c2df02cd493609e844901f9492e02b924980b20be2923c04308b611648bb90d8a27f056489f520fa41e0f9287bc04721ed1c0e223813b0e0603f2922c0ef0e29490e00f81e49f6342cc7d852418272022a91fc6df1f2e48f23d1c1330f4548f61f4813f011548ee0458f9900fd) (ReplayFast.packedGroup 6 0x2de65ee9411173d2b2e095936317511fae2e69435180a2e9409592e306a71bbc39e8571260a0aec15c859b0b9619641a98c2c8e0f171c5e2466584b648522ecc45b23bd175e12791bd04950d5e15f82bb027205540818449187d0b6612b857117ba166c7f8901b0cd246f216bc1e71596166a07dcafd056e4e9c5ee82d71fe103d615f82bb006a301407a8b79024201fc37386ff01f6040409c8443089230741fa87ea81eb03d4228943685af079c1689110837f056c83e414582de028c16c82bf0bb20b5c2eb82bb057215f401a8c3904b6020437786e70e7a1bfc0df8b89024203ec080835706a211241c281450cca1db438341bf806a0ea415e82bf1872096c04086e70da201140df91db013a00fc1ef906e837f0afc15e82b9006a0ea45f88257274e1bbc37387130da241640df8045164e080c86f543b96f24b2c60b5439881e030a9e3c2bb057200d49e35437a3b62de29e3c25b02564f1aa1ac0351872305c5de943384b6504439d8080a86300fc0f3541d9f8a50562098472a7a70fd40aa8096a70f186c16a537b8bbe17bc29251d1a0a647429b5c62d01ba0be21a9c38706a54d8e09281271871481601a8261239e50728a9c571049e406c9024cab87ce454a64ecc9d088a32aa9b0c0e7221d4d7e33f8902a4cf0fc49334fb5806e3ed29aec12f270d1c9634a8724a6af099c9b14703823e1c0a7dcc3e31f71487e01f921ea5ef048c9b5529b87d24d7a92ac2652535465608f9194a45b00c487a5059805e41620b4c30102d148ae08f937aa44700b49ab51c184ce4bda747c25f1d1d18ce070863295c30ba457051a1806e47027d2c3cd1f491a061b793d286c30d8434050ed86ca4952827c53d26c10a461fb8290a03715c48764c7d8af248aa619c0d5204d2fae316904e970b183480d4afb856e2ddc57d936695ff13e4143c035245906764b889390d4225ca051c0a30b8e173401a83a9057e0af458f8c0f1906011c10891a08147171c61980a304da2faa051cc7d03523fc401d85c70ae2488c2e68c33033a00d41d48087057e0adc15e8b8515fe303c228825b01021bbc373873d0da250440228bb7014604c40f381e326de0c3410d828726b931f62e38c3317d7320c63e8bea814715c487681a9056e2e1457f832926ce0eb40518028a447488c63a4c7d89f200d413094150101134e068816a833b06740908c32833b0afc15d92c90dce1bfc080844301f604e43ce86ef0e7a0ea495380472862488c15c8c3318ea2c7c63e84d301d604d40ce848906fe19641a947eb89a60aec93184b11f1604d43f55431857e0aeca168bb702764b24a17d02b01f550b608d8121175150ae2288131091150a637692c8a84f0e24150542586da0a4a916d22d04ae505637787132829508e37892c8a84308a403d541f888a126a945d28b25c5505e25d849ca31713cc8c552238752505c911541184b65042a0ec035057a0ae427c82610389506e30d851ea82f04ac61952cb82464b2c8159416a6eb00e484a80eb025e03a48a79374a83300e40759178a82f0afc15d91c8a54f0afc15e8035254e4b229e5c03b2795505615e82b90066071283ec13320f9504e1e4916ca0b30af415c9058a8230aec15c812507060d42074d41100ea03a403b541180aa014c7ca879500f51dd61f684cf0ee9425601c90949f3b00ec7ce540f84ea3f4aa06c31d0c71502e013824a871b1d0c1c654098826466aa03c047229150160538028a37346e43755403881e40b2a00c04724794ffe222846ea7fb097c3a353fb87ca42961d690a4a7374e6c375523f808e48fc87a529384224a4c7e553f98c1e18d29fbc3ab210d4fd627991f68a2b0f1c28a91269fd3115c7f453f3878e14341e153f18ae2092a8d9c10f23653ed67da83b6a7df110c3ab53ed813a045a9f5c3e901154a4e9498752a7d30f1c82a53e78802109a9f2c18d00e949862229260a7c701041e053e1878e47da9ccc3ed27314f7e0288ff725ca423a9e9c18b266505a69e9816925094f7604e8110a7b704bc0728147270d3fe613f8ff8a7b319043334dd19ba244da310c3090c41157e307855ea7af181c16653d58ab63f6a9e9c60105954f4618593cf8c2e0b529e6c6bf062e3eb29e5c22303c51d1630586348e4f0dec34646818d2e18fc34047258c7e0d8439287270db61ebc3a287ad0d020e3425e8666a2ab00d48aa902325194dae223936b2056020a92ac6450d011846016804724aa018a1e8c611279503f61e880fc809f013402786d2a7970c4431d53c98622184416a53c7810a0d5c39dc73b0dd90f461e8808aa78b137424353c3a07a017a9e0c3ad2661410e3e680288d6f0c5c35b9042a77f24bc31e895ea5cb0de403a807725ca03bc0f882f89f9b0a847e68084a77b257c21b88aea7770a8c7e68082a77318bc262895ea76f183c29153b5846601ea9d9c94527633f5c7ed807a8ee31bf43b853af9fb23f5c03953ad870a197c35453ab824e020a9d4c29f06060a82785c25b1e154e9e019922ca74b050498946f38de646429cfc44b07da4e7a9d1c11b00fd012e7c584ae8093012402553a1823638229cfc4cf09614c8e1f49322a5334a6414f539d87c216e20f4c38303d14dde1c29376a73740f4867539989ae0ffa9cbc6c303454e5629d88eca72715dc2dc5391864e09229c7c551074d4e361f08028a357))) (q (q (ReplayFast.packedGroup 6 0x3440cf54518ea21d243a987890e621bc42c4846101094536112913b09e606a4134914ca6af00d4209812b057d0d9e0959356860f104c8164277827209cc55f40cb81960d9c13b8306a89f049c8814ba5823604f45d251038cb6440aa26c035090a12242078119057d169631186250b4943ce01c93de9f3701447cd4b9982662e62805c251201643ca92bc4cf24ad512e1048067274d51261f3849aa4bb10bc92e5447887a40b2a22c11b02f94ffe09384bd27fd510e2b493eca883048408d8e58a87f15947e4525981364962a1ac6f126a54a7e08d929f286950f61d781ab005150ee0fe8534a86f114408b543582364932a19c6130a4d3f3e7e79352a85f420c67a456b823648d22b4c5690ad550b62bd824aa82b0c2c17c541185860b1483c4f9b80763e6a96dc41325b6460a9f6c3e702054f1e04f84248e67159439953938126007405f830b03314dde3168629095d4dce12e86630b154d9e8558f9500f54d8e12985d6850f00ec0788286a6bf07c4119535986da0e7a982c3b71fc21622930c56524c14a5e09c907c8d5319743544fb580623f0c27e825904121d4c7da86e5252d4b2e36683a2a5770dc4346529198fa17ea92cc09d02cd49463a59182a42b460c79052058aca161a8f8c4131a81473e1ee8094a38f0b44994518b87ee18a4315916f851a4e4a89fc5652231408e0779022a26f1d443c4858a9c7f13f427a8e3ea23b0d0c0b440a1814200a288cc03709fa09648da510f85820b140f250f9858e0b0406250e780064d6a871c5630b0d30fe16082c50bca17dc28f81e4985b00e4073809b0181086e113821b05f1057e0af8c3f1859416606882f8a0470b4497a501984ba43e27d5c02901364442085c0d702153c7609e8c04993b44fc83e4c4b8aca46d23b2c413088e047c3b24c2da6c2059a0afc03b00a2057c6164c3f80760144871913e987300ec11390e6985b438c17c4c05823a42c25eec25d22312f4e8d982509753111c5d4473f8e7e1e2a5c9cb930b152ea608f846c8cf70344050867a974b0e24261817e97331144245449b827a112424d4b93854640e438f4b8f88ae4fb25c6c4fd04b216125c4d28107c9042e1ba810b02cd2df61c482a28ec704a425e93590ec642c25bcc12502fd2dde228925896e713245afc38702fd2d2e028803b20b92d1e02883ce83bb07749284aff802e47c257ec2c1058a079a57dc04522de4382565d3ed026d1fae7e380848e77015c9484707888e048c237428180b20a02368c283012d199608c8125226e1b8c78e43579cb604ac73e42bf810a408c1da42bd888e111467142bb81d6443a15cc127238d040e22487308203112409e80fe81f70b1c161811481eb035c06892f48147028c07a80fb020209b45a3410181ea028c0808aff0b8e2d7a080c0f501f6028c1358b4a81eb00d41d482bd057e03ec12980810dce1b4402286ff0dde1cf41f8810305760ae407a84dd0262024c2cc85cb205a103c24684850232110c8d9810112462df49b98b9881eb03ec129803501021bbc1ab80f501f6199438340f58206173407a466581f619940928b728e0f09ac5d2466584d63012081c3f101f6094c15f82bd006a0ea404086e70da2011439d8707254a024c09c814904da199457e85c702051c1e39d803501f6094c04086ef06af1cf41ab826d16f10d5e57f870706ae171c620473b87e21cec57d87ea8e7703ec39d8acb16e703ec135826d180a2f5c90285c718412bee13580fa8e7709ac60b46d5881e4d0207dc0a301f62d521abc03528650d4e042873b06a104c60988149223a19ea16cc1a90bad0a1e1138072828b1bb47e2940882070afc15d82bd006a095c0a28085193a2e3c37386ff0205051601a8257239e3eaa07dc5cd057e0af401a83a907e20d4c0a284dd01ea03ec27986d50b2a0a1c91983b702321d243a984890dfe1b44378844d089e01140408afb0126096c1ab40fb86a60fc40a285bd0b96173407a82bf057600d407d92a5012604e40a481530d1a2dcc16c825b024250bc04042d9987e0b64625935f1e352dce5be8b9917262e3412d935e828b0d4c1f885cd0fd6051427986d524662bf657e92cb02562df257ecc3902422e2236ac4f3050e0afc15b82bd006a0ea40a48093003a011436a92a70dd6046404081130222096c22c865715fa4d9c5ee41458b9a0fc41a987eb01f6024c0a485710b36051432c92cb278e2df207dc2bf057a00d41d48015003e011402b86d50dd6020412d80fa8fd70ea46028c17287604ac0a492bb254d19965f892cb16ed0d4e3f5835316e613cc91984f3006a50b45e9866517512f4e08c84f3050e0fc415b812515fa15c45ee8b7d0a32114404e83e5022a0ca48524b7386a61fac1f882bb057200d42e58b7300fe1bbc39e8c2d04b650441a8838517a530b601a807f0dce1bfc15f82b705762bf42b8859b0cd219bc85283e5088611440808b7c96e717343f585cb07460d4c1f8942d185a2dcc5d48bd308a2096c1c288191f7530b6a1681190b9a1fac2e583a30b7a0d4c1f8812516fa15c478d8c4b08a21b8c2cd838907ca30fc80c867f10bd0d4e2e68035180a2e94092835300fd1fae2e68035286a1fac565807f0dd61d348c5803500fe1bbc39e82bb185a2ea412d93770b962f4a616c03500fe1bb47e286ef0e7a50442b8859b0b96196478d84c92829) (ReplayFast.packedGroup 6 0x7c010804502e2118409085c507e20d5c6eb8b7708a243c2230c119211a38d20b8c24b0ac63f2207cc19904ca38e2044cfcb0ea61b9437884f5033248d43a3811904a6099c0b8808901f24ac408d8461008e41ac1018abe88c32d446ad8d95007e02740d4916908a22ddc193907d0eea0f848d6816a81f3022429c84f51f961d243a986e5246a1d1c129826702e204647cb87510f1206642be83b1075235a4023906b04063fe48b48e5b0ac60f8c2bc946907d603e432c808b0e62372c09c84610226395457f8fe5091502267e587490ea61b9491a874704ce3e5c01a82731af202246c94d7989ea3f2c3a487530dca1d1c13381711f2e06641398d690f4e0fac7fc8e5a82e31b5c0cc8e35267635e207ccf970aca0fac04580f90e61022602387a902e202226cbc4d51ced16967928d97006a169404086eb207a44ec2798f29008a3ea2794d06b04064382792c5a51b2e3c94794803501021bac81e913b09e600fc867910184064582794c0350dae066414a8bc9178a35cca2c8ff91d0d3c966cb85a52299365e36b9136993b0b04a0a4c47a07a48b22d2d2072202099c1298199006a17442d2827d1f1e311c03f92330dd613cc81e8afa988f046408d812704fa0fc404b81a904920b0c8b483e31f1e01646238f1f1bf61dd464e8221021516962e88ff904ce0a547928d970b4a3caa792c5d12202099c1298d97024e046c08c8035157e080c94d8c471e3e37ec79292bf0eea2dda55fc047024e046c08c81a91ff200d401f916109e60edc3a487531f2e1b9491e87a902e240c455f83eb04e6313c6ff8f231e520924924c4510ee9481e13386d71d3d16962b280470dae00d41d492a70b4a01fa880c2670332174472b45a58dde1e4406583eb0b49042e01f826922d206a4124916103be0f842bd83752202042c0ee82d102ae49228e7c0e30996046c8dac17d220b403403f50e184d209f48b490e1239d05a634981689d9b19741c38358997719f4882869b0d3a257a65bc4830cf106662e28cb70332174c7b641999d9a32dc01a81990ba2159465d51ab85860b14128514f831a06249054cbb8ba632ec8da51478aca451a0ccc265196e06643a085d31d7932de2e28ecd229e17440cc83f1006a46ac65b83b7236a1d443a985630f121bc42c580850cb2197432d811904fa3e3c04b801f04a246cca368f22a35700d4625cc4b22d713f427a8eb6a2cb1964a26514f84ca066401a914f09ea0edc3a48ebb07e20ea42b2827d27a6025c0a48ddf27da3ad28a7c265226f174475b50418cba4812767c4fd26093b363a08198997713f427a8ece95cf2b9c57a86a5156932de27e84f51d9911c6839856508e131161f4873088e313f482843d787ae3f142384c418be219c25f0c22327092ce689b83b68c9306a495f84dd28da121c30a86730c921934a314b3596722cd417c457f843209e415a419997c217442e9819918821d1c7fc857e8eaf088c87092068aff44ec0d88295006a13cc2bf8f85196e32eca2c8d5304465174903457f89e600d41d48c450cb215fc32e865b1e563c7c1f5813509ba51b49848443081e49bc3ab4c45807e06a4134803503c64f2c1018c4520823542622c0350aca0fac902878b20b61bc4839946b09ba49f2620c19917c2174c01a8c4109ea0edc3a88789287e3fe462250af8cb251b2622cd9923563722620c5d11b5106665f085d10ba6094c133946f1e3631047fc819884ef453c8b541999e36066413b8395071e00d427a83b70ea21e243a4803f075231148578c4d189e34840758223232542bea348659215d31161c7803509ea0edc3a986e50ea21e243a58749007e15f41d883a9008e41ac91a8203188a313462781a903be078c169851f0bde13ac2eb9169013a4f6c13c9164988b011c7cb856507d651a439891490116196c221818f09ba03e48c78df8833300d427a83b70ea61b943a487510f123c6c1d482771f2e066462290af1a4203ac11181a307fa01ea857c56507d651a4398865b088651b47884c458afa196433b946909ba45446904c4184ce00d41d481a91ff23cac2b283eb188213cc1db87510e921e2439885830886196432d90af1e3d31066208c4504a600fc0d893cb03c6347410192cf0c224c4c3aa813901f2110c8c78dfaa11700fc0758223211645aaa37c26717c217442e980351b2e13d41db87510f123c6c7fc8d9928d2196432d8d95257e42baa36c4dd091151a62b28582a35719742c54277823248d20ccc0470f5241ac0708203033209dc15a4d81808e46aa5f0c5d30ba236045f09469227551ae68e812b1a7d51a601a84fd09ea3b3c75180810cba1bbc3c492050b8a3b325f0c57d07620e9c13282671d4613d45f050af89ba42ba5f0c035076e1d4c372874b17be2f84919894102320ff42e294691d4e4b4c1f5940719ed51a649881a312b6038407587a91fae341435289669b0315f41d885d11b0235e636b913b04ce35e2967c6e10dea4b3aa33c26704ca3a7a235c3d508d551961e6938aa4fb00d41d485650b0e416c3c281190e9a49f495c4d1b888a346aa31c269049d46de8db8084a8c30f3403ec0eb00f9517e27e91371f85517613490e0a8b741cc89987a8a79b068c9e6848ca8b3032c8395457810a1bac3a68fc31d6d51562f4851e81970fac02386e70dd63e5c81e808b011a032c03054538346)) (q (ReplayFast.packedGroup 6 0x96c12b8e9ca8f73b5c1308e90a0df02748118aff28f2266401d871520de02ec07382f90436069c0f280290c324292837c09d15fe51e44cc921d214a41ba57fc5dd15fd51e62fc85e508492e060918b8081a7146ca0940d181a2034c049456d8d2624da278c56d09e151de32d90628c8b02541bc8092864719141915475824601fa9f5c04727d551ce16282c304d2092272dc0391cb551c616182c7029204bc0884e5b85820b1c0758e5a9f6f00e47db546f858a0b0401f81e4a8d7048c919545785d20b9ca2b474380921d0a037c27304ea01baa33c597177d518e161901aa8bb0b14160851b03c951662b891aaa82309cca0854578ae20a4c8d54c3b858a0b0c8ba406f858a0b0c83c8cbc80d301bc034802896ff0b0c093811b18762ddc5bf52dd84a62efe16282c325b92dd6161812b02422efc5bb8b74a8ab0e0c3e2544187062062a1bc2e905ce0b141618249049e15dc149491f85860b0448dc91b123e0cdc49b5415824a020a9edc2c3058e50da849d093022d43e6020841f21f147f617382eb05860b1c08891fd01f509ae16282c304d64b729e5c27320f13c9e1118f26a3cf0104014500380a2479a0eac2fd065a400c0ea4aa385ba0bac0794a9788a203ea545c2c305822a5c5458aa3065a2a4a545c2c305820ccc1a18a8a952f0b0c1608a8d152e0cdc558539181820c3c0634d1b9a363462926c11b24994e1627991a909091ab631786aca6c31c240be524d8dfe4fb4008924ca42b04a490a535b84ce4102565cfc708e513be1908aca847308e427484ef03c54cee08d8e029e433c8437553218ae247ea986c3f524c54c161908116a59f056c5c7529b888e047c881527d82724622936c15b2311490632d9468a42b198c23951f18ba20f3a8f3c3ab007a41728c0c121229300cc9905101807a0f249ef50e189ee3a92845c5f10ce53b3651d89ef0376296206ac0d508591cfe39f8ecca04b099c1328e9ca02313e47b9473b87ea1cea7fec27d23cd3c9e01d85a49e431d341dc4ea594c227c429f8a629cb31114209812325a9387608d8e1e9bfb03449054dd7997a32fc17c4dd58bc640426b4c39b09be068a68fd36124d919960938664989303440b34b518bce3ff257dcd691ade04946ca4a9b8832027c060493195f6049c08d8ce0868b448c1a28931006a0204375874d234200d404086eb0e9a0edc279808917c23ae2529c38721a924c68708345224624c40448d37007e00d404086eb0e9a0edc279903d22021dea498c03501021bac3a691a1207a44c40448ea51a024cec720893124fa3b02498c047026a13742e2914907d63b423ccd1fd02291b965298a62868b4b3c891853916a24b3c87083450dc91dd613d93908eaf04ec3cc935a8dcb02243728d36868b0d1404487750eae1ea63d48125025639ea3d4ce59024e3c823baccf3024a347a3abc089068a510408c92cf21c2094c01a80470eae04946ea8ff920fa3a2409c83eb0f511d5e0238e59189237f45bb845120fa0dd43ba8f2702d64a6c91e80d104061d5a3d4d3131b02022c10180e10eaf24c437a464987fa263a1a2d2cf007e094c891853907620d1407582230eae422c2d2807b09e60b4c919851f023217a413b8dd6868b43849678089075219241a2902523e21b9691984f3007e4404308434581120d146a0812b1a3d0d1601f80890dca011c08c803f04a6022401a83b102560d3c1a283390242328c6528e1d1ff202749ed8f7923f20fac3d484f3076e1d2c8a485d31f3e0ff44a347a9813a06a401f81e303ce086416991810cf20e3c1938a9a8dcb011c01a83b11e42485409187490ea637f47cb86e51fd21ea479380e107d249049ae4649a59e04d42e98648a59f022496792d384c23c5a967c0891d714a9e0fb81fb05f149f609590caa4df048c3ce514ba296175a922c039185a031c16382f8a24717348914d69824e04ac6b45207806a04ac3f591d98cbe425a571c4bf0cfe2b8a8d6c3e30915453615782a90495448e04485d11ec509de075827725a543c68c18f54a1c302246d5508d8cbe11ca7d4c3e91b013ca626791229e4b049c8654ea3813a396e09780be92631d2c4984dd787fa068a6e5c1231b9d35e6073919299b71b9487a4aff8bd6109257dccdb19e112761f5844902821272044cafb24ce022257dcafb0e8e022457f85d11af12bfe57f85d11b9604942e8803515f6515a6e5c6d71d452bfe57d80890ba2066457f85d1011235e62be8b5187622afe1348abe95ff2f2c72b80351c7e0edc3a986f1010a046409581211cf2374c228907d16ee027401c83750eea05ac17180e724152bee04485d128ce094c2be83b1157f088c01d85a517c206a40ef8c390c36147c2f483af0bde13ac2eb824b013a09ec986495b807201dc922807a92630edc1da84f3081e47622d2c2c1058a077a0b8c3f502b6024a044c1710e8e0224230c2671a2d03e609280f882eb47d40f041718112174469a40f9824e3462044c57d006a0ec42d285391f961d4c372808907e203e43a3825304fa025c7c78015003e011402c805715f641ac10182b503be0dbc64e861b28a903e62d280891f961d4c37284f50a7215f401a83b1074e03e491a894107fa256c0ba817700c224c402282ab1f1d03e62d280891f961d4c37286f10ea21c4c3c484f5033200d407c9147010a09f47c7801d002a) (q (ReplayFast.packedGroup 6 0x49c0958bac83b70bd416982c11fce0f7c32b845911aa50142fd81db03fe31f2025c0bb032e062ca8680eb032206a407084650cf21ae402587390256048470d8fe707be23544d2940480973fa4025918d159d1ce605d81970316543433c87391ea1012e7f4804a8e7302ec0cb818b032203aca8684650cf21ae417a832106fe0b24160897306a20d4c39c8003006a00b437f8d272392338c9238fe692e702ec0cb818b0322543423286790d7206a412988d51fce2b3ca1681fb0f76501246ac3df07c650140fd8ff28d730dac64e862d0c4e4ddc64d812b117d19e623280bb032e062ca8680eb03220dac0d480e1091e268c35c89a10256048433c8c9d16562e2c0168fe707b623544f2823d012e516c5ae48d58256096c1338c1b0b9a329233cc9a1024204ac16980e113a207ec33c89a513ca0d3c4b088d5092a25ca4d2c2d30582076c4d249d1a80a0f7c7f38e0e934b094c17a805903fe269432b8fe719c2442c6b049a5959e3f9c63e91de8d731ae439749a38322062ca8349a19342268c4e7849913ad268e24a849313a126864d189a109222692232c197031602eca868f11032e062c61b8f130972119261bc3ed1fd22b3c7c586570961119605d8197031654341698191035230dca8781fb1182253423484650cf319347f88678a63f016498f4c3786d630dc64e550f814e02dc821550da0fa4c243268aceaa17029c05b80bb280a410c3e493c1118f10bc3e54465918e254423289609e17097c785550984b6099c77f5507885217c42038fe7159d07760ee9386a80b02dca0254fd83e653f2a82c65b0c5e2b42623c0eb188d4d8609d879d26c1535e01694d6a92b52543b5512189aa1752383c44722421c1aa81c4c50cb61c1a84bc65b212d3ea609f8fa8a42300d4908923caa03172c78b52138062484c83954ffa562049c86250eb827e023a13fc27f21d5295e0e98a56a9fb07bc01454fb8c9e1a1aa51c4fd294553e601a812b24bd53de0f88292a213010c0d4916904d250b42bc9177262e17ec30e81e68d071a0c1bc84b0838f442404941c18ae20932002c1c7000a0702a7ac6570bad53ce27e84f71e7538d672b84f71c6953c61d583cea7f74fec7314fed8bbe3fb22fac5f50bde117271fc3b11c7e4fec7424ecf806e3b3aa77c13f0276388a9fdd3fb1c8213e473253fb89ea13dc71b435b86b60d744834beb97d600a406f842ca52706ec75b520f8ba6174481d466f80624a4a334c3ab251e483a2c7c6690b1e19bc9fd5285841e184280ec3ed09ae055439d8097203a4a1421554ed80820eac1f683c928260f0430c928f0836483aa75c44b218e107c1d583ed24ae47ec309864b0b2619ca83dc14920f553a602092770785539e0b288caa9c7046ca7154e5a65e3122a71c79d0dce4cd2a70c13d0236403c99a47358e6a0c8aa51c2651e410b662b882d8a5f3116c22c9156a50b17c422994ab0961407625684af08aa52aa192d2f90649295e18693ce94a30b0418682f893d3180480e928493cb279452889e70932297a4f2ca5713ca12444f44a578926125452b547f8756141c8ff545d8412084475b4ad58d36528a2bfc2690afd18ce3198ad48f2f0fac3cb53f787de4fda93cc31728fd440604e927896ff04945bf436580865172191c36506452dd60928b749f37400c8804409879a3e6a06cc0d90811478e1d591e2a52b00fc94a528187c64a02a6fc64f07c9537637a9131274d4f0e104802d274e3e467c886eb00164f0aa6dc4c72681536680692c8a9af43dc95854d58836455aa69c4510082107c83e8feb031a45e2a68c28f05224742a67c38921a545c626a8f128e07048c1f5813b22e21b9c957800100061c0a0aec15d064e2e3aa66c3d12631532e2fa8520a99309640e15251a322494437a54c78cb6251aa62c3891e354bc62b292f0a98709d48324acb8826049c97184c71595468e2b291a2a8ef09942b29476a9833f549fc90c2a97f0fc482b8577051a007c01083e5012e46cc83c54bd8352452a047c3eb011d52ee2e68344a66f0e240719336a52f4a5c6c044e9a8260f24274894282630fc4098521983964862a5cc65b0cc63c6a560c25f1581469600b91a4a96f0b041869052a7cb3fdc02893e4a96b04ac8a454b380660202a58c25b26ad396625c8e58a95f3d4c9fe8ee8a36f00d48db54ad9bd23b840a08d84a95716dc1bd86889db70bfc95b4e8f9d1e3b6aa54c3792621529e00f801900ed529612b825f1d81527ea4f8f32a9471a4c34c8ab0a9430a9c18993589e4300d47908084a93f099412f8e90a5334a64046535f85524d7a623c03926b91bde62386f6a93b1bac3a69184a9370fc41e790aca933024c04b801503f61ed49c991d0a92f11440998486a4e70ae409392730ed60004a4ac6f1255d524e1c38182a91300f48b683c10c325222853c44b214d52462fd841b0819523e1e49398a91b0f249aa40cb8dce3e5c065548b8ae252262bc852081974644065548787ea056c967823d012d2f762b28bdca6ab0fb49aa4cdba30600c40238cdb0ea5428e1d583f32145513e12f93ab0dde1bb43c48fc523320f54a275485a51e47eaa41c3a311e93c762608f1ca90300b4042458981061bbc37687891f8a45ec2c44fab83523eaaa3fc6c90a9e18da365c6cb0c714476350911ca56f0b2c95b8216a8fb153c7ea547ba8f6) (ReplayFast.packedGroup 6 0x346219cc0bb108a170c54f43258d22119c2ff86210f361db449082d5867a4f6210ec9e114120d8c07b833d0c820c949ec41cf843a0444058830f05da0e740c881970176073c460421d861e044405882ed0d920e7a059c3d9273902c618780b10c2e02cc35f8638816704440588339043a02cc16a80bb118210ec45e4339832e093636283a2843b0b5405989d305aa02cc05d81cf8fe622f2058c04b0672087412680b1072e029c0888735039e03ac13885cb07451cd605980bb05aa093418780f307261fd20e7c2d3039e02ec17882c10e6a094480583e308191cd61b7933101aa101c25883dd20cd0e5e08883968d03017407940b181660b5410e83390222012c46180b10e6a0e5c05d89a7091a1a043d28463119a10ec46789b8919b16040e08ef88f4b10ec46789da8e6b012c10e82d50166044419c80b104b60b5405988b6816302ec46788d3137626cc4de89ad137219043498f1b0e6a1e9405888cc91a707048508e8e918702cc16a821d0096230a467d0a12791230e18789a91185233636689b4918b0c240f582168feb22f48fa932a8fe710ec46247f18d3e1a544ee4681938a1fc44ea46758a724bf224ac45109090b5608882d5072f065c96542d5823209341b7821d009602ec18782d527ba374424692b3072d124e67081211a310b560258339043a09341b78393092647d408c93dd0176125425782d50d0219d43f9918d20111fce4a886cb887625ba33ac675067a248421d89248ceb119c78d8df90d3e03dc49242d5895e47d4491895f12c60b5425884552012258419e873885ab0c3c1ee93310bc6419c16a449582324f7429883911f12178c2f88675092a248c4a688d112c203dc234833d1bf11256340849512e210ec4a94681919a126621d88d2872312641c888d70922233a298ce1b1e25124e08c80bb25660c3c2468397a0ce4f3a1c8c493092a2562126c21d0222012c05d830f073a32740cb818b0322177416a93dd035209441cb92b30a610876088804b01760c3c1b6839d032e062c0c8836d193a4f749ac83970a621b0c246416386de059a088c21d07fa0c3c36582d50bba029c05b821d00960b041c885d105560ac418786cb05aa178c05d9387218602cc0b1811100961a043f980eb266609340e0837107ba0f8c2588f8913423df40448f428fe7174418786cb01764e1c86183cf04391fc619d89b48fdf1a644ef439b93a6275434989d687230e6c1c880f300d609e40d6938d04a11b2e0b180b30d9647d43f887ef11891fc60598163017622f23f7c43b0fde058c05988c08fdf0ff410e46cb861e02ec0b180b305a61b2c10e839b01e601ac4b546cb8fde4f043f88431085e1fd436587f292d706a4a02416392d6046402593dd16ee062c0b1496b8562012c18782ab12d626a6850938692d704442e880bb2186448c4b545e1824a04846e6453183fa2e0461e41fd825604845c541638232012c18782c1014e07f4232816319390876187821d00960ac415590a105a908764d480b30222012c29885d11e3e08749ee8dfb024622ea298c5dd0c2e26a415880b3014e012c18782c10a6207f464e89ab02c74f7408a818b0bc2058a4d5c6171352012c05982b1055614c46e881971f1a09324d4c0bb0c2e0aac158804b016646b412649a79366270c19d89cc8f2b1e544ad449992c6255424c88d0934b09a485049a3934637ec0928dd29347048408d8e5692d7381c0908f088d731ae47878f168d73197c32e8f3c8bc30f6c14045319396270419d89b082c70dbc0b1434f891a3e7c2278486867318a41b88c9c84ff1a6434f8af882230aac08841638d72058a0fec36f071e4f746e841118096044415890a083b71a4c5144111861e0b542f085dd01664f449e493870a72012c16081fd193a0e441b8811104a60acc0ed827f0a61076e0ed834f154a27645778af115e60ce439cc6931e350d3e39c896683b70d3c78d81db0a7a4e520edc96b0a8228ac3498a2c82230acc05980a706de044418782d50bc24f449e493870a7214cc1c7853905623a940ed89a30b9a3c5c27b8e350236376a4d1c9b90a7626da0fec04b05620aac85a804b03fa06b4a0241db934614ec2a081da9347299c4dc833d147d25ce34a8a30869f25cc19d834f134e15044e3497392e60ce44d5854113b525ce554853d14151e6657b8af50d2a2b9239cc53f11d11ae63cc81108b8707e435c41fd804e0f840fe82a704a107f6013802103fa0aac10041fd83fa0f840138250843b174c340404b86d6012c18782d50bba32742ef81ad159e02cc10e839d073e062c7f383df07c650140fd824b0b9609c210ec36b061e012c16a85dd193a177c0d68279159e178416087391fd24ccc079821d0e2a08042e1852f079a256a39ccc9d035a09e4059873903163f9c1f188d58562092a39cc0b3061e0b04079871524ce50140b583df1fcd1ae60ff940483b726a44f9834f1455012e187836b00960e740d4826903b62d4413c942c83b70dac025933303b61b3435c43978c4e18b445f41db861e0dac0d482d30166076c16090a5280a1c541cb46b986d6012c187839d0166076c8d980f30556499c8b4816b07ba41c20edc6b9061e0dac025839d035209a413c942d03b62b3a35cc30f06d6012c1ce8b51159e02cc7f3826907c60aac7f9467984ce198c2c4446588ca30f40928bc288cb))))) (q (q (q (ReplayFast.packedGroup 6 0x159488c946f169101be8c886f5226241ca027c2e708ce004c1748293009e32cc5b082751215013e173846705d20a4c16282c30b8e013c128856302d209d40378cc303672cfc01690630cba31320b4c2e905ce119c149890a819b2cec5a185f30bca0b9c16e8b13073e19cc467404f85ce0b741cf85c70be617941b1401380da0ba41738467052617cc16282c302d208c464285cf0b8e1a24128801316e20f347c685c70b9e0f342fb85f30bca013c2b08527007a0f0498e8929128e1a5c0ce401385ce17cc34483cd05d20a4c0098308809f179416e8638802709d402e85f70bca0adc16182c1121201ec4828913120e245c46d87c106060d6c196862503da0c8c39b8717009e1b4c10b8fb3037606e40d986f5119a004c29380cd007a0f04619890c86130f741e68cc3061244bc5e7430999860b9c17582e905ba375c1e685f30bca42b433894c7194d08c603682e905ce119c14982dd190a0f342e783a500f6065c7c691aa82d3017403682e905ce119c14982dd007623042d2859702d232cc5b08c3f188609d41e483c1061208c49c5839c86130b0c1608905065a241a118c5f30bca0b0c1608a6f14ea0cdc19a8a7d196e26fa0b4c1b105d20b9c14985f30bca0b7416182c10b9e153c1cf867302d208c44fd8a6f14ea29ec53e82ff0c0e1882118c2c305820c2418185ff14e629e45448a87065a180411845ff86060b0c16085ff150a29dc53881ed0666181c95b45ff85860b04350911d1e360ccc536430993f227f488e89fe82d305a414c87f5189a09d45a7416985ce17cc34482c3058205a455c8a9115762a7455b8a13061217fc310c337046307b495b416982d224dc0f582c3058208c45478a9905fe181c19b92b6846317fc46286930e361e7c310416985860b045018a07141e284419b816880db0b74174823104660b0c80d806c83932a0451a8a830b2e14ec53f406d88ce0b741748231046e08cc173829311a601b40e448d384620b74174823311a6075ca1b48d388ce080c11882dd05d208dc6428c112826234c6298c8d287e1e2c5ab87232649234ea0982e905ce0b741758dd718da13d44a0433986723132467c3850cba29f21b1c67306c5153613a83eb253108c6233854d0aa615742e785c7046208a417482e705260bac02d81c9858a0b0c163943703920942118c2e905ba08c4a0982e70be61a2414982eb119e375c5ff8c6d09fa2502467c8cd191a314c27e8bec919b259448885a312d115362a6906c91871664349885c918300ec88748bd870a0a82422c2c1058e3eda180c30113d11fd616182c1140a0b0c1608333068628023f9c38507122eaa3d6c4fd18c51e9e2e187048f372b644b288fd12ce0abc29f87048edb0a5416e82e7073e32e419c8c428c0b0e1c48f44678b8a119c60844698b0a13cca09446788d216f42df860508ce080c16282c320f209cc9bc8b7516fe2eaa233c5bd0b8211a464682c505821db401d81e509e60b14161907904e632542338c348edb16fc2de8469191a17942fb852128261e6c2df85bd0b8211a464685e50bee1484a098605058a0b0c3b686ef0e421e9c65c8bc72796509a3d3c2c505864f2c8324605991a17dc2f286050406126429094130eda1bac3a6879b04163f0c631479b9d6e1d1c5f2476da6a652cc01a8be48c0b0b04163803901d602fc08c82c505864f2c9bc4499807630fc1e4938a88d317042de85c5187616fc2348499196218145b3806f1fa1126616e82e9046e1db424c8b432822119c5894499858a0b0c3cd849916c11e6e16282c3131a1bbc37387891f2e1e6c2c2476d8f061db43d2c4f305d20b9c16e82eb166a13dc27a8b070e6a2c6a3b6c2c50586263437786e70f123e5c3b6879b87a64f2c3d3478389e62d8427b84f516921cd45a9476d8b0e1db465c865d18851db616282c309334f2c7e8446985ba0ba42e285bf046e16f461d8b4d184e308c24c804720e61bbc37386eb0f123e5c3a68fcb181211a492a858517b213cc39ac043221d11a616282c307a611a2382c8ed11d614ec47446cb8bf20bac10888ed11c20ff41dd842b13291acea2f862f0cb21e62320cab5152a0cb455346058b7a2cea2e1d45d05d20b9c16e82eb166a082c58344998b8a2c32234d3cb0119119e32e83850f06162a1cbc91d065a249a1b1cb71169e0ce61c2891e864b145c33442d5955a1a84572428180aa01da0e7c69311e1069e1b682ab074904b61e0852482230bd414040b7a676397a058c3e10b35012e088830f01620bb41ce8197009607bc0f9950a80970c3c08880b1009602ec0e7812d279e02dc05382ed073a062c0c881a7073e1afc359819705aa0c9419c84af0856101c1f684b086734f7429892b304a10c9624780d507210b5617682f503f6410c0fb87c9043b10ec3e9412d861e044405882ed073e1b2410e812d00962494187811101620bb41ce8197009610ec491412d843a0c3c08880b105da0e740cb81cf073e1a440c5832508d2181419e82d50f5a1c140b7812d01ee12644684325861e044405882ed073a065c4b086cb043b02ec4a8830f022202c4176839d0322065c05d848d129a073c187811101620bb41ce81910316012c05d8467043a27ac55080f7067a4f746fc421d839e119c187811101620bb41cf8691073a062c02580bb0bfe0874192853f06720cf476c821101d6) (ReplayFast.packedGroup 6 0x13e00985d300da013c2b2926705820b1c5908c95005a02246298c350cba0d9c82d8c7726162dd20b4c53d252501b6027801308ce17dc2f985e505ce0b7403685d10b9a174c83686890c6e05a47938521282606cc64a832314c2299453185a30d3628dc1558a4282d301b400985d10bca173416282c3054a05a4128826929160d14a098c6882d3004c2f285d30b9a17cc33980130ba2072403685cd0bca17dc29094130646174c2338c95055e0ac416e863705ce17cc34482e9046205a41fe8675188505a6573816905a908c603680130b9a17442f285f703921484a0982af0562119c83682dd0ba618dc17385f30d1208c456c8a1507fa2a2c0b48c9484630b0c1608cb91d6e1974118864086472b641188eb6825b1df4839406d80da04b40218013058a0b0c0e485a504ff0aa412441c984d2004a096c0130b9a04b40d9c3451e6504b600985d1025a0224631412d809e159400985d3025a3f8c638802d20c61974617412d802617341a28b1a80db004c2e885cd009e04b40d981c91e6601b45fd91e516cd072600985d105ba119c83685e50ba618dc2e685f70a42013c096879b03670ba417382dd05d632c46318b3508e23ada096c04107560ba456e406d8b9a2cea027c01308ce17cc2f282e705ba17442e685d30d1218dc661804f00da04b40d9826905ce0bac17482dd1bae32cc2fb85e50a422ffca0984f70d6631b20d9c2e705d60ba416e8dd7196641b42fb85e51e4e14848708bfe825b119c00985d1009e499c2e685f70bca088c2909413068a31b2036c04f0026174416e85e505ce0bac17484670b9a375c65985f707fa01b415782230a422ffc27b8a4a80db119c00985cd0ba617441fe804f19860b742f28637196641b42fb85f3142a1484793849905622f3c62686730c09013e23380130ba6174416e85e50c6e1734659906d0bee0b14160804f07fa04b450a852100da147a096c013058a0b0c096404f88ce2cfc00982c50586013c096c2a9055e0922027c46700260b9c17582e905ba17346eb85d119660b14160804f041e2ffc0448c6d00db010c8ae404f88ce004c2e98cc30ba20b742f2863705ce17cc34485cd009e0ac44f789f70d3227d2027ccc305ce17cc34485e50ce609fa009c2dd00da172c2e385e50c6e119c8368c1105d20b0c009901b177e08cc2cb85990eda00e43d3401385ba0b9c03685cb025a0e942e385e50c6e17cc23386891822004c2fb804f20060144a31852520ba2efc3e78599039232e463884f91801013e16e82e700da172c09683a50b8e179431b85f308ce1a248368c1105d208dc02785c303660ff419a870505ba179431b8bc719720e247f741b3982201b42e382dd05d208dc02785c30b96179431b81b30b2e27b20d9c5f705d20d6a096c06d0b8e0b742f285cb0c6e004c1f882e90bf20b0c0d990ad064608dc19c8093002a406c5df812d0b2e0f0c212433987e20ffc9cc90ad0be617e416082c7029206240c6845d067202fa096c5f70bca0ba4096835b8cea321219cc01b1f750c8e1f883ff05d20b747fb9463031a4ed20d9c01300da171c16e82e90366518c11982ba836717e4175801300da06cc21483fd0b8e0b742f285cb0c6e30441748237079e0d942e1833506460ef450f4335a8ce01b2191c01300da171ca78905d079e0ff42e582e705ba4364a2c8091073e43a405a81a0809f013c887427f9fde28bc34b86a10d462baa0d9c5cb203901b664681b300d906e601a91468367119c64885cf190a159460880130bca0ba416e925527fa2fb46299003046e2c8431d86cb0e6901b6608801308ce17540dc8c9505ba0b9c1d285f30d1217dc174806d071224e419186ef0e42509c139908f2356158c29b827f036501b617382e905ba17b41608bcf066a1bbc3a890731606400c2048bb1174200d4036928c866b1e249ad8baa86472dfc0414309897a507a0dcc1b919290c0e1e683fe837317cc2f281b907fa137433894c718ed06e600984670baa0b9c2f98689182217dc17482c10606423c8d58f8f0ac63e3429b8015192215441e3855d0ab242f4191802d0612418c0dc85a30d2a2572191cb1b22322c1a184c02d20c6258c34f89708607119c2ea8c9104e6004c1f8856506061e34655901d18fd0c0e898903920e64d6c1ff83cd162509fe2d1893284632b643d641c98fe6216c42e869310bd05a613f879880db021420781192489004e0098c10809f165c2d240138026119c17482e705265164646401388ce01b4027801302d22d5c0e48231287e314c2b28468839315f417482e705260b1416182510ac614e492a8bff007630fc62683c920c24154653416985d20b9c233829302d20724a2c8b66839305a4027801305d20b9c233829305ba0bac0e48211008e1534a2c8dd6839305a402780130a720ba41738467052617cc2f282dd167e2cec13a85cb0d1218dc5a181c907fa06e648789150d32245a0b4c04f002614e4036846702d206e459f87a5056f15942c282318f021e2c7cb86f11f66000404041b98422011c2a68c9082d32db45808783019b41cc037cf9324d1013e17484670bee14da009c46705d20b9c16e82eb0026013c2e78cb316c201bc59a404f802601b417482e708ce0a4c16e804f28ae17542a883c7073e05a40dc8b3f04ea03320dcc5e50be619cc0378339198505a65b68b6716a6)) (q (ReplayFast.packedGroup 6 0xb414542a586e21a24329825084df3c6c12980fb075639d479b8125006a0214375874d0fb60eac79b82a504dd1f6e1d194551de509be8918345234209bc75e47d98c2e0792152c02107b20a9230ecf6727fa3daa19ec2110a6d03ee30e80fb067a0eac013801b12a61f644308877079e47d47ec8555106a201c0f2896910e91f661d58953067a187407d801b004a25941e788090fb210f421f888323ea03123ecc3ab004e006c3f2843b0fd247d47ec85550fb607943ec89690fcd20261d5833d0c3a254c4b283cf075a4cc4404842f0862156444148098756009c00d8879087621f48fa8fd90aaa20dc0f2880910f625a60dd8eb092cb2194217843d10c64f043ef495392ca104c07d89531eb125961d5833d01f621841e7861d0ab221da4a9c13512a5187626e896b01f63d6420987c881f7187409a83ab1e6e103c78d80fb2051187620783ab00360eb40128999084a186430e8969243a25ac4b68f1b01f625924b6c33d006a0ed43a986f107be0eac013801b00420f64012811325a206341ff83cf2976171c2ae81e51d1e02024b5c3ab1e6d25a61d58119025e3cdc4b2c3e1004e00d41da87530de24d8c042487790e6259443b4967803600849d74965875a110421a87e1266221c24aec6130a3d0cf61d5833d1e6d256620983ca867b0cf44ac819309ae006c010807300ea3f641d684270f6e1f4c21c87ca92b30f641ff8035067a046400d83ad004203ac0398fd912b2024c9529267029e248c04286eb0e9a436c207931892b300d4013801b00420094a5d8923010a1bac3a690db043b0874821433d867a3c6a4a9c3df27890cf63dd80fb82563d6401283df024204ac4a98959022a03ec1d5946d09ba1934243840f0c2a42943398c730b9a0cf24acc3e107be0ebc1d583d91c1a2e747108b9b006a51b426e8487081e108486d9129068a1d4c71794351de5254e095812107be0eac01083d925a238345ce8e21173651b426e858f090e38bc2078199067b4bec77940fd8fda210c19e885c801f003c00586ff1f2e03f2029c0530855254622583ab083a105c48249418bc6422a49bc485017a1222499c0c3278e02fa07ec13b01f9249e22284bb269d249635f836492473c6c12d8ef29243362c8918da0923f0ebc8ad491d87a2288c062491784be153413a80011f9d11ae235919886b70c641ad46af8c8e182c3578672922b1b0c18582ab26b1244e41686a11055028602980a08807100c212491186de0db404b490f95a6243c56442ad86260ab41cf490f8876110421a8abd131630cc561439d86160e72486c60d24f1242e22584888c1f183c1b247aba9be285a394d24b0131199e33387ab0e524f5a289c5130e6d2426185839e809703940254907806609840404905a4e24372475c4c9211923a679e94f31d55236e0eb8ff291af0e0c09293ba91a74144960477d807a0f023b6c77d0ed9233e1ed83fe919b104c9a7435b83e20d6a462c4f516710f168638feb078a1e82460c03526a51fd6227864b09151fce7ea93f921b100367cb85650e6200347d947c1888651b229ac535200207fc7c747ada27a2e223d3c62f097e4e023d2d16322691e7e12b93c28f372bac57686a115651e6689e8417216647ea3c1c2e305be05aa3bec77d148e1a4c522477d8d361a5c533476d94d629243508a688ebf0dac1b690788e6f0c2c18981e48e6b1854212471b888a196c9174717835a0a149f846f3841200bc29b46d38c964202252c2ed05be08da10ac4a5269507ae0f5829904290a9615280948d97159492a42b784be0ada359c13308a241f4880816a8ceb0c9c13d90928cdf0fb41f245c383e2170c11b464187da114c1f24637888e13149a3462184b6394a302c60513ba1a744e946058d361a944eb42d78ae2406c0d4851b00860b5a2ffc3e904ea19fc2d545f98c8a059a2fbc0470cdd17b620b947e8b870b7c14945a5870a434a29bc0470de5148602093f2893311148d3865b09764aa43c344718aa62382233c26520e510a60238fbc88133ff413e801f1f1d0f761e383c2879700d4091844725a90ef601f8faa86cb0c5c31b436386f246c21adc37920b10b2e303834305950b3e307940c81bf037c98142178c1206ec167821686470c8c02a805326cd0c8e03a8077043e3e52135c32304d6323219cc539224509ae1358c10866b15941f5875e8647022460842d5824e104ca5142c584ca4d0213fcf9927d5098e08d813b116901f61e5807c839309f4a39406d85260942027c2e905ba08dc61f40138026013c13f81c9184e01b45ec82631db101b60098253058a0b04a18804f04fe01b4611801304a60b141608553007e077a163c18f012509fe0098253177e004c118c25f04b63c5a036c01304a62efc29c804f0026094c2fb85e505d20b741188c2704ca2f64036823700762bf4a1b90030a3d08c629c804f0026094c17482dd058a0b0c12f825717f650dc127806d07c22d2c11b41c9a5ba004a027c0130ba2173402781c90bca17dc0d8852105ba174c31b82e70be61714344906d04a60b1416182651982092415482ab142a0ff465d870512da14f44b441c984ca32c2027c5d10b9a004c12982c50586013c0e48bfa809f17342e8801304a60b14161804f039309fc036c5f70bca0b1416081df03c2010c28f404f802609941338bde8027013c00985cd1919) (q (ReplayFast.packedGroup 6 0xdb42e6887b05251ffe3ff8801110e1a4c44248018d321a7c44d47ff912e226434a8882858f00841ec82c68fdb15643e3460385e20e7a2ddc01b004a40bc05f407980f21f122adc0f71be913fe1d585cd09fd01e61d585cd00f213fe0da85c71dc50cbe2a8854f10110a6614c889b0d3a221214cc6a30d2e221a03cc079053206dc197855901f60e142e691f504060eac00d80210ab601dc2dd432f81f60b343ea429981f60e240db829900f20dfc0da83ab1cc60cbc27f882906f616dc34684d70c03180c44b86a5110913fe7eb900727f2006c01280c4865f03ec0db829b00f2006c01284ff0e5a0a5e80393f91fae031203cc1b50b9a03ec1d5807904ab20ac7714079836e173407d83ab04aa01e41608617052e4294323864d0c020a6c76b832f10921a6c426460189fe166441144ff8d3618044134297981a0e146184079836e080c2ad85cd01f60eac27f82970b763b5c1c48e5101d6006c01083cd00f10a5e12a85cd01f60f841d783ab07b20a5c1c28c0d23ba0eac76f83ad098a1cd400d83ad004a031406393310326220c43b843110f116ee76b8d1504123a722adc0270036143c0f244ff98120e1461741b78ab606dc12ac60b0c4e0f841d783ab00360eb41ec80251f5a47d481b82dd23ba109406241b78ab613fc56680fb036e09542dd88110aba21aa2ddc69b102a1574437425584aa06dc401855d109d156e12a81b701f616ec2ad87778aba2022396c8990d2e225a2ddc255036e03ec41b8559100913fe12a81b70b76200c1f08027049609442cc80fb09fe207a2ddc1b70ab60f840138251049609540db80fb0b7613fc42d88c310bd16ee0db83e1004e092c07d85bb0c02226434b8599112d1806350869b0b32226a2ddc3e1004e094427fcf8b0b764b9a19bc0fb10ba216c349869f10be4c6c42a42a5852e3b5c1c48e50852f0e141c38e4484ab17341f080270f7a0c4c14b41b7836a17341d58ee301f61cb40db85990b2a3c2412a8385103106de39681b701620a945c286ba854b03ec0da83ab054a1f5441b830d059a20c440c834b1e110b3635087d2836f1cb415282fb036e06d42e683ab1dc615f407d859709fe0c6c1868835066e225c42e888d107e18041c284e505990cde152872d0b2e13fc18d80fb066e180c42d86db8d3e2152301c6a10d46220a19bc0fb0e5a0a942cb84ff06360c340da85cd07563b8c30183af07560eb41c2865f10b620c479d8693069a0cdc42f87ed108611fc30f8ffa8c0706d41d58f0889ff0a9417d81b7036a17341d58ee30afa03ec40788371006204c4069007070a13943018801059b13fc3bb86db05991cb615283130f790a960db81b50b9a0eac77180fb054a3c241c285990b2a09543ff8819104202cca50872d1e9a205c2d1882684ab06d41d58c6318ce3c241ec83af07c247742e68ee3004e006c12a8eb703ce406c32690088b670f840138297a6b20a5c1cf42a58f7a16f4152454180420f6404a42a5836a17341d58ee301f60a9440e85b30a8220ae1c28f08903b17340da83ab1e9a0a9477180fb26be08d484793d51b4209d4416882f0d2620aa2d9d4a11fe1150607d885f10ba1a4c81d885a854b17342d981b507563d34771854107c2009c15245b3a9564d7c329901a8a830eac01083d90a8209d404a8da08a8303ec81d8828852f0dac12841b78a5606d42e683ab1dc603ec4448f09070a21620dac5cd075e14e40da881d108216642ca81b710ae20ec2a08869203e20120dbc3af0756009c00d88911116208c297901f0b6620440f1882b036e0a5c748483b908216542cc8013036a14e42e683e1075e009c00d83d910ae150441d86290c8e477480481e710ea16c62d8852e90eb0eaca3d8820907703ec43a869b0d32216441d8889875e14cc43dc2e11fbd21d61d78895203e205242cc3af10b2407c40148578b2a03ec1d788890a5e14cc2d882e105da223c1cf869b10ad210640e81b50a720ebc42085bd0a5d210607d889111261a7c434883b87fa220240ec539075e207429982e12075207e4098697102920760da87d09037065c05f47db8c52191c85247cf90b614ec42b42cb85fa0b2a059d4a10e5a02ca0dac81b036a1f3c29d87d288c7210443341b5a7aa206c29c85cd004e006c0da85990fb614f429f888b200e4fe40f2853d10ea219c44683df07560ff440e887f090a082c2318eaa8fb714e400d8021101a14ec40287db102106d640d85390b9a0eac013801b0162078c40f81b5101a14ec40890071ffe200418b81bd10060cfc74e41b58a720eac29e853f1116401c7ff883b062e06d442b829b1d21207e40f853d0ffd206e29c859710361aec3f348258a7e21aa40dcb850b2a165c2e680fb1036209443d4829922620a2412c25b103b0eac76e481b904a208c40d869f07fa207241bc83710251f9e3f387bc90f70eac78246bb875e0eac013801b0d76183429248418a7621aa41ac835112520de40186a1102120d644886a110b12026427886b0d4221b2403c8390d3a21023f5c7eb08dd18760918df484df04fc91d40fb87563cdc40380fb1ed618740448ef281f703ec73a85cd04dd201e4038ef307563cdc40480891ed5202640385c91de5201e07d8e75052a09be4918ef304de03ec78d83a328811ede1d687d3088210d43db93310f951f9e29f87d28fb73f5c03994f08517) (ReplayFast.packedGroup 6 0x3ec0de80b103d60eac07b869b109a0cc43178f0881ef03ec196806d022606f408c80790036009407b8676816306f408c806d00f203ec00d80250162044c12a82510659095607d806d0162044c0de811900f2006c012885b10be1a4c42e82518c9a094412a41138d721e3a058c06d01f60ebc1d68ffb022602c4300885b0db62172058c1bd023201e400d802504a202c2089c1bd0232044c7c54255a63a031a0f5c06d01f607ac12a885b10ba1a4c42f82b3037a0464036825501f607ac42e885b0d3e2154349885f022601e41d58f330cba0f8401383770fee14cc19b437790860eac2ad42b386ee194c2df868884ab06f408c80fb03d6180419681131f1606f408c80fb03d61804196811304aa16fc98d425587560acc350884904aa1fe2159c3ab109609543fd411387be009408a82b302250cb639686a10d36226a0f5c1eb05830cb4125c07904a206f403680fb0cee1f1416086170fb6009408c83df022a0eac00d869b0d72213423e8331018237d412a824b0ff90cb60de811900da03ec00d8025018e02fc30a8c33059611f419686b9065f18a4323801321490cb6429843510a90b2e0de8119003600940638615055f0eac1d6842484ab0cc42ad41eb837a046403680fb0036009442d81eb0a2603de23e80c701f606f4036885b03d611f403c82510232006c01280f70181094630b904c81ef07ac08c83df0756009408a8849066237d407b87f90497063408d8e5083d7046400d80250d7218a43238013214a185430b80c6837b01b407d83e10756009c3dd85270b7606f423f825103d6095424084830d7218a43238013159a429412582250a050956013801b0eee0cbc0f241eb84a211fc0de81b10b7601b403c80fb07c20ebc1d582550a3e177c3098601055e20f444b872d05fa0b2c05994ab0e5620d4489871903d6236c41b41eb83d60ff441242af80f20eac07d8255075e147c309832c84ab094423f81bd0b76149c3dd806d01f60ebc1d58027003607940f3901f09fe1a8412a8601106a2234157853b1dc613741c48e6284ab1a941d7901f075612043978881055e14ec12a44ff84a206f4013801b03ce079423f85bb0a4e1eec07d83e1075613fc24084830d72191ca5582af0a070a9495a912489ff0ebc0de801b04a2009c0f2901f08fe224444584e5107a18240d885bb01f6180444b82cb0e560ff43b784630a0509462dd825108ff06f403c802700364f542dc836b875e0eac306854f0a3d06f60de93c9037a16ec128c5270f7601e407d87d30d421f5407d84810c2e404c35c41bd8b76149c3dd806d00f203ec1d783ab075a0dac27985f3037a1804799847f0c3e1abc44b883d0e5a160432e8ffb104613fc74e81bb106e0f8401382508d5f06f407d832d8b761a843ea4251855e1adc12841bd81f616ec2f987bb0a4e1204241836b00f21cdc352883d065a06ec0de86af10460abc138432d8d720eac74e8387065a38dc42492b51f151cde4398883087e10c43f293c110f11ae635c88870d36220a35cc6a50d3a2262357c80b0d4a20422f9c5bb0a4e1eec03c80fb0d72120430585f30d5e40cc405869d102917ce35c860b0f76149c240836b0b7601e407d87370be619ca39bc60b0c4e0eac85286af0c9a201c0dd8e9d065a211c34e884c8d730dac35c883f10da1cdc7ec88128e6f149c0dd87370ab23ada39bc3df0a724fe41fe84848d730dac2dd807901f60eac35186b91e6619743de873710711ef61fe87c68e6f0eac0dd8e9c8d7316ec07d86a327aa202c1fe880486d716ec29387bb00f203ec35c83af075612041b594330e5f21fc352888a86d70dac43f869d0d5e223a35cc5bb01f61ae444686a310fe0ff443346b981f60eac03c83a700da0cba35bc37b0b6e53da2ddc06d0f8916e68fa81e48b63216c34f88550a830ff44274527875603ec03c86b90a4d0b3616680fa8a4f1f54289c0790ced13fe01083d9012602542db931a86d70ebc1d5860d0a4d092e013801b0c261f62036c06d036e0e8a0dac2b1074501b60da806d062e0ac42d941b587c2009c0da806d004e0c5c1f09359049502c630a80c680db01b41f08027036a01b403c83ab003602c4a50935906164274a4f87be816301b41f0940a80db02c403c82b110f601b433b84dd0b7e13fca1283e1004e006c138825106d64134289839e89ff0ac400d854125c2528448a855126790b1e9e880be80db0ac443d80b107c2009c2df806d032a0b1ca12825106d6242427f406d8b7e0ac443d80fb07c2009c01087ff06e21a2495d8653254a01b2299c5b704a113fe00d802510350db60918f3a8567128c39740b1816206de15883e1004e06d6155824a81670ebc2d840b180f202cc9ac80b10036008418a807306160f642dd94f107fd02ce1d7887b0a6601e42ea80b107c20f642dc86b701661f9c3e840b380f202c400d802107c20f642ea83af10f614cc2dc8371073e0c5403983ab1e6603ec0138f091dc634a432e87bd0faa51743238f9f0e6d02c61d7901f01660acc2ea40798b7a171c27f81b507563d3403c80b11b4209d43e140b18a8201e62e3807909fe06dc10181b50b9a0eac00d80210162406c9ac945d062a01cc69440b186da01e42e683e1004e00841ec823d0162452c96883a2816308f41b680790b9a03ec01083d9016224341d182c725a23e2c3ff436d80f2)))) (q (q (ReplayFast.packedGroup 6 0x3c8a3b7c1a900511cde0d4872f813a00a2396c0d9131d1cae0d485b28d8b10e44a24017802e4c9a318c56f0d89101e2038426841b083431885448e33113c1f246db99fe48a476346d38b6605aa366c26525a51b262098d888d8f04ac8ec46bb89ea1aea362c45507c91afe1d1866f12511aee20983b28d73115c99041e9825207a235bc44326411abe22884808a8311442a046a58896150234fc5770a251a2e20c8421216d19be30f8ef3070e3b62333c2e10b61199622583f507c9045e06c811687e70fcc2a084ff1f81194e331907e8c97103c90a464189624dac255462b825223aa30fc3832989182e1f984fe8c1318ac31385608143149c22e401b80360282303c01b23c1180e00d87f48c03006c48245f380361eb22ddc01b0f5516e600d86d28b6b006c33745b3803646ba1b1c01b06c516c600d92a681bf006c06f4069803601a22d6c01b29f9033e00d80ce8abf006ca0241dd803607722adc01b17d5155600d930c877b006c1de454f80362d2a2a4c01b23fd02e600d80b88a8f006c93145418036421a29dc01b246114ce00d905c8a4f006c325451380364b0a0fbc01b03ed140e00d929489ff006c93844a380363ec2250c01b243d120600d8fba88ff006c2d641d9803607621f2c01b07c9029600d80a48053006c014447d812e015c1be816688c7086c8c944258ac61612127d4f5049d0eb627b820b07590f868918e5e87bf113420b934487b30e1415143af8256450a1d6c58b000a0d0c15143ab803602748f34371825e4f720fac1f50a8e40121b5d19f22d90cde310904a865f186487243018d2e1a6c4b742ff8f0637f40b542cf8c0e199a0fcc01b03f207fc01442cd8036446ca6f868a855f35441058d0284df110c9fb421d80360fb426783e5217241c494042018402046c81a4201a092373a0ddc055040106dea2e8eec81f71b5c77140b385fa0c0203cc02d207d01b6093826e804f0e0c862402585c64322010c2e50c05006e3e383fd003603ec03c86bd05fd006e00d80250f8a00843e6402580f2182c3e6801b0f8a01e434e832f0fad008635287d2803701e403687c90c2a06dc00d802700420094157847d208602cc0dd82df0b6502ce0138025003600840598078837701e403687c90c2a06dc07d839f05ba0c5c3ed87d30d321f5a0dac6c3036901b6013801b0042009410e806d208601e43238629075e0eb400985fb0c161eda036c079043a12843e583710376191c31483af075a01b42fd860b08621f4a036c06d05ba09ac14a839e843b1f5c0dd821d0f7a1f3210ec0fb00f21a643e987ed042906ee03c80270036008401286c50d7e0872059c6c50d7e0b3a058c5530b2a175203cc7d5016602c400d802100f201cc03b805d27820dac19b86c70d920b342ac83d10a4617f41ec88c7101621fc41c885503da14f40dd83aa87b302c400d802100f201cc03b83370ab24edc3e443ab86863b6a19bc3370fa50dae058801b004201e403b80b30fa20ebc2a585c10a5d0cde19b80b100f2009c012801b0042410c03993c1086a1f2a19bc0b10036008403c83fd00ed01e63ea80790b9e53c43e34197832e3e8216bc03524bd0b36306801b004201dc03985550a4502c63ea82d704060eb403c85cb059a0ff426a842701610c061a193d6816301e436383370fbe1f4c03c86cd0d8e1a441d783ab0162213c431843110c202ec7f2883308c60d0c180433790d610e4431432d85c60bcc11b42cd80f20f641ff82cd066e0cb41ef433786d6157c1f087e3066e1f821f0c3e1066e10dc43943e190f210f4438436b87c20dac43c844110f90f863f287e9086a1f8a1efc3df075a0f6421380dd8856037425842cd87b20ffc16b82cc86ef01741e7436b887210dc4414337886610bc3f2433186e6406a196c6b505ff009c00d8021004a0b3a16bc55d0f8d0b3e3db9042859b01c4a78421785fe085a165c3e30b6909de4228276858305bc332400f8236003a159c3ad0c810a669f292e084ab00d41db425184da0b5a125c3f125a10856305892483d70f243be41e5880e085203cc65900f1042e13e810a82bf0aec0af40cb805a032a0dec0ed272505a60948b728227396c9ba40b38faa01e607d80790f7a009c00d8021004a1f4c34f904280f301e431e87c680f301e408980b300f21502089c0fb00f216c207bc1411b9d02ce42a80b3063a213c2ac903a81671f74059843d10a102ce07e884e80f303ec03c86970fa901e607d837f00f2202403c80fb07fa180203cc0f7016621b42aa8078816703dc059855910d902ce07b889b0166224c803886d1fb220fc44680270036204c0f281688167152405940fd8ab24fe207bc2cd01f61a8c3de829927aa06f4089887f01ee03f20dec55910c9044e279880b004e006c80380b303ca20e40b4888081fb2e142a786ba81ef165c1b540b1875e21a4810880480f3259ca78406d80f201b40de81190036009406382cf017d01e68fa806d8fa60b0403c80fb00da18041fe880880f303dc01281bd02320f7c058811503d601b403c80fb075e0eac42d811310ba03f4059869f106a21541bb87f706fa128c34585df0a3e1f3c798411380da0b0442d40f780da03ec07b885b10be1a4c42e824b059601b407b824b10b603ec42f869310ba044c0de8119003600949c4424b81f601b407b885b10be1a4c125885c81ef) (ReplayFast.packedGroup 6 0xf941659257128210ac17781510b764e7a13bc27722a1230e09a80eb24ce45440cd838f02d9226e09c813b20fa377244cc0870689219676c88651de520c684b8f1a8e1f1c3c41848978276511244ac71b1e01216e30c8600901f01048df48058246201224bcf97092d070e40781c28eab21244c64717808a4d92321c45707c918961b788228c4701143b741438706050a2d4d3350276216a1b8c14906e2476c097832707b652620dec093002a06f22b4c11b19bd140680d8ff109020dcc8f5434784da406c7f891ed068e1c5c1b98a5089cb16ac2b487550b52169c32184e50a0116ae31186250b550ad6a1689a5159e0ad2449c12119bd224609a9309256652f2447ced90f7a0494727488d807e3fc41a382d10779222e14192c4911338a427c8de4910f00fc397488584ce33da441c2671e2522068b0941b213921fe838895090fb03dc9f54701883e525a2e1c0431fe2146c13681a90b86078a32bd1310e02439c95746558caa195a43cc09d008247e48be939090ef17648c742a98086146c7f882a922c121d63da934c90e7099c435481584ce2052438cea90d963cc232bc65707c921be5ee82750f161c8c80c486d841613dc5c9404d809a3692435d06107aa2052336c66d09be21a620f930890cf00ec10d807290cb197432f8ef890c75144946476b8826131423994230ed5218609082be90bf100424240a7814e005a026cf5526a61b9c7cb86ef0f221c8463a804d1ea9217612f88490101216e7cc808e87330e643674403a43a100c06046c18d824e5a24ec49d2441212637788490dcd21661c2814290af096c889808290ab3f5c8fa8fdb1faa490a229c4530855013663c804d1ead214e9c290d890a340b42079308909f13d416b484d84ea096c37a86fb20721c8497883490541187630e8f070242380a30ec12b0c3920b641691ec907b04cc41e484b806248fa424c7210f223e5c0264847810621042f0c11b0bc237d2421cf050dba3802420c5e11ca11b4e369907c8dbb1b7437391c0907f3d8c9068eb89003130408e46d388a200fc09991010da504761f48449023a200460247d585ee1f5241ecfe7220230b40b5483b85d60ba402d853290731f5c70a4837882649ca19ac3a9066a464224bc497001920d61f4806c906704bc0cd406d805a01b21d6c25d0759125e3cb8497011d20c610584f72991208693581c6902b04ac9b483ae8fa7178ca6545298a4e14a23b1c13f0ec50a06071910a83eb40140fa82808ee30ca440a46fd888a1f12343c771283d17ce09d8c0486d3108420c85f285b7105c85b404d84be159413a83eb056e245c7d98797011e4ea42d381ed209e01341b482da8bff097c18343358dfa0cd2296c51b270d139e5d2900d26690e0601a9348840f53ec343865107c908163e9812529b1050e12d8820814709d41f3867f0146419412b93a7281e1bbc3738207040a1c843c88f97054217fc2d4808f07021894273852d02860b6a410d113209509fe13f90728e4f197c41041c18bb61c9c0e0482f920e3f1c363449d8ee21272416cff106630cc4a7b47ad87ee53423bbc25d0f590abea2e82ae843b112c10e456d82364d821abc77706ad102e161840a86f33f542b6432f8c5a0cba127c3e3049d0446174811082171d04085415f86f2057a2c7c0130b1d20aea1d93829053096c46b411185e60442413d4732211209671f93fa904716cc0b6481d82562072410c12b268d207e17282f5046d20766fb81231e21206e3d58ee88817195c20585fa90330c2c0f04693921e1a4c56a8aaa902f20644a3469395922b1c3498ac48fe3448c79847ef8fde367c730813b1c091fbe07b8d6b027a35722b6d0071fb60782180d47d033b0674180856d1269073e47781cf11d9076e51781db14490df61be82cc857f00d415f439b87361fc43f789da86970d2c40b4819928a1a4c4a4479b8f362b545748697155d205e4098f1a902b02742ec8114902732ec0ce47378bb204da1cbc03f0e6d0d2e48d839706660d0c48c4347835209b40f341cb839600a219fc813068e2a4c19f8ab0868f0d2c1a38a8c902728ec52e8343148120465068a270d2e28a2407c00b232d2036375903d0ef50e1e8dc907282d3197c0b4838702724c141aa480b9d2e096c78947d3827e04943e948098c5e23b2403c257288e512a402cfe919bd200e9cd92ae80db011c03645f98bf2024a184c6ed1f8a1c343738759024e04fc1f483090571200638587090e023e5c9774799883a1e623ffc7d505f11ff601c872e8ff7011490847f98746278a3fbc38316f11fd692e941e8613497418447ed8f3a3d423f4c7e31d2a096c75047e78fc63a4c12d8e9e8fc709843f147e58e2a1cba3f1c2571db1118e09a80eb0076114404e936f2202408c23147e1825645247e3919a8fbf04ac0918d5a8fbb13e416b47db8b5a08ca3ecc44702464bb23ebc03b01d65064097935d029641ba3eac0391af11f4e2618b5e81ef04fc07b470782461c1a3e8c14906e11f3e855895a8f9b0274097920a8f9752749d347c9871213240bf47c79faa42f23e2c12729b514969bd85f508ba178c29247c3813e027422e47bfa7022512249ccdf0246124a3dec26704be3b623ddc12319bd1ede0cf835b03451ca62d887288f5b197487747ab82563b623c7c139027641f4704477da3e642da3bbc127024a)) (q (ReplayFast.packedGroup 6 0x3acc25c8bed17de3af424e917d1bbe04bc3b849cb9d6a530c7ad49c780161f042ca89c71d263424776820f103618424e3cee90b3a27042e58ef31d263bac4178ed8938719fc51449c183d64f9ca0983c901d601ec2ab89b7930a13842ea45958f82002ca4785950b9e171c4e089c3006626dc3798ef328ee3bba4e1c5c7291e0fac4a889c304ea2716983812c9387135c1f685c7078e173c74c8ef3098a196c4e1495199ea2684680802b12a20ada4e1cac70a4e40543388615077d27062e3948f0eaa00cc4dc86f3291e171c01989b91df226fe2b28265253a13cc9f04595a91e1f044df859513821bcc77687ab25092706a4789c1298634d24e0d48f1a111656a47859519f526fe00589bf13821bcc77449c19a16530c69f49bf9d2a33f429bc02d0a6d26e66858d4116522c9c42e47559d823a545fa8bf10eaa33f23e0c00b0f8217444dc85cd137e0d1401989c0937317344dc49c19e660d9c78249bf868a3aa24dcc9b9137a06643658f3a937b0d1479e49b99d82066475549ab9e5a06647aa47c1801617443e047079a6e34ec3838d328f9b417c92047c18f9a17343e0493f8a2e108c86147c1937a174c3e08eb7006626fa3e0d4c10f820ff44a2862f13723af23e0c7c1128a24fc31784b91ec11f064d587c1137126f62e684d70ba653044d58033137a26fe7b394771ec526f69dc89b98d963daa4d5ceb727723af23e6c0410f9a51849f983dd09e63acc6988f550aca099494e47cd8b9a3acc3e68f52934f34fc69e937f1a891f363658f548e0f1c1c92047c18c5e13149c0471b930a044c2fa84b187f60f9208bd2df022e12c2383d05f0e350cd633180618e0e018207bc4c50795002e00587c1066a4fa43e68e39134e391c19b86e71f2e023c09c907d01ee235c73649a7806a269c4d58e70934f1b5c72747cda7d238dc01985c70d551f0619a853922464fa472e43358b8e17443e684dd026a4fa429c8335134e1bcc3e08eee934f0fac37980131dca119c3738f97206204e483e821d29590cd601683eb134e0ea44dc827523220cd437a86fb17f21d2c3c8825509cb436c208841509c926e65ed8bd701963a3c83947cd8b8e0b1c9f487cd136f00cc4d9cd0912db34dc5918b1f10b91f0613287c0869f341c58c8b1d10ba34aa005c00b069e39bc4b68e39131739749068e4692db4244482ccef005a14dc7234037904a26a4019803711b72f245e28e8510ba393201bc825135200cc355920d1c9e099401b46ab97662ebc732885d1c890d3e2e68e3904ef39bc3658e7081f70d1472e400b87d604d413b834f001600b407d85950a6e3bb4016820f23ca4c4c09c88d720fa52b22cac02d0a6e3a4a07dc5950de61aac07d8f028d5747943658ee48b2b00b41f58eb7134e23ac29b8e9880170d3c00585950d5634244d98d348d57137409a803901d6454454d819b0b960dfc09c89b10e3a109c4c7840f12da3bcc76e90db0ea21d74776862f1dd619fc25f86aa8e3b137422583ed20e2236a2caccfb09ba04d4075915103360dfc09c8e9304ea1f9c38e400b869e04d42ca8033131624140058b37166621746a7400ba41a002c695490587d6343c6838d1109f224124d9d20d1a45262e26e813501d645440cd837f027225ac4b6c27504ae1c724b5c96d1ddd230e82286c10ba91f3667c8035134116564b5834f89ba04d4020841f20aa431c8488feb22b22b841a7802d0a6e3a4c7768595182a478a2cac6cb1ddd0d3e26e8869218e165484890c709e6342415b8d3684ef137409a83eb069e173413b87cd005a0d14a03898b1e651f360168345280e3abc8989025010109de13b834f068a348a13bc4dd026a4b6401c80eb04ee35a43e682f70c520544461434f89ba04d420f90c70ba60d3a4d8d00727f2030a4d6c265221526ae15b84fd17662ebc42e49a99c660adc72049a797ce2f8c748885d1d5d14dea2e8536934333d46808b09160a21724cac67f1165262e8988466910b2214680497198c221747a5496d84ca00dc76e496b84e20e9c74788fd1d5245ac75c40e9807a0f241b585e901d125a6133808492cf04ec6f749658aca09747f14037806e312a37bc0470ded254e22b848092a313cc1ee46f78dee4642492c3d10aae427248dc043083e431c0e6891a9247033c4c7491b819e156c4c740cf819e03ca48cc1a904d2010c8b0909d0776263c06792389227133c1f6844b20e2254498a925707da13fc2e9914483c706a484e941b03c515361348912822f49ec08b400b8416096400580010a99002e105827504b2002a48ac4511079233e267890a8fff06a41348c39056a09ec13c87fe856b06a413482b48b73133c79485b91215231e2e78013118d1f061f5856507523f0c76787490cb21f0439842c7879a13744678135007203ac8a8946d284246941634913a172220219ac03123221bd43a58913066923ae27a88ea9227110c93f43f98ba604d426e9055083e431c43483f90c064512487c4bf09391ac62ea8013210a254435892568e1f12fc49f400b8a9a0a7c005870f0e3d23ae1d4856511d63f2a486c20715d5241e09a821d9e52106410e4905875215947e188eb8ea21d243c4873128d2110c85748db88960fb42c7904484ef04d413b48d788960fb42404151899e0fb4225939f09560544813842b1282495a463c44b099e0fb483884ff12a2) (q (ReplayFast.packedGroup 6 0xb6613682d8817b179405e411185c204421a5c459268905a6094816883931b3c1a5410b8392042a0afc54f02bd00361f5800c854f117c40e42798096002c13c84d707da0c0c1f682a70bde18cc7f485a326863852319c59d052a00d41f68fe90bae168c02645ef806a0adc27a8c83190e2172153c2a707da3fa42f785a31e6517be2b290611e090a9e14a859d0bae3cb213cc00b0646002c0258279054e52ec01a859d0bde3fa420983a907d60ed43a48eef234637aa2f7c3ed09ae172c13684ff022e0b62153c2a71db909e6009804b04f2002a2ebc0eb026a1c7446142798b3a09e44838ee88b4709b427f82d887c30f3c9cc432384525192153c59d04f3088c2e683ed09ae00ec13481a917c222042e985ef09d6045c2eb404b8016167428a804b04f20c8c28a80430352156c15383ab10760f842bfc57f005a464419e86f5226226347b1457f9a6a09d41f58d331a6234dc4d98445056e245c003853d0e650f861d5827507d61374863841f078a13cc31382b70c660a2c59e43ab8792504c075807b03ae08c447b42a78b3a004c05e83ab07c20a9a297c7bd20e50f8602185150352156c1e480eb215218ec4db43ab89ba30541e242798a2a1674a4785c3214e523c28a81b1054e09e469a8c83190e3d8c065898c84f309e458f8b231a62201469b825f1092020a153cd091dde09ee774802d138d09e6016833c8433112c43f404b8096002a0f9c5270ce102f62ee85e30bbe108c98b40a5a7f23f5498a404b83e61454021859d029a02f406f85d3009609ec02181a90ab61674285852f04d2249427982a9081e106c1dd80a50d1a1c1c1f58218847313143cd41f3829a1454021859d04d206a405e851d01be156c2e9823903e6012c13c827b87fa0f0213cc269008624941f5859d0776106c052868d134e08664a18945127a252421c85a305150296178827b104d012e0d480430ab6145413480bd124a09e44c780ed01ca02941c7804b0322031c84e809d04320a9c5a88acf1349029607281a90afe016c1d580a5033e4c44a548375134909e61dd8f8d130a4894072805b017107ce154841f29a60f8206fc1a904d2010c26b83ed1fd213fc2e985d70596036406f802900b607cc13c82b4817b06a4134804322c24c540f38219083602bc05d80bd0052016c17b80db242e209a323d25702a2191c8a244df888a12e440a43e1826a09a495f88910916137c92994bc8647034c2e14277825e067a0a6c3c904464e2a08bc14d08ae045a005c00b014600dc13b83230a42002c05180371cd639b473884b9088a20547294323806e028c005832304ef38e47358e6d1cba104c13b43239c720c8c7358e6f19de4a140958e52864739ac0f5840f1cda09de3f08e52806f028c005803704ee171c1f5872d00660f84355877106461bcc7274771977a2f0473d885d1c910f86396853907c21dc41f583231cb91dc68918e6487c314e41f0472d9c6e2e8c5cf8e41006a21740448e3284ef00dc2e3800b014600dc13b872d0b9e1dc4738803328ee39d23b8ccf1137e39ea396c27717462e7c7208ceb005a21742e88e3284ef504c91484f30ba226a407d8277056e39c213bc033138e393a07dce7b056e392201bc00b014609dc71c80370b9a03ec4c58e631c9a1bce310830681f739e472f920d1c9100de07d80368647104c40d42778146002c1918e3904ee24122cad12107fd09de2e6827686470fb4a0984f31c720c8c72382b729862f2c5e38e85093b4a3c9904323a8260f241f685cd07fe3fb426a9015298239ac7378e712a0a39d2051c00b0f8212742ca86f30e5a028c19187cb0b9e0c8c01a8771088a12e475e87271d3d1dc613a8ecb10b23c4a191c27507d60c8c4e983eb19f251ec096432384ea0f342e787711d5a2fa45f28eb1121e377401c8c4702960c8a051ceb310c6173c7a880330b3a01340518f5890c73acc0198c5718b621742e38f3c8e5b002c3e0849d0e5a3ba240dc3a90066159413284fd10c51cb676e881b21951bce37985370de62544396825729860c1c798472d92a23aa420990db0e923e5c0478139188e1cb24a8c7551d6648347a947559e76530c75546f39dba3ba474991850ea61bc4a5a8ed88b2b12743e0800b0b2a27144a889d70de649443e580350b8e2682379c7550de634c23aac5c70ea9275e13a83eb1d52274e12b812d1a45271624e87c100163b747748fe9268637aa4a8c3ed09ae0c0a2cac49d001616547f4872d04ae25444b5d20d060e3d4a4a8d4c31e611cb67548ddf26863aca2cac49d0f82002c77485950b963bcc2628fe91dba25646f546db93621cb4060459592d63a4a24ec7c100160fac2ca849d13a609d436d895104ae27144ec8445274e04b43738f9724de003404781390b8e339c59e8b3b0082275c8c749d98db6148401986f31371271612b827507d604b469949518a4209d41f589c512a1275e97c83dc8db709d41e3941303d6173c27986190a0a0adc3b89229007a017436d8bfd17f63b4c48783231bca052c43b49d3893a002c3e085951dd63ba429084b9088a3bbc4e8c8151db1234e2b2826511a5271e1b38ed8893b002c3e08595138e127429b49cd825a351a29bc27507d614dc12b94c3025a34d229bc53719f512762ce83c9282607ac4e085cb0c32141c24e8771a74e1b9c7cb8fb3008a425224ec9cb04ea) (ReplayFast.packedGroup 6 0x38c4d68eb689cb004c0fd80a901c600b436594d7246e442c7d486e104ce44c47898ea100fe112c26783ed0232086424340bb80ba02ec0544497815215f405d8037092e34c428a80bd13260884009891320aa0ff448d44978afa02a402180bb03f600dc8b084f3092e03e468c826708d9125e28a82690086458449281a90026244c82a855b07fa2462236c06f010502ee05d85cd076d11a609282670833197482d43e1824a403c4b4422b84ce1cfc9ad40a9845602a420c83e10ba217346a743e183f60f842638469226e174401992af0dda3f142e685d31e963e0c209862b1e2d11a6093941303d6174420786191d6e49cca458033255e1bb47e2846d08860f941f685cd1ef9106605484190ba202a469a44198ba2159475b92c104ca1bbc3c484690fe10f862e88f528457174401b81fb0152448c043822b08a241f404e813322022a5c10e84d30f06482c01c80411a5108ae7988d35010e0f24a4694ef29cd02a62e6849707c20104009853903f60fac2ce9091282607ac1e487d3233a52242f484ed00d2469403d807509ca08ac02287151d723d540198127247604e409d86751c2901a60f5853901524edc034841889cb07ec3658565006e01ec03a855700a626141fd8eb30ba60f9438184e308ae377a24bc087068a3ccc29c887088330f2429c88e1260213a2205c6cd11090f8669b86cb19f507ee2e681fb008e021c00583e1006e0d1473285650816080c83586e1226241cc1338e50881700fc8b08e5109e6099c94e41fb810e00dc005801319de2eec0fd43e1810e002c154840b07c200dc738802d1cd60d9c729440b806e39c486384f307c200dc2b2929d04ce394a1f0c03719de021c05d800a866345dc89340f385ee0b940794279914e0ff4456422da2e23c6a0ffc3ed12a507ee111803f04d206a43ff877518721f9205dc03f044607ac1e4807b294e02ec8ae41df92b6176488040cb87da13fa051c3ed2909012e2f484ed0036457c3ca4037819605bc04380a3009600dc2ce809e83bb47148cd409f807e15c4136901b1fe206a44168373066214242878519124a0a4c0ef82f305ea0b840fd855f03ba027c057840b09624c62065c5cd0095023629f88e0809f04ac78b404b809605bc04380a30362013c0468345019600d44d98c8b04f1032e04383451ddd0236027816f010e028c02583b1006e023422f84131eba12e41e58838811b1394027816f010e028c02580370b3a3bbc01a803b009a323464784dd035203ac09a846322a218940cd404f82de021c051804b011a013c06584130f7a40b2065c04b006a032c0ff822d0096032c0ff8539036234241f08c19182e1cb21f0c04b0aca137409a83a90f7a14bc81686e7081e4aac62241ff806a00dc1f581ff04ea097c0968b2f165a21720ffc0370a7206c46868c1f183a1cb2065c04b006a032c0ff822da6a61bbc3738791092d07fe025856503fe08b477b87bd1fc508b60d883eb026a23ac6128c210e5907fe3e0804a8197012c01b83eb019609d412f87471399032e1f58d0d1dea3bf409a88ea811b05bc04380a30646013c02583e10bde3bb2027c199009705bc043804b1e6607fc027853902de021c05181b10096168c1f587bd000241cc09682751816301c06540018f7a0fac58e8b191a2a341c1a7884904ea0004041884d011907fe2e8804e80b70d9c789404f82de021c02585a3006e013c0ff805b088a12e43f187d513a107fe027845f02de021c051804b006e016c22284b90ba619dc40a8f091e3609a432d862f06f225ba02dc56520c23c4a027c5a302de021c025870f00b613743a58843009e2ddca15909b2569016e69287d51dbd013e387874b010e05bc051804b0b4600dc421803f009e016c2bf8ede80b705bc043804b013a04bc051803f079e13843de803708a208b45bb942b256a4dbc935864d0cd610640d4872f00b60bd417081ff0bf618ec63e898509e6038415b910b1a0d1c3e3a5808702de012c2d183cf0ba626ac79b84dd0e1d1d2e043816f0146012c2d180371a4e3d0c3ea8ee10ba609a47a483790c5e220c47f45a7879a50822d1c16f010e012c799816f010e012c01b8f2f02de021c051804b10861f5c72d8c5508c513960b780870146012c1dbc5d1157d0d8613a85650f2e161c9d482a114321ec41b04279806a0ea413a83eb23220cf437a86fb0e961e4427283b6806f00dc13c42d98ae213fc32182d8867315942d342798b460ce413a827907d61f84118812c8fc300d44b645a38fc2171c0b78087067209d4025827907d6168c3f18f0b02591f8e695856520c234522d1c16f010e0ce402582790b46464401686f522624d4c79e8c69120d1f860b78087067209d4025827907d6348c016833d025a096c78447d5805a0cf4399cc6512e1168e6928b1b120d0ce619c803787da05bc04380371fd2168a19cc0870e6652ec19c87cb8f56432a3e0cd0f07c31ef40dc4339810e05bc399804b04f2004c01b83e1067214e40d887c1120e305c77c8c190e591f06043816f0e66012c13c801307c20ce401a890713711cce0b7808700961ccc2e68edc8e6709e40b78087006e012c1f08539036217446058c071a0e3b94396c0cb0a5d09e6043816f04f116e61f685b8892f0fac24b471d84b221b21b8d47106e11c1e01d88548c671f8c40545e585d61f5222ccfd71361)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a401b83eb25921b9c3988443064a103c41e82b2864b40a400042b39dd6538c6f5428b8152028c77c83df0152000491a92c90b2a3bda10bc5cf1de507b605d80a9000200d44d940a39e4a0002045c3ed0c6215c441582b301464a42000c00101521674043809f011600040f6828b064a1d5410b88d71e5d0c9605d832501a6475469843258a6e4244a0981eb08360d3c1f68c7718f60c921a7c9cb21d65374759428b8b8e000210bc08b21d61bd489893a71d5107b600080a90b3a021c04f80a9011600040f682171e5e0fb42b883e508ae0a2c373947b27550a2e1f58f970dfe1d5c7004217824e131c09f90eb24e6085c37c870d24b9085e1f5813f0d0e43aa0f6c0a90b3a021c04f804127e607b4a0981eb081e085c93989cb29860fb45f68bef0939085e0f681eb081e01049f98eb724e6095c4e587c507da1ada0f6c04127e614da000c08b017602a401b85c30bde3ccc0f6803f010e09d41f5825f056e245c0b984f3040616ac19c852b0a7a000410b8f3b18c2319c19e8849108d085e1e685610b9e47d485e41ed810e0d3c01c81ed18d23cf4757878f0066095c04786f522620bfc9d0808483db09d41f5825f056e245c0b9833903da14f475b80330e6505ce3c687930f2244c439192cd02e6020a0f6c34f079a14e448b8203056e13cc12f827507d609c414583390a5607b42b082170b9e4f2430f83a314710a2e13a83eb0f1a1e4c3c891310e464b34960889b051517be04585c31e66097c13a83eb27561bbc3c885ab18a221221a7ccf900660d3a2e1c0bb0b8617ec27982b70bde02ec69b45fba18e504c69845efa1223d522e1c5c3282613cc13a82b70bdd170e05d82750b8617be78b81270706215a2e1c86f16222c5412f88492755168e2a9807a811702a40458edd04d202a48488ee88117022c054859d010e168c04fc09f05b30fb416c45a381520fac2d18e9100664abc37385711f2e1bfc3ab8de90b863b842e4c3ed0c85170e376870d0dce1d6409384c7027e1fd493945a3815209a424bcc1105523054a7642a983d6103c9398eea811702a405d82a9092e3b7405d80a9011634448488ef8811702a401b808b04d24244a09820109e61ef42364269815202ec684408b807e02a460880bb07d606a439787bd1db2011409280830dce3e5c91e808b04d204e41f680cb08ae41f425a90b91a1645f40f54497892e3b9474886cb25823b8c2cac6ef0f12173c779853fa6b63b6217fd07d16ee02740998327043a0bfa24bc49720aa3ba2154c0a905523b740548c11017602f429f8d111852504c0f5850b081e106c2fd927301963bfa29fc56520c23b62274c3ed10b50aa605d80a905523b7424bc3c9078e344467a86cb1a1d0aa605482a909d23b9424b8de889d301041e183c1081e106c93984e901963bbc60885650e062dec6ec91570d9637c2274ceff1bde125e2b287028553131c0548edd024e304402083c3078213cc30c840f083649cc15483ed08ae18040fd8c28855313cc77f81fb8cf23b6205dc497015200dc05d82a90b3a021c00581fb1c92235c04f41fb892e02ec05487cb03f5125e0fd8047245a1b8489886f701524b241efc1251db10aa615483df017700dc1f580ba87bf00dc15480a91c8d0cf60d48b770266492436942a983f6011c91686e122621bdc05480372592223c839428b9e7a4064783422b87da1ae20fdc0a9006e00b40fd828b04563914355833d0b8e398a115c08700164754115428b83f602a401683eb01c648dc7d4828b0dc209d489882a91dc2235c2978f32855300b41f58d8102720a2c13a82a90152235c77542a981524fa42ce82690896133c1f684b50d6109a60548eea83f702a401b83eb03f609a405d8e4484d3021c005805d0152167428a85c30457021c0058515005a02a401b88db067a391a0fdc02d01520fac07194d7246e3ea41458d810dc209d409d91311dbe3bd46f683ed08ae4c842978ef8825b0fb42ca40bb84ea188409640a983f602ec1ef82a90152021ca5d8539079e09a429c85d31a5e0de49be41fb815200fc24b82a907be02ec0fd8269224634a411285c9213a458495f8d151a560b24279812504ce159411580831a5e1bbc26d8789235224da24bc3df017634c40fd80bb07be0aa47928d22855302a41ef80bb055234dc1ef84970aca418405d8d1687bf07ec071802d01520fac04383df05163604139813b1fe20d1470081fb01c60fac0168d81027241f41ef81fb01c600b405483eb010e535c91b828b0dc209cc8988ff1068a14fc83982671e0d0f7e05481a903f6038c01683eb0026010c15484e91226156c1458fa91b0209cc09d8e1119020f7c41344e981520aa40fd802d29ae48dc37091311eaa3c44092896889cb038c26394fe815307ec05480e3005a0fac04384e509d2168c2f786252246212c8f28d81068a04ec46b8de28c4b07ec071802d006e0fac0438d8102761fbc46b8e088bdf17442d184e5015207ec1f580890bde04ec6ee86cb1c0d17be0168047206248ec37a811b2262119c6ee45a389d207ec05480e3005a0fac94b457f824e02da274c4e503f602a427485cd0a7f021ca6b89bc89d307ec05480e3011213a2287c0e309d3409488544e58152139427481fb01c600b41f58d81027204ec83e85cd1c2913a605484e503f6535c2e68f5489cb13942e881fb0152) (ReplayFast.packedGroup 6 0xd3e707811b25d61fb437341ed87de07b41ff4339810e05943f788b502363802192c25f050234cca718cde85ff3854a718f5c858b3d4479694e31c1d0ade3a38f2c8567097c7ad87471e5d0aa6465828b87fa2342134c42701aa2a6a03fc08702ca002c2df88b5027604fc03f87ee8447198c5654205807203bc18d807283f70c249d541d5899e112c85f939e80ff38949fe8e2280d301041e380688017002c777800b0b8a00047b4406987ba53541e0400f9eaa34dc41a8f5c8017002c00780691dda1ef43a340698b7e003c026c0011de1012e1f78540801f2264005c06903aa01a4025800b001e17140f59413212201342858ee9081e004c9398eeb182a182c8be404d83d6103c2e28ee9098e046c22382c51d25003e2e28b7b03d6103ca09861900260fbc848841b1bda080485984c724e60f946f7844308aa4d048bb82651bb1002e034804b0016107c007811b00fe01347fc8d08809b046c03f811b19f64b04373879d214634ca007ccdf01c600b403f8fa9023204947948f12801701a4005811b001e3fe402641ed8b82138a026c04d00fe342a026c4c7009a3422007c11b001e01fc698404d8236038c0169105112d003e09d811b0082131c2238657009a1c2c07181ed19f634d40198265258213dc9a386ef0dce196c3308713001d07b61e38cfb0782099436a400b80d2012c0f68ff9001507b666e94d71bd9002e0f68ce1001637820f6d4d719bd01a602580690147000479a4069814607aca0980130002424420d81ed00d2046c0fd8c2b1df645dc06582a883f70f24111807b101e22ea034c515079237cc7158f9d0446007c034807a83db028c84881eb081e00040f68df304023bec74d84c7088e0b120f6d09103d6103c1e49413007a000404385d129120dac27681ed0276539c1f683ff096e07ec070914d00f507ee09d811b009a050c1328ec283db00046f38e1f04ca49cc3e28e27088616d2051c0a30026000407d826704ca3aec0ef8f5f12263b620efc0010982385c69c80e30ad903ee00082811a71028e00080a301f6387c6a181c5823601fe01690f700fd028e00080a30dda3f14375903d1eae010400084c7024e07140ef804d01c634e20efc00119d2379c2148e2a838b0f1c2e783c1081e2ea49438e308287403c04140a98002535c6a5404b8152012c0e281431dba0edc0a1c5c52826424477484f30285071602580a9038a07562e28edc838b0fbc01c8013013a1714a0981eb2122108c20d81c51d2a306c96084a321661b9c77a83e51f2e176491e8045123d0716a0984f30b8a050a025c0a90002012c0e283b71dcd07160099413212213cc0e285152826142c05e83c9044601eca538069101e32d40ef404b8152000479a80130002504c84884f30096071677d8143898e049c0fd404b8792504c01c85d100960daa054c0a91a12038c3de910a815302a47fc8001010e050c6378d2d29ae0cf479f41438002021c07d814316820cf46a1414381f6000404380e32216099c7918c4f067903ee00084c7024e535c69082670cf24eac27986ed262a3f1432540a981520fbc07d81430a1e15046924143810e004c0a18d3102e7010417f414381c600b48858fa904ce14ec78940fb8152535c07d840b275503eea6b853b01770c2469940a98002021c79a8041002602a417f8f5681530004a6b8d3881474b0468192b11d85023e25b8852809b04ec32b870b112d00de7e393aa801f049c37f8033027648ac007817f03aa0712006c467226610a2005c0e3135900060008087001602a42ce809f0002021c006800b017602a401b808f009a028c07d83371ce22ee45db884881f718840438e65176a2ebc5d9884901060cf442040a39cbe00d43b8408f811e504c84884f301f5023e6768cf3056e13cc2fd400d8002021c00580a90b3a027c01b8001009a023c6e784470c42048c04186e7001a39c2047c03700020134043800b035200fc397804508be0fac3108fb30dea1bec89890390e421e44041808102561ea400383610aca45ca026c0370152391c000c08f0002050c04380a30b520134054859d013e05cc260813f21d61bd437c91310e1a4e9c3fb8dda82e716a470888d71c1d023e0268571010e028c0a18001015200dc2ce809f0b9205cc01c808f21d61bd489892c920962dfc17f87e8811f18cc82586e71f2e023c09c907d1ea105ce02680bb02e6130409f90eb0dea1be4898870d274e1fdc67b41738ae21724699414382e607b40548001009a3b6409292c90dce1bfc7cb83eb02860fb42b888d71bda0f9409d92a108864dc20a1c0a90002013476c8143024a4b24376870d040a259c52941ed810e02a4026859d013e05cc13480a90072304401b808705fe3ba20b9c04d0002104c0548ed925c61bb47e2862b0287172c779404d800207b402685a90286385483e8139011e1bd48988231209501360b9800103da021c01a859d009905ce0a18f170002104c0b94275813a057414982f30ccd05ce0949028828700040f6856504ea0fac145845f006a230415b825f122e050c83181730dde13ec19c87970e42413c31f94270ef10a2e00081ed0b3a021c145803500990a2e00085ff03db07b40548eee83db0a2c0548c1103da0acc08c821c856702a4000923525921bbc3c48ed926b63bcc2e78eec83db02a41ef8087051600042b281ed0752)) (q (ReplayFast.packedGroup 6 0x4f6a013c00b00a608ac01340bd994e32a4a764027804e014c00780b5800207ac207828080a7003c0058053016a07fc00080bd1e7e3d1c41a8d2c817b000405e8cdb10963dc205ec0011a9620dc6a140b58016235c000800f00a63cd40008d3910963d7a029c027001e028c00780011e4a3d5a013c08708a2009c04e813320fa00e488083ed064a1e0c26982f7067a482a013c4510902002a007c5bd0017002c0078027046203ea013c00f001600040138053046202d405e8f791c5a131c09d86570e1617ca05ec00b0002003c0138053046202d46e880830dda1c340dd80010be6387c3318679159613cca098e0a816b3c8c6ff84c7088e25643e282ff1e19014e013800f001600040299091046202d47b481250706000409480bd087a40a479a40bd824a020c376870d0dde1d741c180010be605fc05e81390b9e4e7c718867d0d5104a604186ed0e1a00040bd9351027602f42e78e30816b08c40008dff1e2e3c3409d811b25d61d1c3768f2b0e1a173c30f90d51e35014e013800f0016000405d90910462014c1c1812501061bb438690b102f6130421e90291e8d014e6ff8f1329c63c32013c00f00160a540008027016a0fb422b8129007202741188357027e3de465f8cbd1e2e131c9d583830dde1bb439e870d02d242c47c3813909aa2e3c256832102ba0ca41aa83510cb20b24062840100a61ff40d681a9048206bc768833f065e3b3401290ab244d04fe000823101061bbc37687890e7a1c3409f8383028604e40bf81bb898e3d5a0a1c09d0072115c1f68001171e12d416183210eee0d541a8866305923dec062832909aa103c256840100a61ff40d481af1d8645f4159413f80023c8c7928f0d282617242798424825302d40438133061102d6007800b000202d41188357028604a47bc81fb1efd04a6000812901061bb43868fc5216204fc7b89215081e104c0f58f46828700041628f22816b009c0438039013a04cc83e86b3122a02fc3c180db241212840394027801e002c00080e10376117c26381f9016a3c5c3d48231004e4eaa05ac48f013a131c22f80e104620d5c9d5944f02861bb409c870d20ea060c05a838303d63c341168413129907e6263845f001e002c0008231275607ec3768f130e1a0e0c1ab818283770384007800b052a00040438039013a039c0778325194e32a41318f2306ae0e0c04186ed0e1a060c0bd8129027209d45c7832705f206b42d681f903750c9609986b3061347f410e42ff881e07aa16bc1271c390ade093814285673de48aa8f3e85033d5c9398f5e84df00047ab426384be3de2054c0a91ee1088e1e488a6825313042638f70823b38c47c094e31e9d02f670587471c5502ee09d813f1c4d01ae2288133013a440445b9099073a4bd4138400f80160a5400785c10745003e05d800f0016170430f806a81771a7c007407f8996131c6a2406b8a76006e09b8dd11171003e007800b052a006c78995090501006e007800b01c6130409f94010dea1be4898870d03020e0c4c68f16801f003c0058295158209c400d807f0b7e33fc11a8d470416236200dc00b001e2b040359091282607ac207801b017609bc7b740bb9e2613cc7a884c7025219e200dc00b00d6424400d80bd1ea9006e09f84c1001601ac0f5840f212202ec3b1811d1c1e16fc005800f00d642440f5840f017604fca09861907920a541388041010e46749fb94370bd213b47dc801b024a26244cf40bba4e63c42035c00f00d501fe14a8087027e23240b290fd009623d41c181fb1a3101ae005829504e22b0403f8f5d0016021c05e806b00960594111407f80160a541388ac104c601fc7898383024a020c37786ed0e7a1c3415984c70cc602ec40a936d06aa110c09c84ee85673afc79c84fd05ad01fe260813f03f601fc788426380160a541388ac1010e012c0b282230b7e0aca111c295098204fc4f384db0c3e1fe203fc125010640343fb400f80fe003c0058d3721223d5405e8f5c80ff003c78b800b00fe01ac05e94b11e8902f611881fa80d73c5c118806a80ff002c78b804b1c2a01fc17f8f4480d73dbc79e84c1027e1fdc806904a801f01ac00580bd27ee06a4007803f0ab6021c41d8d31083e012c226844f02ca4c5c13182e50c4e11dc49140bd817a4244a0981eb081e4fdc0d48443044608c43e242238a160a5415b87bd04450ade64d8c990bb20d3a111c34f0ffa011491e86f522625054788407f82762002035c00b00d60d8403f93ab06123c4c1118d2680ff002c0358361007e06a403f832502320ada192c32506710d8614a87bc84c7098c66f407f80961cbc69287fb1a7901ae01f800b010e01fc22f84c704620d8403581190352006c4c493ab0dde1bb4184873d1f8a3c4c32983830cc6110c277835480d701fc1b0845f010e01aa1b0c00b06c20eda035c1a9007e02743fe801b13123f9c201806b03d90b169d583091e2501fe03f8119001608c41ef82c5010606a437387fd1f2e011491e8f5087bf046402582b78b7e002c11882b701061b9c709879d1eb50ade0058231010648d43738e010f3a0aca03fc00b046201fc15b824d8b7e3d4a03fc04b00fe16fc4d187470bc102ee14a83830cc604a44d789bb049a26d2007c12708be002ca6b800f04be02ec041426f84de1f121dbd44f0b823cda1b0c4c712b23854a2785c11c31) (q (ReplayFast.packedGroup 6 0x3d52094c5bf00c21714777400b8016013c00285bf291e34dc030c04f0a7602340d7802d008e1714030898d004e1bac3768f531c2640f47e283351e2901860168deb1dd204a4a3a86eb0dda40f47e28060835f013c046800b000a523c2e2853b1a1206bc69881bb84be1eec32d84c501061bbc37687891f8a45ec8cc41af800a523c2e08d3a835b239c476843b086a110447188e51866227a0b9c65b098a05ae574901714b504ee2f18c40817b048c32d8636814b198c133896920b61bb41ea8fc5075d023600590a3009f02347ae85bf014a023400580050b8a02f4a698f631dde3d54108804f0c2102f67b1802d07d23bbc70a8211274902962df808d0b8a0fbc00580051dde029469b408d8b7e17140468eeb017a009c7ad40bd811a34cc00583ef0b8a02347758005014b0eac09d408d80160014043816b011a263401386e71f2e4fac9878c89190a02f49fb8f53088612e440a8f14811b002c2e2816b07de001404680a5027634d2052c005075634d2046c00b0b8a05ac1f7825f000a029425c886b011a04ec68b408d8972097c4358d1704be1704383808c814b002c2e2816b014a00141f7813b0b8233ec69d93a709ee082c31792030ddd04ee01e83c9027652241b580eb212a01ec02a823307ca0c3475185f4814b05ac005825f0b8202940b98d31011b010ca0983c903ea23dc4a2894303ae02320b9c04307de001404384dd027620ec59283c482d71714005816b097211144e8416b9dda001477484dd0b823bcca6081438c5e12fc4af40bd87de137405e413b879242b205ed2b5015215cc3cc400b817a3ccc05e813b000a135c2e085bf00163cb47988f37098a050a005c00502761704005413b8b7e02f479985c5017a04ec7988edd004e348a09dc0bd02d63cb40b98f430b823d24262865b027505ce2e08f370cb612e4798813b8c5e4ecc1fe813a82d700141f784dd215a170409a80eb007209a422c81691e863d2431793bd12ad05a679887a71e6d059632d813a8287196c317813b92c21d144af40bd800a02f409d814302d205ac0b2875321e105ae646890682d302f409d81430bee097c183869f0499050e09d8087017a0d147778087068a00140b9813f8026241a09dc0bd02d604ec0a18169158204fa0b4c1431eba05a437a9131158241ca0b4d32327d604e483e8e148287050c00284dd0b7e05a209dc031000a1b5c12f9353205a0c1c373840f1f2e04ec75a8eb32646137495a8dde827700c49a986eb207a1dec101825f205a442c3738f9701c2484c279840f060e001409d8f51007e4c8c8bc8e0e827716fc09d416b810e0d140b58eee82e705743a991831dd105ae0ae87531f9616fc7764169800a00fc09a81650ea6436c2078487089a08c488580e10182030c04d94cc82cb1bc411890728277001426e803f265204d454d83d1027603020aec6f10a5d04ee04d93188253198c76c40bd825202f42df8087068a20fc77740bd8b7e0e9c09d916b006a09543a986f126a600140cc80bd295d04ee8b58005033200d42e0800b04aa1d4c37893531dda001401a916b07de42b412a87530de24d4c26e916b04aa0664779862f0ea61bc401a8e931dd6099425f808515ca046407e8fd7279904a60948d37025204ea0a8c65b098a11aa09dc13b04be1d1c2df8d34827700140cc8d08825304ec0948ff91dde050e118813f860e3d5209dc129000a3fe407585a70f7a40b420994ae8253001401d81a9010e03ac2bb84dd026a012c8a8819b0a261d7c411400b82a2112c23f40058016000473985bd000903ee9c08ad0800b0014005800e800b002c738800b000a003471c800b000a009c7fc8e46804f00b44c68211101900160058cef0b7a002c002800f8b7e39ba002c13b004e03eca0984f30b8a002c002800f1c7239c4560803326a61bbc3c485c10251001673d8e491c76188410592c124aa1bbc2b387890e421c4c36c858b075a001410685450c5e0b3a09dc0fb00161454737802701f607aca0986190a16002c1e480130b8251f40f6894507e618bc5ea400f8b8a003a094ce71234e39d208ed5031b9d03ee0058e5d0b7a002c0438345001e1bcc013800b1cd502f63de94f91db102ee32d8582816b11fc0ea84ab1282100492b4027804e00040058e72804f1a7c2de80270b8a16fc05a800b017639347408e85131a1b9c7cb804b10f902ee01385c5016a011c005804b1b9e391c108906b0dc21b7c8988f97131a4c8c74140b5801633ba013d091004d02a622883e4804f16f42df83ef0d4a002c0258dcf004e399473086dd1ca1009e2e2804b0016373c0078621066e44ec373802709ea3a044d1879c804f002c738400f9c8e002e013800f0152002c05a8001038a34e205ac0011c3e535c674400b8016235c013800f015200040ef8f5e815302ec054800b127e003c013800105ae504c06981eb081e106c07d80b507da172c08e813b017a125c32b84470e161f143e482571da904765ca8b970cd103ee2e6800a81774244054c027001e02ec00588d7015102ee051800105ae432c7ab40a98016009c00780010176021c0b280a9000202ec25b82a88153172c08e84cb11a102860928df680db02841f24053800234e2013c053001608ac000800f004e03ec05483e91a7201b47ab40a9800202a207dc0530016021c07d91d502e503ee17582e702d6) (ReplayFast.packedGroup 6 0x469892671b4907f60008d45199e01fc25f8cf1203a34f20afc01f1ff9029e698822b043208ec126803b1fee06a42d9908f050a01441f886450a9e029c0af828720f647440fe912c82bf00ec7fb81a90b66423c142805107e219142a784650436057a053c03b00a206a4014908f04e6020c9bc86ef04061e24039926909e6029a11dc23b048201441f8908f079a1914139828504ea2fdc5f98263006a02043778721053e0a84101807b1f2a38ec2e783891d8909d602883f104ba423c3228565223209cc1e68c5d18b23f4c9d382030dde01ec3908f950542397c1c485cf1e8109761e6803d2826154c03b4241800215946bf93a70dde1e249348b8d09e6504c6ce423b848200046d8823b1d6e44fc79d424180020904139908f1b49090600082411b4a014414a908f050a097479642418aca3f243c58723053e082c759422b9a620864120822b1ea9097601e83c91f4508ae2b8824d04560934028825d07e2423c3228273050a09fc13a8ca1193e3f4c1018d1e84ff3a8482586ef0e420a841c285cb1d8909d6847827304160a7c38f9131209509be105882884bb0974126426397ee3e6c755425d98f63e6c796424d80023692120c0010482171c6d942419a62171c6518ca5079a43ca11dcca11f3508b611d802884471bfc07f4219843208c411182950fd215c4115d01b07e23fdc8d983e48447000412d8d948433096c68c41f983f20f92106c03f0a9907fe9028fe1076907ee3e6928683f30b2c0fa84aa810f15f414a816f08be19dc1d1866f2256021a06ec5f108aa07d406e84aa83eb115432783e483db020c7c992f08177010405d94e883d31114a0b41df8aca099c7d741d790623c4a0e2d2810151070e30289c8835f00046df4173898204f496486e70dda1d64386849b24ba40a2037c03304ca13dc037808482d3131c83b414184b6488a094c6212059044e071944a81d307a485d918281bf06943fe402f841200bc81e8711038502f628d803f111a015c1a340bb88360f0205bca2f1466289c307869d1421028e30d80c4810f441c78d407da2060f5405d40699aa6343ca278d3e80a74b8c19b404f8cb613242c4404d8246528a023c0b70afe372a013c1271b9500361c186630e39002e1d49186800b097445e40018002002c00680270a4201a4023802d00a60134a2e80630dc244c400293a70c2204ac75340058002002c0138005009e429c7ab404f80d2011c000800b001a009c290802d00a60134a2e80630dbe3e5c0028f571ebe534c8eb8e16809b013c02640698016000469c800d004e148400283c903d6523c07585cb27ce530411180618d8a24f2013c027009e014c023800b000201348f48eba804f002c0008d390016000479a8027009e014c209806121b61d4c37893a70099018600580011d75009e0278039000a03ac006800b0002009c79f84dd026a0b1c2eb85cb08b209a47a381691309009e00580011eae013c01c800501d6014c00684dd026a0b1c2e586db081e009a029c00d0016021c04f804f8b9a0032013c7e72059003600580011ed2013c00580050002003401383ed09ae173c2e8801300a600b408b806100fa097c4c686e71f2e01041ee84f3253a0f4c818813926ee032c034407d9df63bcc05e8df280c3003402780270b9e0f1c00280610c8e0efa030c005004e135c027801307da0862029c04f001a001401384d70ba2173c1f6807d001600046ab8d13118e045c0dd8d42804f013c00685150016000407480470ba201041ee85110a0a01344c686e71f2e028c09c80270016001400093231c2e32446498876804f47a4764400d80fa0034005800100a63d940058001004e3bc2006c04f00160014000806107da135c2e98117022600b4853800d1eea38ac05e8f84801b0014016800b07da135c2e981170002003406f8e17017a3db206fc04f000a429c03e800b0002021c06f8ec28227002c0028061009e135c2e9807d000235446ab862f214e53046a1817304ce3482030c00b0002044c7af8061088a12e440a800100163c62089c04f07f20012074c07d00a5028e005800127d63d7a03ec005009e504c1e4807d01d6168a03ec07d000a002c027948f138101f6002804f0146004c1e485d3291e07ac9f39413029a01f40759489276203a47f6898505e2044c8a084b081474244027c04f0016028a027c00b00023da40d7800b0002013c79a800b00023da400281350002002c043834509ba071412f902d081e3ca495a805302823d7a027c00b00023cd4002804f0016021c1a284dd22a20b1c36185d4809f00040058f35001600047b4804f025206be005800103ae00140cc804c825300140cc81af089604a20d7c005033206bca15800b010e4c2409a80eb058e00e48a8842128da066c2ea839302da208c17b92fe83af097c1838f56838b021c000800b068a3bc20d7c00100160014a1581af0896513412f8ef0835f0004005800500a60504780825f10a105060058001009a097c13f81411c2d0136005804c80a7002c02941298f7a5132046cd1327fa3542027c00b000a000426e84d709c20ff402780870002002c1a280611ed2104c01a9185001600043a787531f8a1bc49a988951de50186005826e809f3cfc79994c71e9d002e2de85bf00c23d8c094808d001600b4023804f0b7e018429d821120d61b848988e1528ea)))) (q (q (ReplayFast.packedGroup 6 0xfc400c809308de1eec2d38b470bf511be12b80191a461f7469a43ab87e2052404b823d0fa109be00c8d230116094c2898d4b1aae35441f88d21240e169c05488930032348c12987dd04da340a001cd090b8e16f42c8846704de33bc1d585131a960fc426183e508de0ff4001845109c50eae68485c70b7a119c13783ab093a351c33f8207074624e224ec4671a12171c2de826f19de0eac12984a30b4e13249d586ef0e422df4105849d0cfe081c2f844a388ce34242e3859104de33bc1d5825301061bbc37687210e1a2df410580a919be2e9424ec26d19fd0eae67783f107f60d54261846e84df354c13782530032348c3ee83aa828b0514042426f99de3c6c13783aa88cf16440458cef0b921274159866508ce006a24ec3ed0a8e022c67785910b92000c1fe85bd0b4e1324045846f874624ba233c16f07450f768168d22875709b468240378992049c01b846e841f149c7df41bb87e20f920aac20f04223a4a09fc5cd022e115c09f83ed067e119c21c849d282504fe0458f25060e18842004053a372014a08bc1170b9a086208bc08b04220ce4052d39b2561022e0458155067e04fc0aa80a509ae0fb42e585bd022e000486540a58116029409f845f02aa06ec27783ab1fd212842b381230f7a0afa0ddcfe902aa06ec1f981550116128c2ff813e83770554045833f0376097c09f8329824646da0ddc155011613ec09f8123082640a427d408b83760ca40aa85c70872119c49f808a865316f40ddc0a502aa08641ee813f065214eca478155095606ec278c5c1056512ae19485bf02aa0cf41ee832902aa17042f0432986520f760aa850486530ca40aa84ac8653159409f815520c20f4a052c155014a0ca4a478456865317340aa8345067d02962e684d707da04fc0aa802d0ba6171408b800109e20ca425583dd098a0292278c5d70a09136601a802d1a45114e12f916520c504fe09f8452895f0acc820842488a70554126437b9282217a0aad01d0026055426c83f50e764f4c278868306f6114c25744f189b205549bb931f07ea21d224dd0d9079d0ffe25c92d6870319641c043d981c61e7a192c6f1131909461f8921b104102ee2d186a30d3a28ca001c57d0b8e172c0018d2323de08d405d92e107fe12c4192840b07da082c1a388e681770f640018d231a6e47bc11a85cb017612c4192840b056618bc105838911da3f7446f40bb9a6e000c69185cb19be126c2d58d090b96004c1288389168a02ea128c3fb096e47bc0098251161602ea24dc16f20aa138a1ecc0031a46337c28a85c70b9e340468885211aaa0fc49708389096e094608d803304ae17bc042400399be09442e5800325c21482128c16f0d7d000e25b84db0b96170426a85a71a92111c20980028033006412885cb203a34ca128c01906aa0fb435c85cd0936171c19284b1084a096c128840b2302082c37787210b960f6415940198b7a00642e385cb0b4e345c2e68d3b0972197c36387690eba13c46898d51070a1ab2278c67f275a342200cc45707e2123c2e585bd040e00645a28b41082f12fc2fb401988ae0fc42de85c70a6a004c26e84170ada0f8c227844d24ee436400c84f123ba4c222b6c3f10b1e121220bc41d082e15b463e85488bf70fc485645f78cfe17c22fac25f226240e404292f102324ab22f9d1f126a905860b086d086cb1a240b083648be3258c1fe89488bdf1bbc37687210e1a0a84951817e8bdb33c4a678d448bc3097c88b832f070a0f4a2ebc02d0b870d9c1e945b587ce3bc20e1c67f038516b61bd82cc8b570fd431845a9a57a1a3c1b2c37b012d076e0ed83651021169e0538d428b47284c34a8a108b2b1e947e543478982132c1a345898eb21eca2c1c1f301f515fe98a912707fa2ba42bbc61503e515ce3b386ba802300449304003823e465400192d48573525415c456d8c3217b2000c0010fbd159e00086c88ac30004490454f80022bea2a6c00125e515060008b688a7b00045b2453780022d9a295c00116d514860008cd48a27000466b450f800236ca282c0011b5513ee0008da289df00046c644ed800235d225ac0011b1112c60008cc8895b00046d644ab80023662251c0011ab912860008d588937000466244978002357a240c0011ac511fe0008d8a88d700045b1446780022d5a22bc001199911560008b58887300045ad44298002333a212c001199510860008d7a8817000466344018002359a1fcc0011ad50fce0008d6487df00046d843eb800236d21f4c0011b750f7e0008d8e87bb00046e443d5800235da1e9c0011b250ede0008d90875b00046b743ab800236121c9c0011b4d0d860008d7086af00046db4355800233421a8c0011b3d0d3e0008db8868f00046de433f8002366a19ec0011b510ce60008d6c865f00046d7432980023712193c0011b810c960008cd2861300046e142ff80023682175c0011ae50b9e0008d8285af00046be42d3800235fa162c0011b8d0ace0008cd8855300045b7428780022d52140c00116d909fe10582a282e70f9c0b9401785a6005a13ac2751302295421f8a4c84eb09d44bf8439149d09d6219843113050816313820505f1098e4958935086224b2035c13300d622e2120c125229105a695886ed0e1a05a211dc443251508ae00e8015017d086e00f917483db097c0f642198002361a053c0a71dd2) (ReplayFast.packedGroup 6 0x1d240428581077102d62078037000634440468d130aca0034686841f1a460ea425883f118222c3c86d874927da337c34580a8811b043c20f80f919de02d4207808d0dfa34c2046ccef016a02340068d3d098e1f144398d1a821f02d420783dc81f317042df845707ee02d420780f91a46526c57f94790f5a0afc08c8493029206f207cc45701f2107c5a18b45001a0a441fb82cd051e108c20d90b307ca0a341b88575228103e608780f91a69043e262841f03f903e6317800d08ae4fe41fb80b5081e000c20f80f925c2043c6a48d3d0cb6088a087c0031a6234dc9fa849881f318bc00183fd07762b9469b8d3109ee196c2bf8cfa816b00dc0018253016a1484688908304ae340205ac253006e097c132942f0961023600680031a921bf46a0406986ea043c0b3400d806e07043de81c1001a01a41e38d23010e23043778789011a173c2df84af0a2502360068069078e348c816840f03821364046866524ae158c32c9062811b022c677800d00d20f1c6918f250b7e169a043c0371a1101fe09391b680d300342e781c1011633bc01b806909620acc9aa944f085101a600685bf006e34ec0348d13001a070401b807f01024b0426c851519e901fe0e080370dde1e2429f4069801a022c67785bf002607041f6944f0b4e133c225866503f207a42b180690dde1e242c38659204e495a034c003010604642dc400d816a0234006808b19de00dc2e0807f00d2021c6858d45071218bc07c85ed1fba1efa07cd3bf25c1021e0458cef001a17040e08087011633bc046800d0b8201a407c8d2300fe07041f6803700063bcc32d862f298205ac111c04107fa160c21183c081f31d1c0e040698382022c677803700d102d6046800d0382022c6778037096210a4a2784f0811b00342e0844b099e0fb400180b4801b00dc684808b19de070411185a727561bbc3c4800d17ba345a006c08b19de169c9d586ef0e7a1e2407c81c1006e35440468d211a46003441483830cc60d649b98d0304060b2427990c08447070411192571e52196408c81ed0106144c37786650f12438a111c40f205a069a0f4c2e305de0bcc2dd86408383000c69b4037800600dc69b40f787e23e9c00f827d012e2f4c0dd4037806e34e4a5f8456806f00dc699845707e2462407b80a70972174469a83e70272174c69d865b0cfe18bc0f485890d4d03de22b827d0b8a34e401b8d330ba634ec2e88d35038233bc261867f006e115c2e985d10b8a0fc47c780150c5e022469187f301ee24320e0c4571f1e00540e085c50ba600dc22b83f1040e13742e881991a461fcc6998d3b0cfe12fc575862f1a6907062e28d38834f107c69141018e0203de1fe9054806f115c01b80891a4500de0458cef07da09f404b815b0ad2337c09c8fa7002a17442e280030032169c2238037096e0ff424f83c1078642e4207919d175226943b08321044500de2e2808b19de0fb42e984ff0032169c13e809702b615a47d380150ba2000c97080371a76196c26489d50ce2405430a849a806f09f404b815b011604da00cc5d329d5000e00184572396000c7f88d090b7a070401b801919de172c07b82e5168a2d0459881a7071219fc49c40f7800609b45df8457017a348c00c8571037616f401b81011ec208ec07b85090a32176489e89312196169a11dc019099633ba080c00304da2efc22b80bd1a46006467783f10b7a040407b84bd04750406001826d177e115c05e8d2320360c8400c8cef0ae206ec2de85090a3244f42ec85a719be24c4971902b020103de001826d0ae2115c1f885bd01ee08ee28085a68383000c01b85db2035057e2b781ba800708ec00c8cef08160fc40af8d0919ee04941c1825b0b96000ca414037803233bc11d83ed05b2102c2de85710aaa06ec2d3844302be342467b80370b96341201bc65f04b600da07bc01919de06ec2cd8443070100662de801901ee172c15940f78032144c212808b06aa08ec20586910cfe09b47f8901b03820dcc2e68d090526096c1c2887b149100662de849d04c2022c15e845f0b960064691849304de3534671841301ed09be01a83fe84c30fc40a4824b025e4f7404e9471012e06f400a805706e62c942d8423b8b8e08ea001ccef1a12187c001423b9a2e115c1f8823b02bf057c7d3423b84de00cc11d8d23003233bc13081251a1202143778721070609fc6a385cb08dd09be11d8d23003233bc13081251a120e0c2b885cb0aaa17241d18467026e26ba120cb471f4d08ee120823b0b9a0abc6844241854606c414a85bd046a09bc120446f8b7a354424783f1040e0e8c6a980030cfe292211dccef04c204942de83f10fba351c2b8855507ca08ec2d342a38b9a3422120c29519de0e0c12086ef0e7a1c840928261246613cc2b882a3265a19642cd85cb00050abe0d88295046a16f40458d3304df09bc23782af0ea6169c37894b488df172c0d88295046a16f413791a1055e354c41785a6875704ac68b42af8b96022c1f8820704ae06c400c8d2309ba0eac6a58d57055e12fc4f743ab84ae00d41d483ab041613e48d089f113ee150c3a6858d0b3e16849f783e48757022c6a38d530cfe12fc52f426f8b96342412b80191a46022c2de85c707561644237826f0272128c24ec49d0b4d128e01a87bb010a1f743738d471aa61d641f381e8893b171c00c949a88df)) (q (ReplayFast.packedGroup 6 0x117c1e481eb029a174c9f3836b291253042f4871a801b141419c800d00c6504c00085c509e607ac2078127095a07ec2e9832e80c70004024c5c5021d003600081b3067e0224000c00d067e070400685050092000400187bd070d000619f83390f7a05ac16b841301d600e422f84fd251a528c3a88119025600043c48c4728323a8c8d3814b028e2bfc64e81a309c23c6a024c1c1001a14143de8049060e0fe2024c00d0a0a1ef422f80490fae0c8c19e8001109e0cfa024c1c1001a14143de800309b20124209814509be0eda024c049025640b41db4049810a1bac376874d1f8a460c8cd8144801b14140e081fd00060ce410c825f131a1bbc37687891f8a012400685cf0679003619e832f010e0032024c98d0dda3f14375903d04be00b488b8211226a3f44182806306ba1784045869107260a1c22a8445097201241d7838c83fb070422f81eb2826103c27981fd0cb6131410684010c42469c3c38fc50a9e11ca106c1eb081e504c1e4808b01d601ec10c820309e6097c8d384990f0a1d6c2a9916706ad07f6197941309e607ac1e480410382117c0fe84010c4217041ea854f08d907f604580eb0b9e138403d91a527ce24744c241c184320704001810f2562038c375903d226a07be2df833c83833c9419f81eb282607f478b84f30836103c263812704be4eac3e286ef08861e249fb81ef03820a0415484e883fb13cc20d840f098e049c12d86790dfa1f1429b852b069e110c27441f7a7fa12d20f7c25f24d107b601982b883d3287c108821883bf0e4c260827883bb49348e141c181064d0437784450f120d3c93483e882d705ac19c817389ba022c02a82ed05e604d407590df033607bc3fe816c82d705ac0e083b100aa1ff40ef81ef0826437ca5d817282d707041d880550ffa07a40f790df05d63e940b541c1838207a401a8413000207741c9808b067107a617682e905ea0bcc1f783cd0f9d07060e0800103bf00e402a82ed05d20bd417983ad01d6474c43384b5241a0b4a0e0c05505da0ba417a82f32466432c27c83ad05a603ac43341a7804e432a0b9c40102520fe20b5c4010de60fe20a2c3f901160d4208bc10f049a045c46b8504822f045c256808b0672431c1e984f304ce04942364117822e12b436583ed099e112c0018539011605ac0a2808907f210840b986eb207a433c101857d041905ce8398267076d05ae01693fd042217d41fc86e1219d051629c87bd0a99045e08b808b021e000c0a2816b096a0eb41f785c70b9e145428783eb05a60e2412c8209222a41ca0b5c11727d20cf20a2c5d10679045e08b82950ba2158208bc10f095a000c0a283ef08fe0bfc267844b0062045c0a8c56508a5051610c8003095a171c282802d0aca097c8318659028a133c225944d067d0516087824c822f235c0d7410f895a000c01685c301c903e63a1838a81d3103c00640e581ca172c28240e5865e000c07283d309761114016872681cb14142e380030726045c19e40b58caa402a046c0e91e2d021e20781508007000c22b406b8c8a07dc7c74037813a024c04b93dd002a015c161837327221ca2015c573281100361e393e2800f11141ff40038056021c0018d230382345c698808d001a430c27981df0f020d9c0038d32800700ac0438d3100d600d40018037010a049c3dd812b02d633ba01bc3a9001a00dc37786e70f1249846868bdd1e25000e01a806b005634c400680031a923c5c0958144810f52fc69c406f851a41a41f8828f012e05247c5832b0b7e15d2015d4bf00d600ac69c406b806e000c11887bd1a2100ae0158d23297e01ac26c81c102620ea4006856500de173c0438f131ec2224c20c40878aca137404683e7016901be0dc8565075200346a38ce501f24fb409086e712d101ae01b8cef00d6136c1d184db006e19bc869406ba97e00ac046800d006e000c03781bb090e121408c865900d6352468681ed1a9501ae046848700d6525c66f406b8232158c6778d230752000c224806b09b208c404286e70dda4fb4386808680df33bca5f802b0886114466f810f00d633bca5f802b1a46000c26c811b04620214376870d00de021e78e8d2080df33bc08d817280d7348c1d480370006344476c8d1309b2046c2b283e7240225a2015c0031a6e00ac230806b19de337c68b8087297e4bac376870d0dde1e2408d8f1d00dd01ae04690c300560fc400184dd026a3fac98480130c06451430986c10d8603b4072819f06562c9422692ff2222402a015c3f10262114485c806b08c200ac1f88451011a003401b8b0f1822430c04e907d1732083c935840c805704c467783f10152158c228808d001a069c3c586f126a6020c0158119024a2dfc86c826909162c5c8f9820e834f16142c384f30cb20efc1fe849480d733bc01b80031a223c5c12d8383024a01aa037c08d001a352c93484f3262a0efc67f83c700de351a05ac1352571023604681a7016a000c69b825f280503e669091471a39001e0039260811b02342d383ab01f105ae58b837081f3000c69b80b504be02342d3840f01f202143768fc52336043e0068d3281f303e404685a7001a001c6998565081e0f9c93a40f9811a34e205ac08d081e003401b80031a1a3444689856507ce02d42d380370f5600dc0068d0d24ea001c0ee400b888a0f9c2b283a9006a002c93083d70de2) (q (ReplayFast.packedGroup 6 0x41f880cd08fa3e3a0acc2e3249d055e347864f0e31054601682b88287107416d413fa9b205f2095c89d115a05dc452410b81123cb2082c0891e0d040625c8445025503d60a88e82819b174c2e280f50ba2050c066868d027e040408282e50bba179c313867102ae138c08584bf07421e6a085c4e3195a39b40858c9a82af00041f88149012e0aac313819c820b00041f881470222004c0a182f9019a040407a85d10d1a04fc933827d1f4e025c00e8015003e052497484e30cee0a5c0ac8157020a0924158879b0472057626584bf1ced056600083f11f4e007c13e8f8d11aa1a4a0abc00100260fc41e790b910f1042e31784cb02ca3d72080c00101ea03341f8882102861a3493380030202000464b83711ce904067b0816f09c63d641c88127027205a207ac0f5000204c473a8001019a3d841f880a90ac604c42e88147027e499c00180e30982325c7b58f6724aa09e475e84b3021641f207ac101000204c40a180cd0d1a04fc07a8f691eba4ce42fb40f58002055c1f880a90ac604c409f9267000600b4044841701ea11a4786415780020fc40548563026203340009267000600b40448e6108d23c4a0a8c0891cc1053607189951ed1052e0448f36828f000402b815701250516000845b02bd050e00083f10506056404b413f88120002095c02d0fd5045e474916b20223b02081c00104fa0ad207ace6701123a22072c3fd01ca4e04217894e81cb10c421a894c81b710bc4bd40d38dd25202066c00107ea49b2064c1bf000102c600083f511ae01549aa80010ba20ec4120405580aa022c31087bd1c9d015602a808b1ce2000408180030062133c225944d0cb219942b1906280ab00041d880b10cca0fd402a823f012902c600084cf168e4b8202ac001076219942bc80b107ea112c2679071019206a401f809f03c6079c028805900ae0152064c0010cca158c0458013043a046474783b1104a032472087dd1d0903262c294230f15027e0d4803f15fa027a058c95d1fca495a04fc5030439021e348808b271e20945608a3d14b213343b987af21da299435a84a90dc9018e000873b099e0fd422585cf03f20dec2154055894a2942006d4bf0003003400085c70679003600685bd0001003625680010afa003402a8063049a039409f81eb01a6103c16b833903da0e4a031c055001a00041268339067e049c09f8413006a4a241c9405580c6021c045800d0b3a14e4000857d049a086407285cb079207aca0980eb01a65304197909500f64f9c16b898500aa489c12b83fb0162165c103876c810f17340004063811600341268393067e111425c803525ae04ac1e9400d80021734006813509ba022c29c800100c6010449f91d50cda424420f82690c6a08d40f4800280c71674000821900c60cfa006c59d000200340019091067e173410c8063a41a027c16b400d8b3a017408b833907261304071805d04f24cbc269907d092e538409e833f05164152000c00d0002424482a800300c6045c04380c901c6077c1c9932f09a6130483e828b027a125a064c339010f003428280130002018c25693e909ba10e419e83c50d960b5a031c50500c6171410c4063801a000486384f321224fa4001825f131a1bbc3758789207a0cf4868858b0672196426e88688097097c066400d867e021c19f829500020034031804b09ba04d416380eb02e6454423580db01ea489c9e8822b21bd012e00680010192050c02585c10b7e0bac1ab830909ce12020a1c0c900c600340008231006a0ea40a184db0b9e06bc1758357064e23042b283e70dce418c92687310cb2120422190fa82870a542ea83cd0d7e0ce2064c06300020324081c4cf07da0c0a064c00d00021a7c267844b006a06bc0a8832680c700340008063001a07ba031c003046241cc37787890dce40b42088415081e484c1d48117095a018c08184dd026a03240a193090cb24bc429e8541069e510c1f9414389ba4ad4207810f846240b2081c03507520d8427683370c420f9c2b286e7205a418c081840f0cb202065cc8dce80c7045c001833d01c605bc03181330d6619ec13c85cf068d018e1c980e30982538424b400180020932006c001067e0034287834503ed003619f800d0a72018c0b583450102021c06d86590a0a00d412f88c481eb13748a8813501d6066c1b78845011600e4231904702da179438a809b039603d206dc4dd22a204d4075819b06de21140458039261250aca36904702da0f6c2f282f70136036c1b4943d244d021e1a2821881030d1427693fd0801018e19f800d00060d14031840109da3f2c192875280c7000c1a285390116137409a8081069e021c03182c4810f04d41a284ef01920b9c01f852b0a6e13740458231209640b4375840f207a4c242439497226a19ac89e8f1707e610f421981ab0242156c4e7408180063f2c0ae875280c711640a1400d8002003419f8345096a13bc2b584a100961ef40dc83de8093000c26c80e307c1003600693fd067d00360068003007213ec906803505ce08c4040902d0dd6103c3a6825509e6012410180810dda1c34377873d0002143c78b90bd024a0e0c164835306b20c8432c8b7724ae0fcc78e834e809320a478b400da1a21b84898800d02823c5a006d0d10dc244c44c6400180020124000800d0a0a066419f800d01d60004a3080390116) (ReplayFast.packedGroup 6 0x57e00c8ef0824300647788001003200b402b84f30aca057c0988ed90f7a16143c586f1010a04846f5415f803209ea0a6c0191dd5052e00c8ee88287022c2e0810b22de0002086c4331441040e8888000817b00641d1861f003502ee000822b017e496404940b780323bb202bc10300ad02ce00c8c1480af006402b8c150032000497083c72826015c40f8627001a14d400180b304221c12059c00125c20f1c644805780024b841e3800d07e2004ca09810d0b96050c02b80bd000200642e58535000608d4a2e80b71ece239c478870507a23f7481d86350e8a237446f82fb0bfa23bc05983430e4902de00c80010006517411a85cb0a6a02dc47388f10e0a1a7434a8fdd0e8a284205bd45d0b963adc0a688e7035a16647ee80ba80af000400c92e1078e015c05b8eec8287000410380dd06c902de00c800107e204342e58ef325c20f1c0069413046a052c0a1859902be03741b2862f2186108ca6080b712e6076a0afc0010032504c00683f125c20f1c2e5814b046a3bcc10380191de23bac25f89c2829700640aa80028287000400c92e1078e504c11a810d0b96003429a85710b361d14382410d8002006497083c72826015c086814302963bbc00c82351d72053612b88d882970064000941325c20f1c02b810d028608d40a5825f11b1052e000801925c20f1c77680010032504c97083c700ae04340a18235029613dc13289f08297006474941438032000c0aa8019036e000a086c01900ae09c2082c001204e1cec9f340b5887a10dc50d409180323a3a035c00107e201aa02bc00101224c54021800d25c20f1c1f88535002642f40d48c7d05a2000405780b50052015c888409180020fc4048810d003e003497083c7262a14d40098c7d016b106c21180b522f9024600c800128264b841e3832d094a0474528810d258e00740069315046e14d40098091047e31f44ce81bb020a11ec2118736820b000400c941325c20f1c08e84a5065a0412086c0190002504c97083c7023a08dc189832d094a294498a8043001a0fc429a801301263e3c0d48c7d03ce00a411f80ad03761edc08685f901ba45f208ec00100b207c47c7411180323d8c12f8eec81b725e406d897c821700041be85ad012d041600c82350efe294497a410387fa47da07dc00120023e3a07bd0ff000102e60008019200600f402893df282607ac17a80751f46073405c40f58032188472240cd926e42f200cc00108120062051c4cb2925016e23b8185131d00660a680190146016c000801307e204440b2819918aa03b48e8405b8002006400983f1022205940a6808b001a06640518c5523a2499c001802d019a03d40d390250c3a02142e986ed00b63f1407b810b0d8e052a07bc1d70209016e0009267000600b40b6805b1e7103d6051814d0032066406680f5044a040a07ac5d301ee0b4407a40f780020fc40b28013022231548e840f5807e0e5411087c7063d028e00083f100320594009808b104203d408887b5000201041f88fa701ee15ec2bc801d07c6028a07ac0010032174c2e894c1008203d4006808b07e2081c0a69267000600b406682e50bba179c2f581f308ba06ec2b1827d1f4e025c00e801f01f6453c195824904a60ac408e920b0232416ca5c8c7a823b022c0668185192e1e6c1cd84bf0a6103ee0008741003103d6000801909ba3fac1f180f681130ff456940198002047407a808900260fc4066926704fa3e9c07b8097002a015c00c882102b253940b3815f02c60bc42e9920f01f6050c32483c081f703342718e751cda04dc6e881c28033022407a814d0ba6006407d8e74814745f4a4880a3218503ee2e88e6f00021744a6080f70af215ec009862f177639ac8be865b098a430c80a80fa823b03d40068e7281eb00041f8827d012e03dc2bd8fa7008a007c9338003005a033487a86e1226241cc129832b049102262e9814d01ea0224796814b0002499c001811d2562397208ec0cd0dda3f1408e929b1c010476066811c81eb053404480cd1c0200041f8927d0002053493381610be600049338003005a3d848e780f482c305840b984c10b8a399a0b9c00124ce000c0168e5d0236038c8da41618aca39740009267000600b40b9414d82c205340458f5c829b00040b0819b029a499c001802d02fa1bac81e8e7102363ccc7ae817702d243d409c871682fb00040cd9267000600b49d18e7082ef05847aa80191eb905860068f690002123c1f881611ce205942e982cd082e3daa0b0c00124ce053479985d10336000c08d84c1027a43340b487091eaa431c82a841f0eb2174c7ea80e52891053600083f1022205f40bb829504d6053439d816105f217ac31481d519490536647800104fa00041f8829504d605f408880cd24ce025c82994e502be174c7ae8001001a499c0018e71029a3daa0d3c4dd026a4b620bec1a702ee0ec47aa80010ba20fc40be41a7800217441f881770762499c066827d012e0f3c0ac93551ea905f612085fa82ef03340d38001033605f41c783950246022c14a826b07e205dc0888caf23a1066e0668e1482fb0004091844701160a541359267000600b41f88165022205dc657918308264b5c96d87b50e920afc25b86ff03423c5c09c833b22fd05de0009267000600b40034173823607720b6c0891e8d05ae8c5800082cb00041f8888a82bf))))) (q (q (q (ReplayFast.packedGroup 6 0x158c3c4870d011e060a02ac055006e010c01e8003009e08447a94055806e010c01e8003009e084401784e507063c52027c04f083e106c02b83bb081e004c0218037005e00f400180b70166052c0aa83310112146c305812c809f010c017803d000600b401b805709e602dc0ea81d70426055428d81cb009e052c02a8127098e13940b486790dde1bac376835f0f1240f47e2807d01f243d2027c05709e600f4001802f008600dc05b81550a36072c027814d29d63ca413085c1023211b40af404f81c600b4260804f029608ec1f0813d027241f40ed404f8982049c33c823a808700bc01e8003005a200c021804f02950156001802d255e09ec0e6404380aa013c017803d0006015c86786e12262010c28d80788087107c01b803d00ae056c05a804309b63f54404823880f3000c13d81ca80ab00dc05b804f809e00bc01e8003083e0154a758f2909a20464052405580aa013c017803d000600b40b78057017201e407080650dc244c40a0935301e62a8c78b841f0a0e145c067407980aa013c20f804100ae02e43d190f900f2141c28b80a1019f44f48f9854881430104017816f00ae02e417b82e50a5a031400e826880f300dc01e807902b600bc001823102e6038c4bb407980aa013c20f8041005e00f400180570a3606a403c87a3014a046c05040a5846200b49cd808480f3015c285851d083e0104017816f007a02e406782e505ba44f43be83e480ab013c20f804100ae02d402a855b01aa074499f4055809e02d4052805501b2107c020803d00063ca408c82310c4601e205ac057017202941f284eb00aa107c01b87d324ca495c21340a58896101a02ac41f00ae02e4303925704fd013e02b804f0a3600bc01e8003005a13cc02a8eb304ae038c7c881411e210156017803d014a000a027c04f005e00f4001802d219e1b8489892af1ea9013e01e8003131a1bac81e90cf005d00de01e800300ae13cc02780b5005e038c3cf802d255e1bb43868127266e14542e78ebc8033006402a4001806e0002146c37100010a2e2d4800082ab00640aa428986ca00020ddc1bb00010a1e2fd80008437086c000425184a20002037c001003201ba142c66500010a0e2b68000850300642da427f9042000213ed487000104b600c812c84f70064297427180321f6a137c019244d008600c802084d7006431942698bf20002130c0190f79097600c866e840300641004025803200920cbc019032d096600c82a484ab0064a3d424d80322422125c0190739092648880008483092c00041c7838e000211dc0191db108e600c8ef2846f52dc00041318262000211ac299000108ce00c949e81a3034400042258c8a0002111c3bd000105c60b880008443496c00041bd837a000210cd0f30001085e82b8000841f4b3c000420da3a200020fec2bb000107ee5a3800083f30b0400041f7a11e00020f9d2e1000107c600c933c83df006487441ed8dc600020f5d053000107a67fb8000812b025400041e38032175204cc0990001077e00c8ba683bb00646f7405980b200020edc0191bd5075e00c8c0e83ab006460941cd80323be20e5c0191ddd070e00c8e4e8383006477f41bf8032392a0dbc019185506ce00c8c28835f006460d41ad80323bea0d5c0191c91069e142800083370a34000419980320e8a0bec019074905de00c839e82e70064138416d851200020b2c0191db9058e00c823282c3006411b405180a200020adc0190469054e00c8e9682a3006474d4097812e0002049c0930001053e7c780008293056c000414382920002086c14f000103a60a9800081b70fd400040b987e2000205ac515007a013c0018057005e13cc9f483d91d65013e00c804f042d022600c81511dd5013e00c80570a1a3bbc28a805709e600bc04493e90b7e006474d8efb04ca049c027408980ae143428a83c709e6022482a80191df2234c74a40898d2200bc26480e90032015c286802f007a000c01692af0dda3f14093845f10ca11ca021ca1f0c1a148c06d80b5021a2872017c03d005e000a01ec00100a20f2401e807704ba02e2017c00100ae0fc4044802f0116010c1e385150a2214342e785fb28fa042c0f98471102e082475e404380ba015c0b080430a3651740a141618002022c1f8882100ba015c2fd84dd0776004c07281430c4e3f5430686bd28ba1e8424240438002022c1f8882100ba015c0a1821128ba010c28e81610776058c072852302ca25344548437129505960b2842f086622b20b2c955087a22aa072c0e512aa252c21d895682c701740a1821128ba010c1fe81618002022c1f8805725c20f0427085771faa042c40b8f668287000400c808b07e2208402b814311c204742ab877f00c2229a0a1c0010032022c1f8882100ae0eec025811d0aae1dfc324404b91ca238c21784330862239c44f88ed09c23f5a017c08900ae13cc025851b0c4241cc01786ea809739c40258089131a1bac310805709e600be0178e388097145402580891cde263437786d90f12188402b84f3222e08442c585450d42170473a404b80ae13cc044804b1ce50226044812100020fc42df8057051e40140a140898032022472341218032391a044c01900ae0484044850d1ddd022600c80890b963bba044c0190116057c02b8fd51dd6000400c83f10116042c779867f097e3bb431780891219) (ReplayFast.packedGroup 6 0x24ca06fcf610972104c1e58e18809b00ac2e5816f0092012c29c920d01e2104c86580df0232048c0228459048201343178e1881e314e405c808b0b96042c009807b0c5e013431385bd27f240ec7ed8fd505c20b7c0c98ec3082e3afa03dc5cb1eb101360178377128900ae0158f550056004c05c81a5021e01440a08093021a323c07880f90222013403d40f180a20904078832901e6058401d818881e3022c0158c8f017201441128035002601640788123041a058400381c104ae3b1a078c051048203c4079410f8826043a0d2c413006a0ee43a78fc528d6043c015808b00a2090471282a72811043e087804881e302e40748059002601440b0824117220832026c0f1020500ae0de81b10092014412081a50826022c01581dd009a054a015c1bd036201240288241034a104c01582a7294506f605c81b100920144049810d0282004c0b080b302050626028824101720894209801301d601cc08e82bf041a048c5c3411b81720144049810d044a00ec0b08141002600bc02c810326d6189c57f80eb00e6263c13a81d30312030a015c1a500a2090415381a500563adc07c80028223046c08881ea836317fc0d2c1a50092097c03041a58282029c0cd8f56800700e4075800280c305bc024904b0dd640f43778721242613cc816840f002602e40b68203014a012c030805901d2069430488f7041a064c0b941a5811602e42ac827f01c90186024904b0dd640f4377872102da02940b7804b009201bc087841300c2097c0aa8f7280c3412c37787210dd640f40b68203242613cc20781e309c2018405c80e900b2004c644820d03271ed48e3416d853e41ac1398045029d0186a2e80751d6e201c473404b816201242e38033017205b4816840f031a0184a2e80750095018605c80e900b209b4030418d83ca071a0b6c5c7017203a402c825304ae3adc030c5cb06f2004c01780b906ee09fc14381f3128a24f403084b7086209e449d80d1031a064c57f81bd05f103a60b680e9012d010e09a8042833f1314466416980924ff473840b181160124310902d0162104c735416583e200fc0b9405980b2069c0a7405d823a01720b0c03b02c1055e2db815682c303c4090415f80624b5a0adc0ef024304840394155805e0ddc143406b80a203bc035411f8172111c3b2811f0272435c0288092829b06ec01985af03c5052e05c86ae819719ac85b40bf8282032c8de4063a6aa00bc34f83770b8e018a00bc017007e02440b988b6802f030c05f89330c32005c0f88091116d03ee18a868080ef00ec07d80f900ed050605c8051012904f60288039045a0252096c0510072024c04a812580ee0d6c001405d80ba058203ac05d02b5000e03a800280ef01dc001407380e6000a03dc07b000503c6078800281cf039c00140ef81de000a090c227000501c60388002823708bc0014111843e000a07dc229000503e61e6800281d703ac00140398072000a01dc03b000501460288002817b05bc05e40e587fa039202dc47b00b503ce8b5888881bf473402440dda22e012206dc5950091022604e808880af015c10340d58a9603ea067c0db01b903264b28048816f097c02a403d8b2600f203ac05100e901de028807680e7014403940b581b641c2055c08b0292373a052c2110091028e0178c5481430c4c0be409b80320152047c0b9051615ec32881ba8113007404d826880af07d4144404f809e1722024c0490116015c0a64079828620ca02bc0570092015401880b302960a34003812303b5015e02482870262137404580550062017405c83b1075205340ed8057089208e4085827f079e12fc2e385bf0ab2072c0af82810aca19fc571873115d61d2421883b48093017402a83b10112048403c81cb011e076c064907d029a04e4024823a811f0154044812100f2072c08d9335246a1bb405b870d219a05342df8062811301540a58f25024101f685e80ab0edd01e6071805501721abc2e581db0472046c99a86ed0e1a028c11d405780aa00c42e785c10b9602dc0af81cb04c2451a02ac02f02c9013e0a480db041e091c04b404989820122021d453033e068c07480ed0f6a040c02c814e806715c40dd4027805e512c00181f704e6010c1e6802720ca3cc2013c0272896000c0198043079a095c05c904b0dae48343768f630e1a1abc2e58e131ece046c9a8404380a200e40fb827300ee080c7e94033804e512c0018051007214cc0f4813904ae00bc02183cd0b8e08640198c8f05aa31ea021c0272896000c0f4813904ae00bc4b580339e5a131c15b4027a896000c02880390a6602e411281f703d200cc12b81b1005e010c013808b046a07f4120825101d604341e6811d02c60814186804f1e5a3cbc70084b90fb2103c0618189131d013e0458033009e3d4c7098e591eb5013e0d8811d02c60b9413787dd02320ff43db40278086014401c853303ee07a412b802f1cd639745dd92e5079a39bc3ee928301be009a021c051007214cc0fb81e904ae06c405c804f00862eec97283cd1cde1f749418119034a1ff42d9821d04d1013e0178e5d008707f426e82c7023a09bc8a8404185a2088a01ec4eb12b900de0b7825d0332237a017c037005e00f40018057017200b4021804f0422517428e850b0a36038c02a841f008232146448f63022244f49a98f1507ca1bbc3768383024a)) (q (ReplayFast.packedGroup 6 0x5400f9391049e1a2c0dd4061804a00f400280b901a21a0418e830f05be03ec02e817300c6026c01f8c490112018404b9391047e08f41f2847908ea0722012c025007a038c043800504a6004c01780b900ba05cc10e8089007e0304207902d1cb900660408018813702e422880a9048608fc08a801d012900960438253005e02e4002803d00ba009404d86590a4e027c4518a570c2e227c33980a509b6173c2e086bd1cc63a144568e87115e00c421d81fe813f026c44e8087000a027c1a081b51149027e012805d013e16e478d8f13097e09e204fc02f000a00f402e85cf1e2e394406d8e5681372274017803d1162233c04d88a3069a027c26d85cf06ee07ca04fc0b9000a042c45980ad0c7e117c17e8697059d026e46788b1113a02e4002809f01360d24056c1991149027e467802f0172001426d85cf0b8207cc24481fb07a2113c1128093257a092c367409b821647d44598739115d0096002809b010e00bc05c800509b6173c0f9812b03f606d412480930912242c228802502cd021e01e804900ba021c11888a08137066412e88a4810f00f40028049005e017411888b70086021c479809b0b9e066447a83411ca250e4078409b807a0014024805d0462021c47988b7008600bc04d819911ea0d0478b8e510e8e395a04dc005005e02e426d81f311f607ec049844111fe037c244848d121611440ac8986810f00f4024805d0462026c26d85cf11f60f44043409b807a0014024805d0462010c01780b9033216e48fa88f5021623fc481869b1cd210fc0784087888223fa021c0e30079001604d802f010e0174025803d0092022c05c828703763ccc0c683770b9e156412f898d0dde1c8405c805d00963ccc07481bb050e1374009803d0092039423d81ef23663c148338273054200141bf8c730085026e04d83e30ac600bc043805d009600f402484dd050e053c79983770aa200542ae802d04be42f48318659126d026e017803d050e0ddc02e802f00963ccc11f828709ba0f8c2b1803d0092173c016825f20c61964242808b27ce03f447c4087809600bc02e8f33016e00f4024898d0dde1bac390903d02da0824754405b8b7e0dda01ec039007a022c0288087017213740a08093044a49ac0ab809b013e02b406a81a30d9e016c0a640d5807a027c039811d0096014405c82250a660c4c05ac0a3041902b604f803d0116021c02880b9012649ac26e809b131e050423c84830d82053204fc0eb0079026e01e80510172024c26e808701be026c9db81850919026e01e828709ba18f47fa4087807a03e4143403d80a2017408280b90026050402c81f3012603e401e8087013e0a1422580b5044208fc09080ad012223ec04d88a0815b048413780ce813f021c02880b90126043c088409b82f223d2043c051017208940498105010e043c624408780a202e404980590026112c05a80ef044100f602e810500a2085c0f980f903c6050405c82250126004c01780d5015a00f413f809b04d2312406b809f0196209404340cb80761caa04fc051074e076401d8072810f02e4009805d03c600bc06a808701371254054834b0195021e624808715be2b6c219899a810f021c4c8843715ad021e21e842f132d00f602e821703c602e404981f3005e117c247828524ae026c11f8247007a027c04340ad80ba00bc0828051042e07cc07c80d5002602b4345828481ab2f345da81df17a22f2c12f81b8815b00e4082805103e60354017805d0172004c0a0805901e64e3c63e80f9044a024c0568245015231240ac935f00e502b60148363080a02b40e2815881e7014401d81a901e504460888268820b050426780b9020a048a090c03b0241048e02880b9044a024c1348c490223056417b80d70282004c05c8051025a00e411180f904e201ca087c14101720416054824716ed03ce044802880bb00bc2e380f306ee02e49aa827f127a172c0f9805d0ae200cc054847508ee24ec08282e304d2007400a9390820b40ec218894480bb0174079c0b90282069c07984dd0b8e14040758039026a01cc13781a281e7014446b814b0172171c02c8093044a14040ac8c4902c6033e01c8072803303cc0878285089602d40068019019e172c14181050595043e0258e6c81e7133c26d8f61009606fc78981990b49020602583370dde1e2431092050cb21594816840f0dce0ea49f6808081e3012c09440df8d7a1d12057c24902f9028600980b9044a4dac049407184920282025c02f00561374143804b00a203e405c8093021a01c40758039026a2a6c0d1863d00e604741378013044a0c4c1068c890bd2177428f820306fe0504139813101164c6420782170352078c01480af03ce094c06f950110c22e4206fc4f507661d443c48721287e0a740db40718096050401584dd01be172c1438071026a52840d140df8096037601c80eb00e501762e38154809705bc024802b00ba012c90680b90a0200cc05c80a50116172c08585c709ba16f403a88e711e2037c06e8f610922063447240dd814a01d447888e701161a7433f826b01b9037e2e5808b1daa12fc76440618172023c2e082cc80bb01241188060809b017418c911e805700ac02685bd01be029c7ab40df811600ac2e5804d00a2090405c809301be1314017803901d601cc08e8033088600d496b811908061f0c2f385df046e) (q (ReplayFast.packedGroup 6 0x172c2e085cf002a39ec72f8e7d019239e200ace53005e188400a8e651cce2f743c586f120e5007601c80510172024c0a08013005e049407c801b02e60e9c41288fc803700e4028815b0445003672980050036029c0068e7c8037005400bc02f1cb90056310935680030054000801d04a61a4401b8571002e166c2e3801b009201d4a2e8021039d006e002801b003a00dc000801504a615c42cd802f0066171c2928691002e007c05c8051012651f424f8025102500de00a801d012100960578071062a033a00dc015003a024400a801d003e02e434885c7004a006c049402580a2012403a945d006e188200dc001002a094c2b885c70b36013c3488017006602e40a3801d003e00bc03491530c1a066400d40218d223f5200fc005005e00ac12a401d804a008400a8253002602e402c80e9003a189c00f820d0636078200ec691002e000400e819c804b008400a8253000202e43488025002e0674057807110310096010801504a61a449ea8174804300043488017003a0c0200fc6270622083200ec0b90d22092401f801d062605da00ec00501720924348801504a60164009909d061602bc01580b480370674000c0050036005400f80490c4200743488021017a001433b8005023202e480d8033028a46cc8dd846500010086002801b002a007c02486210712007434881990cee02f445c901b021200ca00fc01504a6007400d8659005e02e402880930272008402a80f5003e049c3e4870b2112195c9ff8025170605c462f4025802602e4028809300760504065815b0205007e00280a7003e3cfa010c01504a60084012801f004d009600a801b004201041c4801d00ee00bc3488745004a132c0214025800a18b40128aff04c5010e002801d0042005400d80410712010c20780130076050405c80510126049434880770e8a04e402b813f1ba2051c0b8842d01c9015e070843f00e601c449a4043817201440498139044a00ec00990db0e9e1c340c080e100e6048408e80cb05f1010600286210355008601a80b900a2024c00a801b0cb200843108413098a0f2c49380ab037d008632c84c9024e50a4093941c803b0054129801f003a0104021801b0cb20084024876b004d010e002802f0d2204ec021801b0cb2005402b86211596529202bc00502321a440248201004e07b420984c509c62532020c01d006a0054129801f0036196401984430082001432c825b04ae18845658ea0808301240cf8027800a029c0d64021800a095c31092c915961bb4761870d266e029a00ec015005e095200dc691002a0014015808b04a600bc05c82550a4e402480a92c70482010200cc36d1c0d005e05c8056802b001403080190d2202e4124801b005600bc00a857d003a0014126817700420ab418a828d00ba005a00ec005017209241bf802b00aa04640c382ad012e03741398026802b001434880b904920934015808b005e018c0c3812f0322024c00e8015018a26648a080331e65018e34880b9049209340318065031607ba032c0050056022c01780b9018601e44cc91411e6616441f24063849206540c781970456024a030c0610036022c05c86910216067400d806100c6177c2f18691011602e40858065128e252434b892880cb0014045802f0ab207ec0a7824108ba0532031c691003218e431a831b0d2247d4a3e85c702c901860028691202e0062021c0050e69006e002806500321a4400d84e300da02040308049008624ba030c0050d22138c030806310250206002901680db1314002815c80870014017869104b209741c28e55082603c200dc69104fa006c03180bf007a010c0b9807703c5010e05c805101261a440218033093e01b4409401b800a00bc3488049003602f4058825880c700e400980b90c4e018c03ec0f9025901b6348859903c603e40f9406180c20502032c6910331018e81d831d063601ca030c0b90d2216b202ec0050c39010600280b90cee37542b8806c80330174481801911ea1a7402088fa80330174481801901721a44057831711ee23fc34c83fd11f5017605c869100af042c05c80570d0a16ec2db84a7012d010e05c85bd00ad006605c869101160064085890280330014015808b005e19f402088fb0032131479c85bf0cfe3cfa020c3fd11ed007e07b801f042d00f610d8216804f00b47e6402585ca0bc40be401991f6240c34c869d0d2a23fc47a82151201001601e8049000a010c02e8f17070600f400c8027004a046400980b9191e4b24919944b0dd61bb42798eb9207a1c3401f90cf245a05ec1018045027242f402080988087017411880430032001401e802502324b24375903d245a01148678203246613cc7da813300c200fc03e4043803200f401281192052103c018828524ae158c32c905a804f010c0024019805e01747998055007a2634376870d0dd640f412f8005004a04640178f050706038c84f802703063cbc75484b700ca080c01e802d050a112c2b18018801f097c88b4005801e00bc0028e5c803300fc01e90730dde1e242c2906309e61964066400f800a00f4024805d02d2018c00c800f1ce5018e002805d1ce10186018922d00123ad494f8dde804b001401e80250172018c04480d10d020c3c172801300c202a45bb868b048e031c00a809480c3001401e80250172018c044806101a21a04172801304d2) (ReplayFast.packedGroup 5 0x6cc13393568047008c05d921d243100ae01c80e700d5009600f85cb000a008401c8051001205bc05c809304760094015808900520504122802d026e041c0dd402d817200240108051012608ec0b7801f0b9e00940158039011200a40d4802f000a3c5c13083a711fa22dc0938116805700140b7848f029207e41189138804b001401c814100a2004c01780b902de04f40b9809d02b6016400d81371ba202843138aff117d008600f800900920e0c024802f0b9e172ca80898d0dd61d340128231014a0082012c0051e12460c78f40218092263437786eb0e4240f40b6401f84ba002200ec001000a08e400980b91e4a3b149068f77022601f200cc013017201f200ac001192d00360158f36801300340048005000200ac008c02f1e6d002600680090022001401780130056172c0a080b900a2024c0868015030a000e00280b90116000c13f80f901ba04740288093021a050427085cb0026006408d935f011e0b9418d83990a52263a00cc5cb00dd005602a825f046631ac0b081028023003400484e106fe03ac0d14009800a0034270802b005e0dfc00e80090022005405285cf0031005600284e1034603b407080b9005e004c01585cb003e043401680550116173c02688e7002a2634375903d00be011404a80a3020500560028f4509723cf2008c00d09c20dfc00481a301c2443400a8066801300141bf800d017200bc01585cb09c2007c09c801d00aa022c08c910d04621bbc37387890dfe00840048e091e2e3cf48bf833302010026002800d011600bc01585cb06fe138400e80b9003e04e408c8055221a1bbc3c486e70dfe00840048e031e0e112407f833325e2170479f4009800a0034017802b0b960dfc270801d0232015488686ef0f1200246fa8bdd00de382a004c005001a022c017802b0b960dfc270801d0172007c09c811900aa08c488686ef0f121b9c37f80210dda3f14375903d005a4bdc00480110b820cd47864021800a015479c8f451c0a3c4c8bf8bdd064200f47a3401f803a00b402a81a1012608c402e80e1008a034a00ec14304ed0056002800d005601543dc802d0b9600bc04580a5053602142e085cf1e661b9c7a68f4324c23cea006c001001a08e42e581c30476099c0ef804900390036006801500420cdc375874d003e460c012401f800a00347298015004212dc00f8e6a804b00040028d971cfd007e222801e80430004002802f1cbe005473484d51cc2111425b8e53102a172c732401f8062057c1a488cc802b00bc006801500b607ca00ac00d002a394c00280011d1a00bc7348e7f23061d443c481f317ba3a2c2e38376802b0034002802f1ca6)))) (q (q (ReplayFast.packedGroup 4 0x400a801280030004008804b0066009400e40018002095c0168001006e1bbc390803c806f412c008402f898e018200fc139003d00b6139802280530034033401f801a007a011c0090281003602880098012008c00840098b9e012400680230012014a011c049004617fc0064023809200b40148049004600b601d804b006d00a6089802c804706a4006898d0dda1c34375903d04be00ec025902d01c648b48679213008a080c279803f110e42f4014806500c6157c06c8041085e25d200dc0b90045004e009801a801f00bc11940098012003a002c005014d011e002802f008d01ae0178005022d01a600294a48003000411c406781720892032c0051ba1018e002813680c300240bf405f800a329202ec0050359016e0028f7280b300146544057800a3afa029c02f1e6100460008010809b00140178f3a808700bc63540418012060a01ec009054100ee002802f1e5900de0028e6a806700047214031805e0014755402d800a3aca012c001180500860028e3a803f02e4049400d803e0034000800500f5003600f8049001a014c00f8009005e00342728e5c801b001401780010b96003200fc02f1e6600147aa801f011a012200fc04b1ce10026004801f004200941c185cb002601540a0802d0b82009c03f801b012100b60028055035e) (ReplayFast.packedGroup 3 0x3c0cd802704ca054c0058150802700240068013000a085c02e40138022003c01a80850dda3f1420994091e42054c27e81c0801f013c00040038002003412040018002173c00880090002004c00e804b001e03ac001401d802200b4009801d00aa003c0238025006201341059378804b004400e80470026005e0078017002b007c2638015010500760088013003a40b4209806b227500760088091002700740518012803b007401287471912004a012c25f0166004a00ec011003a004c021805f172206cc025811f0c41007600880130086017c025807f1799004e01180090025005680680608023172c000c0230012)) (q (ReplayFast.packedGroup 2 0x2496486eb0dda1d3438680070016004c3ee8fc300be006402d4013801e000c00f805700421304030400b800e0044007800325921bb47e28015082650247908e8309fa38f2003c0030022007c00392c90dda1c34310802f00d1001e0118009001e004401a80130336009c209800b000e0702005c0230012) (q (ReplayFast.packedGroup 1 0x2a002c00702320024002800b02d60162005c001001a00240018029001e00e4397809d0056006c0674007800e002c0088003002d002e01d80078022) (ReplayFast.packedGroup 0 0x1a00041cb8003000e046400281271776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32111 : (runProg 6 (evenMask 217) (s32111,get4 s32111 0) p32111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h35 h36 h38 h44 h72 h74 h85 h94 h99 h102 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4264,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5340,Z985,Z985⟩,⟨(R u121 Z2093 121),Z6398,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),(R (R Z7353 u35 35) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4656,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1180,(R Z5546 u36 36),Z1180,Z1180⟩,⟨Z2371,(R (R Z6584 u35 35) u99 99),Z2371,Z2371⟩,⟨Z3234,Z7479,Z3234,Z3234⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4811 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z5958,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2563,Z6803,Z2563,Z2563⟩,⟨Z3443,Z7680,Z3443,Z3443⟩⟩,⟨⟨(R Z802 u8 8),Z4958,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1615,(R Z6252 u94 94),Z1615,Z1615⟩,⟨Z2771,Z7091,Z2771,Z2771⟩,⟨Z3810,Z7848,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z5390,Z1026,Z1026⟩,⟨(R u74 Z2162 74),Z6477,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7387,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4736 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5677,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2414,Z6660,Z2414,Z2414⟩,⟨Z3277,(R Z7516 u94 94),Z3277,Z3277⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4840 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1447,(R (R Z5994 u35 35) u99 99),Z1447,Z1447⟩,⟨Z2589,(R Z6837 u94 94),Z2589,Z2589⟩,⟨Z3550,(R Z7720 u94 94),Z3550,Z3550⟩⟩,⟨⟨(R Z828 u72 72),Z5065,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1655 u94 94),Z6294,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2823,Z7133,Z2823,Z2823⟩,Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4468,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1073 85),Z5457,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 Z2242 44),(R Z6517 u94 94),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),Z7408,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4761 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5765 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2442 44),Z6706,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u120 Z3304 120),Z7554,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z739,(R (R (R Z4862 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨Z1512,Z6024,Z1512,Z1512⟩,⟨Z2662,Z6871,Z2662,Z2662⟩,⟨Z3613,Z7758,Z3613,Z3613⟩⟩,⟨⟨Z905,(R Z5128 u36 36),Z905,Z905⟩,⟨(R Z1760 u102 102),Z6327,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7168,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,(R (R Z3995 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4556 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u6 Z1112 6),Z5494,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z2339,Z6553,Z2339,Z2339⟩,⟨Z3175,Z7448,Z3175,Z3175⟩⟩,⟨⟨Z565,(R (R (R Z4789 u8 8) u36 36) u72 72),Z565,Z565⟩,⟨(R u91 Z1380 91),Z5820,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u104 Z2481 104),Z6773,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3352,Z7647,Z3352,Z3352⟩⟩,⟨⟨Z770,(R (R Z4887 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1560 27),Z6154,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2697,Z7062,Z2697,Z2697⟩,⟨Z3742,(R (R Z7790 u35 35) u99 99),Z3742,Z3742⟩⟩,⟨⟨Z931,Z5199,Z931,Z931⟩,⟨(R u101 Z1899 101),(R Z6360 u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2932 121),Z7314,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4284,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,Z5354,Z1001,Z1001⟩,⟨(R u121 Z2106 121),Z6454,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7359,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4676,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u85 Z1188 85),Z5584,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2379 u102 102),(R (R Z6588 u35 35) u99 99),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3259,Z7486,Z3259,Z3259⟩⟩,⟨⟨Z654,(R (R Z4815 u8 8) u72 72),Z654,Z654⟩,⟨(R u27 Z1403 27),Z5975,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2574,(R (R Z6820 u35 35) u99 99),Z2574,Z2574⟩,⟨Z3469,(R Z7693 u94 94),Z3469,Z3469⟩⟩,⟨⟨Z807,(R Z5018 u36 36),Z807,Z807⟩,⟨Z1626,Z6269,Z1626,Z1626⟩,⟨(R Z2778 u38 38),Z7112,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3816⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1031,Z5402,Z1031,Z1031⟩,⟨(R Z2219 u108 108),Z6484,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7392,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4742 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u120 Z1234 120),Z5700,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2427,Z6668,Z2427,Z2427⟩,⟨(R Z3288 u56 56),(R (R Z7522 u35 35) u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z687,(R (R (R Z4849 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨(R u85 Z1493 85),Z6007,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2593,Z6844,Z2593,Z2593⟩,⟨Z3566,(R Z7725 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5083,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6305 u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2830 u56 56),(R (R Z7141 u35 35) u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4504,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5463,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z2291 37),(R Z6524 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7428,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4769 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1307,(R Z5773 u36 36),Z1307,Z1307⟩,⟨Z2451,Z6736,Z2451,Z2451⟩,⟨(R u120 Z3308 120),Z7559,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z752,(R (R (R Z4867 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1516,Z6114,Z1516,Z1516⟩,⟨(R u120 Z2678 120),Z6875,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3632,Z7762,Z3632,Z3632⟩⟩,⟨⟨Z910,Z5147,Z910,Z910⟩,⟨(R u104 Z1857 104),Z6335,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2898 120),Z7172,(R u120 Z2898 120),(R u120 Z2898 120)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R Z4572 u36 36),Z175,Z175⟩,⟨(R u85 Z1122 85),Z5507,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2348,Z6558,Z2348,Z2348⟩,⟨Z3192,Z7452,Z3192,Z3192⟩⟩,⟨⟨Z596,(R (R Z4793 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1384 91),Z5850,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2516 121),Z6777,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,(R (R Z7654 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z774,(R (R Z4893 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1572 27),Z6159,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2712 37),(R Z7071 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3747,(R (R Z7794 u35 35) u99 99),Z3747,Z3747⟩⟩,⟨⟨Z935,Z5221,Z935,Z935⟩,⟨(R u37 Z1973 37),Z6364,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2936 121),Z7333,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4304,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1008,Z5371,Z1008,Z1008⟩,⟨(R u44 Z2119 44),(R (R Z6458 u35 35) u99 99),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2976 121),(R (R Z7365 u35 35) u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z343,Z4700,Z343,Z343⟩,⟨Z1194,Z5607,Z1194,Z1194⟩,⟨Z2388,(R (R Z6594 u35 35) u99 99),Z2388,Z2388⟩,⟨Z3264,Z7502,Z3264,Z3264⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4820 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5985 u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2581,Z6826,Z2581,Z2581⟩,⟨Z3491,(R (R (R Z7699 u35 35) u94 94) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z815,Z5023,Z815,Z815⟩,⟨Z1641,Z6284,Z1641,Z1641⟩,⟨(R u120 Z2783 120),(R Z7118 u94 94),(R u120 Z2783 120),(R u120 Z2783 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4428,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,Z5416,Z1036,Z1036⟩,⟨(R u44 Z2226 44),(R Z6496 u94 94),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u44 Z3072 44),Z7397,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4749 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u120 Z1242 120),Z5736,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2432,Z6690,Z2432,Z2432⟩,⟨(R u120 Z3292 120),Z7530,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z701,(R (R Z4853 u8 8) u72 72),Z701,Z701⟩,⟨Z1503,Z6012,Z1503,Z1503⟩,⟨Z2642,(R (R Z6850 u35 35) u99 99),Z2642,Z2642⟩,⟨Z3575,(R (R Z7737 u35 35) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z883,(R Z5092 u36 36),Z883,Z883⟩,⟨Z1712,Z6310,Z1712,Z1712⟩,⟨(R u120 Z2837 120),Z7159,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4520,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5481,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z2311 101),(R (R Z6533 u35 35) u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),(R Z7434 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4777 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1347 74),(R Z5786 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2464,Z6743,Z2464,Z2464⟩,⟨Z3317,Z7564,Z3317,Z3317⟩⟩,⟨⟨Z757,(R (R Z4874 u8 8) u72 72),Z757,Z757⟩,⟨Z1521,(R Z6128 u94 94),Z1521,Z1521⟩,⟨(R u120 Z2685 120),Z6879,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3639,(R (R Z7782 u35 35) u99 99),Z3639,Z3639⟩⟩,⟨⟨Z918,Z5171,Z918,Z918⟩,⟨(R u37 Z1879 37),Z6344,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7301,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4592,Z187,Z187⟩,⟨(R (R Z1147 u70 70) u94 94),Z5518,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2354 u38 38),Z6566,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3205,(R (R Z7458 u35 35) u99 99),Z3205,Z3205⟩⟩,⟨⟨Z608,(R (R Z4798 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1389 91),Z5855,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2537,Z6787,Z2537,Z2537⟩,⟨Z3380,(R (R Z7658 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z778,(R (R Z4902 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1586 91),Z6166,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7077,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3757,Z7835,Z3757,Z3757⟩⟩,⟨⟨(R u91 Z967 91),Z5321,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6377,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2940 121),Z7339,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R Z5379 u36 36),Z1016,Z1016⟩,⟨(R u74 Z2150 74),Z6471,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2980 121),(R (R Z7369 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z352 u69 69),Z4728,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1206,Z5660,Z1206,Z1206⟩,⟨Z2401,Z6654,Z2401,Z2401⟩,⟨Z3270,Z7509,Z3270,Z3270⟩⟩,⟨⟨Z671,(R (R Z4826 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1428 91),Z5989,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2585,(R Z6833 u94 94),Z2585,Z2585⟩,⟨Z3512,(R (R (R Z7703 u35 35) u94 94) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R Z824 u72 72),Z5033,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1651,Z6289,Z1651,Z1651⟩,⟨(R u120 Z2794 120),(R Z7126 u94 94),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4444,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1041,Z5432,Z1041,Z1041⟩,⟨(R u44 Z2233 44),(R Z6509 u94 94),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3101 u108 108),(R (R Z7402 u35 35) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4757 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5751,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2436 44),Z6698,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u120 Z3299 120),(R (R Z7536 u35 35) u99 99),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z724,(R (R Z4858 u8 8) u72 72),Z724,Z724⟩,⟨Z1508,Z6016,Z1508,Z1508⟩,⟨Z2647,(R (R Z6854 u35 35) u99 99),Z2647,Z2647⟩,⟨Z3598,Z7754,Z3598,Z3598⟩⟩,⟨⟨Z897,Z5099,Z897,Z897⟩,⟨(R Z1737 u38 38),(R (R Z6315 u35 35) u99 99),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2858,Z7164,Z2858,Z2858⟩,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,Z5488,Z1108,Z1108⟩,⟨(R u101 Z2320 101),Z6546,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z7441 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4784 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1369 27),Z5793,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2471,Z6747,Z2471,Z2471⟩,⟨Z3326,(R (R (R Z7634 u35 35) u94 94) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z764,(R (R Z4882 u8 8) u72 72),Z764,Z764⟩,⟨Z1526,(R (R Z6135 u35 35) u99 99),Z1526,Z1526⟩,⟨(R u120 Z2690 120),Z7056,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3665,(R (R Z7786 u35 35) u99 99),Z3665,Z3665⟩⟩,⟨⟨Z925,Z5178,Z925,Z925⟩,⟨(R u101 Z1894 101),Z6354,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2925 57),Z7308,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z4060⟩⟩,⟨⟨⟨Z191,Z4624,Z191,Z191⟩,⟨(R u85 Z1175 85),Z5530,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2361,(R (R Z6579 u35 35) u99 99),Z2361,Z2361⟩,⟨(R Z3209 u94 94),Z7475,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z622,(R (R Z4805 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1393 91),Z5862,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2557,Z6796,Z2557,Z2557⟩,⟨Z3386,Z7675,Z3386,Z3386⟩⟩,⟨⟨Z796,Z4943,Z796,Z796⟩,⟨(R u91 Z1596 91),Z6245,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7084 u94 94),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3786,Z7840,Z3786,Z3786⟩⟩,⟨⟨(R u91 Z977 91),Z5327,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6389,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2944 121),(R Z7347 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4272,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z5341,Z989,Z989⟩,⟨(R u121 Z2096 121),Z6400,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2951 57),Z7356,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4664,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1182,(R Z5548 u36 36),Z1182,Z1182⟩,⟨Z2374,(R (R Z6585 u35 35) u99 99),Z2374,Z2374⟩,⟨Z3247,Z7480,Z3247,Z3247⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4812 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1399 27),Z5970,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2565,Z6804,Z2565,Z2565⟩,⟨Z3446,Z7682,Z3446,Z3446⟩⟩,⟨⟨(R Z803 u8 8),Z4963,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,Z6256,Z1620,Z1620⟩,⟨(R (R Z2774 u38 38) u56 56),Z7092,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3811,Z7850,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4360,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5394,Z1027,Z1027⟩,⟨(R u74 Z2163 74),Z6478,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7388,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4738 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5691,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2418,Z6662,Z2418,Z2418⟩,⟨Z3280,(R Z7518 u94 94),Z3280,Z3280⟩⟩,⟨⟨(R u6 Z680 6),(R (R Z4842 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R Z1469 u21 21),(R (R Z5995 u35 35) u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2590,(R (R Z6839 u35 35) u99 99),Z2590,Z2590⟩,⟨Z3551,(R Z7721 u94 94),Z3551,Z3551⟩⟩,⟨⟨(R Z829 u72 72),Z5066,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1656 u94 94),Z6295,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2824,Z7134,Z2824,Z2824⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1077 85),Z5458,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2276,(R Z6518 u94 94),Z2276,Z2276⟩,⟨(R u57 Z3117 57),Z7410,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4762 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5767 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2445,Z6710,Z2445,Z2445⟩,⟨(R u120 Z3305 120),Z7555,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z742,(R (R (R Z4863 u8 8) u36 36) u72 72),Z742,Z742⟩,⟨Z1513,Z6026,Z1513,Z1513⟩,⟨(R (R Z2670 u36 36) u56 56),Z6872,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3614,Z7759,Z3614,Z3614⟩⟩,⟨⟨Z906,Z5129,Z906,Z906⟩,⟨(R Z1761 u102 102),Z6328,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2894 120),Z7169,(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4560 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1113,Z5496,Z1113,Z1113⟩,⟨Z2341,Z6554,Z2341,Z2341⟩,⟨Z3178,Z7449,Z3178,Z3178⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4790 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1381 91),Z5822,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2484 u108 108),Z6774,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3353,Z7648,Z3353,Z3353⟩⟩,⟨⟨Z771,(R (R Z4888 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1565 27),Z6156,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2700,Z7064,Z2700,Z2700⟩,⟨Z3743,(R (R Z7791 u35 35) u99 99),Z3743,Z3743⟩⟩,⟨⟨Z932,Z5211,Z932,Z932⟩,⟨(R u101 Z1901 101),Z6361,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2933 121),Z7315,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4288,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z5361,Z1002,Z1002⟩,⟨(R u121 Z2109 121),Z6455,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),Z7360,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4684,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u85 Z1189 85),Z5591,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2380 u102 102),(R (R Z6589 u35 35) u99 99),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3260,Z7487,Z3260,Z3260⟩⟩,⟨⟨Z656,(R (R (R Z4816 u8 8) u36 36) u72 72),Z656,Z656⟩,⟨(R u91 Z1421 91),Z5976,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2577,Z6823,Z2577,Z2577⟩,⟨Z3470,(R Z7694 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z809,(R Z5020 u36 36),Z809,Z809⟩,⟨Z1628,Z6272,Z1628,Z1628⟩,⟨(R (R Z2779 u38 38) u56 56),Z7114,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3817⟩⟩,⟨⟨⟨Z35,Z4412,Z35,Z35⟩,⟨Z1032,Z5410,Z1032,Z1032⟩,⟨(R (R Z2220 u99 99) u108 108),Z6488,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7393,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4743 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u120 Z1236 120),(R Z5714 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2429,Z6673,Z2429,Z2429⟩,⟨(R Z3289 u56 56),Z7525,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u6 Z691 6),(R (R Z4850 u8 8) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1496 u94 94),Z6008,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z6845,Z2594,Z2594⟩,⟨Z3568,(R Z7728 u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z866 65),Z5086,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6306 u94 94),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2831 u56 56),(R (R Z7142 u35 35) u99 99),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4508,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5467 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z2304 101),(R Z6525 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),Z7429,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1329,(R Z5774 u36 36),Z1329,Z1329⟩,⟨(R u44 Z2454 44),(R Z6737 u94 94),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3309,Z7560,Z3309,Z3309⟩⟩,⟨⟨Z753,(R (R Z4868 u8 8) u72 72),Z753,Z753⟩,⟨Z1518,Z6121,Z1518,Z1518⟩,⟨(R u120 Z2679 120),Z6876,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3633,Z7763,Z3633,Z3633⟩⟩,⟨⟨Z911,(R Z5155 u36 36),Z911,Z911⟩,⟨Z1860,Z6336,Z1860,Z1860⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z7296 u94 94),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z4580 u36 36),Z176,Z176⟩,⟨(R u85 Z1125 85),Z5508,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2350 u38 38),Z6560,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3196,(R (R Z7455 u35 35) u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4794 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1385 91),Z5851,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2519 121),Z6779,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3375,(R (R Z7655 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z775,(R (R Z4895 u8 8) u72 72),Z775,Z775⟩,⟨(R u91 Z1580 91),Z6160,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2714 37),Z7072,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3749,(R (R Z7795 u35 35) u99 99),Z3749,Z3749⟩⟩,⟨⟨(R u27 Z941 27),Z5282,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1974 37),(R (R Z6365 u35 35) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2937 121),(R (R Z7334 u35 35) u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4308,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1009,Z5372,Z1009,Z1009⟩,⟨(R u44 Z2128 44),(R (R Z6459 u35 35) u99 99),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2977 121),(R (R Z7366 u35 35) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4704,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1199,Z5636,Z1199,Z1199⟩,⟨Z2389,(R (R Z6596 u35 35) u99 99),Z2389,Z2389⟩,⟨Z3265,(R (R Z7503 u35 35) u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4821 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5986 u94 94),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2582,Z6827,Z2582,Z2582⟩,⟨Z3495,(R (R (R Z7700 u35 35) u94 94) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z816,Z5026,Z816,Z816⟩,⟨Z1642,Z6285,Z1642,Z1642⟩,⟨Z2784,(R (R (R Z7119 u35 35) u94 94) u99 99),Z2784,Z2784⟩,Z3825⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4432 u36 36),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,Z5417,Z1037,Z1037⟩,⟨(R u44 Z2227 44),(R (R (R Z6497 u35 35) u94 94) u99 99),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3074,Z7399,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4750 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u120 Z1245 120),Z5737,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2433,Z6694,Z2433,Z2433⟩,⟨Z3294,(R (R Z7533 u35 35) u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4854 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1504,Z6013,Z1504,Z1504⟩,⟨(R Z2644 u99 99),(R (R Z6851 u35 35) u99 99),(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3577,(R (R Z7738 u35 35) u99 99),Z3577,Z3577⟩⟩,⟨⟨Z885,Z5093,Z885,Z885⟩,⟨(R (R Z1733 u36 36) u38 38),Z6311,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 Z2839 120),Z7160,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3887⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z5482,Z1095,Z1095⟩,⟨(R u101 Z2313 101),(R (R Z6534 u35 35) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),(R (R (R Z7435 u35 35) u94 94) u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4781 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u74 Z1353 74),(R Z5787 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2465,Z6744,Z2465,Z2465⟩,⟨Z3319,Z7565,Z3319,Z3319⟩⟩,⟨⟨Z758,(R (R Z4875 u8 8) u72 72),Z758,Z758⟩,⟨Z1523,Z6130,Z1523,Z1523⟩,⟨(R u120 Z2686 120),Z6880,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3641,(R (R Z7783 u35 35) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z920,Z5175,Z920,Z920⟩,⟨(R u37 Z1880 37),Z6345,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7303,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4596,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z5519,Z1148,Z1148⟩,⟨(R Z2355 u38 38),Z6568,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3206 u94 94),(R (R Z7459 u35 35) u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4800 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),Z5856,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2541,Z6790,Z2541,Z2541⟩,⟨Z3382,(R (R Z7659 u35 35) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z780,(R (R Z4903 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1590 91),Z6233,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),Z7078,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3758,Z7837,Z3758,Z3758⟩⟩,⟨⟨(R u91 Z970 91),Z5322,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1998 101),Z6378,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),Z7341,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4332 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z5382,Z1018,Z1018⟩,⟨(R u74 Z2152 74),Z6472,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2981 121),Z7383,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4732,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1212,Z5661,Z1212,Z1212⟩,⟨Z2404,Z6656,Z2404,Z2404⟩,⟨Z3271,Z7510,Z3271,Z3271⟩⟩,⟨⟨(R u6 Z673 6),(R (R Z4827 u8 8) u72 72),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1429 91),Z5990,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2586,(R Z6834 u94 94),Z2586,Z2586⟩,⟨Z3515,(R (R (R Z7704 u35 35) u94 94) u99 99),Z3515,Z3515⟩⟩,⟨⟨(R Z825 u72 72),Z5036,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1652,Z6290,Z1652,Z1652⟩,⟨(R Z2804 u102 102),(R (R Z7128 u35 35) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4448,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1069 85),Z5436,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u44 Z2235 44),(R Z6510 u94 94),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3102 u108 108),Z7405,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z501 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5752,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2438,Z6699,Z2438,Z2438⟩,⟨Z3300,(R (R Z7537 u35 35) u99 99),Z3300,Z3300⟩⟩,⟨⟨Z726,(R (R (R Z4859 u8 8) u36 36) u72 72),Z726,Z726⟩,⟨Z1509,Z6018,Z1509,Z1509⟩,⟨Z2649,(R (R Z6855 u35 35) u99 99),Z2649,Z2649⟩,⟨Z3602,Z7755,Z3602,Z3602⟩⟩,⟨⟨Z898,Z5100,Z898,Z898⟩,⟨Z1752,(R (R Z6316 u35 35) u99 99),Z1752,Z1752⟩,⟨(R u120 Z2886 120),Z7165,(R u120 Z2886 120),(R u120 Z2886 120)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4544,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u6 Z1109 6),Z5491,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z2322 101),Z6547,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7442 u94 94),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4785 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z5796,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u104 Z2475 104),Z6764,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3339,(R Z7640 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z765,(R (R Z4883 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1554 27),(R (R Z6136 u35 35) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u120 Z2691 120),(R Z7057 u94 94),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3666,(R (R Z7787 u35 35) u99 99),Z3666,Z3666⟩⟩,⟨⟨Z927,Z5190,Z927,Z927⟩,⟨(R u101 Z1895 101),Z6355,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2929 57),(R Z7309 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4072⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4628,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1176 85),Z5537,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2362,(R (R Z6580 u35 35) u99 99),Z2362,Z2362⟩,⟨(R Z3210 u94 94),Z7476,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4806 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1394,Z5890,Z1394,Z1394⟩,⟨Z2558,(R (R Z6797 u35 35) u99 99),Z2558,Z2558⟩,⟨Z3388,Z7676,Z3388,Z3388⟩⟩,⟨⟨(R Z798 u8 8),Z4944,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1597 91),Z6248,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7085,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3789,Z7842,Z3789,Z3789⟩⟩,⟨⟨(R u91 Z979 91),Z5329,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z6390,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u121 Z2945 121),(R Z7349 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4276 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z990,Z5350,Z990,Z990⟩,⟨(R u121 Z2100 121),(R Z6449 u94 94),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2952 57),Z7357,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z4668,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u85 Z1186 85),Z5578,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2376 u102 102),(R (R Z6586 u35 35) u99 99),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3257,Z7483,Z3257,Z3257⟩⟩,⟨⟨Z647,(R (R Z4813 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1400 27),Z5973,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2570,Z6805,Z2570,Z2570⟩,⟨Z3458,(R (R (R Z7688 u35 35) u94 94) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z804,(R Z5013 u36 36),Z804,Z804⟩,⟨Z1621,(R (R Z6257 u35 35) u99 99),Z1621,Z1621⟩,⟨(R (R Z2776 u38 38) u56 56),Z7108,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3813,Z7851,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1028,Z5400,Z1028,Z1028⟩,⟨(R Z2164 u108 108),Z6479,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7389,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4740 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u120 Z1231 120),Z5693,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2421,Z6664,Z2421,Z2421⟩,⟨Z3283,(R Z7519 u94 94),Z3283,Z3283⟩⟩,⟨⟨(R u6 Z685 6),(R (R Z4846 u8 8) u72 72),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1470,(R (R Z5996 u35 35) u99 99),Z1470,Z1470⟩,⟨Z2591,Z6842,Z2591,Z2591⟩,⟨Z3563,(R Z7723 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z830,Z5072,Z830,Z830⟩,⟨Z1657,Z6301,Z1657,Z1657⟩,⟨(R Z2827 u56 56),(R (R Z7139 u35 35) u99 99),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4480,Z88,Z88⟩,⟨(R u85 Z1081 85),Z5461,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u37 Z2278 37),(R Z6519 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),Z7424,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4765 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5771 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2447 44),Z6732,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3306,Z7556,Z3306,Z3306⟩⟩,⟨⟨Z749,(R (R (R Z4865 u8 8) u36 36) u72 72),Z749,Z749⟩,⟨Z1514,Z6028,Z1514,Z1514⟩,⟨(R (R Z2673 u36 36) u56 56),Z6873,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3615,Z7760,Z3615,Z3615⟩⟩,⟨⟨Z908,Z5131,Z908,Z908⟩,⟨(R Z1763 u102 102),Z6333,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7170,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4564 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u6 Z1114 6),Z5498,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2342,Z6555,Z2342,Z2342⟩,⟨Z3179,Z7450,Z3179,Z3179⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4791 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1382 91),Z5840,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u57 Z2490 57),Z6775,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3359,Z7649,Z3359,Z3359⟩⟩,⟨⟨Z772,(R (R Z4889 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1566 27),Z6157,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),Z7065,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3745,(R (R Z7792 u35 35) u99 99),Z3745,Z3745⟩⟩,⟨⟨Z933,Z5214,Z933,Z933⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6362,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2934 121),Z7317,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1004,Z5366,Z1004,Z1004⟩,⟨Z2112,Z6456,Z2112,Z2112⟩,⟨(R u121 Z2974 121),Z7361,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4688,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u85 Z1190 85),Z5601,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2381 u102 102),(R (R Z6590 u35 35) u99 99),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3262,Z7488,Z3262,Z3262⟩⟩,⟨⟨Z657,(R (R Z4818 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1422 91),Z5982,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2579,Z6824,Z2579,Z2579⟩,⟨Z3472,(R Z7695 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z810,Z5021,Z810,Z810⟩,⟨Z1629,Z6273,Z1629,Z1629⟩,⟨(R u120 Z2780 120),Z7115,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4416,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1034,Z5411,Z1034,Z1034⟩,⟨(R (R Z2221 u99 99) u108 108),Z6489,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7395,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4744 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1238,Z5732,Z1238,Z1238⟩,⟨Z2430,Z6676,Z2430,Z2430⟩,⟨(R Z3290 u56 56),Z7526,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4851 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1501,Z6009,Z1501,Z1501⟩,⟨(R Z2618 u35 35),Z6846,(R Z2618 u35 35),(R Z2618 u35 35)⟩,⟨Z3570,(R (R Z7735 u35 35) u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5090,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6308 u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2834 120),(R (R Z7143 u35 35) u99 99),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4512,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5473,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2307 101),(R Z6526 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),Z7430,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4775 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1330 u10 10),(R Z5776 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2459 u40 40),(R (R Z6739 u35 35) u99 99),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨(R u120 Z3310 120),Z7562,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z754,(R (R Z4869 u8 8) u72 72),Z754,Z754⟩,⟨Z1519,Z6122,Z1519,Z1519⟩,⟨(R u120 Z2680 120),Z6877,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3635,Z7764,Z3635,Z3635⟩⟩,⟨⟨Z913,Z5163,Z913,Z913⟩,⟨(R u104 Z1863 104),Z6340,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7297,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z4584 u36 36),Z177,Z177⟩,⟨(R u85 Z1128 85),Z5509,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R Z2351 u38 38),Z6562,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,(R (R Z7456 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4796 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1387 91),Z5852,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2523 121),Z6781,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3376,(R (R Z7656 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z776,(R (R Z4897 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1584 91),Z6162,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2732 101),(R (R Z7073 u35 35) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3750,(R (R Z7796 u35 35) u99 99),Z3750,Z3750⟩⟩,⟨⟨(R u27 Z945 27),(R Z5317 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6366 u35 35) u99 99),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2938 121),Z7337,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1011,(R Z5376 u36 36),Z1011,Z1011⟩,⟨(R u44 Z2131 44),(R (R Z6460 u35 35) u99 99),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2978 121),(R (R Z7367 u35 35) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4708,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1201,Z5641,Z1201,Z1201⟩,⟨Z2392,(R (R Z6598 u35 35) u99 99),Z2392,Z2392⟩,⟨Z3267,Z7506,Z3267,Z3267⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4823 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),(R Z5987 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2583,(R Z6829 u94 94),Z2583,Z2583⟩,⟨Z3508,(R (R (R Z7701 u35 35) u94 94) u99 99),Z3508,Z3508⟩⟩,⟨⟨Z819,Z5029,Z819,Z819⟩,⟨Z1649,Z6286,Z1649,Z1649⟩,⟨(R u120 Z2790 120),(R Z7122 u94 94),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1038,(R Z5421 u36 36),Z1038,Z1038⟩,⟨(R u44 Z2229 44),(R (R (R Z6498 u35 35) u94 94) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3099 u108 108),(R Z7400 u94 94),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4751 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1248 u72 72),Z5741,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2434,Z6696,Z2434,Z2434⟩,⟨(R u120 Z3295 120),(R (R Z7534 u35 35) u99 99),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4856 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1506,Z6014,Z1506,Z1506⟩,⟨(R Z2645 u99 99),(R (R Z6852 u35 35) u99 99),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3589,(R (R Z7739 u35 35) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z894,Z5095,Z894,Z894⟩,⟨(R (R Z1734 u36 36) u38 38),Z6312,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 Z2840 120),Z7162,(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,Z5485,Z1106,Z1106⟩,⟨(R u101 Z2316 101),(R (R Z6536 u35 35) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),(R Z7438 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4782 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1355 u94 94),Z5789,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u104 Z2469 104),Z6745,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3321,Z7566,Z3321,Z3321⟩⟩,⟨⟨Z759,(R (R Z4876 u8 8) u72 72),Z759,Z759⟩,⟨Z1524,(R (R Z6133 u35 35) u99 99),Z1524,Z1524⟩,⟨Z2687,Z6882,Z2687,Z2687⟩,⟨Z3661,(R (R Z7784 u35 35) u99 99),Z3661,Z3661⟩⟩,⟨⟨Z921,Z5176,Z921,Z921⟩,⟨(R u37 Z1885 37),Z6348,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2907 120),Z7304,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4600,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,Z5521,Z1158,Z1158⟩,⟨Z2356,(R (R Z6577 u35 35) u99 99),Z2356,Z2356⟩,⟨(R Z3207 u94 94),(R (R Z7460 u35 35) u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z618,(R (R Z4802 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1391 91),Z5860,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2553,Z6794,Z2553,Z2553⟩,⟨Z3384,Z7673,Z3384,Z3384⟩⟩,⟨⟨Z790,Z4913,Z790,Z790⟩,⟨(R u91 Z1591 91),Z6234,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),Z7079,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3780,Z7838,Z3780,Z3780⟩⟩,⟨⟨(R u91 Z971 91),Z5324,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1999 101),Z6379,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2942 121),(R Z7343 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,Z5383,Z1021,Z1021⟩,⟨Z2160,Z6473,Z2160,Z2160⟩,⟨(R u121 Z2982 121),Z7385,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4733 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1223 u56 56),Z5662,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2406,Z6657,Z2406,Z2406⟩,⟨Z3274,(R Z7512 u94 94),Z3274,Z3274⟩⟩,⟨⟨Z674,(R (R Z4836 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1430 91),Z5991,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2587,(R Z6835 u94 94),Z2587,Z2587⟩,⟨Z3545,(R Z7718 u94 94),Z3545,Z3545⟩⟩,⟨⟨Z826,Z5039,Z826,Z826⟩,⟨(R Z1653 u94 94),Z6292,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2806,Z7131,Z2806,Z2806⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1070 85),Z5448,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 Z2236 44),(R Z6512 u94 94),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3103 u108 108),Z7406,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4759 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5760 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2439,Z6702,Z2439,Z2439⟩,⟨(R u120 Z3301 120),(R (R Z7538 u35 35) u99 99),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z728,(R (R (R Z4860 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1510,Z6020,Z1510,Z1510⟩,⟨Z2651,Z6869,Z2651,Z2651⟩,⟨Z3603,Z7756,Z3603,Z3603⟩⟩,⟨⟨Z901,Z5101,Z901,Z901⟩,⟨Z1753,Z6325,Z1753,Z1753⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7166,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨Z1110,Z5492,Z1110,Z1110⟩,⟨Z2325,Z6548,Z2325,Z2325⟩,⟨Z3173,(R (R Z7444 u35 35) u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4786 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z5799,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u104 Z2476 104),Z6767,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3341,(R (R Z7643 u35 35) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z766,(R (R Z4884 u8 8) u72 72),Z766,Z766⟩,⟨(R u27 Z1558 27),Z6148,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u120 Z2692 120),Z7058,(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3668,(R (R Z7788 u35 35) u99 99),Z3668,Z3668⟩⟩,⟨⟨Z929,Z5191,Z929,Z929⟩,⟨(R u101 Z1896 101),(R Z6357 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2930 121),Z7310,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4080⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4640,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1177 85),Z5540,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2367,(R (R Z6581 u35 35) u99 99),Z2367,Z2367⟩,⟨Z3211,Z7477,Z3211,Z3211⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4807 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),(R Z5910 u94 94),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2560,Z6800,Z2560,Z2560⟩,⟨Z3390,Z7678,Z3390,Z3390⟩⟩,⟨⟨(R Z799 u8 8),Z4945,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1598 91),(R Z6249 u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2753,(R (R Z7086 u35 35) u99 99),Z2753,Z2753⟩,⟨Z3795,Z7843,Z3795,Z3795⟩⟩,⟨⟨(R u91 Z980 91),Z5337,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6392,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z2946,(R Z7350 u94 94),Z2946,Z2946⟩,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4280,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,Z5352,Z1000,Z1000⟩,⟨(R u121 Z2102 121),Z6453,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2953 57),Z7358,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z300,Z4672,Z300,Z300⟩,⟨(R u85 Z1187 85),Z5579,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2377 u102 102),(R (R Z6587 u35 35) u99 99),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3258,Z7484,Z3258,Z3258⟩⟩,⟨⟨Z648,(R (R Z4814 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1402 27),Z5974,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2573,Z6819,Z2573,Z2573⟩,⟨Z3462,(R Z7691 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z806,(R Z5014 u36 36),Z806,Z806⟩,⟨Z1622,(R (R Z6260 u35 35) u99 99),Z1622,Z1622⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7109 u35 35) u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3814,Z7852,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4368,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,Z5401,Z1029,Z1029⟩,⟨(R (R Z2217 u99 99) u108 108),Z6482,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7390,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1232,Z5696,Z1232,Z1232⟩,⟨Z2424,Z6666,Z2424,Z2424⟩,⟨(R Z3285 u56 56),(R Z7520 u94 94),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z4847 u8 8) u72 72),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u85 Z1487 85),Z6005,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2592,Z6843,Z2592,Z2592⟩,⟨Z3564,(R Z7724 u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z859 65),Z5076,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1658 u94 94),Z6304,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2829 u56 56),(R (R Z7140 u35 35) u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1083 85),Z5462,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z2285 37),(R Z6520 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),(R (R Z7425 u35 35) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4766 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5772 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2448 44),Z6734,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u120 Z3307 120),Z7558,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z751,(R (R (R Z4866 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨Z1515,Z6113,Z1515,Z1515⟩,⟨Z2677,Z6874,Z2677,Z2677⟩,⟨Z3620,Z7761,Z3620,Z3620⟩⟩,⟨⟨Z909,Z5135,Z909,Z909⟩,⟨(R u104 Z1856 104),Z6334,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7171,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4568 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u6 Z1115 6),Z5506,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z2345,Z6556,Z2345,Z2345⟩,⟨Z3181,Z7451,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4792 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1383 91),Z5841,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2499 57),Z6776,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3372,Z7650,Z3372,Z3372⟩⟩,⟨⟨Z773,(R (R Z4891 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1570 27),Z6158,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2708 37),Z7070,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3746,(R (R Z7793 u35 35) u99 99),Z3746,Z3746⟩⟩,⟨⟨Z934,Z5215,Z934,Z934⟩,⟨(R u37 Z1972 37),Z6363,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2935 121),Z7318,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,Z5370,Z1005,Z1005⟩,⟨Z2117,(R (R Z6457 u35 35) u99 99),Z2117,Z2117⟩,⟨(R u121 Z2975 121),(R (R Z7364 u35 35) u99 99),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4692,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1193,Z5605,Z1193,Z1193⟩,⟨Z2382,(R (R Z6592 u35 35) u99 99),Z2382,Z2382⟩,⟨Z3263,(R Z7501 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z660,(R (R Z4819 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1423 91),Z5984,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2580,Z6825,Z2580,Z2580⟩,⟨Z3489,(R Z7696 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z813,Z5022,Z813,Z813⟩,⟨Z1640,Z6277,Z1640,Z1640⟩,⟨(R u120 Z2781 120),Z7116,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4420,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1035,Z5415,Z1035,Z1035⟩,⟨(R u44 Z2224 44),(R Z6494 u94 94),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u44 Z3069 44),Z7396,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z495 74),(R (R Z4748 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u120 Z1240 120),Z5735,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2431,Z6680,Z2431,Z2431⟩,⟨Z3291,Z7528,Z3291,Z3291⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4852 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1502,Z6011,Z1502,Z1502⟩,⟨(R Z2641 u99 99),Z6847,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3572,(R (R Z7736 u35 35) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5091,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6309,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2836 120),(R (R Z7144 u35 35) u99 99),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4516 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5478,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z2310 101),(R Z6528 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),Z7431,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4776 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1331 u10 10),(R Z5780 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u104 Z2463 104),Z6742,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3313,Z7563,Z3313,Z3313⟩⟩,⟨⟨Z755,(R (R Z4873 u8 8) u72 72),Z755,Z755⟩,⟨Z1520,(R Z6126 u94 94),Z1520,Z1520⟩,⟨(R u120 Z2684 120),Z6878,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3637,Z7768,Z3637,Z3637⟩⟩,⟨⟨Z914,Z5165,Z914,Z914⟩,⟨(R (R Z1868 u99 99) u108 108),Z6342,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7298 u35 35) u99 99),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R Z4588 u36 36),Z181,Z181⟩,⟨Z1134,Z5510,Z1134,Z1134⟩,⟨(R Z2353 u38 38),Z6564,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3201,(R (R Z7457 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4797 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1388 91),Z5854,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2529 121),(R (R Z6784 u35 35) u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3378,(R (R Z7657 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z777,(R (R Z4901 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1585 91),Z6164,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2734 101),Z7076,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3756,Z7834,Z3756,Z3756⟩⟩,⟨⟨(R u91 Z964 91),Z5320,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6368 u35 35) u99 99),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2939 121),Z7338,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1013,(R Z5377 u36 36),Z1013,Z1013⟩,⟨Z2148,Z6469,Z2148,Z2148⟩,⟨(R u121 Z2979 121),(R (R Z7368 u35 35) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4724,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1202,Z5656,Z1202,Z1202⟩,⟨Z2398,(R (R Z6600 u35 35) u99 99),Z2398,Z2398⟩,⟨Z3268,Z7507,Z3268,Z3268⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4825 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1427 91),(R Z5988 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2584,(R (R (R Z6830 u35 35) u94 94) u99 99),Z2584,Z2584⟩,⟨Z3510,(R (R (R Z7702 u35 35) u94 94) u99 99),Z3510,Z3510⟩⟩,⟨⟨Z822,Z5030,Z822,Z822⟩,⟨Z1650,Z6288,Z1650,Z1650⟩,⟨(R u120 Z2792 120),(R Z7124 u94 94),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4440,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1040,Z5425,Z1040,Z1040⟩,⟨(R u44 Z2230 44),(R (R (R Z6500 u35 35) u94 94) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3100,Z7401,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4753 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1254,Z5746,Z1254,Z1254⟩,⟨Z2435,Z6697,Z2435,Z2435⟩,⟨Z3297,(R (R Z7535 u35 35) u99 99),Z3297,Z3297⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4857 u8 8) u72 72),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1507,Z6015,Z1507,Z1507⟩,⟨(R Z2646 u99 99),(R (R Z6853 u35 35) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3593,(R (R Z7740 u35 35) u99 99),Z3593,Z3593⟩⟩,⟨⟨Z896,Z5097,Z896,Z896⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6313 u35 35) u99 99),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u120 Z2841 120),Z7163,(R u120 Z2841 120),(R u120 Z2841 120)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4532,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1107 6),Z5487,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z2317 101),Z6545,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R Z7440 u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4783 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1367 27),Z5790,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u104 Z2470 104),Z6746,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3322,(R Z7633 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z761,(R (R Z4880 u8 8) u72 72),Z761,Z761⟩,⟨Z1525,(R (R Z6134 u35 35) u99 99),Z1525,Z1525⟩,⟨Z2688,Z6883,Z2688,Z2688⟩,⟨Z3663,(R (R Z7785 u35 35) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z922,Z5177,Z922,Z922⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6353,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2918 57),Z7305,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4612,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1167,Z5529,Z1167,Z1167⟩,⟨Z2359,(R (R Z6578 u35 35) u99 99),Z2359,Z2359⟩,⟨(R Z3208 u94 94),Z7474,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z621,(R (R (R Z4803 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u91 Z1392 91),Z5861,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2554,(R Z6795 u94 94),Z2554,Z2554⟩,⟨Z3385,Z7674,Z3385,Z3385⟩⟩,⟨⟨Z793,Z4937,Z793,Z793⟩,⟨(R u91 Z1592 91),Z6237,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7080,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3783,Z7839,Z3783,Z3783⟩⟩,⟨⟨(R u91 Z973 91),Z5326,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2000 101),Z6380,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2943 121),(R (R (R Z7344 u35 35) u94 94) u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4348,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z5387,Z1025,Z1025⟩,⟨(R u74 Z2161 74),Z6475,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2998,Z7386,Z2998,Z2998⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4735 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5675,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2412,Z6658,Z2412,Z2412⟩,⟨Z3276,(R (R (R Z7513 u35 35) u94 94) u99 99),Z3276,Z3276⟩⟩,⟨⟨Z675,(R (R Z4838 u8 8) u72 72),Z675,Z675⟩,⟨Z1446,(R (R Z5993 u35 35) u99 99),Z1446,Z1446⟩,⟨Z2588,(R Z6836 u94 94),Z2588,Z2588⟩,⟨Z3546,(R Z7719 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R Z827 u72 72),(R Z5063 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1654 u94 94),Z6293,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2817,Z7132,Z2817,Z2817⟩,Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4464,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1072 85),Z5451,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u44 Z2239 44),(R Z6513 u94 94),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),Z7407,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4760 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5761 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2441 44),Z6704,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3303,Z7552,Z3303,Z3303⟩⟩,⟨⟨Z733,(R (R (R Z4861 u8 8) u36 36) u72 72),Z733,Z733⟩,⟨Z1511,Z6022,Z1511,Z1511⟩,⟨Z2656,Z6870,Z2656,Z2656⟩,⟨Z3604,Z7757,Z3604,Z3604⟩⟩,⟨⟨Z904,Z5104,Z904,Z904⟩,⟨(R Z1759 u102 102),Z6326,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7167,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4552,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u6 Z1111 6),Z5493,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z2329,Z6552,Z2329,Z2329⟩,⟨Z3174,Z7447,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4788 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),Z5817,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2477,(R (R Z6770 u35 35) u99 99),Z2477,Z2477⟩,⟨Z3351,Z7646,Z3351,Z3351⟩⟩,⟨⟨Z768,(R (R Z4886 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1559 27),Z6153,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2693,(R (R Z7059 u35 35) u99 99),Z2693,Z2693⟩,⟨Z3670,(R (R Z7789 u35 35) u99 99),Z3670,Z3670⟩⟩,⟨⟨Z930,Z5192,Z930,Z930⟩,⟨(R u101 Z1898 101),(R Z6358 u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2931 121),(R (R Z7311 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4652,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 Z1178 85),(R Z5545 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2368,(R (R Z6582 u35 35) u99 99),Z2368,Z2368⟩,⟨Z3219,Z7478,Z3219,Z3219⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4810 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1396 27),(R (R Z5918 u35 35) u99 99),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2562,Z6801,Z2562,Z2562⟩,⟨Z3441,Z7679,Z3441,Z3441⟩⟩,⟨⟨(R Z801 u8 8),Z4957,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1606,(R Z6250 u94 94),Z1606,Z1606⟩,⟨Z2758,Z7089,Z2758,Z2758⟩,⟨Z3799,Z7846,Z3799,Z3799⟩⟩,⟨⟨(R u91 Z982 91),Z5338,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6394,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u57 Z2947 57),(R Z7351 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32111 ok32111)
