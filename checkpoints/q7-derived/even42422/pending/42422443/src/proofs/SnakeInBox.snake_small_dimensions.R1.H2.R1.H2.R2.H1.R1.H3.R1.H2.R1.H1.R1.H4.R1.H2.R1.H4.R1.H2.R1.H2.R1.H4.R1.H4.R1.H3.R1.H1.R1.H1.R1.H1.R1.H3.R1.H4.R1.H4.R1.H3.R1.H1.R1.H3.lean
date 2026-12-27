import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s20127 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150539907251877609496) (lf 57349) (lf 57349)) (node (lf 1564857) (lf 98415820406798) (lf 1564857) (lf 1564857)) (lf 53332690051105) (lf 3318163)) (node (node (lf 7379454317793297612932) (lf 8855220868584682405918) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819325087) (lf 1062970467466051592) (lf 12819325087) (lf 12819325087)) (lf 1007723) (lf 3195229)) (node (node (lf 10404369013426501148690) (lf 9298194933431208296488) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7449862223) (lf 999920072951316572) (lf 7449862223) (lf 7449862223)) (lf 8389599349) (lf 963857191004717086)) (node (node (lf 1026919682362613892) (lf 1144050658216755320) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794139) (lf 122058408493150) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124) (lf 1135023667417153620))) (node (node (node (lf 1335443) (lf 7084261378811794538524) (lf 1335443) (lf 1335443)) (node (lf 4362543145) (lf 15839232179) (lf 4362543145) (lf 4362543145)) (lf 15772459235) (lf 3195163)) (node (node (lf 1171597) (lf 9298239963929923944478) (lf 1171597) (lf 1171597)) (node (lf 581699) (lf 103364428922906) (lf 581699) (lf 581699)) (lf 69826572574823) (lf 3457393)) (node (node (lf 14832607389) (lf 9150593962542034059310) (lf 14832607389) (lf 14832607389)) (node (lf 1843401) (lf 7231817309306648477710) (lf 1843401) (lf 1843401)) (lf 1040503) (lf 1135014319756378152)) (node (node (lf 3825541129) (lf 9298240000213807661152) (lf 3825541129) (lf 3825541129)) (node (lf 53332555767837) (lf 1153042463503417436) (lf 53332555767837) (lf 53332555767837)) (lf 9445881521099733975230) (lf 1080989267981631588))) (node (node (node (lf 1006706695) (lf 7822257242551085383708) (lf 1006706695) (lf 1006706695)) (node (lf 11585104751532957909018) (lf 76974941601800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1099008066820260004) (lf 3473717)) (node (node (lf 12147990681) (lf 8855301938875533361192) (lf 12147990681) (lf 12147990681)) (node (lf 1026930679425286276) (lf 15838838816) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9372026984762366017710) (lf 3359103)) (node (node (lf 999886538786652302) (lf 1117002671636545600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14295916741) (lf 1071934784022577166) (lf 14295916741) (lf 14295916741)) (lf 8523849851) (lf 109964048818240)) (node (node (lf 7449468943) (lf 135799082385416) (lf 7449468943) (lf 7449468943)) (lf 1008927827197329564) (lf 70926889590849) (lf 7084252369413516525592))) (node (node (node (lf 7305658333200028598407) (lf 9371954881531346681884) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9298023808194401697948) (lf 882780298318970888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66527500755045) (lf 3293509)) (node (node (lf 10671562903) (lf 8265105207707556298792) (lf 10671562903) (lf 10671562903)) (node (lf 110514207752328) (lf 15839232140) (lf 110514207752328) (lf 110514207752328)) (lf 2023669) (lf 1135014318682636312)) (node (node (lf 10625756967207516209176) (lf 1008923977697722454) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1108007568553853078) (lf 107764756545568) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224768237) (lf 117661167542358)) (node (node (lf 1369155863667130408) (lf 107764153155652) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 123710025162911) (lf 141304358969537) (lf 8264925054926368129048)))) (node (node (node (node (lf 1106053) (lf 8855446045267516456984) (lf 1106053) (lf 1106053)) (node (lf 1564851) (lf 12013830176) (lf 1564851) (lf 1564851)) (lf 8657838173) (lf 3211529)) (node (node (lf 85771370446980) (lf 8855301933377975222302) (lf 85771370446980) (lf 85771370446980)) (node (lf 17114325151) (lf 90169484083214) (lf 17114325151) (lf 17114325151)) (lf 16040943843) (lf 3162463)) (node (node (lf 8043618171440365453450) (lf 9298275998224501112872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1827023) (lf 1153042460282191964) (lf 1827023) (lf 1827023)) (lf 8389566517) (lf 1116999920575774750)) (node (node (lf 6912598055) (lf 8855446078252865290324) (lf 6912598055) (lf 6912598055)) (node (lf 14967087323) (lf 129757137371228) (lf 14967087323) (lf 14967087323)) (lf 70927023726687) (lf 1117010368419266646))) (node (node (node (lf 4630585349) (lf 6862945485923151052828) (lf 4630585349) (lf 4630585349)) (node (lf 8120639513) (lf 120958292394076) (lf 8120639513) (lf 8120639513)) (lf 15772442787) (lf 3359007)) (node (node (lf 1237139) (lf 8264925063722461151272) (lf 1237139) (lf 1237139)) (node (lf 1728707) (lf 999883789067599898) (lf 1728707) (lf 1728707)) (lf 110621361578709332567638062) (lf 3252619)) (node (node (lf 52229017165851) (lf 9150666020136072118318) (lf 52229017165851) (lf 52229017165851)) (node (lf 5839167571) (lf 103365100027918) (lf 5839167571) (lf 5839167571)) (lf 2089207) (lf 109964250431534)) (node (node (lf 828755251310133384) (lf 9372081019704308629600) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12839366271999406669852) (lf 15839232104) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841401) (lf 1135033563021803622))) (node (node (node (lf 4764852231) (lf 9371783744745506291740) (lf 4764852231) (lf 4764852231)) (node (lf 855787295844221082) (lf 5682236760618164142088) (lf 855787295844221082) (lf 855787295844221082)) (lf 1099008066820014244) (lf 3506487)) (node (node (lf 14295670937) (lf 1008916278968844328) (lf 14295670937) (lf 14295670937)) (node (lf 12027736546106338197510) (lf 108862658150470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9372022478413690945710) (lf 3539327)) (node (node (lf 18144022470681) (lf 9150593972437638709312) (lf 18144022470681) (lf 18144022470681)) (node (lf 16443416773) (lf 1071960075742855194) (lf 16443416773) (lf 16443416773)) (lf 16980599019) (lf 1008911878976176192)) (node (node (lf 130853629116558) (lf 135798813687816) (lf 130853629116558) (lf 130853629116558)) (lf 1826911) (lf 70926621089889) (lf 8264852997332330070040))) (node (node (node (lf 1188972293469052934) (lf 9298239962830412316700) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362592315) (lf 891802895300214792) (lf 4362592315) (lf 4362592315)) (lf 66527500754985) (lf 3260743)) (node (node (lf 10671546503) (lf 9150548923247225389096) (lf 10671546503) (lf 10671546503)) (node (lf 1794255) (lf 990899679557025860) (lf 1794255) (lf 1794255)) (lf 2007219) (lf 109964250284060)) (node (node (lf 15235080355) (lf 1117015866312949856) (lf 15235080355) (lf 15235080355)) (node (lf 5839167513) (lf 130854501072928) (lf 5839167513) (lf 5839167513)) (lf 139105067049149) (lf 131954818703472)) (node (node (lf 1532083) (lf 135802974732358) (lf 1532083) (lf 1532083)) (lf 122610245099679) (lf 141304224751841) (lf 8265006119719660945432)))) (node (node (node (node (lf 1597573) (lf 8855464059666025971736) (lf 1597573) (lf 1597573)) (node (lf 1564823) (lf 135802974158880) (lf 1564823) (lf 1564823)) (lf 15101321437) (lf 3326217)) (node (node (lf 1216014783430647814) (lf 1117002669354844190) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 141300197744829) (lf 990869992743075854) (lf 141300197744829) (lf 141300197744829)) (lf 139104127639781) (lf 3342687)) (node (node (lf 1279072873855819802) (lf 8265006131814288850990) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16040714439) (lf 1153043559793819742) (lf 16040714439) (lf 16040714439)) (lf 16712114357) (lf 109964250382376)) (node (node (lf 15503532199) (lf 9298239993616737894484) (lf 15503532199) (lf 15503532199)) (node (lf 14967070931) (lf 1071964476071067716) (lf 14967070931) (lf 14967070931)) (lf 141304358985951) (lf 1035951072684589152))) (node (node (node (lf 13221568645) (lf 8486258964412544385052) (lf 13221568645) (lf 13221568645)) (node (lf 16711622837) (lf 693631317556019208) (lf 16711622837) (lf 16711622837)) (lf 130307497681093) (lf 3244321)) (node (node (lf 14161240211) (lf 9297942731852075089960) (lf 14161240211) (lf 14161240211)) (node (lf 1459212463387459588) (lf 1153006176398475290) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 132507192058031) (lf 3449251)) (node (node (lf 52228882915343) (lf 1144024268595511348) (lf 52228882915343) (lf 52228882915343)) (node (lf 14295916691) (lf 990895281644732430) (lf 14295916691) (lf 14295916691)) (lf 8658034793) (lf 1116988374428614702)) (node (node (lf 101166412497032) (lf 9150666050922397696102) (lf 101166412497032) (lf 101166412497032)) (node (lf 123709890978005) (lf 8781641078763290329156) (lf 123709890978005) (lf 123709890978005)) (lf 70927023808625) (lf 1135039060579942512))) (node (node (node (lf 10134560903) (lf 9150449837458353291292) (lf 10134560903) (lf 10134560903)) (node (lf 106115557187765) (lf 7231763262812585050120) (lf 106115557187765) (lf 106115557187765)) (lf 131407143526599) (lf 3350935)) (node (node (lf 954848893111255172) (lf 1117002670025932840) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8486466157489772093634) (lf 15839035532) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8657969257) (lf 878307490654584856)) (node (node (lf 53328528793625) (lf 9298239982621621616704) (lf 53328528793625) (lf 53328528793625)) (node (lf 6376054855) (lf 8781641055673546145818) (lf 6376054855) (lf 6376054855)) (lf 17114816731) (lf 1080971125838446656)) (node (node (lf 925743) (lf 135799216635918) (lf 925743) (lf 925743)) (lf 52232641437727) (lf 116061638510494949099438144) (lf 900812294651707416))) (node (node (node (lf 92919001325703) (lf 6420223629252828135454) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228341791) (lf 990895281242079240) (lf 4228341791) (lf 4228341791)) (lf 66528037642281) (lf 3195211)) (node (node (lf 2214797321) (lf 9150593959243499175976) (lf 2214797321) (lf 2214797321)) (node (lf 1925315) (lf 1071964472849842244) (lf 1925315) (lf 1925315)) (lf 2056419) (lf 1116999920441557020)) (node (node (lf 125906229469349) (lf 1080989268317175908) (lf 125906229469349) (lf 125906229469349)) (node (lf 8120967253) (lf 129755525972000) (lf 8120967253) (lf 8120967253)) (lf 141304224653501) (lf 139651399639166)) (node (node (lf 103916265447589) (lf 12013633640) (lf 103916265447589) (lf 103916265447589)) (lf 8265145767599913156766) (lf 141303956250817) (lf 954873082366558232)))) (node (node (node (node (lf 1597575) (lf 9150666008041444212760) (lf 1597575) (lf 1597575)) (node (lf 2023575) (lf 15839158436) (lf 2023575) (lf 2023575)) (lf 140752589668572) (lf 3260687)) (node (node (lf 11745222791) (lf 9150593953745941037086) (lf 11745222791) (lf 11745222791)) (node (lf 140750441922748) (lf 1071934786035892238) (lf 140750441922748) (lf 140750441922748)) (lf 138554573168874) (lf 3309929)) (node (node (lf 14832345243) (lf 1117002670428586030) (lf 14832345243) (lf 14832345243)) (node (lf 16040714383) (lf 130857722544238) (lf 16040714383) (lf 16040714383)) (lf 16443547861) (lf 1035935127954047016)) (node (node (lf 15503581351) (lf 8855473100950141190230) (lf 15503581351) (lf 15503581351)) (node (lf 16846119067) (lf 1071965575582695494) (lf 16846119067) (lf 16846119067)) (lf 140204578824383) (lf 1135030260728823904))) (node (node (node (lf 1351813) (lf 900815593455075356) (lf 1351813) (lf 1351813)) (node (lf 12416524441) (lf 882782501905924104) (lf 12416524441) (lf 12416524441)) (lf 134706081079461) (lf 3260715)) (node (node (lf 12147990675) (lf 9371783751342576058408) (lf 12147990675) (lf 12147990675)) (node (lf 117111478853765) (lf 108861046964256) (lf 117111478853765) (lf 117111478853765)) (lf 140203773485231) (lf 3375485)) (node (node (lf 122608365592731) (lf 9298239979323086733370) (lf 122608365592731) (lf 122608365592731)) (node (lf 1744981) (lf 1153024868230365198) (lf 1744981) (lf 1744981)) (lf 1153058410315284664) (lf 1080971125033140276)) (node (node (lf 385039) (lf 9372063014101892137072) (lf 385039) (lf 385039)) (node (lf 123709890928797) (lf 8781650099156684619868) (lf 123709890928797) (lf 123709890928797)) (lf 70927023743041) (lf 1144050657881211000))) (node (node (node (lf 11208351879) (lf 9150539909450900865052) (lf 11208351879) (lf 11208351879)) (node (lf 139101174472885) (lf 1062934183581794312) (lf 139101174472885) (lf 139101174472885)) (lf 1108012517094375590) (lf 3178821)) (node (node (lf 954862087519273092) (lf 8855392010868080934952) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 13490512069) (lf 108864268763206) (lf 13490512069) (lf 13490512069)) (lf 17248952559) (lf 963877532842246168)) (node (node (lf 53330676293657) (lf 9372081002112122585152) (lf 53330676293657) (lf 53330676293657)) (node (lf 122609976533143) (lf 108862657576992) (lf 122609976533143) (lf 122609976533143)) (lf 9372081034554964132026) (lf 1135014321366990912)) (node (node (lf 532521) (lf 16577036320) (lf 532521) (lf 532521)) (lf 123710025195735) (lf 141304359002337) (lf 8412471985918548705304))) (node (node (node (lf 11342651529) (lf 8855193846986918133790) (lf 11342651529) (lf 11342651529)) (node (lf 12953575599) (lf 1153024867827712008) (lf 12953575599) (lf 12953575599)) (lf 13282196226605860028456) (lf 3211609)) (node (node (lf 101165338640520) (lf 8855464068462118993960) (lf 101165338640520) (lf 101165338640520)) (node (lf 1053962173398139018) (lf 108861047242822) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 1859763) (lf 783713205909569566)) (node (node (lf 1026919682362613922) (lf 1117024662405972080) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1549304248956272724) (lf 129757136781344) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139104664395965) (lf 1008922877850550356)) (node (node (lf 16443220149) (lf 130853897338990) (lf 16443220149) (lf 16443220149)) (lf 9371950412022486253726) (lf 9482770506747171700928) (lf 1117002668952191000))))) (node (node (node (node (node (lf 155653) (lf 8265105198911463276568) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 135799215751182) (lf 1515687) (lf 1515687)) (lf 8657838175) (lf 3547567)) (node (node (lf 1155211) (lf 9297942726354516951070) (lf 1155211) (lf 1155211)) (node (lf 17114325179) (lf 999873891047030792) (lf 17114325179) (lf 17114325179)) (lf 16040960235) (lf 3244381)) (node (node (lf 6862900449933387776138) (lf 9150666016837537234984) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6375989263) (lf 120955675148380) (lf 6375989263) (lf 6375989263)) (lf 8121131093) (lf 1008893187278503966)) (node (node (lf 1368103) (lf 1144052857240010876) (lf 1368103) (lf 1368103)) (node (lf 6376104027) (lf 12617810024) (lf 6376104027) (lf 6376104027)) (lf 9445872513899808129212) (lf 1008923973604081750))) (node (node (node (lf 1597587) (lf 8264852999531353325596) (lf 1597587) (lf 1597587)) (node (lf 4362543129) (lf 16577822908) (lf 4362543129) (lf 4362543129)) (lf 15369789603) (lf 3277083)) (node (node (lf 1171593) (lf 9372080983420424912926) (lf 1171593) (lf 1171593)) (node (lf 680003) (lf 882790198755754010) (lf 680003) (lf 680003)) (lf 62129856897071) (lf 3482023)) (node (node (lf 990895282651873420) (lf 9298167915131978907694) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1974473) (lf 90169483198478) (lf 1974473) (lf 1974473)) (lf 974951) (lf 1144021519011135528)) (node (node (lf 7046766601) (lf 9372026976508780085344) (lf 7046766601) (lf 7046766601)) (node (lf 68725987057693) (lf 122058408001630) (lf 68725987057693) (lf 68725987057693)) (lf 9445881518900173848766) (lf 1135032463510175844))) (node (node (node (lf 1543577607) (lf 8855274910680699322396) (lf 1543577607) (lf 1543577607)) (node (lf 105016045559963) (lf 129751768432648) (lf 105016045559963) (lf 105016045559963)) (lf 1062975421309026468) (lf 3359031)) (node (node (lf 14295474329) (lf 9150449844055423057960) (lf 14295474329) (lf 14295474329)) (node (lf 1026937276495052932) (lf 130851279847456) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 999903581552459926) (lf 1135017070146060352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 134705007206597) (lf 103364428038170) (lf 134705007206597) (lf 134705007206597)) (lf 8389615675) (lf 109964250579008)) (node (node (lf 131404458745999) (lf 98417297653768) (lf 131404458745999) (lf 131404458745999)) (lf 1135030266232520860) (lf 70926889525345) (lf 8264843990133075312664))) (node (node (node (lf 1122313) (lf 8855473069064303984668) (lf 1122313) (lf 1122313)) (node (lf 1135011022429913244) (lf 990866690986475528) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 57731273498665) (lf 3342661)) (node (node (lf 10268893319) (lf 8412679160297501147176) (lf 10268893319) (lf 10268893319)) (node (lf 745551) (lf 130854501318766) (lf 745551) (lf 745551)) (lf 2056437) (lf 711654512359882780)) (node (node (lf 1335331) (lf 1080981571735781462) (lf 1335331) (lf 1335331)) (node (lf 9076798001593970114710) (lf 120958896275488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224768189) (lf 123158725681248)) (node (node (lf 434227) (lf 135802840514628) (lf 434227) (lf 434227)) (lf 140202833862863) (lf 141304358904001) (lf 8855220865286147522584)))) (node (node (node (node (lf 1138821) (lf 9150593950447406153752) (lf 1138821) (lf 1138821)) (node (lf 1466535) (lf 16577232928) (lf 1466535) (lf 1466535)) (lf 6510321697) (lf 3227913)) (node (node (lf 1171471) (lf 963880282023968798) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 103363623616526) (lf 1581121) (lf 1581121)) (lf 16846282987) (lf 3211615)) (node (node (lf 8043618172539877081226) (lf 9372062974519473537064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1958095) (lf 122055186776158) (lf 1958095) (lf 1958095)) (lf 16980582645) (lf 1144001176099864606)) (node (node (lf 11342766243) (lf 9150593983432754987092) (lf 11342766243) (lf 11342766243)) (node (lf 14832853203) (lf 990899682778251332) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747966) (lf 1135024766928781398))) (node (node (node (lf 9463472261) (lf 900812294920142876) (lf 9463472261) (lf 9463472261)) (node (lf 12953526453) (lf 135804450832476) (lf 12953526453) (lf 12953526453)) (lf 8634112179769926238370) (lf 3440927)) (node (node (lf 1269907) (lf 8412499016312405999656) (lf 1269907) (lf 1269907)) (node (lf 1859779) (lf 84671791431706) (lf 1859779) (lf 1859779)) (lf 132507192090855) (lf 3375481)) (node (node (lf 52229017165839) (lf 9298239972726016966702) (lf 52229017165839) (lf 52229017165839)) (node (lf 102157552558725185994768402) (lf 891802895702867982) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2023655) (lf 1008913530592428078)) (node (node (lf 101166412513444) (lf 8855473108646722584676) (lf 101166412513444) (lf 101166412513444)) (node (lf 12839492374438441861148) (lf 140750105870440) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023841393) (lf 1117024658312331376))) (node (node (node (lf 4764917767) (lf 900825489059872796) (lf 4764917767) (lf 4764917767)) (node (lf 1126004373065261234) (lf 639585916024897544) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1892455) (lf 3522871)) (node (node (lf 14295474309) (lf 1026930677478359080) (lf 14295474309) (lf 14295474309)) (node (lf 127008023060679) (lf 120957286056028) (lf 127008023060679) (lf 127008023060679)) (lf 1974385) (lf 3309953)) (node (node (lf 35736342749213) (lf 9298167925027583557696) (lf 35736342749213) (lf 35736342749213)) (node (lf 1098999269653364932) (lf 8191237158922709663770) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599003) (lf 1008913531800387648)) (node (node (lf 130854635823246) (lf 78074721230862) (lf 130854635823246) (lf 130854635823246)) (lf 69825498701911) (lf 70926621089857) (lf 9150296712871999160344))) (node (node (node (lf 1188972293469052932) (lf 9372026939125384740892) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362592303) (lf 129753379045384) (lf 4362592303) (lf 4362592303)) (lf 66528037642341) (lf 3293511)) (node (node (lf 14429708439) (lf 8412724196293774934056) (lf 14429708439) (lf 14429708439)) (node (lf 1925327) (lf 999906878811783236) (lf 1925327) (lf 1925327)) (lf 2023651) (lf 954848892238331932)) (node (node (lf 1017911383462019235) (lf 1135030264822464608) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8120967255) (lf 140750105870368) (lf 8120967255) (lf 8120967255)) (lf 141304224719085) (lf 136352864755832)) (node (node (lf 1466531) (lf 120958292688988) (lf 1466531) (lf 1466531)) (lf 140202699612319) (lf 141304224751809) (lf 8855301930079440338968)))) (node (node (node (node (lf 1138823) (lf 9150611964845915668504) (lf 1138823) (lf 1138823)) (node (lf 2023615) (lf 120958292295712) (lf 2023615) (lf 2023615)) (lf 141302345490653) (lf 3162383)) (node (node (lf 1216014783430770703) (lf 1144024267119116318) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106115624304824) (lf 999877191997833230) (lf 106115624304824) (lf 106115624304824)) (lf 139104396091621) (lf 3514795)) (node (node (lf 156136825421853) (lf 8855301942174068244526) (lf 156136825421853) (lf 156136825421853)) (node (lf 13893165199) (lf 15838838888) (lf 13893165199) (lf 13893165199)) (lf 16980549861) (lf 963877533915988008)) (node (node (lf 11745419427) (lf 9372026969911710318676) (lf 11745419427) (lf 11745419427)) (node (lf 16846151899) (lf 1153029269363884100) (lf 16846151899) (lf 16846151899)) (lf 141304358887647) (lf 1080987068958376032))) (node (node (node (lf 1155205) (lf 8855193845887406506012) (lf 1155205) (lf 1155205)) (node (lf 12953526441) (lf 76974941011976) (lf 12953526441) (lf 12953526441)) (lf 130307497681061) (lf 3277089)) (node (node (lf 10537345171) (lf 9371729708147047514152) (lf 10537345171) (lf 10537345171)) (node (lf 1459221259480481796) (lf 11007000608) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 140203907735759) (lf 3473785)) (node (node (lf 86441664369572614550765582) (lf 1135017069743407162) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14698602707) (lf 999902480899489806) (lf 14698602707) (lf 14698602707)) (lf 113643749955258445950943288) (lf 1116999921649516590)) (node (node (lf 483375) (lf 9298240003512342544486) (lf 483375) (lf 483375)) (node (lf 139103322218715) (lf 129755526266948) (lf 139103322218715) (lf 139103322218715)) (lf 70927023808609) (lf 1144046259834699888))) (node (node (node (lf 11208302727) (lf 1080973872201596956) (lf 11208302727) (lf 11208302727)) (node (lf 106115557187741) (lf 7305550239107557474312) (lf 106115557187741) (lf 106115557187741)) (lf 131407143297191) (lf 3408193)) (node (node (lf 954862087519273106) (lf 7896161319033439420456) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 7896134315035445444742) (lf 130852890706030) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1657395039200723048) (lf 109961364463640)) (node (node (lf 53330676293663) (lf 9372026958916594040896) (lf 53330676293663) (lf 53330676293663)) (node (lf 122609976631495) (lf 8781650062872800903194) (lf 122609976631495) (lf 122609976631495)) (lf 17114816699) (lf 1116998270033264704)) (node (node (lf 4362461225) (lf 9395658784) (lf 4362461225) (lf 4362461225)) (lf 69825364418591) (lf 116061638501487749844697152) (lf 7822176175558769311768))) (node (node (node (lf 110511187370119) (lf 7084306415907579953182) (lf 110511187370119) (lf 110511187370119)) (node (lf 8523341883) (lf 999902480496836616) (lf 8523341883) (lf 8523341883)) (lf 13282160193960349040680) (lf 3293515)) (node (node (lf 3825410057) (lf 9298167911833444024360) (lf 3825410057) (lf 3825410057)) (node (lf 1925339) (lf 1153029266142658628) (lf 1925339) (lf 1925339)) (lf 2056403) (lf 1134992877333479452)) (node (node (lf 125905424130181) (lf 1117018065336205412) (lf 125905424130181) (lf 125905424130181)) (node (lf 6510256153) (lf 108858631045152) (lf 6510256153) (lf 6510256153)) (lf 141304224522429) (lf 139651400097918)) (node (node (lf 12685090997) (lf 16577036392) (lf 12685090997) (lf 12685090997)) (lf 9371954918371161194654) (lf 141303956119745) (lf 963880281621315608)))) (node (node (node (node (lf 1204363) (lf 9298239960631389061144) (lf 1204363) (lf 1204363)) (node (lf 9076653869361316282518) (lf 130853897535598) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6913040483) (lf 3293455)) (node (node (lf 11745353871) (lf 9298167906335885885470) (lf 11745353871) (lf 11745353871)) (node (lf 140750441922744) (lf 1152999579328708622) (lf 140750441922744) (lf 140750441922744)) (lf 138554371817700) (lf 3211631)) (node (node (lf 121508719730843) (lf 1144024268192858158) (lf 121508719730843) (lf 121508719730843)) (node (lf 1843407) (lf 140753327194240) (lf 1843407) (lf 1843407)) (lf 16443547829) (lf 1080956278874701864)) (node (node (lf 15503515783) (lf 9372081014206750490710) (lf 15503515783) (lf 15503515783)) (node (lf 9224371956933029675162) (lf 1153030368875511878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140203773386943) (lf 1135030264486920288))) (node (node (node (lf 1613957) (lf 8855220867485170778140) (lf 1613957) (lf 1613957)) (node (lf 16711622825) (lf 891789701160681480) (lf 16711622825) (lf 16711622825)) (lf 130307497435301) (lf 3309873)) (node (node (lf 14295474323) (lf 900825489865179176) (lf 14295474323) (lf 14295474323)) (node (lf 125907571875973) (lf 120955675050016) (lf 125907571875973) (lf 125907571875973)) (lf 140203773452463) (lf 3391869)) (node (node (lf 122606218043535) (lf 963880284305670208) (lf 122606218043535) (lf 122606218043535)) (node (lf 6241820741) (lf 8191237152325639897102) (lf 6241820741) (lf 6241820741)) (lf 136905708437688) (lf 1116999922052169780)) (node (node (lf 909359) (lf 9372081028500401651824) (lf 909359) (lf 909359)) (node (lf 139103322218653) (lf 129757136879708) (lf 139103322218653) (lf 139103322218653)) (lf 70927023611969) (lf 1144052853146370172))) (node (node (node (lf 13355835527) (lf 9298113862040845713436) (lf 13355835527) (lf 13355835527)) (node (lf 139101174472861) (lf 8781343808202534502408) (lf 139101174472861) (lf 139101174472861)) (lf 1108016365720617126) (lf 3195205)) (node (node (lf 5838675991) (lf 9150539916047970631720) (lf 5838675991) (lf 5838675991)) (node (lf 110514274869385) (lf 120958896668764) (lf 110514274869385) (lf 110514274869385)) (lf 17248952557) (lf 1008889888743620632)) (node (node (lf 10625756950164884652056) (lf 1008922878186094676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1108007568553951430) (lf 120957285662752) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072701) (lf 1144021520621748288)) (node (node (lf 925737) (lf 12013830284) (lf 925737) (lf 925737)) (lf 140202833862875) (lf 141304359002305) (lf 8486258962213521129496))) (node (node (node (lf 13490135177) (lf 7084333437505344225310) (lf 13490135177) (lf 13490135177)) (node (lf 12953575583) (lf 8117459179931387346952) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3227993)) (node (node (lf 1269787) (lf 9150611973642008690728) (lf 1269787) (lf 1269787)) (node (lf 6375989319) (lf 129755660779590) (lf 6375989319) (lf 6375989319)) (lf 1728691) (lf 864777999202385950)) (node (node (lf 1026913085091496068) (lf 1135039060915486832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1549291054145634328) (lf 122052770775072) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 139104127525053) (lf 1080980471888609364)) (node (node (lf 9002857885867424759972) (lf 135805659086958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1843297) (lf 9482770506746634698944) (lf 1144024266716463128))))) (node (node (node (node (node (lf 286725) (lf 9150548914451132366872) (lf 286725) (lf 286725)) (node (lf 1515671) (lf 98417297702926) (lf 1515671) (lf 1515671)) (lf 6510338081) (lf 3383707)) (node (node (lf 1171595) (lf 900825489194090526) (lf 1171595) (lf 1171595)) (node (lf 12819226783) (lf 693632417336082446) (lf 12819226783) (lf 12819226783)) (lf 15906726115) (lf 3277149)) (node (node (lf 8043492070650799079562) (lf 9298239969427482083368) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7449731087) (lf 129757137174620) (lf 7449731087) (lf 7449731087)) (lf 8121131061) (lf 1080950781316562974)) (node (node (lf 3154452519) (lf 8265105231896812109908) (lf 3154452519) (lf 3154452519)) (node (lf 6241869851) (lf 15839232164) (lf 6241869851) (lf 6241869851)) (lf 9445872510601273245884) (lf 1008923977362178134))) (node (node (node (lf 1597603) (lf 8855148809891132719132) (lf 1597603) (lf 1597603)) (node (lf 8120705081) (lf 1153029268759904324) (lf 8120705081) (lf 8120705081)) (lf 15772475619) (lf 3375389)) (node (node (lf 1155209) (lf 900815594260381736) (lf 1155209) (lf 1155209)) (node (lf 1614019) (lf 891797398010511386) (lf 1614019) (lf 1614019)) (lf 69826572574767) (lf 3391859)) (node (node (lf 1302559) (lf 8855473078959908634670) (lf 1302559) (lf 1302559)) (node (lf 1974497) (lf 103363622731790) (lf 1974497) (lf 1974497)) (lf 974935) (lf 878307492130979886)) (node (node (lf 92919941079177) (lf 9298276029010826690656) (lf 92919941079177) (lf 92919941079177)) (node (lf 68725718556701) (lf 129757271785566) (lf 68725718556701) (lf 68725718556701)) (lf 9408965512754617893054) (lf 1080990367493259366))) (node (node (node (lf 2617319431) (lf 9150422815860589019164) (lf 2617319431) (lf 2617319431)) (node (lf 138001528627387) (lf 1071933686255829000) (lf 138001528627387) (lf 138001528627387)) (lf 1099004218327990436) (lf 3408183)) (node (node (lf 12147957893) (lf 9298023796645367906344) (lf 12147957893) (lf 12147957893)) (node (lf 12027736550504854511682) (lf 140746884644896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9372026984762365821102) (lf 3408255)) (node (node (lf 999903581552459918) (lf 1144024269400817728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14832804037) (lf 882808891392950298) (lf 14832804037) (lf 14832804037)) (lf 8523833403) (lf 954870336271843392)) (node (node (lf 104465350049934) (lf 1112497968739041288) (lf 104465350049934) (lf 104465350049934)) (lf 1135028616763703452) (lf 70926889525313) (lf 7822131139562495524888))) (node (node (node (lf 1188963496369373188) (lf 9298194926834138529820) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1135012671898681500) (lf 129751499145224) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 66528037642343) (lf 3162439)) (node (node (lf 14429659287) (lf 8486466136592473571368) (lf 14429659287) (lf 14429659287)) (node (lf 1486246157188972610) (lf 140750105968768) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007267) (lf 864776899690758172)) (node (node (lf 11208532131) (lf 1117010368754810966) (lf 11208532131) (lf 11208532131)) (node (lf 6510272597) (lf 122058407919648) (lf 6510272597) (lf 6510272597)) (lf 139105067180253) (lf 125357748936804)) (node (node (lf 483379) (lf 108861046964275) (lf 483379) (lf 483379)) (lf 140202833862815) (lf 141304358772929) (lf 9150368770466037219352)))) (node (node (node (node (lf 1204357) (lf 9298167903037351002136) (lf 1204357) (lf 1204357)) (node (lf 1466519) (lf 107764152565792) (lf 1466519) (lf 1466519)) (lf 70925010313249) (lf 3260681)) (node (node (lf 1215997190170861574) (lf 1008916278297755678) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8657575969) (lf 882783601685987342) (lf 8657575969) (lf 8657575969)) (lf 1126030764565946594) (lf 3277151)) (node (node (lf 1286173) (lf 9372080988917983051816) (lf 1286173) (lf 1286173)) (node (lf 1695887) (lf 129757271392350) (lf 1695887) (lf 1695887)) (lf 16712114405) (lf 783718703467708456)) (node (node (lf 11745435815) (lf 8855473099850629562452) (lf 11745435815) (lf 11745435815)) (node (lf 16846135515) (lf 999906882033008708) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634616894) (lf 1144031962425442390))) (node (node (node (lf 1122437) (lf 7822176177757792567324) (lf 1122437) (lf 1122437)) (node (lf 12416622761) (lf 140754065293416) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 3178785)) (node (node (lf 1728659) (lf 8855220874082240544808) (lf 1728659) (lf 1728659)) (node (lf 1613893) (lf 129752707989530) (lf 1613893) (lf 1613893)) (lf 140203907735787) (lf 3408249)) (node (node (lf 52231030448159) (lf 9298276001523035996206) (lf 52231030448159) (lf 52231030448159)) (node (lf 14430150867) (lf 129753379094542) (lf 14430150867) (lf 14430150867)) (lf 2023639) (lf 1080959577409585198)) (node (node (lf 92919873962120) (lf 9150621013826612281444) (lf 92919873962120) (lf 92919873962120)) (node (lf 12839492372788973043740) (lf 130857722937454) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841377) (lf 1117024662070427760))) (node (node (node (lf 4765048839) (lf 7896071240443822080028) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150620029082) (lf 738668413341253640) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 61029942616135) (lf 3359035)) (node (node (lf 14295670941) (lf 1035937876733116456) (lf 14295670941) (lf 14295670941)) (node (lf 127007083520135) (lf 122056797683806) (lf 127007083520135) (lf 127007083520135)) (lf 7584211049) (lf 711652313336627224)) (node (node (lf 53328528793629) (lf 9371954901322555981888) (lf 53328528793629) (lf 53328528793629)) (node (lf 1761367) (lf 8781532969282489057306) (lf 1761367) (lf 1761367)) (lf 16980598971) (lf 1035935129564659776)) (node (node (lf 385065) (lf 98415821291534) (lf 385065) (lf 385065)) (lf 53332690001951) (lf 70926620958785) (lf 6420223625954293252120))) (node (node (node (lf 10268778631) (lf 9298275991627431346204) (lf 10268778631) (lf 10268778631)) (node (lf 4362592287) (lf 882808890184990728) (lf 4362592287) (lf 4362592287)) (lf 62129454227497) (lf 3342663)) (node (node (lf 14429642887) (lf 8486511172588747358248) (lf 14429642887) (lf 14429642887)) (node (lf 1695883) (lf 107761535615044) (lf 1695883) (lf 1695883)) (lf 2023635) (lf 1008892087766876188)) (node (node (lf 125905424130211) (lf 1144037464077221984) (lf 125905424130211) (lf 125905424130211)) (node (lf 6510272537) (lf 999906875724562464) (lf 6510272537) (lf 6510272537)) (lf 141304224719037) (lf 136352865214584)) (node (node (lf 1466515) (lf 135804451127388) (lf 1466515) (lf 1466515)) (lf 140202699579551) (lf 141304224686273) (lf 9150449835259330035736)))) (node (node (node (node (lf 1204359) (lf 8855473066865280729112) (lf 1204359) (lf 1204359)) (node (lf 1368215) (lf 16576741408) (lf 1368215) (lf 1368215)) (lf 17248821471) (lf 3211535)) (node (node (lf 9961593105864873598982) (lf 8855392005370522796062) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1153027620231151800) (lf 78074721665038) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1135039063399416036) (lf 3457381)) (node (node (lf 10537361549) (lf 1008916279371497518) (lf 10537361549) (lf 10537361549)) (node (lf 16040845519) (lf 130851279847528) (lf 16040845519) (lf 16040845519)) (lf 16980549845) (lf 1008898684836642856)) (node (node (lf 15503515811) (lf 8855446079352376918102) (lf 15503515811) (lf 15503515811)) (node (lf 14967070875) (lf 999907981544636486) (lf 14967070875) (lf 14967070875)) (lf 141304358887615) (lf 1117015862219309152))) (node (node (node (lf 11074117765) (lf 9297915703657241051164) (lf 11074117765) (lf 11074117765)) (node (lf 12953526425) (lf 90169349832712) (lf 12953526425) (lf 12953526425)) (lf 125909316706469) (lf 3195179)) (node (node (lf 12147957907) (lf 7822257249148155150376) (lf 12147957907) (lf 12147957907)) (node (lf 11953940565910645915652) (lf 12617613344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 140203907735727) (lf 3187075)) (node (node (lf 87421577519247) (lf 1144024268998164538) (lf 87421577519247) (lf 87421577519247)) (node (lf 14430134419) (lf 129754989707278) (lf 14430134419) (lf 14430134419)) (lf 140754200477940) (lf 1135014320159031342)) (node (node (lf 1342130966965370914) (lf 9298276032309361573990) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 139103053766869) (lf 1153051260133310532) (lf 139103053766869) (lf 139103053766869)) (lf 70927023808577) (lf 1135043454868357240))) (node (node (node (lf 13355786375) (lf 1135017067730141212) (lf 13355786375) (lf 13355786375)) (node (lf 139100906021045) (lf 8117206978352254140424) (lf 139100906021045) (lf 139100906021045)) (lf 1108016365720846534) (lf 3522881)) (node (node (lf 954862087250788484) (lf 8265096200508301541416) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8486430125394151096454) (lf 140748495356032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 141303419363565) (lf 109964250251288)) (node (node (lf 35736342732825) (lf 9298276011418640646208) (lf 35736342732825) (lf 35736342732825)) (node (lf 122609976631447) (lf 12617809952) (lf 122609976631447) (lf 122609976631447)) (lf 16846250171) (lf 1116999922857476160)) (node (node (lf 7583686697) (lf 12013633568) (lf 7583686697) (lf 7583686697)) (lf 105785658228184424664186958) (lf 141304359002361) (lf 7895963151853741735960))) (node (node (node (lf 13490004101) (lf 900812295054360606) (lf 13490004101) (lf 13490004101)) (node (lf 8523341855) (lf 129754989658120) (lf 8523341855) (lf 8523341855)) (lf 13282196222757368004648) (lf 3162451)) (node (node (lf 10268893321) (lf 9371954888128416448552) (lf 10268893321) (lf 10268893321)) (node (lf 1794187) (lf 990900779068653638) (lf 1794187) (lf 1794187)) (lf 2056371) (lf 1135014318951071772)) (node (node (lf 125906229436549) (lf 1080990367828803686) (lf 125906229436549) (lf 125906229436549)) (node (lf 8120868889) (lf 999920069864292384) (lf 8120868889) (lf 8120868889)) (lf 139104664527069) (lf 963886881576763476)) (node (node (lf 12416622757) (lf 15839158412) (lf 12416622757) (lf 12416622757)) (lf 9371954918371161129118) (lf 141303419248833) (lf 1008916277895102488)))) (node (node (node (node (lf 1335435) (lf 9298275989428408090648) (lf 1335435) (lf 1335435)) (node (lf 4362543157) (lf 140749502185600) (lf 4362543157) (lf 4362543157)) (lf 7181492323) (lf 3326223)) (node (node (lf 13892837519) (lf 9371954882630858309662) (lf 13892837519) (lf 13892837519)) (node (lf 140750441906360) (lf 84671790841882) (lf 140750441906360) (lf 140750441906360)) (lf 138554573168868) (lf 3285391)) (node (node (lf 12684861581) (lf 8855392014166615818286) (lf 12684861581) (lf 12684861581)) (node (lf 1974479) (lf 1153052355886841966) (lf 1974479) (lf 1974479)) (lf 16443416757) (lf 1080971124227833896)) (node (node (lf 8486285992611741450374) (lf 8855473106447699329120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810525) (lf 129757137567836) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334) (lf 1144037459983581280))) (node (node (node (lf 13221798021) (lf 9297942725255005323292) (lf 13221798021) (lf 13221798021)) (node (lf 16711622809) (lf 990868892963012616) (lf 16711622809) (lf 16711622809)) (lf 134705543946405) (lf 3375413)) (node (node (lf 14295670931) (lf 8265006128515753967656) (lf 14295670931) (lf 14295670931)) (node (lf 1026937276696404162) (lf 122055186694176) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 140203773255855) (lf 3416479)) (node (node (lf 122608365592719) (lf 1008916280579457088) (lf 122608365592719) (lf 122608365592719)) (node (lf 121510330785989) (lf 8781532962685419290638) (lf 121510330785989) (lf 121510330785989)) (lf 140754200477880) (lf 109964250529850)) (node (node (lf 3154436111) (lf 9372081032898448162936) (lf 3154436111) (lf 3154436111)) (node (lf 139103053717661) (lf 1071986468451106908) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590897) (lf 1144052856904466556))) (node (node (node (lf 13355901063) (lf 8855446047466539712540) (lf 13355901063) (lf 13355901063)) (node (lf 864795044787683484) (lf 90169080545288) (lf 864795044787683484) (lf 864795044787683484)) (lf 9076870067985174806694) (lf 3227973)) (node (node (lf 5838725143) (lf 9298113868637915480104) (lf 5838725143) (lf 5838725143)) (node (lf 13490512009) (lf 122058408296542) (lf 13490512009) (lf 13490512009)) (lf 140753663541484) (lf 1008913529116033048)) (node (node (lf 10625756967207516225564) (lf 1080980472224153684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1108007568553951382) (lf 15839035424) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1711438235534573684) (lf 116561655914580)) (node (node (lf 925761) (lf 16577233036) (lf 925761) (lf 925761)) (lf 123710025195679) (lf 141304358969585) (lf 8855193843688383250456))) (node (node (node (lf 13490266249) (lf 900815593589293086) (lf 13490266249) (lf 13490266249)) (node (lf 17114341567) (lf 8191246156226359771144) (lf 17114341567) (lf 17114341567)) (lf 909419) (lf 3277145)) (node (node (lf 32437673631771) (lf 8855473075661373751336) (lf 32437673631771) (lf 32437673631771)) (node (lf 7449731143) (lf 1071965572361470022) (lf 7449731143) (lf 7449731143)) (lf 9224480056518695862450) (lf 109961767116830)) (node (node (lf 8412526037914533249156) (lf 1144046260170244208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1549304248956272664) (lf 15838543904) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445872513900345131228) (lf 1117009268907638868)) (node (node (lf 93696104730989123072213014) (lf 140749501988992) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510338141) (lf 9482770504547611443392) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 155655) (lf 8486511163792654336024) (lf 155655) (lf 155655)) (node (lf 2023609) (lf 135800693047310) (lf 2023609) (lf 2023609)) (lf 70925010329633) (lf 3178761)) (node (node (lf 1269899) (lf 8265006123018195828766) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 78074721075214) (lf 17114325167) (lf 17114325167)) (lf 16846266603) (lf 3342685)) (node (node (lf 8043618172539944263818) (lf 9372026945722454507560) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1695943) (lf 1071977666989375580) (lf 1695943) (lf 1695943)) (lf 8389566549) (lf 1080971123556745246)) (node (node (lf 6912548903) (lf 9150548947436481200212) (lf 6912548903) (lf 6912548903)) (node (lf 6376087579) (lf 140750106165376) (lf 6376087579) (lf 6376087579)) (lf 2089087) (lf 1080981571400237142))) (node (node (node (lf 7158066364012550996100) (lf 6420223628153316507676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8120639529) (lf 1153030368271532102) (lf 8120639529) (lf 8120639529)) (lf 15504007331) (lf 3490077)) (node (node (lf 9530605704) (lf 7822203205952626606120) (lf 9530605704) (lf 9530605704)) (node (lf 1630403) (lf 990876589812842522) (lf 1630403) (lf 1630403)) (lf 110620845065368920025317422) (lf 3539315)) (node (node (lf 18144022454287) (lf 9298194936729743179822) (lf 18144022454287) (lf 18144022454287)) (node (lf 131956429406408) (lf 882783596853854222) (lf 131956429406408) (lf 131956429406408)) (lf 2040055) (lf 109962840858670)) (node (node (lf 101716168319113) (lf 9372063005305799114848) (lf 101716168319113) (lf 101716168319113)) (node (lf 12839492374438441861204) (lf 1071978769722228830) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2105473) (lf 1117019164512288870))) (node (node (node (lf 4764803079) (lf 9297996768450533867548) (lf 4764803079) (lf 4764803079)) (node (lf 138001394393243) (lf 1152998479548645384) (lf 138001394393243) (lf 138001394393243)) (lf 9003074083391570215076) (lf 3424567)) (node (node (lf 14295441541) (lf 9371810772940340330536) (lf 14295441541) (lf 14295441541)) (node (lf 12027664488512300269574) (lf 107763146522692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9372026984762097385646) (lf 3473791)) (node (node (lf 999903581552427150) (lf 8855446067257749012544) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16443482325) (lf 129754989805594) (lf 16443482325) (lf 16443482325)) (lf 17114833147) (lf 963877535526600768)) (node (node (lf 130854635823270) (lf 98415418343432) (lf 130854635823270) (lf 130854635823270)) (lf 1135030266232471708) (lf 70926889394241) (lf 7895918115857467949080))) (node (node (node (lf 1188972292462395396) (lf 9150666010240467468316) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1564735) (lf 103365099978760) (lf 1564735) (lf 1564735)) (lf 62129454243881) (lf 3227975)) (node (node (lf 14429642899) (lf 8855401018067335692328) (lf 14429642899) (lf 14429642899)) (node (lf 1695939) (lf 891820487754694724) (lf 1695939) (lf 1695939)) (lf 2007251) (lf 109961632899100)) (node (node (lf 15235063971) (lf 1144031966519083094) (lf 15235063971) (lf 15235063971)) (node (lf 8120885333) (lf 15839232032) (lf 8120885333) (lf 8120885333)) (lf 139105067180221) (lf 126457260564582)) (node (node (lf 1482931) (lf 108863664783430) (lf 1482931) (lf 1482931)) (lf 140202699612375) (lf 141304224751857) (lf 900825488791437336)))) (node (node (node (node (lf 1335429) (lf 8486529178191163850776) (lf 1335429) (lf 1335429)) (node (lf 1564839) (lf 135802839924768) (lf 1564839) (lf 1564839)) (lf 8657838113) (lf 3293449)) (node (node (lf 1216014782356905990) (lf 1080973872335814686) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11806492703664705568800) (lf 891790800940744718) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104396091627) (lf 3318163)) (node (node (lf 51129505521691) (lf 900825490267832366) (lf 51129505521691) (lf 51129505521691)) (node (lf 14966972615) (lf 1071978766501003358) (lf 14966972615) (lf 14966972615)) (lf 16712114389) (lf 864783496760524840)) (node (node (lf 11342766215) (lf 9150666041026793046100) (lf 11342766215) (lf 11342766215)) (node (lf 14832853147) (lf 129755526955076) (lf 14832853147) (lf 14832853147)) (lf 141304358985967) (lf 1026943873429831776))) (node (node (node (lf 11074084997) (lf 8264898035527627112476) (lf 11074084997) (lf 11074084997)) (node (lf 12416622745) (lf 639588122027474952) (lf 12416622745) (lf 12416622745)) (lf 1603345245998456930) (lf 3211553)) (node (node (lf 14161207443) (lf 9150368779262130241576) (lf 14161207443) (lf 14161207443)) (node (lf 1459221260487139394) (lf 1071941383105658906) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 140203907735783) (lf 3424633)) (node (node (lf 52228882915351) (lf 9372080992216517935150) (lf 52228882915351) (lf 52228882915351)) (node (lf 14698586323) (lf 882808890587643918) (lf 14698586323) (lf 14698586323)) (lf 2039929) (lf 1080971124630487086)) (node (node (lf 101166412513416) (lf 9150666049822886068324) (lf 101166412513416) (lf 101166412513416)) (node (lf 12839492374438441811996) (lf 140753327587456) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841345) (lf 1135039056821846128))) (node (node (node (lf 9597689991) (lf 8265006121918684200988) (lf 9597689991) (lf 9597689991)) (node (lf 1126004372998078618) (lf 846754804398145544) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 108203214782563847118798886) (lf 3391803)) (node (node (lf 810733705035399300) (lf 1080973873006903336) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 127008023044231) (lf 11007000680) (lf 127008023044231) (lf 127008023044231)) (lf 8657969263) (lf 864774700667502616)) (node (node (lf 35736342749209) (lf 9150666030031676768320) (lf 35736342749209) (lf 35736342749209)) (node (lf 6376054867) (lf 8191345245313766752282) (lf 6376054867) (lf 6376054867)) (lf 17114816747) (lf 1080969473014235200)) (node (node (lf 532527) (lf 78074721787918) (lf 532527) (lf 532527)) (lf 69825498701855) (lf 70926084087873) (lf 7084306412609045069848))) (node (node (node (lf 13490004103) (lf 9372080982320913285148) (lf 13490004103) (lf 13490004103)) (node (lf 8523358271) (lf 891816089439748104) (lf 8523358271) (lf 8523358271)) (lf 66527500738601) (lf 3162443)) (node (node (lf 1253401) (lf 8855446054063609479208) (lf 1253401) (lf 1253401)) (node (lf 1794243) (lf 129755526561860) (lf 1794243) (lf 1794243)) (lf 2023603) (lf 1116978478823964700)) (node (node (lf 125906229436579) (lf 1035953272043389028) (lf 125906229436579) (lf 125906229436579)) (node (lf 8120885273) (lf 107759119400992) (lf 8120885273) (lf 8120885273)) (lf 141304224653533) (lf 138551888470140)) (node (node (lf 1387172460663054386) (lf 135804585345118) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 9371954918371161194702) (lf 141304224555201) (lf 9371810764144247308312)))) (node (node (node (node (lf 1335431) (lf 9150620972045170425880) (lf 1335431) (lf 1335431)) (node (lf 2023591) (lf 140749501890592) (lf 2023591) (lf 2023591)) (lf 17248821469) (lf 3244303)) (node (node (lf 10671480967) (lf 8855446048566051340318) (lf 10671480967) (lf 10671480967)) (node (lf 1153027620231151800) (lf 129751902683150) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131957302051044) (lf 3408231)) (node (node (lf 12684861595) (lf 1080973873409556526) (lf 12684861595) (lf 12684861595)) (node (lf 14966972559) (lf 140746884644968) (lf 14966972559) (lf 14966972559)) (lf 16980549813) (lf 1008913530189774888)) (node (node (lf 11745419399) (lf 9150593984532266614870) (lf 11745419399) (lf 11745419399)) (node (lf 14698569883) (lf 129755661172806) (lf 14698569883) (lf 14698569883)) (lf 140204578824415) (lf 1117015865977405536))) (node (node (node (lf 13221601413) (lf 9371702679952213475356) (lf 13221601413) (lf 13221601413)) (node (lf 16711688377) (lf 103363489366024) (lf 16711688377) (lf 16711688377)) (lf 134706081079493) (lf 3244331)) (node (node (lf 14295441555) (lf 9297996775047603634216) (lf 14295441555) (lf 14295441555)) (node (lf 125908377215173) (lf 107761535320096) (lf 125908377215173) (lf 125908377215173)) (lf 131407411994799) (lf 3219847)) (node (node (lf 122606218076303) (lf 8855392020763685584954) (lf 122606218076303) (lf 122606218076303)) (node (lf 8043744303020015894674) (lf 1071960074937548814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153058410315284664) (lf 109964250480692)) (node (node (lf 1433647) (lf 9298276037806919712880) (lf 1433647) (lf 1433647)) (node (lf 139103322218709) (lf 9445723866517553774662) (lf 139103322218709) (lf 139103322218709)) (lf 70927023743073) (lf 1135043458626453624))) (node (node (node (lf 10134610055) (lf 1144024266984898588) (lf 10134610055) (lf 10134610055)) (node (lf 106115557138589) (lf 846761401468010504) (lf 106115557138589) (lf 106115557138589)) (lf 1108016365720846502) (lf 3547567)) (node (node (lf 954862087519223940) (lf 8486457129393218813992) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8486466157489704943750) (lf 107764757135428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194349) (lf 954870333587488792)) (node (node (lf 53330676293661) (lf 9372062987713613070400) (lf 53330676293661) (lf 53330676293661)) (node (lf 118211661586583) (lf 107763145932832) (lf 118211661586583) (lf 118211661586583)) (lf 16846119099) (lf 1135012668542779456)) (node (node (lf 7583834159) (lf 9396215840) (lf 7583834159) (lf 7583834159)) (lf 105784551419033653416149022) (lf 141304359002353) (lf 8264898033328603856920))) (node (node (node (lf 92919001325701) (lf 8264898036627138740254) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953575611) (lf 1071960074534895624) (lf 12953575611) (lf 12953575611)) (lf 13282196226605860044840) (lf 3178841)) (node (node (lf 12416393353) (lf 8486529186987256873000) (lf 12416393353) (lf 12416393353)) (node (lf 1925259) (lf 999907978323411014) (lf 1925259) (lf 1925259)) (lf 1859795) (lf 878294296917508126)) (node (node (lf 810740302977712260) (lf 1117019164847833190) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8120967193) (lf 120953259130912) (lf 8120967193) (lf 8120967193)) (lf 139104664527037) (lf 1008922874092453972)) (node (node (lf 12685058213) (lf 16577822860) (lf 12685058213) (lf 12685058213)) (lf 9371954918370892693662) (lf 9482770506747171700960) (lf 1080973871933161496)))) (node (node (node (node (lf 1597579) (lf 9372080980121890029592) (lf 1597579) (lf 1597579)) (node (lf 8120639541) (lf 12617932904) (lf 8120639541) (lf 8120639541)) (lf 15504023779) (lf 3162395)) (node (node (lf 7600842271574514024582) (lf 9298194927933650157598) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 565315) (lf 90170289389594) (lf 565315) (lf 565315)) (lf 1957999) (lf 3309935)) (node (node (lf 14832345229) (lf 8855446057362144362542) (lf 14832345229) (lf 14832345229)) (node (lf 16175079625) (lf 846761401870663694) (lf 16175079625) (lf 16175079625)) (lf 991351) (lf 1116999921246863400)) (node (node (lf 1384489) (lf 9150666047623862812768) (lf 1384489) (lf 1384489)) (node (lf 68725987057749) (lf 1071977670210601052) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099734106302) (lf 1144037463741677664))) (node (node (node (lf 1105927) (lf 900822190524940316) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 999876092217769992) (lf 1531963) (lf 1531963)) (lf 1099008066820260036) (lf 3391797)) (node (node (lf 10537345157) (lf 8412580081105698816040) (lf 10537345157) (lf 10537345157)) (node (lf 954873085387358340) (lf 9396092960) (lf 954873085387358340) (lf 954873085387358340)) (lf 9372026984762366017742) (lf 3441021)) (node (node (lf 855771350710796430) (lf 1080973874617516096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14832804051) (lf 9445732842930482954254) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 1116999922454822970)) (node (node (lf 7449468943) (lf 98415687041032) (lf 7449468943) (lf 7449468943)) (lf 1135030266232520916) (lf 70926889590881) (lf 5829873772398985314328))) (node (node (node (lf 13356032135) (lf 9150593952646429409308) (lf 13356032135) (lf 13356032135)) (node (lf 1135012671898730676) (lf 103363220078600) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 62129454243941) (lf 3260741)) (node (node (lf 10268893331) (lf 9371900844932887904296) (lf 10268893331) (lf 10268893331)) (node (lf 13490495625) (lf 12617613416) (lf 13490495625) (lf 13490495625)) (lf 111830139851395718072385586) (lf 1116999920173121560)) (node (node (lf 10625756967207516225560) (lf 1144030867007455316) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1108003719927611542) (lf 130852890460192) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14020102025499227619420) (lf 117661167083606)) (node (node (lf 7583834153) (lf 12617932940) (lf 7583834153) (lf 7583834153)) (lf 140202833862871) (lf 141304358969569) (lf 9150341748868272947224))) (node (node (node (lf 110512261243017) (lf 8264925058224903012382) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819325103) (lf 990866691792273416) (lf 12819325103) (lf 12819325103)) (lf 876643) (lf 3178845)) (node (node (lf 10404368998033204142098) (lf 9150620980841263448104) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5302181903) (lf 1153030365654286406) (lf 5302181903) (lf 5302181903)) (lf 2007157) (lf 109964250300446)) (node (node (lf 1026919682161262724) (lf 1135043458961997944) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1549304248956256280) (lf 107764757332036) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445872513900345131196) (lf 1135023663659057236)) (node (node (lf 1515699) (lf 140754065391744) (lf 1515699) (lf 1515699)) (lf 70925010329693) (lf 9482761497348356702400) (lf 8265096191712208519192))))))
set_option maxRecDepth 524288 in
private def p20127 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4e17f8bd2993b00c41604c438be22ffa611c52b18451d4e19a8752839714a40e54c0d8a5630325f9c52717e52fb62938bec9007149c4014bef8a562fba0d8c52b0361041e04381068207021c0814109810e0422085c08702150b5e15382d685a30a9c1684173810a05ca04fc085013d1676294859c849f07a412745a58a5216922cfc5290b3d04160438104866f0aa419b40898106022229dc5270a7514d629385348b4714a42d144598a5611624d8c52b13611176295845c88ab14ac22a4bc38a562f0a22bc52b08ad116e295845a85a70a9c169442b855610aa15ec2a505790b0615282c082d707ac0b54bbf8a5a2efa1adc52d06b50d8e296836286bb14b41ae43618a5a0d82277c4ef18852ff61528bfc8d1b1a743464c9b8cb6182264cc31105f1195e1c686568d3f1a3c34f44a98b1212a264bc03902f50146028805304351ed615287b48c2319443084c9581e2102c0b04bd7808e3212322c1fd09be2f5c32241798302003c0bc4c77865e0e6a32bc38b09f9192e0fe86570c95188635b86208c6731dc3194c938042035215fc2a5057d324655a8aa1021e2b6a647c1a300d1323615482f899170a9401e82c09893021c624424d83d20932342c6850d3a197a644c3890781321e2a885a0921b242447985b31219321607880649907313c1f94c8189fa318415582f898f3002463c4c7f865a13f263ec1a317b51a9635284de98f7005c0bd4c79802e05da426c36f109931de34e860c85870a941614c7588160ea2639c325064224fa638c1a318df03c4034406b82521014078815a80d301ac000806898db2f2411a834384220a4a19ec343067a3182634c2a518d131ae0708bc898d300ec1614c338a5a30ca1afc3ef0a5a03ac1af4c67831a071a125c1e90495187e30f86b50c59319663082f8986314b46184c6384921562630c48b091213f262fc17d03ea086a0a2c14507e9166e2cd83f498bb136462dc593098931662a6824a98af0aac27e4c55846a0a4a629c2a505be1ed2628c69d0c651a0635b8680989f14b41af4c4d8712164c20983f4989714542bf4585810e02ac2c24c4981560e540824c478a5a14a41fc4c458a5a14a41f74c43841613e422b4623834e02022b6c69d0c45158e2b1856d09f913260e284c8988307b40f580268c771a3c31d47b580760d1415f444f830e113a1fbc23901f10fce1fb82e907e51d5e17582f307e112b625984ad05f11d4e073835c8c8714a414186428b4314a42d0464d8eae1d4c3da85c50f55189604780650c27184c35a86068223193436186250221182e354860a97ff149c5ff453d8a4e14f2617c1c5033212fa36dc2f505da0fd436d83ee9853021c0428c2e8e931d241bb87528df70bb41938083010a01ec05346db810e021413d80eb027d1b36366874918521b6a366c6fb0d9a1b3a37dc1590df530fe13e85e3053530f619086fc8483079407e8240987707941204c39840a080409f46c18d861b0229bc527047614da61bc387026203fa61ac2110535196e35b865a986703ac618c32d06bd30be14281c5042a04fa616c6670d52185a615c6c30c991b360a986cc9853053c0ac8702984f021c0428083157a2a740988a86984b145c06b4c2383221162610c5270a6d14e62938538983f144c249857c983b09ec14d4c1b831a071260cc4f30b01191e14384c28c5707f4323862a8d630a0c35841ef83c607ba60bc5290a8e1672605c083014d1ebe043808318151d5e3ab85c10b7a1d3a3abc7af0b961d5a60ac20303891ac604381e90aa6093a357c6b10d5d304e28985808df7054437d41458a8e15fa0a0c1410422051232ac4f10af9180e3018654982309f414d4c0f8a4e14441188536981b107c22c463f8d7a18fa321c5530b411816302864303f91a8635186a09817096c0914c0983d214a42a984fc83f7079c0fd41cb8a8e167a0e4c1c9041e072a2c2c38f0209160e2c284e30b05301e29680e5065a0d72124c1e904912fc62938c068893149c5f844438a5606542138456853b110c272844885330a741008298918f231c45e85b31185301e11d850f0a7530164a689a30b96269a601c94f136e16bc4dc4c018a3210fa34cc239035d180630086988cbb1aa432e4bff846e14f233cc65b0d6e19e25fec0370581191e358864685ab0a9c16a4bfb8a4e08ec29e4bf98a5a12b417c833307ce15441ae82110b412fde27184f306952fd607280f8900b164c20a84c505e60fba0d8c19108b506b60d682030361200e11d853a9003200c400880506ca202a5f9c23d0a792fc611e853a91d32fc447488f106ca236a5f8cbf111c20d9c46a4bf186d60dc446948038ffa200c1b387fe8ffb0dac1b887fc97df066420f845697db143429a4beb8d3a1a125f4c025003a0c2c5f3c48305f12f961c884fc97c7135c24184968c6b1adc31a4be180922f7e0df809097bb0e5417c4bdb808e019a29cc50b0a712f6611a829a97af1af435246658d6a19925eac1fd0c7a1b0c3214bd3809202425e8c6b50c252f3e35a861e979b188435b86148abf0e7c283855e816702cc05f8026979714ac0c8821a849b0a0c2a9824c82e70c6404f416d82da05cc0134bc9846a03e25e3c529097626c60cc845c91ff2f1c4d8846d11fd2f1e22f846312052f1622f89789787064422b4bc188be106c2174bbf81ca0d72227c41b089d) (ReplayFast.packedGroup 6 0x373607887d09b970b6415f4dc9882a136c1934d678d0619741574d118712104c6b3405d80ba34426e3c1370215371607083f09b8700dc16142c785fa0b1a649c039192605fa6e0c40f02c10a5e13e82969b7f092c0844645883619126dec05b06260b4a14bc235052d36ee0728c4e9b73084410080f886370c6c1694db7804205f2354c2ff0d51201609888049b6b15ec2bc843e9b670edc28a857c8b470f9414485a29b63083c14d4d63989e358c1ae4daf818e02dc013405382ca0bbc17a802f00a6009a664cca911a300f416140e39992234423288cc81bf038c06f802680cb00a40324dad8ae60f1a6d5c4d51af936a6073802692cb114416b47f38fe625943fa836b0ff125961b7836d12d11fce4b087f306ee25926d3c1ff0a75025602482ff0129218e2348862999311c42338976986f0bcc1748bcd8a5614a425f40678082019a4cbc05d05a9262e01c80ce930f00a4664498585de0bd41068061188120065e68c368b1b20042c6898506da0da44c54985930e0dcc4cb458d86ea16341b789849ab300e406980d103ce35626d2c0510101368e6d18da512e211bc4bc4da588da11c44b94da3919e234423588ca9b430c2c26c83268d6b1ad407f4d9f870a043c63a4d31837e34c21d6c685075936761588685075107ce07b81f3019d366e60781769b33066422b4107872a041a6cbc0271882064c10d4d958a92152c17c4d93847a03e26c8c009002e05fa6c7c5fd0bf6142c4014d8d8a8a30ea6c5c5410b1536262d7826f051d361e27184e707be0d7410885a09b0b12bc2d14d8384da0a3a6c0c4ad0b3d35fe6bf88d1119a11844654d7f9afe11bc234896e9aff25dc23189729afb120c24c4d7b8a8e16826bcc389062a0be219bc33719ed35de175875707de0a242cf4d758906125269ecd3d17f135ce1c48d649ae30bcc24b4d6f8066047c0444d6d869232aa6b5c11517f132fe18a8cbe9ad30e141d44cf5893a125c2a48cf49acf15bc1df4d65862e0fc2311c0f70c4531961538c649ac70c3c16a4d61872a051a6afc029195d357624184c49ab7075c4774c49826e31226acc0a90435329e653866e9a9b19246a64d5786a20f5a6aac029067631d434282b09aa7107c27e4d5187260e446994d4f870a31d2047c04905fe023a6a6c67f18e9352e63a867f0d062f3c32e80ff00060ac26a4c61d1a1d351e1eb834d05a531961888c649a8b06fc0494d43860a2f7a6a0c215038d34fe1e183c10a2a152427e42838aa60a0c2cf4d3d8502042269dc67d0ab934e633a86689a6f18cc0ad4d3587320e5c699c431086e13f2343c61d0d0d34c609383050126129c34f861a98eb0cec63a4d2f81d60d8233cc2b10cf20dea659c3851a3a10045e78cb29a5b0c043244d2b867e33da694c13b027a086a693c335189d331e2008cc6996b0464055810897af2f5c02382fb06a232d2692c2f9021215541254d2387120efa1aac355066d34860568353066d05be0b780269a3f08040a14d1d82520e1c07f4d1b80ae016410d4ca385fa328a68cccf705f1345e35d83f88c3f0e1409380ff0c3e056a2b6c385024e15b407f4ca5994a185268ac01702f92f766308bdc99330a9c64c4d138c0e2f446874d1180be086a687c3030256023a686c2810495342e2ba8347078934262418bdd810e2f72683c3c502121a4e14086929a0b339427e4d03845e03e2626c0f118993406019808899ff00d40444c998906326267cc35119f133f61818131012533ee067851d01a133e617e844d058933de2438cf5890a13f2679c6670d0533c61a882c699df195c27e848705f133b615282f899d713dc1ae4ce9833e019a673c03b0581336e1818cda99cb02b419b4ce3804205ea353c43b19150366353860681a7036400680d299c3124417c4cdf872e13f266ec495191b15d42b28657191a13f265cc03b1971336e098808e99b315ac27e4cd78ade125266ac5a50bf5334e01e843b0585334620f8456999f17542c04ccd85d6125a665c32d06b91b2e18286ca9993068c0338c9b99360ac2663c383075132f61c18cbc998b0f5c661c68d0cd133063328606997f164c1f7456d8ada18640474cbd87fa0ea25eec31517b932ee28c844099730ce41614cb780aa009a65ac6070cca0b1a659c67f075132c617984be995f0cec1584cad82ca009a655c34109f932a621a843d09f9329e34f84a6994b0e0c1724ca3889a0b22650c2c918bb129c62cc69f0cd53136020806497f302ac0824bd380760d141614bc586a21aa2402c041011d1ff618882d28d9701045ef46c38626016c04f46bd87ea1aee2a9828304951ade0df8bd28d6b001c04746a980920b1a353cbd103722f4a352c1b9012112ce2598bf88d470c54402469d862a31722cdc3150b35113e291844e8b1b0ddc3fe42b1853e0ac215ac29f05690abe14f82ae85670a7c15945338a3e14ca290c5210b19162e290858a858b0a8416242c985420b2234ac46117890b1e15082c68d2707a462c4651862a313230ec6510c390b9635b82e48c4f1a4c313468f8d461a52344c6bd0d4919f635e86ba8c9f1af432746298d8618a233dc68f0d9519d634e867c8ce71aa433d46678d52199a195c6b50655192635a86488ce31ad434444df8d4e137a195c67506550b9633882e48cdf19cc17246498cde0b920fec64903f9327e04380850281)) (q (ReplayFast.packedGroup 6 0xe5409b81049d8304dc7054ebf815639aa75eccf71d5911de30084769d7713cc2bf4e2d85560bc424c8e2d092d3ae624c849d090a111260cc4e718313ade4ae87f706ea25e275ac57b1d3d37b62b98e9e8ad315a46f64eb389ca1232758c33f015a0342071c0e312f225d423488ce9c6f14641a584f7088938762048e3696d7015416e8b6a9baf375c70e82e09a0b342c1e285651a093abe17983c4991310446444c858cc618446424ead8af6126a276c4ed0695374e2bd8dd29d5709f42624ea9822e2fe2753c1e703d605da62fc0391cea005c02b8c5e8d27161465a86931cb53a660f38e989d2b34b474a4e8f9d1e357a752c4f30af9189602086249d1707dc74540218042003c06b4e8b9d1637724c2c6170cce2612747ce8f0cb13a8e20b8da09d43016c16947f58fee0c943fa4e9f871e046c1e14e5783ee395a72dc1191cb5348e2088d2282e70e540b94dad824236b2171c1a305c53a7614681609d370aac0b38026880f101c146815e9d3308ac10d4e9786760eb46af4e958cb2357a749c34d024a37820fac1f501a50b96172869a9d23176c0e54e8f8cca384a746c32d177e033a68ec6211a393a2e010898a9d130e146aa4e878b2632c465f4e8588a60b5a741c65b1abd3a0608f83c09cff198c3088c6e97eb1d4c06b80d1045e2fd273ec167085539ee092815e9cf303c473c46978b2e1562344c4bb05ad113e3448697089d399e56f8e3d155503de07b8e669bab000c5e78dd49a8308446a04e79867619e273bc593082617f273ac1e703d605f2739c1ed03ce0352054c02d01ea02a40684e71889a129a737c20f0285069e0d381a5043539b61a384fc9cd7045c0844e5986a23962734c1d9039e22a2733c1f5131539960dd89169cc704841e04d4b86760e140878d4a894f11f42534e61847e040272fc1c30d8539261898e489cbb1d4c01343a9870a043c1d44e5b871e0f1272cc129070e0f5a72bc0ab022e262a705c3951c15395669f82f8894f06ec2534e5384f60a4a728c1250d8532d61c78cb482eb013c02d82e082df05d40b74ce3801a338a674c03f19d231ea058ce3f021202c467b4e4f9c16048a0b9c13702e6393600a810a9c970bcc24c4e498a5614b402d82d69ba712746e9849a9c8f0cb41a54e45892a0bcc1df4d2d870611f46964e43808e328a720c1e703d2098a71fc1ed03d2042271ec0ab022e00e40fb80d69c770e6466f4e3985e6126a71bc53106fd38d60f881789c670bac24d41fb8a3607ea718c4e309e21112717c52d01d6086a254c301095138b6289844486af039c1ab456d821e15b230fc10f0c3d352617f8d489967043c6594e0380523212379c10d0de51dde5f68776978b16f4701498585fe2f120f9c02d03e50cae105898485470a8c19546a389b21a8a6fdc26f1bf5144613985109b930c246e4496586222592715c50f0a75364e0728d929b1b09cc6c6444f88c6113a714c317027a0a1c04f4e2781ca30c23a9c52d0ea5389628685369c470bac24c4e218896330270fc1f702f1387615382f89c3703840a34ae58af62b926f0c38307ad0d5e07283571bc1191e32384be9c33107c5e14ddd8072377270bc4db0931385601b80888b0b04642c24d6b85b63272689c2df19390196023806495cb0e3c08d83c48d4b1a945724c2d880a0d4417d83d697c3012417f8c2d17c129e611e8c208d4b1a940528a7896d70c1c16946a58d4a2daa687c33b1979341e05a802698af0ecc17c4ba18082343a352c6a515c92e4e17c8b398552315a352c6a51ade2e82352c6a5172600a465786630c2232140208b38975f01046898c849757047c055838f1a0e35aa5cdc50f0a692ce60508b388d4b1a945d742a185420e0c17d8648970f0f942d046a5970e2e6c0238ae501422ce417f8bab0c0e2f443524bab96d631c45d54e13808e33c25c3c2d90d4e2e1a708c3031a8d383e19383b70931383601882db057d382e055810a898f0cb41ad44c1898e0bac2604e098156040a656c2a700be32b2678c2fb19e112f625c84bd05f1381e0438083192130be113853285db0bdc1768085185e0722702c1f702fd09fe13f81c49c07140423885328a1314240f74e018a2e07ea2f5c5eb046e14e26ffc531162537f628585349877150c61d4dfb8b5e14862a085209bf309fc127479984fe13123bbc01d0016303c5fd817c811b043c04645118a8a1482118c511046214ea379c6f30f320e943bb4df78af61262379c6f307420e8c3bf46f38dd60e7c379470187960f3c3804df5854e0aa46dd4df38baa14e26f8c325122937be2878448985b30b465146918c3a1a426abc3831aad37b62bc84fc9bcf0e241848de69bd7090c0e34de987860f0417c85790ad20cfc62b4de788220fd208ac1150111201618188049a0304746804623805e188a6f2c0491945378e17880269bc333ec1a580d09bbf16ec4a04c7b801231ea62ec01708860b52164c2fd18ba0b22660c30705ba015416a4bdf883e11525edc60717a22f7a171c04717b63304651408d824e0574317862d0c422f44049808d05c6001c07f4ddd83ee05da6edc1171891376621c843309f9375e18382e09a932f140248d490cd937561c2810f01fd0af616c82bc9a8f0e0c3388bd10802343c095803f1a8d374e179848f07890b2602382c88d0b0ac434283a69ba30cb46e7c0eb06b9) (q (ReplayFast.packedGroup 6 0x14740bf4be7810a0c645f34c9b880a0e1c09482fb1cb230b434580071a3931961a48dc2989b108c0b54c0387c234ba5e2c4f709e20e6a4d5c2370a75228e19d8d67075d220e4508883094a228a47ec4f709ca0d2a47dc0e107ca050a45fc46708be22fa47cc46711f523de1538bc488df23dc23788f908c223f2237c46f08d226aa47bc47108ca11ac47b4bc5860e0be25dac753004e0b3c07683608c67018c07c42c988fa1334164461f854a354468c415b821e187c093800302b618cc6264bad8d4e10ec669832317570d041a48cf497271594247857517251af61ca8e0b1d521af25d4c483062a33b25d3c03b054a0c2416f8d13057e14646a883411a312e9616c86a69747131425f819908b12e76087806a972f00ec69982c0972b10441848326971f079c116821a8f3b09ec0a3478d8b7226a23b5c30d064d1d7e3b5836f0ebd1c2e2da85b912051c06380879d0f060f4c38147018e021e341e6870a8e1b2e3c38681d10e352e3e0ed81cd0e592e365b38c031dea254a5c2c203042a03e223bc4770cd50b6e01882db00aa0202533ca671703068c5674b678b0e3bda5b2c5b51de52cd61528e2c94e710cc5394a75815634f2511c3911a4128861138bc48f6b03ac5da40e781ce349a354c1211bd118960438d2488eb0bcc69f437f8a9e0be2047c47501b218945c7808f0f6a2e741bf8b97060e2e3453a8b67172a2b845d480a103462cd403483031a8e181a23acb8d14ea2e545c284751e0e2ea223ac625171e023c5708037057e0d041bf8b97171a29d45fe85190106288c5108ca9072631945d686cb17010dfe5c68a7516ce18945c78ae1006e023c15f8339172a1ed45ce840b1752068c03486070c1a199462886751c26390c1bd837f01b22eb41a68ba2811f2d9c5ca8b6501b20c240478b9d171a29d43128b8f1752068c16c8b9715c2102c034860f0c0e1834300866518a219d47218bad0d520d345d1837f0672370c216847908ea132c268844b0d4a10547434ba38a5e14c4352841509b2164c2fe83f3051639ea354cb8d14ea18945c782d9172e2ea40d18b9500d2181c3328ae10d522e025b2c625171e0b645cb8b8d14ea384c336861116c9023e3128b8f068a2e3453a8625171e0b645cb808f01b20e242088e8115c12e565c68a7501e22d9a5c6c0a515c118963128ae096cb323c5d446258c4a029453a4b47824e102c19d838518ea36746ea867e8c4b18945ce8b67190a2e02312c0a514ea2d9c01480f116ca0ce45d5811f01422d1c59a81270c4a0c0c64480d896cb2d945c0c0a116692d960148b6719363132599c0ab1a7a03da047c04719e219b430e8b33166a023c40281250b0a2d1a599c0a115c12b7620a80d894e7059c2288cbe856713dc22040d995ba2e8c05080a5166629cc0d180d9171a00a403386090c0e196c5e882b30d962e942168be3174d036606c8b810d4e2e9206ccba315ba029453981a301422ccc5b282d9172a03c406c8068859311340dd82c89e1f191c0e24f0d897e191c6434e838d963a0c30a4f0b851a1a92784cbed173631a2783c613191d3c161a28f038076372a6a2c3051a89370614680f11b812ed61f08cca97672ecc2688bb49e03303c0674eff896a3bf6143859e8cab144c32a844689f713ec6274efb9dea300c77ccef51df13bde77d8c031dea3bda77dc5b10b7216ac4aa4ef98b8a26f277ac5cb0b6a3bd277bc5b10b52254277ac5c113753bce2d485b312953b6610684fb06b939ae03180a69c9f0e3c08c83c0896f12dc0cc880699870e647354c2d99e2330c6164c9d8062327415f8519084211025c1c2dd064d041e7278106959f2b3c0198089023a2e0a731c4111cc53346004805f19a20b026d5c13707e9354e1c8839305e60c542c984d51b56125c25f856b1aa532166af80290082321219ec33d1db13bc62b88daa9c1b10546d04d6b9ad632ec7064eef88223bb61c4857b1dd704841e1468987ce1a22774c3eb09893b9e0ca842708b13b96093808e998b0c0c1a88cc50d513b8e0ca80269dc308dc28685f31841388e29a853d09ca080c22b444f8a46106c2274dbf9c4613120d3c323093103de05580f7010e13b476f8bf7005e01446df80c901ea086c0d3816502fa009c28c8b389b7f02ac5fb8cfb1cae0d2c1978dbe89db13842764edf89f613a41a54edd8876344a76dcedb1dba25242dc89a69dbb16dc2e789569db7172c2e485b11299381601c8e04997f12142154c33871232fc61986509db30a946bc4d15805e345404043e387c60f6c17c4ed7807a05ea2b6c041024e15b400186249d3b103474e4ed580b60c4c16a4ed1841607fc0d78ed09da713a427d81e703da0d2c06b4ed183d6079c01a81769d9b08240e24e41890635e203bc07700e2009a427c03d1da11fa608e808882a307fc10681e703da3b320a6c14d02a20524427414d8fd205343e04e3f824239026b0c209041a07a40f681031ac238fa768c1eb03ce10ec0bf43ab8ab60eaa720c57b1c8132de0f581ed054e32da765c11b1d9501d60ff820d01f101be037807518813b3e09082609d9b03e40674ecb871e38fa764c0d1045e035a750ccf50aea127272ec05b06260a9c0428ea118ba3972763c1251a6f34dc0344e6b8156091c7354807884a115a251c7e10946201a762c137013d35961ca81371ac93936726809e9d87) (ReplayFast.packedGroup 6 0x5c420f827d041e02d406281e70dd2313424c833708ba0b3c6f141698a5613ac0718d0102d211020b8c2310182038c0fb8ace82d3392c75f8e81025f3abc6fb407f845e01c403980c104ae01fc4b9883880ff030412b8973039a20aa039c279053501c635f8169025e01c41d280730bca03042d380c9046209440ed81d111b6237c45a88a70a0225dc6ea84a111ad01c6060829101920e8c12c822f00fe1dfc3c0818311ba05c406280b5031e3a640d484eb00e23a120c1c1db00e501fe03980c104a209640c1807f03b622da03fc0c104b209440c1822f00fe24ca0c1c5e501820a441188259030626f40d98e990a5a0d9c4cd41b3842e030412c87bb0f7a08bc06280b50dde227a0c1c073025e05a42f285f501820a442d3825704e615140c186ab0366162c362864f1b1a043c11385031d3212940c680c50982022456145039a022762252c0c10bea1794148870d042e03040fb80b5018a17942fa80c90746146c12c822f03ce23e468086ef09822b0a113c5e50bea0304148822f03ce14ac5e588a0836708c40608259094a12840d9819f11fe24b44bb89b483670e8c0608259045e06cc493890102e2063403c81a88367079c4bb8bcb1161060e61586c1110501ce09781690bca17d42d380c9046203041288259030601cc3558c2b0d8206cc1d289bb110624e20d9c993126e15146c68511048203ec1e481431129060e4db83a5131d01ce09781690bea03040648259045e01cc0c183a511b201fc4ae41838bea241403f897a80e7030412c80c90bea060c09781690bca0a442d3822f033e03e4617846903660e944ae8073131906ce0cf85e50bea030414885a70192096447f89908307140c2808990825f17942fa80c10b4e0324118825704a2096411786af0aba04bc0d9883a825f030412b85a7052217d4117825904a208c406485e50d5e1574433886b10d2150c09786ab0a0225dc0c1883300fe214a0c1c863185d04be139851f03ca30ac36081b31b1a14442c5883b01f60f2424f8143038e20940c1818d025e20cc11386048abb1ae411780c104b2094412b82310192169c2fa85e50d5e157443788290d56209c42a48298a8a09cc36081b30b1620f4250897710c915762a1855d1c16140442c46b983b61ae2413c19f0bca17d406082910b4e0324118825704b221b447f885a8d731ae436081e7045e030412c825104ae08c406485a7052217d42f286af104e20d44378bcb04e615142c584a110c9209e35c86c1045e030412c825104ae08c406485a70bea179435786bf106e209c1398d8b12ee128441846bf845e38b2357c843108e212442088450a82382c2ae86bf0d5e2884414807f107d209e0d9882691433a640cd88b8913f06cc497488381820964139854504823634288858b01f60f240a18883114225dc250889e91ff030412c822f0a0623fc617846912f626cc07c807380e622e203fc07f01f105a66cb80c103ee17d414880c90746146c12b8259045e3abc07c8df702d213ac22041698182096412b8d0303ee02d406283a30a3608bc0b484409b2f03040fb80b5018a17942fa8291019208c41d1851b045e03e403d807900da1c3445c80e3145605a4495c2bf088923e66fa88f88ddf09e43778d9691f30a941558337088d20b613e85e105351ba62418dbe8747030412b80c501121ba406081f715a10e861d1892a873f0e8447c83a3073e20b21d0c8dd11e60e8441a4cdf9d7e330c66f48f99d0e20ba386c2ed0e1922e606081f9016a0314128825903ce14ac4bb8e99032a22e46f1855916721c3447c4de385ee378a45cc2f505de009a459c8b9036622ca719c46f159d05a615581e71d3201440b480269a070bd41e246e9818238e4681806d04b238cc374849b090a3a160fb816b1a0d3a065558e81160538e611780c104b212741078e389d03043c55f4e3989b60a6a719c2f709351ba6178849a8d8f38cc71c83f484e30c241fa424184e20902290c3cf04ea1482350c6e70dd2009a269c6c70d42134a42ac83501f201fc42a4e2d80f203e2705c5030a0e21b247fc471185d03060608d031d0223fc705807b1071382e47f80c11a06382c0d9807b107d23fe742827b1c1604347048e2c8d2b1a5447f4e2d81923bcc14c85f50bde38b408680c5011138b60868c911d5e38b2779c10d1d0a09ec70580c9053238247798c91078e3bde2b7808e9deb059c27e4ef3845e029407c4e8791aa0e944794e85845e0a4a740c22f04f20a4a0a1c27b02851bbe13c81971d311bae37586ee8ddb017c1888e848dd71bac1b886ec9cf7043c58f4e2d8932023a4d7c5270a5217da4d6ce070dcd218e2388862866f1264725833692ef09e429581991d3125d646882e08d2b1a544bb846b12e925ce03d8bc892df16a447a48ff92e625bc232897091f30654716446f88de23fc4d788f9135938b60cd8d06919b233c231897491972334465846712dd232e46588cd88be11b44664e0b845e09dc1494de98596313a697c16f03f5341e0628d06831f063c6974dd58a8609cc6c58d3b0d8933ce6878cf319e1374e0958401070633123abc4b5038d12e617983f90eae12e414384150b3d359e24582f89a8f047c70a4d3f8a6a2fb428584949a7b04ac6a24d2f8316009a696c423004d349e2a7859c9a4b04846e94d21853e34b268ec4d7064d33b66548cc909fa)))) (q (q (ReplayFast.packedGroup 6 0x1d5244ac5cb0b8a1eda3f4c5cb0f2d1aa615287e915e61aa43f48a4700522c5c58d89ff13fa225417882a905ce0a9c1718b1d09ae2f8c42c8499166a151c6ec48958fd20a9c57f46a9854e1fa43548afe91071db4437c36b0ec11dc636a83770ed91aa63f482a515e621bc3b880a315361fa456286a90822352458846a98fd227fc4fe82f105de007c17386a90d4921be3f480a3153621bc5628d49162210443f4886f13fe27f415582a90d4a15a474f486f8fd22b14584840b054a2bcc19d82a50fd20bc415488830696145428c849b16351dc65848ac515621dc443748838ef20c843ae486f968e028c54d486d88ca119c38f47e98d4a00443f444c98a56084c10b8529099121ae1b9837511e121a63bc877d10cb0aa4153837706d61b5c6dd87749077144c21f468b862e02141c98d668abb009c39a816f02d5147e1028c34870f352457a42d59a720dea07dc4e71d750076241830b0a3d004e4f989f1086610e407d8657002600741e1812115bd007607d857b15bd004e00989f3086610e44f880fb0cae007455585850232300c682833f1bb2330c56f401d80262be407d841116160bec55f83fb087610cc72c838702521a2c6168adf0c42001c09081f71b6a3984131401393e610cc21c89f101f6195c1538307002633bc434855d15bd004e00982dd010a029a009c01301f60c1c16a801d03ee2b7a00ec2f7003a006c01c81771c32135c68e84991c1e0eec06b40fb88762bb4581833b13e627c42198439085a0abc32f8beb157e102c43280fb10762a544358adf1cce337c12180f7190a290241dcb0315da0cec157865f17d620ec435c11715bd20ee05580fb1606102c576833b18922c2c1c183a715be20ec733855b03ee098c1a5826504860cbc07b8c6b020921964328b0290d3008c0568d1890cb2aac7408d6890c701044c3485b88aa0c2c42cc83f181a12fa1e6c3cd079e259a42bc3931bb121560dc8b3c90a72fb407148498a62103c4b4477196122ac40878ac48e6b0aac6964653919a25c231fc07907ed141617e8ca0851f151c28585d50afd099e1198c3e83df1cd42e0873283d30e5418b8daa818f0adc28c83b1016f0cbc1a5405d93020174498896d016e25b41b880c912bd01764c0896d00ba0dc44af405d930225144b683770ff6141411281ef0c7e194c02e81570186215a02ec9450b9a08946c1828f1126099c1358269123624d40f4809b182a017205bc3770ff501763b9877106e20ddc1b5895f0ff6259c713852d01ca0cb406380b700ba086c7718d62908f0e241e14111822230ea422c37f1b01210e68d809e8017006c00580ce908330e4729483f897e0664262483d9dce1164155802690772aac72b8ade90730cfc1a38c80906f0294568483580620afa418c48306322f3459c865717cd1a1619d8684825f15ec097482997a617d46544545871a36541e2412f9bee1514097402183ee008470248278ace15dc669843b06823bd4702482583ee0992402c3490af920064cf89a10b82251a3ddc6571ca91e06296852b05a11dfe4d389a90b822532386c4511cf91c066a88ba88de708ac119817c8ddf14541a546eb8ac215ac59c46e98ace15dc59c46db9b2a312a360c20f040206ba35fc3e91b9d1ae624184d71a7d1abe1ca81048a8704641c7858514ea051a120c54304811aae18482f88c9f2004402461f811e2b045ae8035806a1fa22fac0ad0ab9162e5018e491421157601c812103ee0cfc06b455986120e4417c454585e6342c69545038a062a7202fc05f08a60b5228fc4d70989144602080670c26350a281cd01168513e6689841f1ad5129e21d8bab19a5129614f8e9488bb3a6c27e4447862a135462d444183c609b45ea850887470a1c2a38d7b03961604720857e866f143c53c42958bb6096414a40ed81da36a2167c0d101aa07dc091429d860e2e0a139c1e903da0e546e3425796ce3bec4ac41d189d2369a05ac1d1016a2b3a0e8c1d11da202d44f841d1816a02944f840b5816a082c0ff8a1913ea074405281ae844f029476840b589ae13bc26580b513f2089c66080a313ce2734128c2fd089a01246518c59094d089e26b80b513f206ec4ed84db13fa07fc2748c21041213d42cf820b038e07a40f381af137e05e40d18493116622bc2d488b0816b07fc27484db1842082426b820b038e02940d78ed11436287405a81bb0a6222ba0e8c4f909d207ac0f3817702f200f421f41b388c62b3a0d4c32512d9067614688c683070b6476a40c585b22ff2060c41107123baa05acb81138501c621b861e80572f2406081f7005603040c1807104620e8c28d825704b203246d680c5033a01b405a419d8dd61bcc56540c5854a0aac22240b5874602d406280270846032428d807b125500ae0608257005602220c1c0c103ee0e8c28d80c9018a060c22282df1255060e06083a3045e01cc68080b5018a032403c84eb09ee0aac20f8423183a060c13e806d0182095c12c8071078e08c401386eb0de61b6c5df87011601060e0f38e9900a206720b8c559167105a675c829c80e308bc716832500e101fe1ca8ebe80e30e8c28d80c104b208bc0fb807101f201fc16f829c80ff126416f8421088901c606081f7018a03241d1851b02e2107c03882bf088d01c61d1822f00e2030412c825104ae146c11880c900fe07dc0b4829b04f2) (q (ReplayFast.packedGroup 6 0x17cc3b2874308be09bc2698d8a8b0f09f445981ff053515fe192876903b61c422acc50b0aa722cc29fc1ff1be5145e0f3851709f9148e2a3850b199d14863d6874b0eaa17243a8424d849a1fa43a54509848221a46fa837111b5141e28a850b048112d63a383cb0eb512c61e78722889f081c1098292888311042db85b10f2d110649a8792887f142c45942978bb60a5a20dc5b10b921e7a1e7c41b079e1bda217c21704161baa20dc3c907960ca438943c5854a0aa428e834a877321b438c87a508e21e9a1d2c83f107a12fa1b1c205042a06ba120c86904820dd41b9879684831b7412086de84d70d8c36c826b0dad0d8e1b1826b06da1de21b1c78506e61dd214ac363052a1e141bb878886c71b7436f836b0db10cde17782a905ce0a9c1ad80eb989e03ac1fa432985520a9c0758362863f018c170429586de0db43cb426b86d20d9436e40db81b603f43ac426985e20aac152850d093210fa133c2f31aed042613e8108849b0fec4af424186e22192110c2a90ab1087613e8294830b16e40c241fd8712398a0f7c5ad0a4107961858d1c83c70b7c41a41bd86661afa02fc31100bd06ce13e8e9081fb156c07e4189840636c20c3c05918bd06162658ef882e3043c5a34113882630ca058c2f30161044615582a7184503f608986a901fa0444450891b04ce30fc101827d0eae1c7c2df872a82230c8407e876d0d520c942de876881fb044419080fd0ee622e40894111822608dc35480fd02e220b408841719886044e06d81710226036c190874282e31aa406d88fe826304c428141138e962fcc3688b9b06e61d12088c7b30b861e7a084c2f105de084c13b817081fb03f43548587021224c449b41098b6216ac3db40fd97fe161c06d86a90eb2259c2d5857e81b71aa414580db0b0e259c192889e81b71aa414580db114e036c354873305160c7c44a40db9162036c35480fd0f620c843b740fd81b61ef445b87a9181e2fec3d1802500221c840be81b281b71aa42e381090226036c47c87b11dfe138c29b818481b7044c07e8109022222c40c4831f09621dcc4578eff09c614fc2a98a790a6e1c443ae87650daa1d8439e87670442061c28380db0a4a0ca40f282690c89062645886a90b8a0aac153889f0ef61e845e385070f4a2fec45a841b181e1ce442a86410d1e10ba089c0fd02121aa4089818902222fec0de889f063e1dca0dec6a90b8a22bc49785a312e214fc19088b1093e1da4388875d0eca1d8439e84af0a0e0ca40f2844f0ecd062635485c70311044e08486a90b8e044c0c4c8f90f622fec0c2c18511621e3a0c2c42d0e2e00940088c0f116e05f40d9879082230a94154850f02220f141a54113864a042435485c5113e1cbc38388af0f0e149406e86a90b8a2fec38e8c0f04420614220873882230a9415483b90de10426354873305161bd207ec6a90b820a2c0088023021a062444a873311b204240de80cf0dbe33ec068824d02aa1cfc13480fd0e120a241f28d85022503f615282a901fa04441ce834a837b043435481890e662364084828b112a170415388fb0e12052c0fe826d0192389c39d82410f12078c10e85090e7e149406e863d0aa6190c30286291dfe0f2409981bd03dd07f60a5810d0022008c06b877d049a0e9439f826901fa04420c4c10d0022008c0c48337181e035a0c4c10d0022008c78041138e9a09ac291810d0d521ccc46c8109051622542e082ab05520e741a38c090e7e0794134824101921b7c1118155022203f438488cd0f6a12d43c481ef01b606240fe862702250906086801100461cec067821d0a1218f461582410e1223ee14488fa84d7148c35488d90e660a2c44a85c1054a0aa41a58bf70a3a361c77f873b0f1207bc0f1821d0a1209ac0c4863d0c0a0374384897185122e1a4b3c8f90eb61d642d6874a92bf1fa43ad85b70ea11ec64af87b10b9e1e6a4afc5c50b8e1e4a126c2ab055209340fc8c0882130bbc0118109125e041246cc8d90b8216d43de457f864a1d422a6c515054a0aa41a542558a2e153412a857e9273145461247e99272173c2dc879e8f5b1eb43f487928f5b173c2e687ac92731ecc2dd879291ff23fc44a48af85520a9c45746f5912a0c7c45346f18a1e0d2a1e2c6a905de004401186f5078a170437883371e0124de3d687b30b521ec249ac5b30f5924ce13c8eaa8e571c5c0e6872a92630c9448d492f87ca190a45bc2ab054e22da493c279038e080c14d491b9236249c3cf85a90f35249e2d985bf0f79246e3db87b90b5a1e5a480c209053523fe3aa85bf064a1d2a258c2ab054e12c44d848f991f21ef42dd879a91f3171c2d7879e8e671ccc3db85cd0f35237e008802301a923766078b9b17e6035246dc3670f0923663dc85af0f6d235e14481ca919b1aa439985c10b5e168c3dc48c784260a6a374c6e9053122e611b882c9163389445847338b82171c3cb471f8e3e073439948b7895e1152457c3df06b521b643688af0f5922d622f84630e3922ce29485471671215610e85088e4b06ec42a41ef83de1c92458c2ab054a00940088d9b0a1a1112457c4690e391d363d487a70b821d32453c7430eda17043b74895912a1ec43d685c10ea1228645087970f3616f43c948a191421ec42e487b69143170c2df87ac913f227c2dc85c50f79227e3d985af0f61225644a87590b7a) (ReplayFast.packedGroup 6 0xe2418a8c45067907d60fa8d58852b0c5414a451d862a14722a2c393055114fe18b8ec48a67073448845219bb63b041ca81371a2d14761c9848b0551145e6a48b0c8a13120c66b45078856195a269c389062e0aa225ec0ab14ea0b9225ac315186e3112259c3f51c5e0fba258cdc318ca32aa256c0b31b4912a618a8bcd17ca0aa2008c0110ab91286008868a8937004467044418022151221fc0110f7510be008884487d7004436d43e38022315a1e7c0110d5503b600880ec874700441d14077802201da0c7c011031d037e00880de878b004468343c3802234ba1dcc01117cd0eb60088bb486ff0044684434b80220f8a1a1c0111c8101be008806e82df00440b74337802233ba194c01109790be60088dae85e3004462042ef80223652173c0111af10b96008862485a700445ee42d1802212b2155c011096505b6008816c8553004417c40b3802202ca013c011004d0a9e413849a854b0eb4157429782121162089c11307810a562c9885884df34a4421426b80522ada134c17b02f2059c28e84fc844b11f40dd82e50951087e0c88c0c829f053c439887b03aa22220a7c14f10e2075c43c414f83a6077c440414d829a054c0a7814b0f8507be28c8c7e834f2dac6608d1303c6386460382da83370c844254195928224f41b5893a82af0d345b5411d95ca1a4a088c011050639043214109802206540cd802681fb0044643837f0b41036e6d18c0d01c500ae1f58c86804b0c1c16c82d319a20b42011c0850391007e2c785f8803310542fd401180560bc4011801904de125417782a505520044190801f0a1e0d2c1e18121011d007e13780110462007c17882ef054a00ac6eb807b11bd004600c801101b600ac19085fe804700ac01180190022036c17882ef054a0aa400f82a706420c8c6eb85ff00f6143429d8205189e09aa011c2a90a320a941a582ab1802006400880db05e20b9c20b84db034e0c9a008c26f003208940158111054a004401182a702ae00940f780ce804b0bc400c811104d2146424a822502ae087c07e81090bee09f4008802502fe0a5408e8ad0852b0a9c62a824118620a52134c0190222089410f80fd021217dc13e852905de0a9415482a706960f0c09080c305262ce42c8835b0529042610f80fd044a044400c82f105de0a9415485270a1e1784084834b0786048408c829318c62ce210fc1110032087c3db850f1355087e00c82250f360aa415382690f1636ec10f4269844a00641b5879a843f0ddc370415785de03341e183c48223055c01583210221055e10f80190bc208dc13e8156849b2eec2668bbc843f089410f802a848308141a1421f843e0cdc135421f854a0a9c0f7c07b05c10066126802b0642006428a811185520a9c284886904821e5c1b28dbb0f110066126802b06420c8c00c81ef11660aa4153820d189e0bc417782a5003e044200cc019049a00ac19082f105de0a9400f85db066e04466eb807b05290066126802b06420c8c3548521043e161c00c824d00560c8c19086a90a42087c28a857904d10066126802b06420c8c354821f0a52151c08885210032004401185830a9a096c06b424d8bd6142c2a9824d04df0c8c015424d84de1aa4112824c84df09bc285852705560aa46d3856284df09bc2f482e70bce0064147850b05de0cdc1f7880301b20ca425a84b1052e077c3d943298f261d2c0ef8716852f0f3c25a83cb03be1e1a137c019051e1aa4112829680330064112c321005500661128547003214fc137401980321aa4112852900560c8c29082230dd10066112852905ce175c2ea856f0ae210bc37583270022006403d854d1ce5006600880230032007c153883d03fe06bc1dc8a1e844b0ca42b0856b044a369c13742258652136c0f78571044a10fc14986ea887f113c0f7441b80fa06ba194c6a9065200ac191821e86531aa414bc02b064617ac126429383fe0a4a137c5270a162ce2134c2970481089610982090dd504261048108844707fc480421f88821ee420d87b283df14842fe86a882af0a6c06d411185560aa428b402b843e02d4088802b02ae07bc2ee843f01b507be01581ef0ec5055e3a187630ee6055c0f7c76d0ee21d8c15383710eba389c43741578b761aa42f3876f03de1b2430186c50cfa150401280110032008c2af875d044636240ab81590d42030c36a4223844637bc36a41ef9bf607bc1e483cb0dfe0ca43b0411180560b9c088822504fa176c5ec8327016a141c4594225822200ac3b18773043e17b435485b30bd61db210fc02b05ce0c9a088c76f01fa00ac08882e70bc60c9a088c76f01fa00ac3b1833711060b9c2f8832680570c942bf81110eda09a413782250452087c3a186d50e6e0324015875d01ca0d9c3b0426f8eda1da43b985b10d5209bc25087430bde1dbc28085410a6634ec35644a183ba1da2137c2ab054e1194611876684d30c943b4857f02221db413485e50e86128403c8699031a09ba250c1110eda0c943b4857f04d217943a182250bb2169c250875d0ede14043b482f105560a941538c230ece119429986b30d1e134c3b284991801134e15382ab18462f043b344a18daa0dd43b6426f83ae1ca2134c6a90b961d0c1198c10822304443b985df01fa15643b741118afe08ec088876f0bd214e2088c3250afe04443b487670942156c07e85ab04d2))) (q (ReplayFast.packedGroup 6 0x7240dd87270669174654a8a8f05fa18742088eed15151096017849f0ba22dac6608443039210941d68087193e06fc37c870782561d82212c2dd060e1e0402a8cc116d6127c1a984ad084917463b3849f0e5a1da43b18af915ee06fc2668d3d080a186c33d8707082e2bfc14685310b1217423b4c4cb09b61d8c57c8af715fe34f4202828d0a62162430d867b0ba11cb63b3849f07120c242088c4503921da4193807b0eda279c57c81bf099a1cb43f1891f05520dcc2ae891c8edb2f84009857f15bd1da626d876d15fe06fc3b4476d837e2f8458b8769881e0c8c48a4767805e127c3b2830716d6330402a82dd0f0212b419ac443004e0eb419a8424895b127c01181bf0e4d10962088389088613bc1e78807084a080c1078191095a11d23b1cbe10ec51d965898be115f51d8e2998b0a8eb71d6c0534761824e2aa23aecbdb1c051d6e1358a89159e127c2668759060e330402a82dd18ba112c3218a9f08fa34c23accac90eaf2f8456747558822211a35bc6cb01e23c1a1f5c41119120fac4234533930a1ada288c19500ba16ec299426b84d62aec5ad803516c509ae6b78abf150e1d545198be11572068c2888f0504d51d565438abf093e13340df8be11572330416e8ac10392245c26d8ac51c4614c448c461d8c3a379467c8a928ea339244f4474d98ba190a2acc0870ab10dee19d837a854b045c1524441824211021d0c3a1123d1d2e7028e191bb91c261fa83f307220e4c384474783b238540868c948e8b0e54154473783721cda344c68906511d0e6808b608e7f34045bf44bd871e046425e473d805239e239cc10d021e312455245578a3a1ce42ab42d59c260d4416a473b842a39ba384cc311991155e6648ca906921c246b645558d82319a082c75306ba0e5c08241fb807631a476481fb01ad092e2aa85568493092c2aa82488e730d0451145578aae0aa207bc1f71c7a045c15280f711fa38ec121857704c50a960fb82a48e3b1c747544107872a041a39bc1bb16811cce19683be8e5f009c27b816a8e5733ec05b80d08ddb1bb43a98cac8e5335ec309461d8cd61a7c35640958cda187404a472380522eba390c00119e51c7e5c088ce8ab302ac74d85588e3b29d470d8e5680c30834105806105e11c662ff827d0bed1c5e6de8e930d851c4e00a80d68e2333ec345470d8ea63a3406b42b389ce0aca385c0f1080a0dea348c6911bc11c26630870c868f0d1c19f843e8e0f072448f46ff8b6623042f5890283f710ec0fd45218a421e344a5459d9a4e16742a882a8844b0e0c14f84cf0602089237bc8c10e16241a309cedb0c261bdc2e685bb13711bde3098edb12a616cc4a746f5927e25e42da897c8db30bcc1c6838b1bb21252329c97912fa16a44bd42498ca6092404382a88d630ba478646ad899a39c22accecb0ab104be71f812e86b32fb436c430f861e0d622dbc5c30b6d14862e286ac88370c5c29042a7909e0a9a0f7c52d03dd08ae119841a82231ac4088421d84560872057c391015d1bc601e8cec859f00e416746eb816a2e4a362c41f10b504be090812e89f313e466044b985d612e21aac0871c760aa2057c0af06a9085e1038217035d1a5e02e86c50a6725a449e85b500b902f673485331179003605e800c83e307c412f469392661a4a122c4830ace091434b46e98dd22cec5b6812716951ba60988b2702522c82370c89d113616a444c435986b2371235fc99f0d7e268236fc94703b223ba36ec39110ad1b6e1198e348db3303c5fd81788b9f170c2e746d7921a16b42df890a8a6f303c29b81788dab268c4d085af128d1b460e286c9840214ea362c5b31bbd1afe2d489a28d6b1f0442688508b9f17242e78954850b0c441428e5e8d67200435989a50b96252a359c5c50b8616f44a445b78b9e16dc4ac46ad8b56170c4a646ab921a25bc47846a9851203f234bc3930d2d1a863bf8b65134a16bc4a44413882633642fc4693907e0714262468f977e1ff2142c289050a1312345ce3b020919f628a8e468c273b6c602899f0b6a251a12bc85d10be16c4430418596ce095c5c681850b7a255a152c0ab00722ccc06b409186760a92033c0410606019c30980908ca7155c12546458d761e64125462f80660452316c21506ba1bb2240c2891af511fe240847f09bd1886317862d0c422f4435a4643805a178216dc50d0a7506ae02f8c0705b606ac102835c8c83063c0d5429384120a4a098c12b026118f6024863c89ab0ee41c6850909aa10cc21c883089531474254415d851a10340ae463d930a336a302ce310c0918a61ad862786660aa2312c4c3031a1772302cbc50736139c2224603970228d22f9c1ab01b517c62cb858f083117b605680ab0735179e03d858c8bcb021c09189ac8bc7151c2ec85808bc3021c05580268bbf11642eecf0f0985175e29883c5933e0c844bc41f59196194a0c3c0871a6a0aa205cc167007202140c38e9b02fa0f1405c80bd03e917562c9841507e916e60ff820b035e3a9a2d1c20f181a191a2c8c43b17c5161e6618d6d1c790a9e6698349068233dc21d82a68aff15ec24e457981ce16322afcd110abb0d1c69545598bea38f46618e6c88830d1422088288a131354284400d801a36da2a2c4870a89154e0bf8363171d1536199835a888f0e3415444138ac217e219ec483088d044e2098112862b) (q (ReplayFast.packedGroup 6 0x358401889f705a501de03f807700fe0e740898395054a2b42089c157011601fc1ce806d00ef2ab40938aad1a962bba036c2dd00be0c2c3c08b6b0156045c6b081f301520b9410d81390d5d007e26c8563003d00c604381171ac200c40f18d130a3202ac0f9853b06820b7c01d830b06b601dc64e8cbb09d61cd420f805100da1fcc192864680ef045c6b080770e3a0bcc264407f8116029c582808b0242014c03f8aad15f635247728b0d0c361d54089867b1626156c58d828d081e13446ff85d285cb00b46608b6b0a56114c1ab835d04360e5c53a424786420c8c44b407f805a33045b582dd0a56114403f883681eb2aa46a48aa480ff04840fb870d172a02d40a3405386160e3c7658053048e01fa03bc0ab010e00ec2c381f71cae10d40b3807702f902a601680f5015209ae67d8e4684c30154055802d072e1cac03d868e82270e24089425590ea21f40e9888482ab1f24443815510450946208838906be379a123c411188907066a48afc828f04842fa85690ea9014e1858087071e04640558585196a29d41728147048e386c10c883900a6034c72d841704a906fe20786b282c71f2c3e283670f8d055e28b8afa80ff1044185808700fd0316078815a806300c427c4081891612246b682c280ff1474029c38f010e20e472740418612104417382dd198212ac193403183c60d0416f8d1300620c2c5b580550f02155c5df875302da020200cc4d90b260062012c025011609ac02980a500a63404012804114bd014e0df802500820c14559805314663b7423e8ab7053e01fc2818385157e13341288ca71c422ae203fc025008228cc24f8abf099a15e41288ab880a72b04012c04100a6340401281c1014a29c2012c053014a009419d840b066a01fc0298d010082295a03fc62f00a7022c04a80250082127c205833b066a055c0298a31153e2aac5f08aa51982110c3a5405380a6055c012839d037e0ab404580870156045c6b0877303e60984299839500fe03b43578a75054a08fc23d81251a8a185431a81b513ba058c0624261804a0a7c23e82608a6727bc1d4c0f7159909861828ca51a79055e20581bf00a6127c04581c90ee6055c06c826109b60c9478582991221098613084150ec23c2c3654261923e133456f41578816055a121c29f1a99055e299869102ae2b6208ac3250309014e045877100a601043438115014a014a08ac05300660104205802506760cd408a8a5880a7022c029839d0129014e0458095004a102c19d8335155a15b41d48025055a022c055808f03ee0a9408b8e3d1986395c0f98395072e014c6b084ed11fa13f407a85150436090c704879d04c115b641b83a98082290a071c0e306420c944ae40e393120c8c4ad40c580a2190a012c3a90ada00940208726804b127c012873f0bc2070405280410d6d009605280330106010424f808b004a01840628bad00821d5c53440c5808227245f089c4804b020c18485450066031416c8dcb004a10ec2188dc903de06b478480b5138e13bc07145e19a02127c39f80a5081601042f0869106a229ba39fc30705b200943c08ed9006d1c9e68080a514d91ade53d8be114fd17860208a8317c229f22b6c3a90082127c2b686b7007228e4576875b099a11f41838cc105ba015462e844b0bc234c455146cb8532133c48946b7875215b45634691860a04ac3488d3c8adb022c2b68edd014d15b60df849f0ee61d640f1834105be344c1838cc1034e1e042778bef0e4e01c21d4c3a90ef215b41d44687814a2a022b6c0a5008229aa1d4caef15a21dcc6898435011e2c4c4fa89f70eca13342c3847d19822ab42258d30866b049c1d486871a89070604581c081db0c243a24041808203b40458e8304d5010602080ed8ada03b43a18ab681db1dd4076856d00c60cd4253c2270d4e10ec6698cff06460334253821702f10cd624f8a0b14122b3c01b833481db15b430f4037806e020c062830705b2372c0128c5d068203b4038835c8adb0c1435b87750e7e33fc3a380f10ada1b2a39fc7750d6e1cfa3bcc035011d1d1e680811f17151b2e680862f16891ade3a387790d6e2b3c35382270d9635bc1918a2b094d1de63a386b7159e27cc1538ade8e8f1dd46b786b717761b2e36586170c1603c4034861918a21d1a3bac0630ee7022c0534771873a07023b7cead0aba34923b6c587011d1da61cb83991bb235c207cc219040e03e23b3c7670fee0c84404476789960c8c3fa476395521054558476195ba1a921f5c30907d503de15380f68e3b045c38e46b185f6355a356c2f30d610bf617e86ac8ebb0c2c6ae42699cea09a205cc4eb017109be18b826e8eb72bb45f08ae68e9b0bbc2be472d8b1a039c06a4579860e0b7402a874c88ef113423b44ad895a15e4068461d886e0d2463444ad981e2e6c069433597c22d620e0cd6f012b0cd4548875b038209ac24f8b030e5a2c04095809515ea0c1c30e8ae90e4628f401782dd16d6330462e84ad0759025604a8de48e5b0cd45818a910e5a0704135849f17c2133457a875d0d6e28f23aec2dd1b9207245848917081e37c2396c3351609010618280410eb90e1e1c38b00866b09ac3ad8335014d187618382d9191600f40128dcb086a0cb41ae821508ae265a2e8c917114a077c4874425882e37b219ac02f093e10944e88a970ba22dac660805505ba) (ReplayFast.packedGroup 6 0x17c1a0839b0be215843ae81c50d92044a028c01f003601440f282e1003e2f8c045801f003601bc028807703ca0c2c24180830552340401980110282135c30286ed1afa17742a582cd073617b40b7816d065e03546dc8c6d038a053c05e81270256102c5a740778616120c04182a90066135c5e6811f0716054431685dd08a232341a383c680a3007c0378d010036004403b80a900a1044e34985f8804f12fc26185dd0be2065c0c985ed004d0146185848301060aa45e284d700a22e8c24b84390bc635f2054c01f0642017c5f18011003e0c2c241806f01060aa400d8077178a10641fd80330116135c5e6842d0c0a33fc2dc810d1afa156c2f785e90bb21d7420981c5065e0ccc6dc808b00220504054812702561ba44518b4e815322440b1836f111501de185848301060aa401984d7023e105c1f1838d07620c8467f8bf50d5a125420f81a712561ff428d871280df022c053801b814a006a028c30b0906020c15484d7178a181420c8ba30bb2125200dc01f0022022c03b80510036344c16f81e30c3a10c47068341022601bc07a80a8822710c4241830b09ae2f3442c8597172e082c2ef40a983ca135c5b5805f07be02a4176875c81eb120c18584d7179a08241228d328153135c241834b09523b343ae408d8e1e076c3a7401b8116007c008805104a201dc01686b900363244091806f011a079403d81571e1612b435a8c3101ce02a2046c08b003e004403b805104a2006c0918c9102ae3c2c0cd406f89ae2dac14e83d902ae3c2c0898c988037007c045801100a2094435c80770616135c241808d00362f8c42c85a3027e079403d80f500de1b343d78d7c80df01ec2cb84830616135c5e68221055201bc6ec8e3702a903d61f680f511fa163209fc01f0906135c185801100a2022c128808d17c6168c42c86b907920f941ef834b027e049c61e413f86421d7c0a68bd90da5006e00f801100ee01440458251011a00b400d81e500fa01ec2568e8b1c6e2f8a07ac13f042a177a00dc01f17c6007c02880110116094404680f507920c2c26b848310b2168c1a5801b03e60a6c190814d024e1bf20a6c763051a1d0207ac30b09ae120c1ee83e5055230a43ae408d89060c2c26b8bcd01162dac660835305ba0a7402f845107be1d74349827f038a082412284fd0aee07e412f405180ee007c18584d7090600440458141011a324409180f500a2344c16f8edd03c607941a081ab10b217646be4051803e01dc045801102820234648812300a203d620c81e500f60a640a640518906135c18582db005a3b4c5e680f5024e1b8c1548bc51746163c2ca839b0bda0cbc76480d703a201441e1849485b72dac16e875301520d743738626811b007c5f18077011a0b6c10cc30b09ae120c10c8d7c811b135c241829d011a106216dcef1003d02362b88e1680ef007c26b84830022022c03b825108220b9c35c86fb1dde023478587490d9d01de008801f05b60b9403b80d885cb022c0a082dd1d460a64785870711090b6e241830b09ae2f3409742a5804a2d445a68c8514b50986289841f088905561ed83e70b1905360a687bf02aa2082128c4150b2609442b8856b0906135c0538593082a0c2c14e8ba302ae13dc2fe853b040a30e464142518906135c24a85fb0bee08dc16d41d18ac20c2c26b8483178a0e6c1998b6b1746176429181d084372dac1d68cc0843321642d18d7a8357078c16f81ab16d507462f381e4834f21642d086ad041e30320acc025173d0046317801081b7009406d8bb08023022c00880a6823b00945228b0f1742185c3338e131e0a2bf208cc1a701d300945838b0f1ba62bf206dc723177100c61c780870552157408e40118022036c00f802513f627e457180f715a500461c780db010e007c012808b02b20bac05581190b0a00b453a83070612150c70d821501d2033c0088ead00622e620acc38f003e021c04582a9090a046465a8585097a04746858d611d6a0cfc2ae87b5181208645b582510a85036e317801f0116086c053803b0156135c0438edd05be05640ff820b03a2358465b8641022e036c50f421b8ee6007c241808706160aa41c784d7179a0dfc045821b01b2045c6b083a88437086c00f8483010e0c2c154837f1ba60a9456c838f07020c2c16e8e1104c219fc0868c7515ad0a966e9801f0906021c18582a9071e135c5e6808b022e01b46b080f71591086e00f808b043600ec0538483010e0c2c154838f09ae3b7416f815903fe082c0e88cb70be628a210dc773003e120c043830b05520e3c56d801f0906021c18582a9071e0dfc045806d070d0566241830b09ae2f340c38d12803f007c152815904360b940128b9f1692102c05280c514ed0b96317815885a7009457142a59a020562120c40508162ee210dcd6f02b1070601281c1161d056600f802516310556077815902a90576093812b16a5055e18582990482210426c8593082a38341f983f5066637a46584113810e381c09186e4811b0a64420865080ff0c2c25e40779a922b6200fc01f011d00c66a480d8803f340404580a700ee0b7c03f8031003e2ab457d8127021e0e1417f8dd30c422c340ae8e0d1635007e03f80770062078c1a0834905be344c205830b09f201543c084350c4614ec55689f5195206e4046828b051a007c58d403183c60d041a4808b022e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a12166c01114910a960088a8a853b0044598427f80222a3a130c01114a509460088a4e848f0044502424580222ca2120c0111499086e0088a0683fb004452541f980222c9a0f9c0111531078e0088a9483bf004451741db80222a6a0ecc01113a107460088a8c838b004454b41c180222a4a0dcc011165d06ae0088b2483370044528419780222cfa0c9c0111511061e0088b2c82e30044591416f80222caa0b1c0111395057600889cc82b70044500415981ce1cbc627415783ae077c3e64155802a0024067414f826e1af2060c57301810536008814d01460294548414d947a00440508a54825704ac154413f8b8e25b209cc4f709ca10cc75e41318e9a0bbc759412b84ce049c1f740eb89e60e4c09380eb07dd049e1c9854f0551047e27b848d044104762c483ff120e0c9447a411982721af206dc03b01b62e5a089c58f174503de43a88c902a622ea07ac4cd064623ba074c56b1c95036e1a082be818b120c5e68186816f021c64c8397073202ac18884d709062f3401c8a731bb238ec49c849481271b745f140919bb2125a046c30b09ae120c42c85a301f9022e046808b03ba1c6a045c1d9011901fe28a80b680df1144356406786da239a028c4e71d49012619288f0805f0b5457f4025932237f44c7401d91de2fec4cf4011804a004400e8ac316be00d45b4401d805e024c00e80110b2234045aa401f864223ba00ec773003e00bc16f804903ca135c2418d130616022c008801d10b217c405284c903c610c44ea8d6c803b0b7c0f28edd014a135c0f18d1316d60d040d583d907be326400e82ed01ea1792024c0a500a100be1858011005e020c037807f0906135c154804916de29840dc8a0d141e068c5ab8cff092e1da408686dd0a062db4327800300cd01fe0088b7100df00bc037809301060c2c24182a9070201fc0488ace8127004430f407f803e00445bb406f805e020c185801f00220124037848309ae2f34154838100fe0cec4318a5d0123135c2418cff092e35f4086842d0ab6024203fca1314c606e401481a316b6019c24b86dd16e901be024801100de0cec4318a6480930294017c011156e00bc0088abe805f007c0088abb067600bc4318a32805f004400f8abb15660cec02884d709060c2c045802f1572012455e837f04a21ae456284090a6213444cf898f0f5623f41a58ba280930124008801f1576275426b830b09062f341fe838319e63314086812502622fe407b8e0907321912017c0111566135c1858483179a022c16e8b6b053a29cc0178dc907be1ae4562869300ef134437a402f853a0fec5b5834d005e06e400889d5157a1d4c181807719fa024c2818c270ed223da03bc011003e2aec1c1830313aa185430b86190d0219cc3468d0f06f60f5c08680ef024a1c44098406f803e00445bc405f810e1da424d401f9ade00940088ac30116007c05340238a62224200fc05109ae007c008808b157e008c1a182510d722b14029c53109a21eaa011c01100a2135c00f85030116050455e813100a60b7401140539d46223c2688ac4804700440118abc80a3004456040238c7a2ae200fc08b0037021c1c7830b0552120c029807e80230094008801b003e008c0288d011692017c20580c51a02009453b405f9a020562028c023003e006c0088025155e291403b8b06804735bc02883450036009401181fd15c5008e028801f0036047200fc0a500be014400f801b02320b7c6e48f09004a27ec4fc8b15163a2e9c298802303721cc202fcc5300a3006c012806f00a2017c6808a77172232140ac407781e2102c0ad40519ade0142037c0a500bf004400d802500a2017c578405180a2006c00f8eef05a5017e0128aaf02e22c1a028c01100360144680808b0282017a028c08b014e014417a82e9003600b40e082dd18ba086a028c0110036022c0a080511a02017e02f80a51ade0094120815d0116072453b80db10fe3214392405f87f6004400d8d01004a05740458141014a29dc078805f054a056c06d405f9a02105c190807680a3007c008801b004a0574045814100de014426584db163a103c3818247063a0aa42ce848f113a017c44d8bff0b5e2212028c08b014e006c028806f864a022c053802500360044045814102ba00b403780e905ba0c1c5b58cc118ba1bf41d6406f805a009400d8011011605040ae8417163a01bc0e0407785323c2c442406f85ba0c1c5b58cc118ba07241d686f90e0a134439b405f804a057458e840f0dc21c0c18e859c80a30a740e0401b8022007c045848309ae0c2c5e6801b00a201dc0f2805f0c3a00ec16c806f07120e441c9832b1a6612540538d010b02055c19e8593107e1b442fe405f803e017c5f1406f803e120c00d830b0116302c154405f803e01dc028801b0022022c0378d0102ae020c28e830b09060aa41a18d0103ca135c170805f03ca120c18584d7179a164c25f85fb05ea0984166803905e21b72054c321058101de028801f082a104403780831a0214745f184d700bf304c6be40518036007c241830b09ae2f34008808b00de020c0198d01055201442c88d47035a2f1401381e505b201845d18551073635b41998d7d0a46299c47440278616120c04182a909ae2f346a38bc50066017c0308ba30be217b425880270212303202fc4830616135c6a384190c3a020c15482d91e06) (ReplayFast.packedGroup 6 0x19843318045008618ec30881e1191e09b4079862b0265001e0d18503070a0e745618ab7099a0cec6af89870cc21964003863b179e04040f080ff047e0a2c0868c9104ba07dc559401d8a060e1402d839d024a026c0bb817b064600745618ab7099a0cec6af89870cb2001c5e780ff192215c40dd83a0803b068c5618ac5081214c4266801c82f7026c0428dbd1daa0fa41e781a3090a2f0c56181bb114905de19082fe82e300440508ab880230044001416f8b26136434e86a309820bdc24480e7052d058e1c48309188a3224196847481f703ec399415d816a17fa0adc32d010a039c618820d00ae11720a4c55302f5050613b82530491046e0cb80a1162103be22c84c081c702140d6869900b2059417c40c7861a021417984b9024e0fe2052ca3101420b3204ac4cd0ecd024618680850dd60efa046c19b014228e2045c76b0119006e0a6806101160284518810f08fa006a046c011014d022e00881de811333e4335869f05f9020e08d824880c30184519407b861a0e5409b85d480c302840fe404b861a02142ce40339de208645f14027862e1512012cdf9049e0a0404f40238142004600880231a020362011c0230906020c110830b0a8a00946808244804b0c2c24184d7179a089c048402380460092008c023004a004403d80271a0206e2013c62f1a02120c041830b0552135c1e48d47014a009c5e281e505b22e8c2a885ed18ee07ec0868033059a326c13040338906020c18582a9079218bc26b8bcd1a8e2f14052802703ca0b645d1803300c21544258808d1afa176c2c881ad0096100403ecb810dbe077445e407b89060c2c26b8bcd0022056c0fc8bad02e10046008804b9a0235bc14e40259a020b7a008c0111a0206aa008c011004a012a008cd010c5e0042012c3831aa9008e012804b006602243178d6f1a0204340d58023053901b6041808500050136146840d170222f2025c0a5006f340412840259a0206e405284a7014a127c10d8247006e090456782c902dd008e74482da80370e14121400380060712005c2ef1b65000e01181f317c6008c0f984830616064c0ae81d9086610e41aa802303e6135c6be8193004607cc18580030906135c01c800b17d20aa40bb808b043a1a4a005c01b05c20b4c1c2855b032600e40ec815d0a961b746ec8c770bda0ccc00581f70549002e0c9802303e60c2c001804d03a2120c26b801b05c205dc06b8165021a17746068b6b1d2e077a001c193004607cc029855b009a074424184d70616006c170800b0c4a0cec012800304fe087c02581c11c1a01f44ba40038326008c0f9805309ae156c005801b05c201340e8833b004a15845398002804b078c0ed84d10a620092029c4d71af9002e0f1804d004607cc24184d70616006c17088fd17ee2fc400181db0812134429889790f56267c154807f018e1252001c04d03a2008c0f9848309ae0c2c00d82e10326002c0d285dd08b20b745b58dc9069a000c0e0400b809a074401181f30906135c185801b05c2064c0ec81df06c61b046af8c1b0cbe0cf42618beb0382308c0c88d0f0d322e3c086800b131617b464c404d804607cc2c881928047064c0f1802303a22e9476e827f0592077a011c1e3099a127c00d82e10676008c0ef81a31abe19643318611009a076c26d81c903763484456891d03822fc420a8929123e0ddc647404d80360b8401181df1abe197c33a81e3067601b470e402380360b840f181930046136c02981db081214c402a402380360b8419d81e3055a1334011827f089a127c0dd81c9123a249447e84548047078c266849f05ba0724732401b873a013405381e30326008c0e0801b09b2076c201853100a60156191832512d1014e1188bfb17e62fb41918d148037006c13f802303820d440f1830b032605740ec82e5080a0154029807b012a13440e281db090615bc20b86d90f060aa204ac9630642265203dc35b06c2139c102853a80ab008c0e082e5080a006c13f835103c614c40ed8ea3082e01ec03e8055132a2024263837501c501560f1853103b6105c00d827f004607041a8830b08e2071438a88e1090618a2029c02303820b9420281e30616064c0ae81d9078a13440e281db090615bc20b86d90f2a0aa2011c1c500360d0c26b848300460a54284402383c6076c01180528083135c6ba401b803639ac0ef4023973637f4691401b83c6006c208819305ba01041728ea3060a1ddc424401b83c6064c0e08e6b03be0b7402a82e500363a8c31182d30282076c094853d004501b607882e4809b02540f9400385ca0cec1c183fd00060b4c055804b04fe0e74156804d0cbe19d45f5870b06f6331c0ef80ef021a2dac016826b01a1013619d838307fa0b9400182d3009609fc1ce82ad1abe077c0c9804d0cee34840f9806d054901361bd80ef1cae0a92025c33b07fa0e0c0b182ed06a20c1c02582b100020b946788c2d0cd2052433a837a80970d4417d833b07fa0e0c32c865f0cca19c433a8beb19e20b1435883d506f20dec1d380070096013413a85410a0208a415082a30c96107426f430787061c846ce4003821e32cc0018d9c860b36840ed413982721dbc2fa8439066d0c0e04284d285ff0f8418d4011802239ea17ac0110b150bb600889ce85cb00445434133802204ca170c01115210b7e0088b3685b7004458f42d38022)) (q (ReplayFast.packedGroup 6 0xb64118852709b20c345e9803b18d237bc71581ff0102021404680ab019e045c047402f9e122f8c001806d061a00bc1778bd3100a31a2017c00301520224017812305b23b5415e8dbd0ed612bc665851f0389048e0368003005e01040a680a90112344c1868ce7064606a4091818901de03f4568818901de0a6c0ff816f007a234437981671ad903be13c827d01de24ca017cbd3008232e4044811b029a344c01782d919162b42017c001158a03c4000802f176e101416a402f880200ba081c103102a20642308810820705dc081416f89e2122c5d14123840e085c4638122801701b4005415183fe06bc73a4089811202a601d80a8824714ac294846f030a28b2044cc6900da000c67382d9061a0ae405d8089062a0e2410684fb05e2025c1f840bb800601b418684d90b2605bc04c809b07ea0fcc17980e70749022600180a10006339c15c8341094202245f18323096a09a45684089800601b4689807b19ce0ae41a48341061a1b040a8812301762f8c0c7874d00aa06bc119808882a3000c689836307ee085c36081ad19ce0b64250830d02a2020427e80851cfa06445c781550646072404d84bb0e1107260018ee9013d071635081c50b7e16cc2e68958838b07142dd85c7137907164aa85ad12ad06666a08196814b000c04d8199014904e603681388257000c036830d08220e2409541c195ee2a9455c81290381070e001875113de278c74789ec81b32b5c06c8adb1d1e2b620e0caa515722bd46a58ae681df122407741b9840a347a0dac06d0b4a153c22341ab8ca606ac4c185b112fd06ae2d585bd130106a635985cf0352171c2df894e8353173c4a885cd136d069629086d48337000c18c858f091613120cbc003040a084409a88428327065c0c987db08da203a0cbc8150fba118c408419388be119c3ec418782f620643ee8469102905ee0bd87db08ca1f7a0bdc46708e2205a0bbc45f08d6205a0b9c3650fa905063ef83710fad03fe0d18abe8147000c1ca8085026e0c5c6b283f9018e10541418e4c8107000c02d80ff1da901ee03d80a30105042e0788000814701b4001839501463b54190832903d1028e001805b01fd020e001807b03860e5409b83170106039c0858ddb0491020e036800300f60e5409b831706520fe203dc003026e0c5c04f80151d86028402b800902e61b0c04180a300f60dfc0a081630492001435d8583083636e41928c3101aa303c0b8c1850d49058e6ed8002810701b4001839504e604dc18b84111bce0b9c6b2859b065212240b9808302c5053e41d8c011a45047e03684f3023d044e0898002829b0284001411381460002008c0a30007004400140b381660be41e0401f803e233a083ccbb1e05000e001808f006a061a04ac4050129040e4078465102503d60c2864d01f903ce207853109a2006a076c50b0a75029e0e988ce814b37ac081408d978a044c63b408983e22b42030c4e31d6500de1028211042a10bc2594001800200dc52140558496093a021c3230351006e02a83c4800b04dc0f486bb020d0006076806102e2053401b801b0112290420580f300060c240008a3b174a023419d80050c6e18e432e8beb055e353c1d7842d1462156c24e8325029d0016030803702e20534520800114762e94046800300b603cc18480050cbe2fac6a78a3101fe010a002c17100c203d40a680371482000451d8ba5011a0cec00181bb08fa0ac41578005085a06d411f8ec1146e029470f8d4b0d82319c7284001899a00dc4e081bb08fa113417e85050d3628dc000865b195e0a9c046408981ea05ea00dc0f5006e291401b801b011a2e9451f80371482022451d401b8376029c0b88061029a00dc0bb84010602089400189c1137e290452384cd09b60c8400d891f146e1da404d8ea8814f03d4053817b806e29120bbc037147d029e0b880f5029a1a9c0468037014e28fc23e829f006e0e0c180866f14821a7c01c82fd1cba28ea0b8c03700060c344df89c100da03b409c8a3681db00dc51a4087810e03b2079c037000603cc03041338642036a07ac0f50616135c2418bcd006e01b44df82a91aa603d4030837f014a00dc0368343147a043c520848309ae1ae4523828d09a214c44a788670532096c24c40f581ea00dc7788a3681eb018426b86b9006e290451f8a47080a13442eb4085810a0c3415440f3806e04340878c49146100de0508036803b0c8407a4007800e03c400880a3000e00740798132803b004405087510346028c0038085004e05c435381ad0816232400e810082e30b641908afd081605c2099c1a30142028c03486090c1a196c6288e9d026610546e481a300d2182432d840b1abe2bc40b8c4cd01ea1d9c1b183f68267357c5794101882a0c84192885303e903ce0038011021e008c3a8873900b6040407f80f282032a8c0d18e7f1abd03fe04280ed096e14fa079c023021e0214013831700b63b5416b832106460d341a980ff026e03cc29f40ff9546102c39e40f38046043c2aa80f3072a2abc26681a3081623ba079c555021a375c1fa84851dfa0a1c0e3820b19ee15ac0d1839f0a1e07bc23740078022021418b82f502e2016c00380ed0a7e12dc021ced50642053a003c0a301420214013800703060b6400ec4ef01b5001e030801d0d8606dc00381a30792275c56189d3156e133419d8d5f130e) (q (ReplayFast.packedGroup 6 0xfba05dc0a107f102ce0508126815f0284622409980b6259204ac0a1188d0236328838903a202840a2407580b6026416b4071802200046af86630c2231c4567406995462adc0878ae880cf15741df403d8072156201dc7e70ff616d43fc403585e6339467b401d884220ea006c01100020074006814d006a2e0403a80690c0e199401d8e13161900760a68071006a2b22006c08d001a10dc008814d00e2000401a8b8100ce01d403486070cca00ec01e81ad012a05dc2248af715fa03cc20284cd15aa007426d88ce811b053401a89db0102003401d80710022000401a8b810906135c2188ba30432163c0e8854d186e10dc0d680c50cae0234099802e80eb019c008810a80e3019c008800101e20b640ba803b0022000401a8b81035a1f446038f02807700440008035170206b4033800d010200ec057816f05b205d41a9807100ea3732057c03b004e00440008035170206b403380f1015e1f4407c807501b502be1918321001a0adc15d803b007a05340088001006a2e040d68067010200bc29680e70166354403881e503d202bc5ef80bb1792364c0df85ff15a902ee06a8231030d02ce10684fa807702cc01d80110002019c01a81ad17020c84078800d056e0aec159802f01ce36ec06a87d30462050201dc011016600f40008035170206b4033800d0176040401d82bf1976108c6e680df1792052404b80f6817700440008035170206b4033800d181a2e146e640b3806a003416c8193083e041a01ecacf006b0534006842d0176004400081a300ce03c4647860f0c0200d4239844b030611e429886070cca10ec01e801100022bec58d80471946384c58c80b3161900d610b80670022000407880bb191e1834628821d001a10ec01e84cd09a2023c01a8aad163227d44fb8b1b173a2c3410f80b2842f0044006843b086a00f411585b90452085c3b6422b8022003421d843501f201d43b6422981760044000806701e2068c006843d0fa20c8c19082b70fba1f4c0ee814113561f3a10ec14d001a10ec582800d0876020404789f513ee087205dc14d001a10ec58940b3882a02ea036c06d0165012e03686a88007012c00140e381c6000a113c06d049501560368054818f031c001403780da00da042c085000500960128002800b001400142258606000a013c06d004e000a048c091000503ae03680ea824f01b4093413180da04c20acc06d02b1088603683ea843f01b42ab421d80da110210dc06d0d1107f6036859c83f71c5c00141f99cbe000a0fac285000507ce26a800283e3106c00140fd80da03f20f7c26f000507a6036849a83cb01b438041e380da10fa0efc06d085d076e421800283b301b411041d380da0e8a0c1c183000501c6036807081bf01b406f41d18772000a0e4c06d0dd506c63b58002833701b41a541939daa000a0c8c06d0685063e760800282fb01b474d41759b7a000a0b7ce49000505b60ba800282cf1b0c001415b9c52000a0abc06d065105460368cac829301b417c413d80da0bc209dc06d05dd04de6b98002826b01b466e410980da0b42081c06d055503fe036816c813f027c001405980b2000a02bc0570005033618c8002809f013c00140c9826e000a05cc13d000502a609a8002814704ec0014097812e000a04dc09b0005027604e800281430c5c00140998626000a040c30d0005016e02d800280cf000c050800d158210ec559402f91d2143422480a90292063c46a400d80da000c050802f1a2600041868bd3007631a41a482c106720b64190832300ce067c07f80f10c06003404081a31606048c58a89f3081603ac0b7815b02ce3a6c6b2817d00b2026474080c9019a116c251885c80cf000c01d82c106460c8416c8c69014200bc689800100ce06c41b18bf10c7e30c4051810301e22ae456184cd089a05444ce836b1331028e001806701422afc0018d13000203c401d83630c7e0b0416c802f03620c845e980a116062c5420587670aaa128a033c00300760b04191832105b231a419c8bd3014200bc689800100ce2e146f78e270186116c05c846f1606048c20580a31d0220ba033c00300760b04191832105b231a45e980a1005e344c0008067017203c43eb87d90fba1f7c205846b160502e60368abf08de116c084800d1565019e001803b05820c8c19082d918d22f4c050802f1a2600042938e2b040a07fc1018201046e30c422d819102de02e40e3815703262b3c0cd806711dd066e45f845f03ae22aa0c9c8ed06da23920abc7dd02ae1f3a0c8c19b0fae064c3ea81730321066e078819b06da239c47188e508be2afa0cdc8e111d623bc476845f03232dcc1a88b7a831f0da4470414190d6050204acc710c0e19940bb8af7012a2bf20bbce131c862c3a0b9c40508162c020b7c00300da0c340758d6c82a311dc72140a981521f5a0a4c37306da234a054c1730fa502263ea87df06d61f5a040c20b02a100be00180a9005e368416c84d91a260c3404081ad0d82085c01e80891dce06440a4408980da06b401e85b911a2085c3608089029206340c7819b09860cc424486f08113062c0b3822b1b1e163c6b64081815200bc26c80811b420b640a68be302de3b9c237800f05860ce40448d1300022f4c091416f9dae2b42091cb03157e2c2c57c840b01e20b52067c40507fa2aea040cbe300060224054802f1b42) (ReplayFast.packedGroup 6 0x20e0038abd1586129455d8ac113b200040408ab302722ad2003cab3000a2b0455f89d90052000403d8ac305c6001c7778aba80f7024c0e8403b82c60012000c14d13aa07fc05a820d0002044c31981b1029a003427481ff0a7605b418f813d007600e45c0403b841607fc03180f1016a02243ee82cb02f627c2000c113016a01ec20b8209082207fc106829b09d230840f381ed010200ec50b80f507760edc000403b801a01ec20b8209082213d42d08083005207fc1068633053613a46108ed901e200ec08d8bd7144e0c840ba403b864200ea041c1ff041a18cc104829b09d2308405a8a0d144a03c414687ef0fd616c43f6407b801a3b7c0a68113010601ec0ff820d0c661fc407889d480f7020c089814d001a3b7c19081ff041a18cc03d89d501e21ffa041c00d029a27ac19d89e080f727ac20589d48003034c06b8633000101e6077827b03f100f60a6861f001a2bbc01e8b05011e01545568163004101561c2810f021500f630f811300f22c344fb800d15de023c568802917ae2bec02d8055007a2ab202ac079161a03c402a8b1b0252101c318860b18e22c4a02ac081011e2b442b9842503ee048413282630522015203cc9f713ea023c568822500f212240a3407982262c4c0d1861f011e2c6426681bb18e2183c31d81e1051a030458d406d9b220096113802480cb07740a981cf110101162e88045014e24fa022c1d503ae22ea01fc3230642184a010c03f004201e201fc00d004201b4034803f004201b40a5800d15ae0a34579806b02e6044c07881c315da01140d1809b00ca081410a806310ea0c8443b406582e6003408981c301e201ac01f8021051a2bcc56b80450136019401f817302260034036810d029604140ba8aed0642068c43b4045822600345768c8f0c1a19d430386710346020406f804506420c8c0328d5b1151019631f8e57005901160068aed15d605d40fd834d19960d74180837d1c7a139c27b8af10a5e00b422284d91b4500fe08980f1001a00fc022834d00422bac0368aed00d2323c56b860d0cea1c2c19c8e3d158d01160b9811301e200340e1817500ea0c8c01089e100da2bb408680690346323c56b80ab1986183c306863b18a2057c092816717f206dc052839703c2026427e84d115de03a4579403f80d605cc08980f1001a070c03c829f00520cec0388d5f0cf200e432c865f0cc61494628861102be0584701806518de049406e810d007e01140e08af713ca279c0d080ab17f20e0c096834f07a205f471d86490c9613fc23f407982e6044c078800d15d601b4573806905aa0ce403d406b801a2ba4010c11302e603c40418b011606323c582860d18a200845538adb00d604a4086815f080e0a2c5848571104a2b2a010c1131606323c304865b15b6044c0148021056a0ce471e8aca8043045c2168acb0042395c03c8e1e8107044c014817301e20cec0388d5f0cf200e432f8663069a2fac3088d9f1c06323c555803f13e2048c56f80ab02fa01d408b815108ae02dc589406d82e6044c078800d15d601b419c8aed034634dc0948aa315ae045c71e802d105e0c84415407b958e38f406c406d801a2bac574811301e232f4341860b191e2bb2030c1c7013d0016030818f00c201b41ca80c9012a01ec1e480a10d76022c00281f1082a0c9419082490532020c1008c4f09ce306461081850ec101b603080c90d76379a030c11907121044057806100da08141068211042a07bc07b81571a81018608c8389082202bc1128061011a348c05f808e811b0e2420880c5012e0a3a030c11900c204c4046808f012f08941c48411018a153c0e8856f04cd0236208858d011e08941c48411018a153c05781d10aba0574133406d823201b404680971a461d54618805b019604f400e808e812f0464089800d15ae00a40308131012e0ef477b8389082202bc1128221017f277c2ae4097869a0e2420880af01423224086808f03a23444048857503d21a944ef8613003a074c1f68ad9013e011c004872d1c0233a4303860d0cca31441638dc1158502360768e2b1a4501b604781ff02320e2420880af044a0034089855d003a024418f801080c304641c48411015e0894089813101d6039c08f86330c7e07fc1018201045e08f40618c311b76348c27384f700c2025c6f3808d0396157c24640618822047c6188c89017e348c6dd8389014201b40ac813300c203ec26c8e76826707a40bc40c3871210440578225026e025c036842902d6030c0e8855f04cd030e1128411071201b4214800f0185047e05180e5026d03ae08c811308220e2418786330c7e080c11784110712016c03681eb003a0894214800f02d6030e0758180803b0e2420880af044a00342ae80911a46288c00e8ea080c3089421481eb0712104405780a100c2047c24681e30a92030c6914131852604641128299089e157c570411982262b6c0068c9115ae046455a4127846a18ca08ccd55070a2a82085cd550225041e1018201038d018e03181ae805b018c0d64001805a0002027c04f000103e617481a681eb169c07a40f7814212ca01bc0a1006d03ce175813081df083c07740eb801a053a071c0cd0435022e106819880f301e407140118022022a073c0a101d50076248801c81bf08340cb40db8142046203fc3b500fd004e0a6801281ab033425f40c58142)))) (q (q (ReplayFast.packedGroup 6 0x169c00781cb182e14a410485471dfa06cc044803d0aee13f40ec848f008e2e0445681cf118100ae26786f48037003c2d380f2801f003c00d82330b4e0a6c00a81128037044c0a6801b00b1009e0fe815b0125006e00785a7051a009c5fd801a804f009c08980010102003c2d38325064600dc49e89430a5216fc4a0823b012a137400a81db00560422013c1130102003c2d38027064a0c8c26b8037002a024a013c00f0b4e006c712849c803706a41908c73128616f44a04015841e0804031400f8226006c0078015004e010448485cd0b9623cc1928904808317042e285c70092240a013c00f118623142de85bf11820c9445e40158036003c01380410352169c040814d0646010c0fe8093050e02e40ad8167002a000c10882010c662e043f98c3101b60b3a021c1a90646068c01385a709ae040c0ca828d16f9010600185a700861064190832507be066c0638044804f04540e2401b8132006c020804b064209c41c882f307e6009c2d3851f1bd2313c06a809680970104013800f0355010601380990096169c13e8081012606c4020819a8097006c04c85a7010209f4049804b001a0c7c089404b80b6038c0b34027807a0c9404c80810036044c2d3822300ce009c26b804b001e09c4046839117023764363409980060534089802100b1025e4938166809709f4049401b80360c9400d8043001e0c840d54043813a169c1f2804a8037169c60e8235001e025c04c801b0086026c05285c30b7e073449440a581360ddc49681d5136d010e13d809d0b4e0c8c021802b0149010e02185ad0b7e2602021c97f0b66260a00dc09b003625ac491832303aa268200dc09b008624840ea801a808716a42de80a700861afa053c5bd0b4e09ec04e809b005602940e6891e814b169c0ef4099813602640e687e0813309ec04e809b0b4e026440e85c90b66206c40f802b03bd02662df81cd0fc9025e2d3827b001e0234015809d010a024c020c4830079003e00785a717d9003e00780410079002600a800901ad003e00782010123169c29e404789a22b3a007c0810b4e0244049800f008e132c2db81a4808f011c1918037812e250c01b8944812f025c4b585bb1305025e2d7813e801f169c048853d020e003a049c0fd0166167a048c2370535023636b86aa8107000c377406f8812000c207840316e9019e10388c6808f011c0d285c70b7626ea02ec90711de16ec37f4047834a254c2d68950806f16b449e4031829a016200ec0150012015c764863301a1000e001803c801f0c9419080448007000c26b80b509b6003c192801d071204ac01b80af1862024200ec003064a003c00e852d098e1534048401d8006136c00e853d09ae02040fe83250226003c006831f008e00c43f980e10c65011e29e811b0fe618cc28f851080630c940418043079a224a00ec00309ae003c101845b040a0d8410082070102136c0fe8325001a044c18f80b5020e00745f98bd90c7e00c402e81b9013e095400b806f008e071408d401d8006135c26d8113001a003c18f8081040a0d840838207064a02d401881b9013e005400488dd0fe5003e0018323000602d400e81750326000c007816f09ae019c0b381bd1ba20242033cd991a8233aa007c3250007003c00184170af626bc0974003801e008c00189ff025d000e00780230af6169c0898059081e000c6078067011a06940888ece811b019c00185a708220234190809680cf000c2d38bfe8007003c011811300b2103c07885a70af6000c28f812700ce0c8440688090b7a202a001c5a7001e15ec0d481850822000c046c5a7001e15ec35c809280cf2e542d3851f00ce02340e8821907160d740ba408d8022019c77085a7172a0204007857b03fa06aa033c57f001d014e28f89270286027a007c00f000202640078053014e02340338b9b184214347224067811a014c0a6800f053206a44ff8e4b0002019c042408d814e023c029800f06423c2c14c8081022602943198211011902960528112814f014c040800f0402023607e8299093a2fb40b840538102003c20b808d0bee1c6402981b4811b003c00680b1082e26bc00081f30db202140538487011902c624e850d02d1029e4d786d91c560efa052c0f10fcd026620882250712348c057855c812f14f45fd81070089024e04080f5030a0a2414380030b32059c24181d101f20102047c14d00b2044a046c201046e335202cc00d000e2ada007c00f0aea15bc040800d00220a640478059007e05b40e9809f11ae064424040598ade37f2007c411076615bc04081e9053237f42b78be3199a07f400783bb0c261a92007c08d00b233345f185650226003c0498d0d013d003e0838d410c66025464b8ce3001e05940e380d11d62084c1344095831a018a02cc059009e364463d822d00c5024e5f18497199a05342ba809f0126044c65a873b100e018c2378ade8127081c05881b8811b15bc6668be303fa0234309808f8ade1a92046c0890642022e6d18ace811300b4089408380de222c1e5888c80df0f4c1e68960808f00040408575091e124c28381c8805300a42048684800f01bc55c8047000e2af40148cf10cda2afc3088c7c80df00a40038ac10106135c0e8848313b22af400080810112022c66b806f0269022e56081d107160e344ec8dd9156502260e883811576033c342855b00a5) (q (ReplayFast.packedGroup 5 0x2c00785a70102000400f8023092600742938e25181e14e402f86dd18f2041c0dc809e803b003c249801d007e01dc00940238016006c00e800f0aee169c29b801f05e6125c19283230d2d007e005801b003a020400785770046169c0f480850a6e123c242803f003e2f0c34a802b1629007e70f800a803b044c0008081001e169c2948c170396009c00a8c7b0dba07a200dc0030016003c2d384d703a2120c5f18001186e1b740198359083207d43944009821a0022005c03d0006002c006814d158e003c2ad811303a20e040148aca8017044c00d8b81011200dc005801d00060534565811d159900760a68ad28037006c00580030b4e132c20c81b08037022401b832306422e04023805d001d005e04080448017000c00585a7011213740238b8116ba2e24206801e8017022401b801700160004050800f0ace15dc00d81e9072213f420f801d00b6010c03a401d801e006c0448037002e159c0008491014207a41c8857709fa108c2d38bed0081006e00785770b4e14d40078577011200dc00b800b04060004050801b00b600742478323010a05d4021c3e9020e027a00ec49719ea201c1a980748037022401b80170016080c22d8e33011200dc00b800b0406116c0254017800600342d3852b09c213ac2938067007e11145c080471afe1bdc5158a15064a0132005c003001a00dc044800f0b4e006c00b80430caa0074048804901e6002a024c0a1008b169c0224043801e169c29c801b001e159c2bb80430002022402484fd0846109c67a804b864635fc5674049801e0764024848f0922012a021c001042208540e381ee8037028400d8057042208540518060803b003c2d385390b4e147c01f801d0b4e147c26e8612803b0c94023871e8037000c00680a1001e169c02180510036096c60e8073013e020c00e401b801e169c29c80030036169c006800f0086195401b80890017000c01f814d001a028400785a709ba184c6d1800b010e021431980591d6e3a041c0824d1aaa2eca00dc0030036010e00785a70086123c24880490a72012e01b8089007e022a024c00f0142169c12d8259183a01cc04f863302a9010e00785770ace000405085a703b2021427e85390082016c0218045983a01cc04f4043801e169c29c8037011200fc0ba83d9029a2e040ce80588083000c0078567029a00dc04485a7008e2e040208325183e10ac22d8189033a2aca020c003010e0534007849712061b1448386f70b66096c477883302023a0201bc0030112003c2d38c170a8e072c46b81b302b63bf4107805b002e053401b84e50afa12140cd80bd008e2e0422d8cbf092623040328ab2806f) (ReplayFast.packedGroup 4 0x41458aed18e2182430386810cca00541d5801915e2005c7218ae6802f016c0fb800a802b044c0a6800d15da068c20a802d11920c8c03e400b81020072002c003000900060018009011e00340a6800b00022bcc0388b08801700244ff4001802e023c78581f701020a2c000825f044e0052000c0030012008c01e808f1e160534000800d010204ec00580250926376436e80ad066610640d8816d022603fc58b81a3005d00960fb803902fe387c649818b0472018c089400b8aee07dc0008081010a07a401a81330016324a011c003002e023c785803d03ee0004006808105162fdc04c807b002a020c33e807f03d2076413380231c3e36441fd810d033e009c08980bb01e23b1a00ac25f004a093c027801518f1008e0fb882504ba07a40364017800600f40478f0b03ee00040068081051602ac08b8e571c7a209427688fd0aee01fc34580a9002d007e0018020803b009412f401b80062c1200bc63f02650016002802080130024007c14d000a0262005c0e50c7d002601e80030036169c1118067001e096412d800b0ace17ac00b84931bb2002406681d100f601e4197833308322f642c640098006003c24984910bd6169c11180670366020404281d900be0cbc20c806f00a6002412b4017801e006c12c800b0db6364400b401b8036))) (q (ReplayFast.packedGroup 3 0x440db814d1612001c035833d03762c1a008c003001200440a68b08802300c400880030346053458140118002000c637860f0c7607840a68b03099a2b6c7788b06801f0034001814d15d1002e0a6800b001a000c5778021000d002e001800d029a2bbc0038b050076015455640018006005400780170226023c0a68001051601ac20a800b00060034582831f09b60042005c05b0016006a00ac0030226005404780f1029a357c02a80210cc600ec3088c8f1555005e00a808f00e2000c0a68aca802b000c0a6800d002a2ba2005c1f70ae2209408b800a802b000c006814d011e008401d8aa3070a01a4205800f0226) (q (ReplayFast.packedGroup 1 0x67c00280710026387a000c0070062102c078800918e218346288001000600ec00f400380060034034400180020582004c00d15d9001e0048003001e) (ReplayFast.packedGroup 0 0x89800b029a00c400380011abe198c3088c6f18e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20127 : (runProg 6 (evenMask 217) (s20127,get4 s20127 0) p20127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20127 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5026,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1379 91),(R Z6110 u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2439,Z3326⟩,⟨⟨Z191,Z5231,Z191,Z191⟩,⟨(R u91 Z1591 91),(R Z6871 u54 54),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3743⟩,⟨⟨(R Z644 u5 5),Z5410,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u37 Z1972 37),(R Z7022 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2947 57),Z4222⟩,⟨⟨(R Z935 u86 86),(R Z5787 u36 36),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z2276,(R (R Z7517 u18 18) u30 30),Z2276,Z2276⟩,Z3207,Z4616⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1399 27),(R (R Z6522 u30 30) u54 54),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2519 121),Z3443⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z5308,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6921 u6 6) u30 30),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2811,Z3829⟩,⟨⟨(R u74 Z716 74),Z5569,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z7058,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u57 (R u27 Z3012 27) 57),Z4308⟩,⟨⟨(R u24 Z1006 24),Z5848,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2342,(R Z7722 u30 30),Z2342,Z2342⟩,Z3260,Z4680⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5129,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1470 u30 30),(R (R Z6727 u6 6) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2589 u116 116),Z3568⟩,⟨⟨(R u74 Z497 74),Z5369,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1761 u102 102),(R (R (R Z6943 u6 6) u54 54) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2854,Z3880⟩,⟨⟨(R Z772 u80 80),(R Z5714 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u74 Z2152 74),(R Z7168 u116 116),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3106 57),(R Z4514 u36 36)⟩,⟨⟨(R u21 Z1164 21),(R Z5956 u6 6),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2377 u102 102),Z3277,Z4910⟩⟩,⟨⟨⟨Z139,Z5177,Z139,Z139⟩,⟨Z1549,(R Z6783 u80 80),Z1549,Z1549⟩,Z2649,Z3639⟩,⟨⟨(R u91 Z544 91),Z5390,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z6989 u6 6) u30 30) u54 54),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2930 121),Z4116⟩,⟨⟨(R Z803 u8 8),(R Z5761 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z2221 u108 108),(R (R Z7434 u30 30) u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3186,(R Z4560 u36 36)⟩,⟨⟨(R u24 (R Z1226 u8 8) 24),(R Z6062 u6 6),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,Z2415,Z3297,Z4972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5038,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1383 91),(R (R Z6294 u18 18) u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2447 44),Z3352⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5264,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u91 Z1598 91),(R (R Z6887 u6 6) u18 18),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2738 101),Z3750⟩,⟨⟨Z669,Z5415,Z669,Z669⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z7026 u6 6),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z2953 57),Z4244⟩,⟨⟨(R u27 Z954 27),Z5798,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z2304 101),(R (R Z7554 u18 18) u54 54),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219,Z4640⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5076,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1404 27),(R Z6658 u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2532 121),Z3460⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5333,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6927 u6 6),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2830,Z3854⟩,⟨⟨Z728,Z5581,Z728,Z728⟩,⟨(R u57 Z2067 57),(R (R Z7084 u18 18) u30 30),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4384 u36 36)⟩,⟨⟨(R Z1036 u88 88),Z5852,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2351 u38 38),(R (R (R Z7727 u30 30) u54 54) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3265,Z4704⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5137,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1494 u85 85),Z6732,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2593 u116 116),Z3578⟩,⟨⟨(R u74 Z501 74),(R Z5375 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1788 u36 36),(R (R Z6950 u6 6) u18 18),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2858,Z3886⟩,⟨⟨Z778,Z5735,Z778,Z778⟩,⟨(R u74 Z2163 74),(R Z7351 u30 30),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3136 121),Z4526⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z6016 u116 116),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2382,Z3281,Z4930⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5188,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1554 27),(R Z6797 u18 18),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2656,Z3647⟩,⟨⟨(R u91 Z555 91),Z5394,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u101 Z1895 101),(R Z6995 u6 6),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2934 121),(R Z4152 u36 36)⟩,⟨⟨(R u65 Z872 65),(R Z5771 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u44 Z2227 44),(R (R Z7442 u30 30) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3194,(R Z4576 u36 36)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6068 u6 6),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2421,Z3302,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5043,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1388 91),(R Z6316 u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u104 Z2463 104),Z3359⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5274 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1636,(R Z6895 u6 6),Z1636,Z1636⟩,Z2784,Z3757⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z5535,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u101 Z1996 101),(R Z7030 u6 6),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121),(R Z4276 u36 36)⟩,⟨⟨(R u91 Z971 91),Z5812,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z2313 101),(R Z7695 u30 30),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240,Z4656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1424 91),(R Z6715 u6 6),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2573,Z3471⟩,⟨⟨(R u65 Z450 65),Z5338,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6931 u6 6),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2839,Z3861⟩,⟨⟨Z739,(R Z5616 u36 36),Z739,Z739⟩,⟨(R u121 Z2100 121),(R Z7122 u30 30),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3069 44),Z4410⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5863,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2356,Z7757,Z2356,Z2356⟩,Z3269,Z4716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5145,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1527,Z6738,Z1527,Z1527⟩,Z2632,Z3613⟩,⟨⟨(R u74 Z507 74),(R Z5379 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1812,(R (R (R Z6956 u6 6) u18 18) u54 54),Z1812,Z1812⟩,(R u24 Z2877 24),Z4080⟩,⟨⟨Z784,Z5748,Z784,Z784⟩,⟨(R u44 Z2175 44),Z7386,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3143 121),Z4540⟩,⟨⟨(R u24 (R u22 Z1205 22) 24),(R Z6032 u6 6),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,Z2400,Z3289,(R Z4942 u36 36)⟩⟩,⟨⟨⟨Z175,Z5194,Z175,Z175⟩,⟨(R u27 Z1565 27),(R Z6833 u30 30),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2665,Z3663⟩,⟨⟨(R u44 Z583 44),Z5400,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u101 Z1899 101),(R Z6999 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2939 121),Z4180⟩,⟨⟨Z924,(R Z5775 u36 36),Z924,Z924⟩,⟨(R u44 Z2235 44),(R (R Z7450 u54 54) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3199,(R Z4586 u36 36)⟩,⟨⟨Z1344,(R (R Z6086 u6 6) u116 116),Z1344,Z1344⟩,Z2430,Z3308,(R Z5012 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5051,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1392 91),(R (R Z6390 u18 18) u54 54),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2484 u80 80) u108 108),Z3386⟩,⟨⟨(R u72 Z332 72),Z5295,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6899 u6 6),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2803 u86 86) u102 102),Z3799⟩,⟨⟨(R u74 Z704 74),(R Z5548 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u101 Z2000 101),(R (R Z7034 u6 6) u54 54),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2980 121),Z4296⟩,⟨⟨(R u91 Z980 91),Z5828,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2322 101),(R Z7703 u30 30),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3252,Z4666⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5105 u36 36),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z1428 91),(R Z6721 u6 6),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2585,Z3522⟩,⟨⟨(R u74 Z491 74),Z5362,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1753,(R (R Z6937 u6 6) u80 80),Z1753,Z1753⟩,Z2847,Z3873⟩,⟨⟨Z766,Z5703,Z766,Z766⟩,⟨Z2117,(R Z7127 u30 30),Z2117,Z2117⟩,(R Z3101 u108 108),Z4456⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z5870,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2368,Z7835,Z2368,Z2368⟩,Z3273,Z4728⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5162,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1539,(R Z6776 u54 54),Z1539,Z1539⟩,(R Z2644 u116 116),Z3632⟩,⟨⟨(R u74 Z511 74),Z5386,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u104 Z1845 104),(R (R Z6983 u6 6) u30 30),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u104 Z2893 104),Z4092⟩,⟨⟨Z796,Z5752,Z796,Z796⟩,⟨Z2214,(R (R Z7402 u18 18) u80 80),Z2214,Z2214⟩,Z3155,Z4548⟩,⟨⟨(R u24 (R u22 Z1212 22) 24),(R (R Z6044 u6 6) u80 80),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,Z2409,Z3293,Z4946⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5204,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1584 91),(R Z6838 u30 30),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2673 u36 36),Z3726⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5404,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7005 u6 6) u116 116),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u121 Z2943 121),Z4198⟩,⟨⟨(R Z931 u86 86),(R Z5783 u36 36),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7476 u54 54) u80 80),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3203,Z4596⟩,⟨⟨(R u74 Z1352 74),(R Z6094 u6 6),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2434,Z3312,(R Z5018 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5029,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1380 91),(R Z6112 u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2441 44),Z3339⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5233,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1592 91),(R Z6874 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2729 101),Z3745⟩,⟨⟨Z665,Z5412,Z665,Z665⟩,⟨(R u37 Z1973 37),(R (R Z7023 u6 6) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2949 57),Z4226⟩,⟨⟨Z936,(R Z5788 u36 36),Z936,Z936⟩,⟨(R u37 Z2278 37),(R (R (R Z7518 u18 18) u30 30) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3208,Z4622⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5066,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1400 27),(R (R Z6524 u30 30) u54 54),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2523 121),Z3446⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5312,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6922 u6 6),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2813,Z3830⟩,⟨⟨(R Z721 u80 80),Z5570,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R (R Z7068 u18 18) u80 80),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,(R u57 (R u27 Z3014 27) 57),Z4312⟩,⟨⟨(R u24 Z1008 24),Z5849,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2345,(R (R Z7723 u30 30) u116 116),Z2345,Z2345⟩,Z3262,Z4688⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5134,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1476,(R (R Z6728 u6 6) u54 54),Z1476,Z1476⟩,(R Z2590 u116 116),Z3572⟩,⟨⟨(R u74 Z498 74),Z5370,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1763 u102 102),(R (R Z6944 u6 6) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2855,Z3881⟩,⟨⟨(R Z773 u80 80),(R Z5715 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2160,(R (R Z7296 u30 30) u80 80),Z2160,Z2160⟩,(R u57 Z3112 57),(R Z4516 u36 36)⟩,⟨⟨Z1194,(R Z5974 u18 18),Z1194,Z1194⟩,(R Z2379 u102 102),Z3278,Z4914⟩⟩,⟨⟨⟨Z141,Z5183,Z141,Z141⟩,⟨(R Z1551 u86 86),(R Z6787 u80 80),(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2651,Z3641⟩,⟨⟨(R u91 Z546 91),Z5391,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u37 Z1879 37),(R (R Z6990 u6 6) u30 30),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2931 121),Z4122⟩,⟨⟨Z830,(R Z5764 u36 36),Z830,Z830⟩,⟨Z2222,(R (R Z7438 u30 30) u80 80),Z2222,Z2222⟩,Z3188,(R Z4564 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z6064 u6 6),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2416,Z3299,Z4975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5039,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1384 91),(R (R Z6296 u18 18) u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2448 44),Z3353⟩,⟨⟨Z300,(R Z5269 u36 36),Z300,Z300⟩,⟨Z1606,(R (R Z6890 u6 6) u30 30),Z1606,Z1606⟩,(R u101 Z2740 101),Z3752⟩,⟨⟨Z670,Z5416,Z670,Z670⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7027 u6 6) u116 116),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2973 121),Z4250⟩,⟨⟨(R u91 Z964 91),Z5799,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z2307 101),(R Z7691 u30 30),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3233,Z4644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5078 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1421 91),(R Z6660 u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2537,Z3463⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5334,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6928 u6 6) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2833,Z3858⟩,⟨⟨Z733,Z5582,Z733,Z733⟩,⟨Z2086,(R Z7086 u18 18),Z2086,Z2086⟩,(R u121 (R u91 Z3040 91) 121),Z4396⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5853,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z2353 u38 38),(R (R Z7729 u30 30) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3266,Z4710⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5138 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1495 u85 85),(R Z6733 u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2594,Z3579⟩,⟨⟨(R u74 Z503 74),(R Z5376 u36 36),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1799,(R (R Z6953 u6 6) u18 18),Z1799,Z1799⟩,Z2859,Z3891⟩,⟨⟨Z780,Z5736,Z780,Z780⟩,⟨(R Z2164 u108 108),Z7357,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3137 121),Z4528⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z6029 u6 6),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2388,Z3282,Z4934⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5189,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1558 27),(R (R Z6803 u18 18) u54 54),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2658,Z3649⟩,⟨⟨(R u91 Z557 91),Z5397,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u101 Z1896 101),(R Z6996 u6 6),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2936 121),Z4154⟩,⟨⟨(R Z878 u85 85),(R Z5772 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z7443 u30 30) u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3195,(R Z4578 u36 36)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6078 u6 6),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2424,Z3303,Z5008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5044,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1389 91),(R Z6326 u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2464,Z3382⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z5276 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6896 u6 6),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2790,Z3763⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u30 30),Z5538,(R (R (R Z697 u6 6) u10 10) u30 30),(R (R (R Z697 u6 6) u10 10) u30 30)⟩,⟨(R u101 Z1997 101),(R (R (R Z7031 u6 6) u54 54) u116 116),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2977 121),Z4284⟩,⟨⟨(R u91 Z973 91),Z5813,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2316 101),(R Z7696 u30 30),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3245,Z4660⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5084,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z1425 91),(R (R Z6716 u6 6) u80 80),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2574,Z3472⟩,⟨⟨(R u74 Z486 74),Z5339,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6932 u6 6) u18 18) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2840,Z3862⟩,⟨⟨Z749,(R Z5670 u36 36),Z749,Z749⟩,⟨(R u121 Z2102 121),(R Z7123 u30 30),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3074,Z4412⟩,⟨⟨(R u22 (R u21 Z1044 21) 22),Z5864,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨Z2358,(R (R Z7763 u54 54) u116 116),Z2358,Z2358⟩,Z3270,Z4720⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5153 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1529,Z6739,Z1529,Z1529⟩,Z2639,Z3615⟩,⟨⟨(R u74 Z508 74),Z5382,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1813,(R (R Z6957 u6 6) u18 18),Z1813,Z1813⟩,(R (R Z2880 u40 40) u54 54),(R Z4082 u36 36)⟩,⟨⟨Z787,Z5749,Z787,Z787⟩,⟨Z2207,Z7390,Z2207,Z2207⟩,(R u121 Z3144 121),Z4542⟩,⟨⟨(R u24 Z1206 24),(R (R Z6041 u6 6) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2401,Z3290,Z4943⟩⟩,⟨⟨⟨Z176,Z5197,Z176,Z176⟩,⟨(R u27 Z1566 27),(R Z6834 u30 30),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2670 u36 36),Z3668⟩,⟨⟨(R u44 Z585 44),Z5401,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u101 Z1901 101),(R Z7000 u6 6),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2940 121),Z4182⟩,⟨⟨Z925,(R Z5776 u36 36),Z925,Z925⟩,⟨(R u44 Z2236 44),(R (R Z7457 u80 80) u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3200,(R Z4588 u36 36)⟩,⟨⟨(R u74 Z1345 74),(R (R Z6088 u6 6) u116 116),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2431,Z3309,(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5052,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1393 91),(R Z6394 u18 18),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2490 57),Z3388⟩,⟨⟨(R u72 Z334 72),Z5296,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6900 u6 6),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R (R Z2804 u86 86) u102 102),Z3820⟩,⟨⟨Z707,(R Z5550 u36 36),Z707,Z707⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z7035 u6 6) u54 54),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,(R u121 Z2981 121),Z4298⟩,⟨⟨(R u91 Z982 91),Z5837,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2325,(R Z7704 u30 30),Z2325,Z2325⟩,Z3257,Z4668⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5111,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z1429 91),(R Z6722 u6 6),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2586,Z3550⟩,⟨⟨(R u74 Z492 74),(R Z5363 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1754,(R (R Z6940 u6 6) u80 80),Z1754,Z1754⟩,Z2850,Z3874⟩,⟨⟨Z768,(R Z5709 u36 36),Z768,Z768⟩,⟨(R u44 Z2128 44),Z7132,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R (R Z3102 u108 108) u116 116),Z4460⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z5871,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2371,(R (R Z7837 u54 54) u116 116),Z2371,Z2371⟩,Z3274,Z4730⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5163,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1542,Z6777,Z1542,Z1542⟩,(R Z2645 u116 116),Z3633⟩,⟨⟨(R u27 Z522 27),Z5387,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1848,(R (R Z6986 u6 6) u30 30),Z1848,Z1848⟩,(R u104 Z2899 104),Z4094⟩,⟨⟨(R Z799 u8 8),(R Z5754 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z2217 u108 108),(R (R Z7405 u18 18) u80 80),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3158,Z4552⟩,⟨⟨(R u24 (R u22 Z1214 22) 24),(R (R Z6046 u6 6) u18 18),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,Z2411,Z3294,Z4947⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5224,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1585 91),Z6850,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z3727⟩,⟨⟨Z618,Z5405,Z618,Z618⟩,⟨(R u37 Z1969 37),(R (R Z7006 u6 6) u54 54),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2944 121),Z4210⟩,⟨⟨(R Z932 u86 86),(R Z5784 u36 36),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7479 u80 80) u116 116),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3204,Z4608⟩,⟨⟨Z1355,(R Z6096 u6 6),Z1355,Z1355⟩,Z2435,Z3314,(R Z5020 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5033,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1381 91),(R Z6114 u18 18),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2442 44),Z3341⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5258 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1596 91),(R Z6885 u6 6),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2732 101),Z3746⟩,⟨⟨Z666,Z5413,Z666,Z666⟩,⟨(R u37 Z1974 37),(R (R Z7024 u6 6) u54 54),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2950 57),Z4238⟩,⟨⟨(R u27 Z941 27),Z5789,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z2285 37),(R (R (R Z7519 u18 18) u30 30) u54 54),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3210,Z4624⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5069,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1401 27),Z6566,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2525 121),Z3451⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z5330 u36 36),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6923 u6 6),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2815,Z3835⟩,⟨⟨Z724,Z5577,Z724,Z724⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z7071 u30 30) u80 80),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,(R u57 (R u27 Z3015 27) 57),Z4380⟩,⟨⟨Z1018,Z5850,Z1018,Z1018⟩,⟨Z2348,(R (R Z7724 u30 30) u54 54),Z2348,Z2348⟩,Z3263,Z4696⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5135,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1477,(R Z6729 u6 6),Z1477,Z1477⟩,(R Z2591 u116 116),Z3574⟩,⟨⟨(R u74 Z499 74),Z5371,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1786 u36 36),(R (R Z6945 u6 6) u80 80),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2856,Z3882⟩,⟨⟨(R Z774 u80 80),(R Z5716 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u74 Z2161 74),(R Z7343 u30 30),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z3118 57),Z4520⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z5996,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R Z2380 u102 102),Z3279,Z4928⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5185,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1552 u86 86),(R (R Z6790 u54 54) u80 80),(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2652,Z3642⟩,⟨⟨(R u91 Z548 91),Z5392,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6991 u6 6) u30 30),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2932 121),Z4146⟩,⟨⟨(R u65 Z859 65),(R Z5765 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u44 Z2224 44),(R (R Z7439 u30 30) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3192,(R Z4568 u36 36)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6065 u6 6),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2418,Z3300,Z4976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5040,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1385 91),(R Z6310 u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2451,Z3355⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z5270 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1626 24),(R Z6891 u6 6),(R u24 Z1626 24),(R u24 Z1626 24)⟩,(R Z2748 u85 85),Z3754⟩,⟨⟨Z671,Z5417,Z671,Z671⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7028 u6 6) u54 54),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2974 121),Z4258⟩,⟨⟨(R u91 Z967 91),Z5807,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z2310 101),(R Z7692 u30 30),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3234,Z4646⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5079,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z1422 91),(R Z6700 u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2541,Z3469⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5336,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1712,(R (R Z6929 u6 6) u54 54),Z1712,Z1712⟩,Z2834,Z3859⟩,⟨⟨Z734,Z5584,Z734,Z734⟩,⟨(R u121 Z2093 121),(R (R Z7092 u18 18) u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4406⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5854,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z2354 u38 38),(R (R Z7730 u30 30) u54 54),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3267,Z4712⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1496,(R Z6734 u18 18),Z1496,Z1496⟩,Z2600,Z3589⟩,⟨⟨(R u74 Z504 74),(R Z5377 u36 36),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1801,(R (R Z6954 u6 6) u18 18),Z1801,Z1801⟩,(R u24 Z2866 24),Z4054⟩,⟨⟨Z781,Z5737,Z781,Z781⟩,⟨Z2170,Z7360,Z2170,Z2170⟩,(R u121 Z3138 121),Z4536⟩,⟨⟨(R u24 (R u22 Z1202 22) 24),(R Z6030 u6 6),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,Z2389,Z3283,Z4938⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5190,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u27 Z1559 27),(R Z6829 u30 30),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2660,Z3651⟩,⟨⟨(R u91 Z558 91),Z5398,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u101 Z1897 101),(R (R Z6997 u6 6) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2937 121),Z4162⟩,⟨⟨Z913,(R Z5773 u36 36),Z913,Z913⟩,⟨(R u44 Z2230 44),(R Z7448 u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3197,(R Z4580 u36 36)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z6080 u6 6),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2427,Z3305,Z5009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1390 91),(R (R Z6336 u80 80) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u104 Z2469 104),Z3384⟩,⟨⟨(R Z326 u5 5),Z5281,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1654 u88 88),(R (R Z6897 u6 6) u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R Z2800 u102 102),Z3780⟩,⟨⟨(R u74 Z702 74),(R Z5544 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u101 Z1998 101),(R (R Z7032 u6 6) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2978 121),Z4286⟩,⟨⟨(R u91 Z977 91),Z5819,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2317 101),(R Z7700 u30 30),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3246,Z4662⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1426 91),(R (R Z6717 u6 6) u18 18),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2577,Z3519⟩,⟨⟨(R u74 Z488 74),Z5354,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1737 u38 38),(R (R (R Z6935 u6 6) u30 30) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2841,Z3866⟩,⟨⟨Z761,(R Z5671 u36 36),Z761,Z761⟩,⟨(R u121 Z2106 121),(R (R Z7125 u30 30) u54 54),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3099 u108 108) u116 116),Z4416⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5866,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2361,(R Z7767 u54 54),Z2361,Z2361⟩,Z3271,Z4722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5155 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1533,Z6742,Z1533,Z1533⟩,(R Z2641 u116 116),Z3619⟩,⟨⟨(R u74 Z509 74),Z5383,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1814,(R (R Z6958 u6 6) u18 18),Z1814,Z1814⟩,Z2887,(R Z4084 u36 36)⟩,⟨⟨Z789,Z5750,Z789,Z789⟩,⟨Z2209,(R (R (R Z7400 u18 18) u30 30) u80 80),Z2209,Z2209⟩,(R u121 Z3149 121),Z4544⟩,⟨⟨(R u24 Z1208 24),(R (R Z6042 u6 6) u80 80),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2403,Z3291,Z4944⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5198 u36 36),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u27 Z1572 27),(R (R Z6836 u30 30) u54 54),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2671 u36 36),Z3697⟩,⟨⟨(R u74 Z593 74),Z5402,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u101 Z1902 101),(R Z7003 u6 6),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2941 121),Z4184⟩,⟨⟨Z929,(R Z5779 u36 36),Z929,Z929⟩,⟨(R u44 Z2239 44),(R Z7474 u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3201,Z4592⟩,⟨⟨(R u74 Z1347 74),(R (R Z6090 u6 6) u54 54),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2432,Z3310,(R Z5014 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5054,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1395 27),(R Z6398 u18 18),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u57 Z2499 57),Z3390⟩,⟨⟨(R u72 Z335 72),Z5297,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6917 u6 6) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R (R Z2805 u86 86) u102 102),Z3823⟩,⟨⟨(R u74 Z714 74),Z5555,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z7036 u6 6),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,(R u121 Z2982 121),Z4300⟩,⟨⟨Z985,Z5843,Z985,Z985⟩,⟨Z2329,(R (R Z7720 u30 30) u54 54),Z2329,Z2329⟩,Z3258,Z4670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5113,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1430 91),(R Z6725 u6 6),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2587,Z3563⟩,⟨⟨(R u74 Z495 74),Z5366,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1759 u102 102),(R (R Z6941 u6 6) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2852,Z3875⟩,⟨⟨Z770,(R Z5710 u36 36),Z770,Z770⟩,⟨Z2148,Z7135,Z2148,Z2148⟩,(R (R Z3103 u108 108) u116 116),(R Z4476 u36 36)⟩,⟨⟨(R u24 Z1154 24),Z5872,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2374,(R Z7840 u54 54),Z2374,Z2374⟩,Z3275,Z4732⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5174,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1547 u86 86),(R (R Z6779 u18 18) u80 80),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2646,Z3635⟩,⟨⟨(R u27 Z531 27),Z5388,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u104 Z1851 104),(R (R Z6987 u6 6) u30 30),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z2907 u88 88) u116 116),Z4096⟩,⟨⟨(R Z801 u8 8),(R Z5757 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z2219 u108 108),(R (R (R Z7408 u18 18) u54 54) u80 80),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R (R Z3180 u30 30) u54 54),(R Z4556 u36 36)⟩,⟨⟨(R u24 (R u22 Z1216 22) 24),(R (R Z6048 u6 6) u18 18),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,Z2412,Z3295,Z4948⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5225 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1586 91),Z6851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3729⟩,⟨⟨Z621,Z5408,Z621,Z621⟩,⟨(R u37 Z1970 37),(R Z7007 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2945 121),(R Z4214 u36 36)⟩,⟨⟨Z933,(R Z5785 u36 36),Z933,Z933⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z7483 u54 54) u80 80) u116 116),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3205,Z4612⟩,⟨⟨(R u27 Z1377 27),(R Z6098 u6 6),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2436 44),Z3315,Z5021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5037,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1382 91),(R Z6116 u18 18),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2445,Z3351⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5261,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1597 91),(R (R Z6886 u6 6) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2734 101),Z3749⟩,⟨⟨Z668,Z5414,Z668,Z668⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7025 u6 6),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2952 57),Z4240⟩,⟨⟨(R u27 Z945 27),Z5793,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z2291 37),(R (R Z7521 u18 18) u30 30),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3211,Z4636⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1403 27),Z6598,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2529 121),Z3456⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5331,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6926 u6 6),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2829,Z3841⟩,⟨⟨Z726,Z5579,Z726,Z726⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z7072 u80 80),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4382 u36 36)⟩,⟨⟨Z1029,Z5851,Z1029,Z1029⟩,⟨(R Z2350 u38 38),(R Z7725 u30 30),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3264,Z4700⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5136,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1483,(R Z6730 u6 6),Z1483,Z1483⟩,Z2592,Z3575⟩,⟨⟨(R u74 Z500 74),Z5372,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1787 u36 36),(R (R Z6949 u6 6) u18 18),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2857,Z3884⟩,⟨⟨(R Z775 u80 80),Z5734,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u74 Z2162 74),(R (R Z7350 u30 30) u54 54),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3132 121),Z4524⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z6014 u116 116),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2381 u102 102),Z3280,Z4929⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5187,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1553,(R (R Z6795 u18 18) u30 30),Z1553,Z1553⟩,Z2654,Z3645⟩,⟨⟨(R u91 Z554 91),Z5393,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u101 Z1894 101),(R Z6992 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2933 121),(R Z4150 u36 36)⟩,⟨⟨(R u65 Z866 65),(R Z5767 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u44 Z2226 44),(R (R (R Z7441 u30 30) u54 54) u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3193,(R Z4572 u36 36)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6066 u6 6),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2420,Z3301,(R Z5002 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1387 91),(R Z6312 u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2454 44),Z3357⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z5273 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1629 u30 30),(R Z6892 u6 6),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2781,Z3756⟩,⟨⟨Z675,(R Z5532 u36 36),Z675,Z675⟩,⟨(R u101 Z1995 101),(R Z7029 u6 6),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121),Z4270⟩,⟨⟨(R u91 Z970 91),Z5811,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z2311 101),(R (R Z7694 u30 30) u54 54),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3239,Z4652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5081,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1423 91),(R Z6713 u6 6),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2563 u18 18) u54 54),Z3470⟩,⟨⟨(R u65 Z447 65),Z5337,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6930 u6 6),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2837,Z3860⟩,⟨⟨Z737,Z5586,Z737,Z737⟩,⟨(R u121 Z2096 121),(R Z7118 u30 30),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052,Z4408⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5857,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z2355 u38 38),(R (R Z7731 u30 30) u54 54),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3268,Z4714⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5141,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1499 u85 85),(R Z6737 u30 30),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2616,Z3591⟩,⟨⟨(R u74 Z506 74),(R Z5378 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1811,(R (R (R Z6955 u6 6) u18 18) u116 116),Z1811,Z1811⟩,(R u24 Z2868 24),Z4078⟩,⟨⟨Z783,Z5747,Z783,Z783⟩,⟨(R u44 Z2171 44),Z7383,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z3142 121),Z4538⟩,⟨⟨(R u24 (R u22 Z1203 22) 24),(R Z6031 u6 6),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,Z2392,Z3284,Z4941⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5192,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u27 Z1560 27),(R Z6830 u30 30),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2662,Z3661⟩,⟨⟨Z565,Z5399,Z565,Z565⟩,⟨(R u101 Z1898 101),(R (R Z6998 u6 6) u54 54),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2938 121),Z4178⟩,⟨⟨Z918,(R Z5774 u36 36),Z918,Z918⟩,⟨(R u44 Z2233 44),(R (R Z7449 u80 80) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3198,(R Z4584 u36 36)⟩,⟨⟨(R (R Z1330 u10 10) u30 30),(R Z6084 u6 6),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,Z2429,Z3306,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1391 91),(R Z6346 u80 80),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u104 Z2475 104),Z3385⟩,⟨⟨(R u72 Z331 72),Z5294,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1655 u80 80),(R (R Z6898 u6 6) u54 54),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2802 u86 86) u102 102),Z3786⟩,⟨⟨(R u74 Z703 74),(R Z5547 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u101 Z1999 101),(R (R Z7033 u6 6) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2979 121),Z4288⟩,⟨⟨(R u91 Z979 91),Z5820,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z2320 101),(R (R Z7702 u30 30) u54 54),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3251,Z4664⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5087,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1427 91),(R (R Z6720 u6 6) u30 30),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2584,Z3521⟩,⟨⟨(R u74 Z489 74),Z5361,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1752,(R (R Z6936 u6 6) u80 80),Z1752,Z1752⟩,Z2845,Z3868⟩,⟨⟨Z765,Z5676,Z765,Z765⟩,⟨Z2112,(R Z7126 u30 30),Z2112,Z2112⟩,(R Z3100 u116 116),(R Z4432 u36 36)⟩,⟨⟨Z1148,Z5869,Z1148,Z1148⟩,⟨Z2367,Z7786,Z2367,Z2367⟩,Z3272,Z4724⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5156 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1538,(R Z6768 u30 30),Z1538,Z1538⟩,(R Z2642 u116 116),Z3620⟩,⟨⟨(R u74 Z510 74),Z5385,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1817,(R (R Z6982 u6 6) u30 30),Z1817,Z1817⟩,(R u104 Z2888 104),Z4088⟩,⟨⟨Z793,Z5751,Z793,Z793⟩,⟨Z2211,(R (R Z7401 u18 18) u80 80),Z2211,Z2211⟩,(R u121 Z3150 121),Z4546⟩,⟨⟨(R u24 Z1210 24),(R (R Z6043 u6 6) u80 80),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2404,Z3292,Z4945⟩⟩,⟨⟨⟨Z181,Z5201,Z181,Z181⟩,⟨(R u91 Z1580 91),(R Z6837 u30 30),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2672 u36 36),Z3725⟩,⟨⟨(R u74 Z605 74),Z5403,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u101 Z1903 101),(R Z7004 u6 6),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2942 121),Z4192⟩,⟨⟨(R Z930 u86 86),(R Z5780 u36 36),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u44 Z2242 44),(R (R Z7475 u80 80) u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3202,Z4594⟩,⟨⟨(R u74 Z1350 74),(R (R Z6092 u6 6) u54 54),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2433,Z3311,(R Z5017 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1398 27),(R (R Z6518 u30 30) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u121 Z2516 121),Z3441⟩,⟨⟨Z352,Z5305,Z352,Z352⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6918 u6 6) u18 18),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2806,Z3824⟩,⟨⟨(R u74 Z715 74),Z5568,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u104 Z2054 104),(R Z7057 u30 30),(R u104 Z2054 104),(R u104 Z2054 104)⟩,(R u57 (R u27 Z3003 27) 57),Z4304⟩,⟨⟨Z989,Z5847,Z989,Z989⟩,⟨Z2341,(R Z7721 u30 30),Z2341,Z2341⟩,Z3259,Z4672⟩⟩,⟨⟨⟨Z88,(R Z5128 u36 36),Z88,Z88⟩,⟨Z1447,(R Z6726 u6 6),Z1447,Z1447⟩,(R Z2588 u116 116),Z3564⟩,⟨⟨(R u74 Z496 74),Z5367,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1760 u102 102),(R (R (R Z6942 u6 6) u80 80) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2853,Z3876⟩,⟨⟨(R Z771 u80 80),(R Z5713 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u74 Z2150 74),Z7166,(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3105,Z4504⟩,⟨⟨(R u24 Z1158 24),(R Z5954 u6 6),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R Z2376 u102 102),Z3276,Z4904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5175,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1548 u86 86),(R (R Z6782 u30 30) u80 80),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2648,Z3637⟩,⟨⟨(R u91 Z541 91),Z5389,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u104 Z1857 104),(R (R (R Z6988 u6 6) u30 30) u116 116),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z2929 57),Z4112⟩,⟨⟨(R Z802 u8 8),(R Z5760 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z2220 u108 108),(R (R Z7409 u18 18) u80 80),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3181 u30 30),(R Z4558 u36 36)⟩,⟨⟨(R u24 Z1219 24),(R (R Z6058 u6 6) u30 30),(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2414,Z3296,Z4949⟩⟩,⟨⟨⟨Z187,Z5228,Z187,Z187⟩,⟨(R u91 Z1590 91),(R Z6870 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3742⟩,⟨⟨(R Z640 u5 5),Z5409,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u37 Z1971 37),(R Z7008 u6 6),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2946,(R Z4216 u36 36)⟩,⟨⟨(R Z934 u86 86),(R Z5786 u36 36),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7512 u18 18) u30 30),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3206,Z4614⟩,⟨⟨(R u91 Z1378 91),(R Z6100 u6 6),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2438,Z3316,Z5022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20127 ok20127)
