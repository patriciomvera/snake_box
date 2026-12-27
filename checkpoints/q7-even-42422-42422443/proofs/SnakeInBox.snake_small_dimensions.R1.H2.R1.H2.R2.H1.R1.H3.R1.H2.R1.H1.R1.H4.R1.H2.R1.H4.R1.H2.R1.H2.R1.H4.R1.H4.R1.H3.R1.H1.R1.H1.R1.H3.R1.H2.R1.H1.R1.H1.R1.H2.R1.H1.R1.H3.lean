import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s23441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117019161089736806) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 8117233999950018412552) (lf 15637749927) (lf 15637749927)) (node (lf 68725987057693) (lf 140753327095916) (lf 68725987057693) (lf 68725987057693)) (lf 70926889607277)) (node (node (lf 10134659219) (lf 1080990364875931676) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 7231844329804901122060) (lf 1564851) (lf 1564851)) (lf 140752589652128) (lf 3162371)) (node (node (lf 10404369013426366930962) (lf 1144052859924365436) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575583) (lf 129752305074196) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 3195211)) (node (node (lf 122606218076311) (lf 84667764465690) (lf 122606218076311) (lf 122606218076311)) (node (lf 1062970472097415308) (lf 8560280130087163756576) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007251) (lf 774704907478728732))) (node (node (node (lf 188423) (lf 9297870667660967264284) (lf 188423) (lf 188423)) (node (lf 7315267629) (lf 990866690986606600) (lf 7315267629) (lf 7315267629)) (lf 139103053652125) (lf 70927023726687)) (node (node (lf 117110136283283) (lf 9298185920734395400222) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 8560172032700990390284) (lf 12953526453) (lf 12953526453)) (lf 130307766132933) (lf 3293453)) (node (node (lf 2214830107) (lf 9127223304) (lf 2214830107) (lf 2214830107)) (node (lf 141300197744801) (lf 1062934181702926362) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091627) (lf 3440993)) (node (node (lf 106113677910169) (lf 16576544816) (lf 106113677910169) (lf 106113677910169)) (node (lf 5839167571) (lf 14764703792) (lf 5839167571) (lf 5839167571)) (lf 8389566549) (lf 1008893187614048286))) (node (node (node (lf 110511187370119) (lf 9150359765465805717532) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635823270) (lf 8191345235418162102280) (lf 130854635823270) (lf 130854635823270)) (lf 140202833862875) (lf 2105473)) (node (node (lf 14429659287) (lf 1080987067414741036) (lf 14429659287) (lf 14429659287)) (node (lf 1126004372998078618) (lf 8781641047976964751372) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040927463) (lf 3178785)) (node (node (lf 6241361941) (lf 135799081664524) (lf 6241361941) (lf 6241361941)) (node (lf 125358554284229) (lf 129752707727386) (lf 125358554284229) (lf 125358554284229)) (lf 1957999) (lf 3162479)) (node (node (lf 8265006124671624773784) (lf 974928) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 134705007206549) (lf 120959433146436) (lf 134705007206549) (lf 134705007206549)) (lf 974951) (lf 1008905282241953844))) (node (node (node (lf 94568470151309) (lf 1135017067730141212) (lf 94568470151309) (lf 94568470151309)) (node (lf 1532083) (lf 8191020978444014092300) (lf 1532083) (lf 1532083)) (lf 53332689952801) (lf 141304358969537)) (node (node (lf 88520954929289) (lf 1135039060378615872) (lf 88520954929289) (lf 88520954929289)) (node (lf 8388976669) (lf 882786895388868628) (lf 8388976669) (lf 8388976669)) (lf 132506789404873) (lf 3359031)) (node (node (lf 990879889489035404) (lf 1044912086343639052) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 876623) (lf 1071944679626768416) (lf 876623) (lf 876623)) (lf 9372026984762097385646) (lf 3383707)) (node (node (lf 6912548903) (lf 15973376110) (lf 6912548903) (lf 6912548903)) (node (lf 6376087579) (lf 1153042459476590672) (lf 6376087579) (lf 6376087579)) (lf 1153058410315186360) (lf 123158725263456)))) (node (node (node (node (lf 548871) (lf 1135043455203901560) (lf 548871) (lf 548871)) (node (lf 15637749897) (lf 693629112627183624) (lf 15637749897) (lf 15637749897)) (node (lf 12839492374438441861148) (lf 8781650099156684619868) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8389501021)) (node (node (lf 14161240211) (lf 1135039057962696732) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 8707583855704349605900) (lf 1564823) (lf 1564823)) (lf 15772459235) (lf 3326211)) (node (node (lf 102814874558611) (lf 806225706286743560) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325179) (lf 9445723839029763080212) (lf 17114325179) (lf 17114325179)) (lf 16846282987) (lf 3244369)) (node (node (lf 999903581619609750) (lf 16577151002) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 663631) (lf 8560289137286418513952) (lf 663631) (lf 663631)) (lf 2023635) (lf 954848892573876252))) (node (node (node (lf 1122439) (lf 900812294920142876) (lf 1122439) (lf 1122439)) (node (lf 1941677) (lf 8117450172732132589576) (lf 1941677) (lf 1941677)) (lf 9298167940976811278492) (lf 141304358985967)) (node (node (lf 117110136348821) (lf 1035937876733116456) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526441) (lf 990868890010124300) (lf 12953526441) (lf 12953526441)) (lf 15638241477) (lf 3244303)) (node (node (lf 51129237069845) (lf 999873890375589896) (lf 51129237069845) (lf 51129237069845)) (node (lf 140750441922720) (lf 8117450182627737239578) (lf 140750441922720) (lf 140750441922720)) (lf 139104396091597) (lf 3375461)) (node (node (lf 88521223381137) (lf 120954265763888) (lf 88521223381137) (lf 88521223381137)) (node (lf 14698602707) (lf 15972810800) (lf 14698602707) (lf 14698602707)) (lf 16712114405) (lf 1144001176435408926))) (node (node (node (lf 110512261243017) (lf 900822190524940316) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416605737) (lf 8707863076682223829000) (lf 35737416605737) (lf 35737416605737)) (lf 140202699579551) (lf 70927023808609)) (node (node (lf 14429708439) (lf 1144046258291195948) (lf 14429708439) (lf 14429708439)) (node (lf 3959791645) (lf 8781650055176219508748) (lf 3959791645) (lf 3959791645)) (lf 16040911015) (lf 3375401)) (node (node (lf 121506840682651) (lf 1112496869495832588) (lf 121506840682651) (lf 121506840682651)) (node (lf 15503794311) (lf 8560280126788628873242) (lf 15503794311) (lf 15503794311)) (lf 13503584176538181550126) (lf 3342703)) (node (node (lf 1306097771362959395) (lf 140749501890640) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1098999269653364884) (lf 140750642741316) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023655) (lf 954865385248292922))) (node (node (node (lf 112161730035853) (lf 9298113862040845713436) (lf 112161730035853) (lf 112161730035853)) (node (lf 11363716797751741530132) (lf 5903651734897633214476) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 70925010313249) (lf 141304224751809)) (node (node (lf 101715631349897) (lf 131956697792612) (lf 101715631349897) (lf 101715631349897)) (node (lf 11658900732827557789724) (lf 1062930883168043028) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 136904835899593) (lf 3359035)) (node (node (lf 2214846487) (lf 806229005626982420) (lf 2214846487) (lf 2214846487)) (node (lf 1794253) (lf 10738073632) (lf 1794253) (lf 1794253)) (lf 141303419363561) (lf 16107307075)) (node (node (lf 11745419399) (lf 1044957171353976926) (lf 11745419399) (lf 11745419399)) (node (lf 14832853147) (lf 127558113624156) (lf 14832853147) (lf 14832853147)) (lf 8523833403) (lf 138551888052348)))) (node (node (node (node (lf 872488965) (lf 131954818351128) (lf 872488965) (lf 872488965)) (node (lf 15772115117) (lf 8707556831907562078216) (lf 15772115117) (lf 15772115117)) (node (lf 139103053766869) (lf 9445804943405474496604) (lf 139103053766869) (lf 139103053766869)) (lf 141304224653533)) (node (node (lf 46732801155093) (lf 9372080982320913285148) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023575) (lf 990868890009862156) (lf 2023575) (lf 2023575)) (lf 59930430971973) (lf 3211529)) (node (node (lf 837756402579759250) (lf 720650710592782344) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9371810785588751483038) (lf 87971265249306) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1941613) (lf 3391829)) (node (node (lf 53328528793625) (lf 87968916570144) (lf 53328528793625) (lf 53328528793625)) (node (lf 1827023) (lf 8781713116566119088160) (lf 1827023) (lf 1827023)) (lf 1859795) (lf 131951865495580))) (node (node (node (lf 1188963496369373188) (lf 1080956280014962716) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3288719399) (lf 9127460872) (lf 3288719399) (lf 3288719399)) (lf 53332690034719) (lf 140204578824415)) (node (node (lf 954862087519248530) (lf 8264952087519248678956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622825) (lf 122055186694156) (lf 16711622825) (lf 16711622825)) (lf 16443547845) (lf 3277077)) (node (node (lf 18143888187405) (lf 1112518859460280328) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221260487139394) (lf 10335420442) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 139104127590573) (lf 3457383)) (node (node (lf 123705863938193) (lf 107764152664132) (lf 123705863938193) (lf 123705863938193)) (node (lf 1744981) (lf 1062970465587003440) (lf 1744981) (lf 1744981)) (lf 16980549845) (lf 131952670801960))) (node (node (node (lf 900812294652502150) (lf 1080966175619760156) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369129474381430824) (lf 8781713103371979554824) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 9371954918371161129118) (lf 70926889590849)) (node (node (lf 18143619751945) (lf 9298167918430513791028) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362510365) (lf 693635711844433940) (lf 4362510365) (lf 4362510365)) (lf 57731273498665) (lf 3359023)) (node (node (lf 88521223348365) (lf 9396215820) (lf 88521223348365) (lf 88521223348365)) (node (lf 126458200129670) (lf 8560289133987883630618) (lf 126458200129670) (lf 126458200129670)) (lf 140203907735759) (lf 3375481)) (node (node (lf 15369412781) (lf 14764925020) (lf 15369412781) (lf 15369412781)) (node (lf 1540295949585891350) (lf 8781695121958818873412) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 13872528070710259515448) (lf 1135009370343440442))) (node (node (node (lf 148439304618014) (lf 9150593952646429409308) (lf 148439304618014) (lf 148439304618014)) (node (lf 1098979476296319124) (lf 84671790792716) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 141302345490653) (lf 141303956250817)) (node (node (lf 828746454143238280) (lf 136355549610104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358271) (lf 9932767252) (lf 8523358271) (lf 8523358271)) (lf 136904835670185) (lf 3547567)) (node (node (lf 6375596059) (lf 9932529684) (lf 6375596059) (lf 6375596059)) (node (lf 1925339) (lf 1071944679627030560) (lf 1925339) (lf 1925339)) (lf 140753663541480) (lf 131956428505155)) (node (node (lf 1384489) (lf 630578719991365640) (lf 1384489) (lf 1384489)) (node (lf 14698569883) (lf 127558247841886) (lf 14698569883) (lf 14698569883)) (lf 16980598971) (lf 1144031962760986710)))) (node (node (node (node (lf 4630618117) (lf 8264852999531353325596) (lf 4630618117) (lf 4630618117)) (node (lf 15704998060) (lf 8117288043145546956808) (lf 15704998060) (lf 15704998060)) (lf 123709890928797) (lf 1153060609606910172)) (node (node (lf 99516071190675) (lf 9371720695450234617886) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 1071933684510490636) (lf 4362543145) (lf 4362543145)) (lf 15638241507) (lf 3178765)) (node (node (lf 981886983952621714) (lf 882803942382665736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362477601) (lf 84667764441114) (lf 4362477601) (lf 4362477601)) (lf 1639378441399517284) (lf 3277149)) (node (node (lf 10625756967207516225564) (lf 107764152565808) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 184724396580942) (lf 655408) (lf 184724396580942) (lf 184724396580942)) (lf 2007157) (lf 837756401773658142))) (node (node (node (lf 84122371432583) (lf 7822194192156302082076) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449600047) (lf 127552476479496) (lf 7449600047) (lf 7449600047)) (lf 69825364451359) (lf 9445881521099734106302)) (node (node (lf 5838725143) (lf 1080980470344876076) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909018) (lf 140746884644876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 108203214782563847118798886) (lf 3162395)) (node (node (lf 51129505521677) (lf 806225706555179020) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840344261) (lf 1153006175592775706) (lf 125907840344261) (lf 125907840344261)) (lf 8855504637150434525356) (lf 3244397)) (node (node (lf 123708011454617) (lf 16577495108) (lf 123708011454617) (lf 123708011454617)) (node (lf 121510330785941) (lf 1071978764487606320) (lf 121510330785941) (lf 121510330785941)) (lf 16443416757) (lf 131952939237420))) (node (node (node (lf 147337511018500) (lf 1008916278163537948) (lf 147337511018500) (lf 147337511018500)) (node (lf 483379) (lf 7231790286609372577804) (lf 483379) (lf 483379)) (lf 53332690051153) (lf 14167680481138641207360)) (node (node (lf 10330428900450345598984) (lf 131954818678848) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389140509) (lf 7231844334202947633172) (lf 8389140509) (lf 8389140509)) (lf 1621361843598311464) (lf 3244337)) (node (node (lf 720662262378037388) (lf 990868891822161932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012041) (lf 10737811488) (lf 15638012041) (lf 15638012041)) (lf 9372026984762366017742) (lf 3187075)) (node (node (lf 15302295720) (lf 16577708126) (lf 15302295720) (lf 15302295720)) (node (lf 1108007568553951382) (lf 15838576720) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153058410315284712) (lf 131954281414720))) (node (node (node (lf 10738606216) (lf 1080989265364287516) (lf 10738606216) (lf 10738606216)) (node (lf 1564857) (lf 8707556834106585333772) (lf 1564857) (lf 1564857)) (lf 140752589668572) (lf 9482770506747171569856)) (node (node (lf 32437673631771) (lf 1135039062526099552) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 1071938082557263892) (lf 8523341871) (lf 8523341871)) (lf 1925227) (lf 3260741)) (node (node (lf 105014166282395) (lf 1071955127537877012) (lf 105014166282395) (lf 105014166282395)) (node (lf 13758931085) (lf 127554087092256) (lf 13758931085) (lf 13758931085)) (lf 111830139851395718072385586) (lf 954846693550620696)) (node (node (lf 57727649128457) (lf 8781280757807751200776) (lf 57727649128457) (lf 57727649128457)) (node (lf 68725987057755) (lf 129757942218856) (lf 68725987057755) (lf 68725987057755)) (lf 16846250171) (lf 1144037460319125600))))) (node (node (node (node (node (lf 155653) (lf 136355549151352) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 8191020976244990836744) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725718556701) (lf 140753461313646) (lf 68725718556701) (lf 68725718556701)) (lf 70926889492573)) (node (node (lf 10403094675) (lf 9150620974244193681436) (lf 10403094675) (lf 10403094675)) (node (lf 1466535) (lf 87970325725196) (lf 1466535) (lf 1466535)) (lf 6913040483) (lf 3227907)) (node (node (lf 10404369013426501148690) (lf 16576307248) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 17114341567) (lf 130851816718356) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 3342667)) (node (node (lf 855771900802187414) (lf 135800021450778) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1695823) (lf 8707854082677108604960) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 810733704497758236))) (node (node (node (lf 319495) (lf 9371657643955939688476) (lf 319495) (lf 319495)) (node (lf 59926672416781) (lf 999873890375565320) (lf 59926672416781) (lf 59926672416781)) (lf 9298167940976811344076) (lf 115457138711704186634747966)) (node (node (lf 99516339658901) (lf 1080958479843557416) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622761) (lf 8707745985290935238668) (lf 12416622761) (lf 12416622761)) (lf 15906709733) (lf 3326221)) (node (node (lf 51129505521691) (lf 12013600776) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695649) (lf 1071941381091885082) (lf 141300197695649) (lf 141300197695649)) (lf 139104396091621) (lf 3490145)) (node (node (lf 123705863954585) (lf 1466416) (lf 123705863954585) (lf 123705863954585)) (node (lf 6107603027) (lf 14898937904) (lf 6107603027) (lf 6107603027)) (lf 7852564565) (lf 131951999713310))) (node (node (node (lf 92919001391241) (lf 9297933718055750565916) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189365801) (lf 8707854069482969071624) (lf 26941189365801) (lf 26941189365801)) (lf 123710025162911) (lf 70927023841401)) (node (node (lf 10671546515) (lf 9298167914032467279916) (lf 10671546515) (lf 10671546515)) (node (lf 4362559541) (lf 9445723834631716569100) (lf 4362559541) (lf 4362559541)) (lf 15638257831) (lf 3211553)) (node (node (lf 6241361933) (lf 882782497342382092) (lf 6241361933) (lf 6241361933)) (node (lf 125358554316997) (lf 130852219371546) (lf 125358554316997) (lf 125358554316997)) (lf 13503584176538450182222) (lf 3211631)) (node (node (lf 8265006124671624773776) (lf 2023504) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 134704470204565) (lf 122058944790596) (lf 134704470204565) (lf 134704470204565)) (lf 974935) (lf 131953476108340))) (node (node (node (lf 112160656195725) (lf 8412670146501176623132) (lf 112160656195725) (lf 112160656195725)) (node (lf 1466515) (lf 8707529812508821061644) (lf 1466515) (lf 1466515)) (lf 70925010329633) (lf 141304358904033)) (node (node (lf 88520954912905) (lf 1144046259633373248) (lf 88520954912905) (lf 88520954912905)) (node (lf 11658630516849915559964) (lf 81369229557780) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 132506789404841) (lf 3424567)) (node (node (lf 1302559) (lf 1071955127001006092) (lf 1302559) (lf 1302559)) (node (lf 876635) (lf 107762877497376) (lf 876635) (lf 876635)) (lf 9372022478413690945710) (lf 3441023)) (node (node (lf 11745435815) (lf 17181892736) (lf 11745435815) (lf 11745435815)) (node (lf 14967087323) (lf 1044957166320730192) (lf 14967087323) (lf 14967087323)) (lf 8523849851) (lf 126457260146790)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144050654458658936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160329) (lf 7231817306008113594376) (lf 128105521160329) (lf 128105521160329)) (node (lf 12839492372788973043740) (lf 9445732885811436437596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224768221)) (node (node (lf 7748434236364146507923) (lf 1144046257217454108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2023615) (lf 8781370831999322030092) (lf 2023615) (lf 2023615)) (lf 128658297356515) (lf 3514795)) (node (node (lf 120407060603027) (lf 693629112828510216) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819226783) (lf 8707863083279293595668) (lf 12819226783) (lf 12819226783)) (lf 1958123) (lf 3260753)) (node (node (lf 999903581552459926) (lf 1112510064575086618) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449862223) (lf 8707863089876363362336) (lf 7449862223) (lf 7449862223)) (lf 2056419) (lf 963856091828633628))) (node (node (node (lf 1237127) (lf 8264898035527627112476) (lf 1237127) (lf 1237127)) (node (lf 15906218125) (lf 8191237149027105013768) (lf 15906218125) (lf 15906218125)) (lf 9298154428528259072156) (lf 141304358887647)) (node (node (lf 810733705035423890) (lf 131954818482216) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526425) (lf 1044912086343876620) (lf 12953526425) (lf 12953526425)) (lf 134706081079493) (lf 3293455)) (node (node (lf 1946378253) (lf 999897532694511624) (lf 1946378253) (lf 1946378253)) (node (lf 140750441873568) (lf 8191237158922709663770) (lf 140750441873568) (lf 140750441873568)) (lf 139104396091565) (lf 3391845)) (node (node (lf 106113677893785) (lf 135804584968240) (lf 106113677893785) (lf 106113677893785)) (node (lf 14430134419) (lf 17180917808) (lf 14430134419) (lf 14430134419)) (lf 16712114389) (lf 837761899331797032))) (node (node (node (lf 756688309946753158) (lf 8264979100320919928860) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11215908654132681343016) (lf 8781650052977196253192) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 9371954918371161194702) (lf 70927023808577)) (node (node (lf 14429642887) (lf 1080966177230372916) (lf 14429642887) (lf 14429642887)) (node (lf 8389091373) (lf 8781695091172493295628) (lf 8389091373) (lf 8389091373)) (lf 9076870068535266394278) (lf 3408169)) (node (node (lf 86322065875085) (lf 98415686582284) (lf 86322065875085) (lf 86322065875085)) (node (lf 126458200178888) (lf 8707854079378573721626) (lf 126458200178888) (lf 126458200178888)) (lf 140203907735787) (lf 3482023)) (node (node (lf 12148121769) (lf 140754065293392) (lf 12148121769) (lf 12148121769)) (node (lf 1098995421161226388) (lf 8560289157077627813956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023639) (lf 1008908580776837178))) (node (node (node (lf 148437157003270) (lf 8265105201110486532124) (lf 148437157003270) (lf 148437157003270)) (node (lf 12416622741) (lf 693631311650439180) (lf 12416622741) (lf 12416622741)) (lf 70925010214945) (lf 141304224686305)) (node (node (lf 6789122479188201341064) (lf 1117018065336205412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11658900736126092673052) (lf 107762072190996) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 136904835899561) (lf 3277117)) (node (node (lf 4228128799) (lf 1112473780288176148) (lf 4228128799) (lf 4228128799)) (node (lf 1925325) (lf 990879885126402080) (lf 1925325) (lf 1925325)) (lf 141303419347177) (lf 131952938606636)) (node (node (lf 15503581351) (lf 1153057309863182440) (lf 15503581351) (lf 15503581351)) (node (lf 14967070931) (lf 129757136912476) (lf 14967070931) (lf 14967070931)) (lf 17114833147) (lf 1135023663994601556)))) (node (node (node (node (lf 1409359877) (lf 6641539521041959993372) (lf 1409359877) (lf 1409359877)) (node (lf 12483674284) (lf 7231844327605877866504) (lf 12483674284) (lf 12483674284)) (node (lf 121510733455517) (lf 8707908159957497610334) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527069)) (node (node (lf 83417800140907063963435012) (lf 7895981169550786134046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361316282518) (lf 999876089398820876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 64328745918533) (lf 3227913)) (node (node (lf 981871590655615122) (lf 1112477078017802248) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581121) (lf 8117288053041151606810) (lf 1581121) (lf 1581121)) (lf 68726792478821) (lf 3359063)) (node (node (lf 53330676293663) (lf 135800424103968) (lf 53330676293663) (lf 53330676293663)) (node (lf 1958095) (lf 13153894448) (lf 1958095) (lf 1958095)) (lf 1859763) (lf 1116978479159509020))) (node (node (node (lf 1188972292462395396) (lf 9150341751067296202780) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228259887) (lf 1071931485487497224) (lf 4228259887) (lf 4228259887)) (lf 69825498701911) (lf 140204578824383)) (node (node (lf 954862087519273109) (lf 8265006130714777223212) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622809) (lf 127552744914956) (lf 16711622809) (lf 16711622809)) (lf 9003074085041039229124) (lf 3375385)) (node (node (lf 2214830101) (lf 1071955126732570632) (lf 2214830101) (lf 2214830101)) (node (lf 1459212463387459588) (lf 990876586591518746) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 130307497500845) (lf 3309929)) (node (node (lf 123708011454621) (lf 13153894451) (lf 123708011454621) (lf 123708011454621)) (node (lf 51132995510293) (lf 1071977664975962160) (lf 51132995510293) (lf 51132995510293)) (lf 16980549813) (lf 1134999474738790440))) (node (node (node (lf 900812294652559497) (lf 9150422815860589019164) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1369129474381414440) (lf 5682263784414951669772) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9371954918370892693662) (lf 70926620958785)) (node (node (lf 10330320810210796666888) (lf 1135039059573309492) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389140533) (lf 84672327663636) (lf 8389140533) (lf 8389140533)) (lf 66527500754985) (lf 3506479)) (node (node (lf 121506840682645) (lf 16577036300) (lf 121506840682645) (lf 121506840682645)) (node (lf 126458200178822) (lf 8707908122574102265882) (lf 126458200178822) (lf 126458200178822)) (lf 140203907735727) (lf 3424633)) (node (node (lf 12081004712) (lf 16577691740) (lf 12081004712) (lf 12081004712)) (node (lf 14967038163) (lf 14764703824) (lf 14967038163) (lf 14967038163)) (lf 13872496543863466164280) (lf 1144016569598197818))) (node (node (node (lf 88520417976457) (lf 9298167905236374257692) (lf 88520417976457) (lf 88520417976457)) (node (lf 466967) (lf 8117261023746805940236) (lf 466967) (lf 466967)) (lf 123710025212065) (lf 141303956119745)) (node (node (lf 828750302635278472) (lf 138554572865660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341791) (lf 990873288056635412) (lf 4228341791) (lf 4228341791)) (lf 9150666052579048063144) (lf 3178821)) (node (node (lf 6375596055) (lf 12013699092) (lf 6375596055) (lf 6375596055)) (node (lf 128657491869900) (lf 1153009474127659040) (lf 128657491869900) (lf 128657491869900)) (lf 140753663525096) (lf 702645114417414168)) (node (node (lf 26940786663433) (lf 76974940848136) (lf 26940786663433) (lf 26940786663433)) (node (lf 16846119067) (lf 129757271130206) (lf 16846119067) (lf 16846119067)) (lf 17114816747) (lf 131956428898400)))) (node (node (node (node (lf 4630683653) (lf 8412426952121298173980) (lf 4630683653) (lf 4630683653)) (node (lf 15704998062) (lf 8707583853505326350344) (lf 15704998062) (lf 15704998062)) (lf 139103322218701) (lf 1139548161054703836)) (node (node (lf 117108257235091) (lf 8412526032412612132894) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 107761535320076) (lf 4362543129) (lf 4362543129)) (lf 130307497681093) (lf 3195149)) (node (node (lf 1286173) (lf 1112496869227397128) (lf 1286173) (lf 1286173)) (node (lf 8657575985) (lf 10335158298) (lf 8657575985) (lf 8657575985)) (lf 1639370194860933164) (lf 3342685)) (node (node (lf 88521357631633) (lf 5369126960) (lf 88521357631633) (lf 88521357631633)) (node (lf 22549241934) (lf 120952453726256) (lf 22549241934) (lf 22549241934)) (lf 8121131109) (lf 864777999537930270))) (node (node (node (lf 92918464454791) (lf 8264916049926136627228) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567662002214) (lf 129751499767816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 69825364418591) (lf 9445881521099733975230)) (node (node (lf 10268893331) (lf 9298113870836938735660) (lf 10268893331) (lf 10268893331)) (node (lf 12819325083) (lf 8191345237617185357836) (lf 12819325083) (lf 12819325083)) (lf 13208400238713586335782) (lf 3195163)) (node (node (lf 6241394717) (lf 806229005090111500) (lf 6241394717) (lf 6241394717)) (node (lf 125908377215173) (lf 120956614574106) (lf 125908377215173) (lf 125908377215173)) (lf 9298240007368015970476) (lf 3260781)) (node (node (lf 123708011454609) (lf 1071964475467087940) (lf 123708011454609) (lf 123708011454609)) (node (lf 117112149942421) (lf 13153992772) (lf 117112149942421) (lf 117112149942421)) (lf 9298276040562678857908) (lf 1135001673762045996))) (node (node (node (lf 147337511141389) (lf 1026930676673052700) (lf 147337511141389) (lf 147337511141389)) (node (lf 417827) (lf 666609716033650700) (lf 417827) (lf 417827)) (lf 70925010329693) (lf 141304359002361)) (node (node (lf 10330428900450345582600) (lf 1080987068756918336) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557138461) (lf 720657309608706068) (lf 3557138461) (lf 3557138461)) (lf 132506789404901) (lf 3309873)) (node (node (lf 990879889489084564) (lf 1112510063635562508) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595131529) (lf 990879885126139936) (lf 128106595131529) (lf 128106595131529)) (lf 9372026984762366017710) (lf 3219847)) (node (node (lf 15302295724) (lf 16577790056) (lf 15302295724) (lf 15302295724)) (node (lf 1794139) (lf 15972810832) (lf 1794139) (lf 1794139)) (lf 9445854497302812360888) (lf 1116998270368809024))) (node (node (node (lf 87970662154376) (lf 9150611967044938924060) (lf 87970662154376) (lf 87970662154376)) (node (lf 1515687) (lf 8781343810401557757964) (lf 1515687) (lf 1515687)) (lf 123709958095008) (lf 9482770506746634698944)) (node (node (lf 50029859676187) (lf 1144046261780856928) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 1153002877057892372) (lf 8523341855) (lf 8523341855)) (lf 7449976939) (lf 3293509)) (node (node (lf 122606352326811) (lf 84665818284058) (lf 122606352326811) (lf 122606352326811)) (node (lf 15906611405) (lf 129753110380576) (lf 15906611405) (lf 15906611405)) (lf 2023669) (lf 131951597060120)) (node (node (lf 10920940896786848227366) (lf 5903624711100845686792) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 68725718605853) (lf 130857453863016) (lf 68725718605853) (lf 68725718605853)) (lf 16846119099) (lf 131956697333860))))) (node (node (node (node (node (lf 548869) (lf 138554572406908) (lf 548869) (lf 548869)) (node (lf 12416524425) (lf 8707529810309797806088) (lf 12416524425) (lf 12416524425)) (node (lf 12839492374438441861204) (lf 8560289170271767347292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067565)) (node (node (lf 14161191059) (lf 9298194926834138529820) (lf 14161191059) (lf 14161191059)) (node (lf 1466519) (lf 8117288045344570212364) (lf 1466519) (lf 1466519)) (lf 6778806307) (lf 3252619)) (node (node (lf 87421711769747) (lf 806221308240166920) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 140747421515796) (lf 12819325103) (lf 12819325103)) (lf 1941739) (lf 3178833)) (node (node (lf 999887088878043286) (lf 10335182874) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6376005711) (lf 8781641058972081029152) (lf 6376005711) (lf 6376005711)) (lf 2056439) (lf 837755302262030364))) (node (node (node (lf 10134560903) (lf 6346436651858344083484) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 882780299124572168) (lf 7315234829) (lf 7315234829)) (lf 8265136760400524181660) (lf 115457138711704186634616894)) (node (node (lf 117108525703317) (lf 9297996775047603634216) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 8781532961585907662860) (lf 12416622745) (lf 12416622745)) (lf 134705812644037) (lf 3162383)) (node (node (lf 15944730714125) (lf 16577003528) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 882790194729222170) (lf 106115624272032) (lf 106115624272032)) (lf 132507057823949) (lf 3514795)) (node (node (lf 106113677910161) (lf 2023472) (lf 106113677910161) (lf 106113677910161)) (node (lf 14430150867) (lf 15570108464) (lf 14430150867) (lf 14430150867)) (lf 7852564533) (lf 1116979578671136798))) (node (node (node (lf 110511187435657) (lf 1080959578549895196) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416622125) (lf 8781641045777941495816) (lf 35737416622125) (lf 35737416622125)) (lf 140202833862815) (lf 70927023841377)) (node (node (lf 14429642899) (lf 9371954890327439704108) (lf 14429642899) (lf 14429642899)) (node (lf 8389140539) (lf 8560289126291302236172) (lf 8389140539) (lf 8389140539)) (lf 16040911075) (lf 3326241)) (node (node (lf 88521223397525) (lf 882803942651101196) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503909065) (lf 140747824168986) (lf 15503909065) (lf 15503909065)) (lf 13503516619794991923246) (lf 3285391)) (node (node (lf 8265006124671624741008) (lf 120952453726259) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1098999269653364932) (lf 129755526299716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2040055) (lf 1135006071808557108))) (node (node (node (lf 112161729937549) (lf 1080980469271134236) (lf 112161729937549) (lf 112161729937549)) (node (lf 1482805) (lf 8781316788803793485836) (lf 1482805) (lf 1482805)) (lf 70925010313297) (lf 141304358904001)) (node (node (lf 101715631349909) (lf 131956429357152) (lf 101715631349909) (lf 101715631349909)) (node (lf 11658900736126495391788) (lf 9932505108) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 132506789388489) (lf 3473719)) (node (node (lf 2214846491) (lf 1153019920293822476) (lf 2214846491) (lf 2214846491)) (node (lf 1486246157188972610) (lf 8191237162221244547104) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192107241) (lf 3539327)) (node (node (lf 11342766215) (lf 1112518865097424988) (lf 11342766215) (lf 11342766215)) (node (lf 14832853203) (lf 1153043558988234832) (lf 14832853203) (lf 14832853203)) (lf 8389615675) (lf 16107765904)))) (node (node (node (node (lf 1204359) (lf 1144052853481914492) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 84671522357256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12839492374438441811996) (lf 8781695135152958406748) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224719085)) (node (node (lf 1220629) (lf 9298275991627431346204) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 882782497342357516) (lf 1368215) (lf 1368215)) (lf 1876069) (lf 3383707)) (node (node (lf 102815008776339) (lf 806229004821676040) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 9445804903823055896596) (lf 17114325167) (lf 17114325167)) (lf 1925347) (lf 3293521)) (node (node (lf 1318945) (lf 1044933530176258074) (lf 1318945) (lf 1318945)) (node (lf 778319) (lf 8781650066171335786528) (lf 778319) (lf 778319)) (lf 2056403) (lf 1008892088102420508))) (node (node (node (lf 1368199) (lf 8412471988117571960860) (lf 1368199) (lf 1368199)) (node (lf 15906218125) (lf 8781532959386884407304) (lf 15906218125) (lf 15906218125)) (lf 9298167940976408625308) (lf 141304358887615)) (node (node (lf 954848893111279762) (lf 1117002670025932840) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16711688377) (lf 1071933684510752780) (lf 16711688377) (lf 16711688377)) (lf 16443613413) (lf 3326223)) (node (node (lf 51129237069837) (lf 1112511162878771208) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 8781532969282489057306) (lf 565315) (lf 565315)) (lf 132507057627309) (lf 3408231)) (node (node (lf 123705863938201) (lf 129749620252720) (lf 123705863938201) (lf 123705863938201)) (node (lf 14698569875) (lf 999920069864292400) (lf 14698569875) (lf 14698569875)) (lf 16712114357) (lf 109962438246440))) (node (node (node (lf 900803498022609030) (lf 8412553052910864777244) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1369121227842879528) (lf 9445732839631948070920) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8265145767599913156766) (lf 70927023611969)) (node (node (lf 7895918115861830975622) (lf 8265006135112823734324) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389091357) (lf 693635709696950292) (lf 8389091357) (lf 8389091357)) (lf 1908841) (lf 3457321)) (node (node (lf 121506572230805) (lf 9395658764) (lf 121506572230805) (lf 121506572230805)) (node (lf 117661570236550) (lf 8781641055673546145818) (lf 117661570236550) (lf 117661570236550)) (lf 140203907735783) (lf 3391859)) (node (node (lf 15369347241) (lf 14764703795) (lf 15369347241) (lf 15369347241)) (node (lf 1098999269653250196) (lf 8707863109667572662340) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 13872528070710259515496) (lf 131953878761530))) (node (node (node (lf 148439304486918) (lf 9371909845535072895004) (lf 148439304486918) (lf 148439304486918)) (node (lf 16443187381) (lf 7231817308207136849932) (lf 16443187381) (lf 16443187381)) (lf 12987084341976450695200) (lf 141304224686273)) (node (node (lf 720660063086346376) (lf 131956832010342) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 8117450179329202356244) (lf 1564735) (lf 1564735)) (lf 136905372803273) (lf 3309885)) (node (node (lf 6375612447) (lf 81371846803476) (lf 6375612447) (lf 6375612447)) (node (lf 1794255) (lf 999887084515360800) (lf 1794255) (lf 1794255)) (lf 132507124990184) (lf 131954280783936)) (node (node (lf 15503515783) (lf 1153052358504087662) (lf 15503515783) (lf 15503515783)) (node (lf 16846151899) (lf 130856648556636) (lf 16846151899) (lf 16846151899)) (lf 16980599019) (lf 1008923973939626070)))) (node (node (node (node (lf 4630585349) (lf 6862900449926877265948) (lf 4630585349) (lf 4630585349)) (node (lf 15704899756) (lf 720650712538939400) (lf 15704899756) (lf 15704899756)) (node (lf 139103053766813) (lf 8781713150650979549278) (lf 139103053766813) (lf 139103053766813)) (lf 1153060609606975724)) (node (node (lf 83418980732527781374738436) (lf 8264916051025648255006) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639465) (lf 1044912086343614476) (lf 3825639465) (lf 3825639465)) (lf 13134604257418583777378) (lf 3293449)) (node (node (lf 981886983952629915) (lf 74770213634056) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362592305) (lf 8560009910810986151962) (lf 4362592305) (lf 4362592305)) (lf 68726792478765) (lf 3178845)) (node (node (lf 53330676293661) (lf 10737836064) (lf 53330676293661) (lf 53330676293661)) (node (lf 16040845519) (lf 990899676335603760) (lf 16040845519) (lf 16040845519)) (lf 1728691) (lf 1134992877669023772))) (node (node (node (lf 1188972293469052934) (lf 9297915703657241051164) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7449485359) (lf 120955406614536) (lf 7449485359) (lf 7449485359)) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 2080579607) (lf 9298023798844391161900) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 129751768203276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1892455) (lf 3490073)) (node (node (lf 51129505521685) (lf 1112519958971924488) (lf 51129505521685) (lf 51129505521685)) (node (lf 1459221259480481796) (lf 1044919782925271066) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 9298240007368016167116) (lf 3178861)) (node (node (lf 106113677861009) (lf 13154803780) (lf 106113677861009) (lf 106113677861009)) (node (lf 12544308438262509879316) (lf 1044957166320730160) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443547861) (lf 810742500590780460))) (node (node (node (lf 1155085) (lf 9371783744745506291740) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 5903624713299868942348) (lf 1466419) (lf 1466419)) (lf 9371950412022486253726) (lf 14167680482238421270592)) (node (node (lf 10330428900450345598996) (lf 1080969476167958586) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362444829) (lf 8117261028144852451348) (lf 4362444829) (lf 4362444829)) (lf 66527500738601) (lf 3178801)) (node (node (lf 121506840682637) (lf 990868890009886732) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012101) (lf 882793492458635296) (lf 15638012101) (lf 15638012101)) (lf 132507191861423) (lf 3449251)) (node (node (lf 125356406571176) (lf 14898937907) (lf 125356406571176) (lf 125356406571176)) (node (lf 14430134423) (lf 14898937936) (lf 14430134423) (lf 14430134423)) (lf 141303956283625) (lf 109964048859200))) (node (node (node (lf 9731932296) (lf 9371954881531346681884) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123072213014) (lf 8191048000041778364428) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 141302345490593) (lf 141303419248833)) (node (node (lf 828750302635262088) (lf 1080989269927690336) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8523341883) (lf 999880487445594132) (lf 8523341883) (lf 8523341883)) (lf 8855486620552901755048) (lf 3195205)) (node (node (lf 86441664369572614550798358) (lf 16577101844) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14832738501) (lf 120957017227296) (lf 14832738501) (lf 14832738501)) (lf 974947) (lf 711652313672171544)) (node (node (lf 57727112241161) (lf 8117197971152999383048) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956933029675162) (lf 130856782774366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816731) (lf 1117015862554853472)))) (node (node (node (node (lf 1105927) (lf 1080950782456741916) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8781370829800298774536) (lf 1417261) (lf 1417261)) (lf 139103322218653) (lf 1153060609204256988)) (node (node (lf 99516339626131) (lf 131954818400286) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 8117450174931155845132) (lf 3825541145) (lf 3825541145)) (lf 15906676963) (lf 3244301)) (node (node (lf 18143888236565) (lf 74772159815688) (lf 18143888236565) (lf 18143888236565)) (node (lf 8657575969) (lf 999883785980215322) (lf 8657575969) (lf 8657575969)) (lf 1639378441399517228) (lf 3162463)) (node (node (lf 106113677910173) (lf 12013142064) (lf 106113677910173) (lf 106113677910173)) (node (lf 184724396580942) (lf 122052099571760) (lf 184724396580942) (lf 184724396580942)) (lf 8121131093) (lf 954849992085504030))) (node (node (node (lf 110510650499207) (lf 8486276978811053899804) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 130851011411976) (lf 16040452263) (lf 16040452263)) (lf 105785658228184424664186958) (lf 9445881518900173848766)) (node (node (lf 10671562903) (lf 8265105209906579554348) (lf 10671562903) (lf 10671562903)) (node (lf 138001528610971) (lf 8560280119092047478796) (lf 138001528610971) (lf 138001528610971)) (lf 131407277777123) (lf 3277083)) (node (node (lf 1946329101) (lf 1112473779751305228) (lf 1946329101) (lf 1946329101)) (node (lf 116561924391109) (lf 122056126218266) (lf 116561924391109) (lf 116561924391109)) (lf 9298226494919463764140) (lf 3309933)) (node (node (lf 7084274890716363292816) (lf 655411) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 134705007206597) (lf 990899676335702084) (lf 134705007206597) (lf 134705007206597)) (lf 991351) (lf 131953073455150))) (node (node (node (lf 1206988891270258692) (lf 1035937875927810076) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 417811) (lf 81373255860236) (lf 417811) (lf 417811)) (lf 53332690051105) (lf 141304359002337)) (node (node (lf 88520954929301) (lf 9298167925027583557696) (lf 88520954929301) (lf 88520954929301)) (node (lf 8389042221) (lf 8117288049742616723476) (lf 8389042221) (lf 8389042221)) (lf 136904835916005) (lf 3326257)) (node (node (lf 990879889489084556) (lf 999897532962947084) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127556839309448) (lf 999887084515098656) (lf 127556839309448) (lf 127556839309448)) (lf 8855513644349823500462) (lf 3416479)) (node (node (lf 1368103) (lf 15839158380) (lf 1368103) (lf 1368103)) (node (lf 6376104027) (lf 17180917840) (lf 6376104027) (lf 6376104027)) (lf 1153058410315284664) (lf 1135012668878323776))) (node (node (node (lf 1204243) (lf 9298185919634883772444) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 9445426597056309575692) (lf 1515671) (lf 1515671)) (lf 1153045214564941984) (lf 9482770504547611443392)) (node (node (lf 10404224882845128286226) (lf 1135043461646352504) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953575611) (lf 122055723565076) (lf 12953575611) (lf 12953575611)) (lf 8255283307) (lf 3342661)) (node (node (lf 122606352326807) (lf 84670381686810) (lf 122606352326807) (lf 122606352326807)) (node (lf 14832738445) (lf 130852622024736) (lf 14832738445) (lf 14832738445)) (lf 2056437) (lf 711654512695427100)) (node (node (lf 10920940896786378440712) (lf 7231790284410349322248) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 68725987057749) (lf 140753058660456) (lf 68725987057749) (lf 68725987057749)) (lf 9372081034554964132026) (lf 1135032460087623780))))) (node (node (node (node (node (lf 155655) (lf 139654084034686) (lf 155655) (lf 155655)) (node (lf 15637881001) (lf 8781316786604770230280) (lf 15637881001) (lf 15637881001)) (node (lf 12839366271999406669852) (lf 8707863122861712195676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067549)) (node (node (lf 10403111059) (lf 1117024659453181980) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 8560009903114404757516) (lf 1564839) (lf 1564839)) (lf 15504023779) (lf 3318163)) (node (node (lf 102815008792731) (lf 666607515064238088) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 8781641052375011262484) (lf 12819325087) (lf 12819325087)) (lf 16040943843) (lf 3211601)) (node (node (lf 999903581619609754) (lf 12013748250) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7449747535) (lf 9445723845626832846880) (lf 7449747535) (lf 7449747535)) (lf 2023651) (lf 864776900026302492))) (node (node (node (lf 11208302727) (lf 6862945485923151052828) (lf 11208302727) (lf 11208302727)) (node (lf 1417357) (lf 107761266884616) (lf 1417357) (lf 1417357)) (lf 9298167940976811344028) (lf 115457101795695841518534718)) (node (node (lf 117110136316053) (lf 1026930677478359080) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622837) (lf 9395896332) (lf 16711622837) (lf 16711622837)) (lf 16443580645) (lf 3211535)) (node (node (lf 1946378261) (lf 990866690986631176) (lf 1946378261) (lf 1946378261)) (node (lf 140750441922744) (lf 107762474844186) (lf 140750441922744) (lf 140750441922744)) (lf 132507057823917) (lf 3539297)) (node (node (lf 123705863954577) (lf 120952453488688) (lf 123705863954577) (lf 123705863954577)) (node (lf 14295916691) (lf 15838576688) (lf 14295916691) (lf 14295916691)) (lf 16980582645) (lf 1134993977180651550))) (node (node (node (lf 110512261177481) (lf 8412526031313100505116) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622121) (lf 8560289124092278980616) (lf 35737416622121) (lf 35737416622121)) (lf 140202699612375) (lf 70927023841345)) (node (node (lf 10671546503) (lf 1135039059036438572) (lf 10671546503) (lf 10671546503)) (node (lf 8389091381) (lf 8707863078881247084556) (lf 8389091381) (lf 8389091381)) (lf 15504007335) (lf 3359011)) (node (node (lf 88521223397517) (lf 882782500765073420) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430052487) (lf 8191345245313766752282) (lf 14430052487) (lf 14430052487)) (lf 13503584176538449985582) (lf 3309935)) (node (node (lf 8265006124671490523280) (lf 127555362160720) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 990909030104334484) (lf 130855037943876) (lf 990909030104334484) (lf 990909030104334484)) (lf 2089207) (lf 109963646206010))) (node (node (node (lf 918828892453732493) (lf 9150539909450900865052) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639445) (lf 9445399575458545303564) (lf 3825639445) (lf 3825639445)) (lf 53332555735073) (lf 141304358772929)) (node (node (lf 101715094446217) (lf 1035953272043389028) (lf 101715094446217) (lf 101715094446217)) (node (lf 11658900736126495326236) (lf 999880487445331988) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 132506789388457) (lf 3522871)) (node (node (lf 52229017165851) (lf 1153057303689166860) (lf 52229017165851) (lf 52229017165851)) (node (lf 1695949) (lf 8781532972581023940640) (lf 1695949) (lf 1695949)) (lf 141303419363565) (lf 3309953)) (node (node (lf 15503532199) (lf 1071977669606621276) (lf 15503532199) (lf 15503532199)) (node (lf 16846135515) (lf 122060555403356) (lf 16846135515) (lf 16846135515)) (lf 8523833435) (lf 136352864796792)))) (node (node (node (node (lf 1196166) (lf 1080958478769815576) (lf 1196166) (lf 1196166)) (node (lf 12550791341) (lf 8117261021547782684680) (lf 12550791341) (lf 12550791341)) (node (lf 139103322218715) (lf 8781713149551467921500) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719069)) (node (node (lf 46731190542357) (lf 9372062967922403770396) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023591) (lf 9395634188) (lf 2023591) (lf 2023591)) (lf 59930162520133) (lf 3178761)) (node (node (lf 120407194820755) (lf 1112473779482869768) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 7231844337501482516506) (lf 17114325151) (lf 17114325151)) (lf 2056427) (lf 3342673)) (node (node (lf 35736342749209) (lf 1112518860668239898) (lf 35736342749209) (lf 35736342749209)) (node (lf 909391) (lf 9445732852826087604256) (lf 909391) (lf 909391)) (lf 2056371) (lf 1026906486611935260))) (node (node (node (lf 1122313) (lf 8486258964412544385052) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9445615746041636225032) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 141304358756543)) (node (node (lf 954862087250813074) (lf 1080987067146305576) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416524441) (lf 120955675049996) (lf 12416524441) (lf 12416524441)) (lf 15906676933) (lf 3227925)) (node (node (lf 6241361947) (lf 1044933528968298504) (lf 6241361947) (lf 6241361947)) (node (lf 1613893) (lf 9445615755937240875034) (lf 1613893) (lf 1613893)) (lf 139104127590605) (lf 3424615)) (node (node (lf 106113677893777) (lf 129750358917168) (lf 106113677893777) (lf 106113677893777)) (node (lf 981902380739747986) (lf 1044956066809086000) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549861) (lf 1008898685172187176))) (node (node (node (lf 900812294115631238) (lf 8486340029205837201436) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1369129474381430828) (lf 8781695088973470040072) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9371954918371161194654) (lf 70926889590881)) (node (node (lf 1253401) (lf 1080969475765305396) (lf 1253401) (lf 1253401)) (node (lf 4362510381) (lf 7231817312605183361044) (lf 4362510381) (lf 4362510381)) (lf 66527500755045) (lf 3506473)) (node (node (lf 121506572230797) (lf 12013633548) (lf 121506572230797) (lf 121506572230797)) (node (lf 126457663258758) (lf 9445723842328297963546) (lf 126457663258758) (lf 126457663258758)) (lf 132507192058031) (lf 3252619)) (node (node (lf 15369412777) (lf 14765416540) (lf 15369412777) (lf 15369412777)) (node (lf 1761367) (lf 8781650085962545086532) (lf 1761367) (lf 1761367)) (lf 113643749955258445950943288) (lf 1116994971833925690))) (node (node (node (lf 148439304617990) (lf 8412724189696705167388) (lf 148439304617990) (lf 148439304617990)) (node (lf 16443154581) (lf 693631313797922828) (lf 16443154581) (lf 16443154581)) (lf 12987084341976450596896) (lf 141304224555201)) (node (node (lf 828750302635278484) (lf 1117019164847833190) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362592287) (lf 9445615752638705991700) (lf 4362592287) (lf 4362592287)) (lf 132506789159081) (lf 3350935)) (node (node (lf 52228882915351) (lf 135799618535444) (lf 52228882915351) (lf 52228882915351)) (node (lf 1925327) (lf 1044923081460154400) (lf 1925327) (lf 1925327)) (lf 140753663541484) (lf 131955757334595)) (node (node (lf 1035923583082487942) (lf 7231754255613330292744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14967070875) (lf 140752253354076) (lf 14967070875) (lf 14967070875)) (lf 16980599003) (lf 131955757809750)))) (node (node (node (node (lf 1409392645) (lf 7895918118056491204636) (lf 1409392645) (lf 1409392645)) (node (lf 128655344124076) (lf 87970057289736) (lf 128655344124076) (lf 128655344124076)) (lf 139103322218709) (lf 1153060609606975708)) (node (node (lf 83418980840616371454885892) (lf 1080958479172468766) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 1062926485121531916) (lf 8120639541) (lf 8120639541)) (lf 128108474425541) (lf 3326217)) (node (node (lf 981886983818403986) (lf 98415417884680) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543137) (lf 882790193923751962) (lf 4362543137) (lf 4362543137)) (lf 68726792429613) (lf 3195229)) (node (node (lf 53330676293657) (lf 12013797408) (lf 53330676293657) (lf 53330676293657)) (node (lf 184724396580942) (lf 999906875724562480) (lf 184724396580942) (lf 184724396580942)) (lf 9224480056518695862450) (lf 1144000076923781148))) (node (node (node (lf 1188972293469052932) (lf 900814493943431196) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7449468967) (lf 122054918258696) (lf 7449468967) (lf 7449468967)) (lf 69825498701855) (lf 9445881521099734106334)) (node (node (lf 5838675991) (lf 8265096202707324796972) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 130851279847436) (lf 1531963) (lf 1531963)) (lf 13208400242012188368994) (lf 3522841)) (node (node (lf 2214830093) (lf 1153057303420731400) (lf 2214830093) (lf 2214830093)) (node (lf 11953940565910645915652) (lf 1071941381092147226) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9298240007368016167084) (lf 3195245)) (node (node (lf 123705863905425) (lf 13154312260) (lf 123705863905425) (lf 123705863905425)) (node (lf 121510330785989) (lf 1062971565098647600) (lf 121510330785989) (lf 121510330785989)) (lf 16443547829) (lf 837764098355052588))) (node (node (node (lf 147336437276676) (lf 1080969474154692636) (lf 147336437276676) (lf 147336437276676)) (node (lf 434227) (lf 666609713886167052) (lf 434227) (lf 434227)) (lf 1843297) (lf 14167680482238152835136)) (node (node (lf 10330428896601853558792) (lf 1135039059975962682) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389140525) (lf 8707556838504631844884) (lf 8389140525) (lf 8389140525)) (lf 1621353597059760168) (lf 3211569)) (node (node (lf 121506572181645) (lf 990890333708189708) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490495625) (lf 87966299324448) (lf 13490495625) (lf 13490495625)) (lf 140203773452463) (lf 3506553)) (node (node (lf 15302230184) (lf 14899634270) (lf 15302230184) (lf 15302230184)) (node (lf 14967038103) (lf 15570108496) (lf 14967038103) (lf 14967038103)) (lf 141303956185273) (lf 1008911879311720512))) (node (node (node (lf 10738606220) (lf 8486529180390187106332) (lf 10738606220) (lf 10738606220)) (node (lf 1515699) (lf 8559982881516640485388) (lf 1515699) (lf 1515699)) (lf 141302345474209) (lf 9482770506747171700960)) (node (node (lf 1269787) (lf 1117024664016584800) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1044916484390387732) (lf 4228243487) (lf 4228243487)) (lf 9150666052578913616040) (lf 3227973)) (node (node (lf 88521357615255) (lf 1044933529773604884) (lf 88521357615255) (lf 88521357615255)) (node (lf 15906480325) (lf 122056528871456) (lf 15906480325) (lf 15906480325)) (lf 974931) (lf 864774701003046936)) (node (node (lf 31339370061833) (lf 8190984947447971807240) (lf 31339370061833) (lf 31339370061833)) (node (lf 1810525) (lf 140752387571806) (lf 1810525) (lf 1810525)) (lf 17114816699) (lf 1135030261064368224)))) (node (node (node (node (lf 73735) (lf 9150296715071022415900) (lf 73735) (lf 73735)) (node (lf 3288702989) (lf 9127198728) (lf 3288702989) (lf 3288702989)) (lf 139103053717661) (lf 2089087)) (node (node (lf 117108525670547) (lf 1080987066475216926) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 8191237151226128269324) (lf 8120639529) (lf 8120639529)) (lf 15369789637) (lf 3260685)) (node (node (lf 18143888236557) (lf 98415418146824) (lf 18143888236557) (lf 18143888236557)) (node (lf 70922862469153) (lf 1044919782925008922) (lf 70922862469153) (lf 70922862469153)) (lf 1639378441399468076) (lf 3318163)) (node (node (lf 88521357598865) (lf 7986610224) (lf 88521357598865) (lf 88521357598865)) (node (lf 22549364817) (lf 129749620490288) (lf 22549364817) (lf 22549364817)) (lf 8389566565) (lf 963857191340261406))) (node (node (node (lf 92919001325703) (lf 1080958479038251036) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583343) (lf 140746616209416) (lf 16040583343) (lf 16040583343)) (lf 105785658228184424664121374) (lf 9408965512754617893054)) (node (node (lf 10268893319) (lf 9371909854331165917228) (lf 10268893319) (lf 10268893319)) (node (lf 16845856923) (lf 8707854071681992327180) (lf 16845856923) (lf 16845856923)) (lf 15638257891) (lf 3490079)) (node (node (lf 51129237020685) (lf 98415686320140) (lf 51129237020685) (lf 51129237020685)) (node (lf 125358017413317) (lf 127553684439066) (lf 125358017413317) (lf 125358017413317)) (lf 9298240007367613317292) (lf 3342701)) (node (node (lf 8264866511433774596240) (lf 1466448) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 121510330671253) (lf 1062957271447371844) (lf 121510330671253) (lf 121510330671253)) (lf 1040503) (lf 109963243552820))) (node (node (node (lf 95118293082253) (lf 1117002669220626460) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 8117234002149041668108) (lf 1482931) (lf 1482931)) (lf 70925010329681) (lf 141304359002305)) (node (node (lf 84122774184073) (lf 1117024661869101120) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389042205) (lf 8781370836397368541204) (lf 8389042205) (lf 8389042205)) (lf 128108608659625) (lf 3473717)) (node (node (lf 990878240020267148) (lf 1112511163147206668) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 745551) (lf 1062937480237809696) (lf 745551) (lf 745551)) (lf 9372026984762365821102) (lf 3359103)) (node (node (lf 3154452519) (lf 15972810803) (lf 3154452519) (lf 3154452519)) (node (lf 6241869851) (lf 999920069864292432) (lf 6241869851) (lf 6241869851)) (lf 1121531563521933496) (lf 1144019868133081152))) (node (node (node (lf 1812111379) (lf 9371972895929856196636) (lf 1812111379) (lf 1812111379)) (node (lf 2023609) (lf 720652909414711308) (lf 2023609) (lf 2023609)) (lf 140752589668512) (lf 9482761497348356702400)) (node (node (lf 10404368998033204142098) (lf 1144050660901109880) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575599) (lf 127553281785876) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3162443)) (node (node (lf 122608365609119) (lf 135800021188634) (lf 122608365609119) (lf 122608365609119)) (node (lf 15906480269) (lf 8191345248612301635616) (lf 15906480269) (lf 15906480269)) (lf 2007267) (lf 756690508969213980)) (node (node (lf 11342766217) (lf 81372987424776) (lf 11342766217) (lf 11342766217)) (node (lf 53332555767837) (lf 130857722298476) (lf 53332555767837) (lf 53332555767837)) (lf 2072701) (lf 131956831551590))))))
set_option maxRecDepth 524288 in
private def p23441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc2cb4d8986ce0db421247478e3e1d1a6c3c497094a165a6c2c6210a8d360e2f882189b031a44353803100da033c0b181be9afb00946be4d7f896a13d2633c07318cd35f601382929af7338c018829d186535e62ff848d0a3d317e19a8c5f0a35319e1be8c669aef00646bb46978dde1a5a6bbcd73073535d60a4861c9ae71c1c34d80569ae318242044d6f840e0a4a6b6c3e50b2d34ae69e85588417082c14946e784ea1bc43734c898cf634ac33e46bb8eb61aea38bcc890e2d35ae0fc80349ad31a4434dc75b0d3530862af821b0e8b098461047198e321d1437c4d678aa633ca5a3c22f19e529d65a38abb025e29d25a3c12b02862d1a2fac5f50c753596304851c9ac700440fc8059188a094a6b0cc45049d355e057815e96270c046ab81888db71c7c11786db049d0b061308307058129a65348137024204ec5394a699626050c0978a6896272a140958b129abf181c5f5473b86c20d7c304873a8307060c6aec30b060e33ca6adc4690811356613082c09aaf09f41924d558632093a6a9c22718a5354618d82e69a9f089c10c46dd8dde1b726a6c1c3037e0aac193474d874a165a39dc73b0a391c9602f87a28af31d342bc46bf8e4a1afa6a5cd410b2d352600c84910d09351e68687068e6f1cdc3ad87069a2f19ec68b855e806f0dd46854035806e000401a4d45877a0edc69e4d43812e1abe3a786ae8ea71d4c39046b98d721d643794d418a1a0dca657c3e3195d1b1637786c49a7f0dcc69ec5090a0e165a69dc319033134e666782930bae19fa69bc1f9006534d606780ac9a670fbc08a4cdd88ea3372698c63508a134be2bf858b0c3534b6315855e9a57169c30d4c6d86ea31b2694c22f1a49349e1f18d0a9a4b142c691c2270429348615b821a9a33051c68c80629a3f0aac1924d1d88b6102268dc2a9064d34661b48112993b0d7c64e4d17845e3456189824e9a270dc410d4d11844e084a375c7450dd51a8e37786a29a1f089c0344d0d8eb61c5a397c72f0eaa1d8a39dc73b187a1022685c50b06e5342611381d29a0f0f8c2284d0387c618ac6814d0587c6340e23884509a03142c10a4cff8b62185267ec13b081133ee1bc84a9067d33e6041861c99ef00446754cf5856e33ce285821a99e30fbc0894cef80220162676ccc10e1933ae1b08cd299d30da41b38ce78b96171c2254ce5840a0142671c0110065338608f8cb900fe326235ec7450d79337e2338b6299bb18ac2284cdb80520d5c1a74cd986d60d9c66bc56919ab13042ac4cd399960162668c609044a050c28e8c2500b5333e190832305253336131800e9997309428e4cc997ce119c5bb4cc7870a0e1c5fa4c49802207e46244cc589820d541a74cc38cfe154c33c4cc18e3e1b6a64bc019192d32fe1bf8068997b308c1a783510722003c1d583d899770dd41df833c98770dec61d4cb9802e04c402b4cb7809e013415780ee996b119c1cf473d8e3e1cf2229c37900d1113e229836d089d32ce06283d898fb171c1848c7c8c77171c31d42b185620832658c25f01460a9413846a58d4a1d643474caf88e610a2381c70306c932b637a870699570164654c399194f1a8c377870e8d271d3c349475f8762108a3a5c74b0ebd32963ad873699471d843af4ca187c205c407f4c9f835e0ca264ec07f01fd326e64a80588deb1d6c37a4c9981fe30a434c4c9780ae0ccc64ac6a30dde1bf2649c71d0eb21c12374c7610dd102e605c83a107a13246186855c986707ec13a8c330d91323e0a08a72991b171c2f586368e231d7438846e184be0a842d982708ba709d42e986e10e971d843a846cd8e961b323a9c7550ea5322e2d78616830f097c1508270830b0614144818699131d6c3614c878b66185a642c48709651cc63a58730990717142d682a70bb5320635980d498ff1c4c3594c7d8bee18ea346c68d0dc209d263dc0d504ea30cc35946b58b1e0a4a345c68b0d6931e613085c70bee165a389c7610e2531de282821498eb02ec07846b18e8a1ac230ec3e90225186630e857d0c3131ce2e580c1074a0f62638c5c50b523142627c5b10c350cae2e28c4e81eb15f42c683c881db03d413e80ec86530cac13c832898df184433f8423056216ac2ef48fd91be23f432388fe98db054c1df842498d705ec634c0830225319e0aa806298cb16d425946678cce0c0c31d4c63855e0832399c15100c5135e62184910df6135c343c6870e653186116837f00c9317e39c86f78e9e1bda62ec2a9041a316e14383268bc30df40ab8062855b0ab42f0454b8b8a152a629c37900c9152e15885e0888f314c144863c879b0aa415781c48753172c2a583730752111c2fa83d9051218ea1e3c3c70b020f3262cc57d0b1a0f1262bc0c101e5315613180c31845314e2e383d90b1a18da628c2b10bbd313e15985de989b07ac24384ca989716a42ec4c4980b2311e1268c458d361d6c36b4c43865a124400a83348d0b016434e86850dee0cd2620c4910a3530fe34f8c3d8e8a1c6261dc50506e530e607180aa986f08d40374c3587de0dca619c7610dc130c6104804e985f1a64616c7590d4930ae070829298531d6435c4c278d761d6c3534c258e7a1c7c35047238e4a1c8a611c5c903ce0a4a610c3090bee0b0260fc379067d307615581b501e5306e0f384ca983303041ec4c1780560d4a2e6c5bd0b99) (q (ReplayFast.packedGroup 6 0x133c45348e791d6135426988e691d723bc26888ea99270e141cb8c930879317e6218c5f0dee0d84384839a9d730e241cd8e9700dd3ade27f853a9d6b17ac31d4d1d87ba3472759c3e3072a0dca758c387073535ce09c8d731d213abe23283969a6b1b1c39a851c8dbf1a4c69a46cd8d9a1b7a183c30718d11c060fd870109293ab61b885389d570524754c3e908491c0638086ca9d4f0dc42124ddb88e2376a752c15700d138f60098e3c9b770f0c6dd4ea387de052c6344ea18272015a74fce8f07313a761f481169bb70e546ed4c6b828a31aa74dc6830d393a660b186ee9bab37543824e9587123a541cc4e978d5a1c3a74ac705185a3522749c16500d93a4623383989d1f1a5c3874131802204c2746c61108453a2e39e870d07353a2665380589d0f005c02c4e85985a1b52741c487001e0d441a78391196533960738ce49d0311c42144e7f87220d3a73ec00d00a139ee0e880b29cf31ab43814e7786aa33ea73ac6970065398e1f68e629a6b00541998031076234d2250c35b094139ce1c98d3e9ce308d40384c37871e30da737c37d1cdb053c0314de9876637dc38c8de89cd710a421285b10bda165a734c07f02cd399e2fb83090c7139961f48189060f0c1c08b4df7803637da24dc49b0956165a731c50f06e532760b2838f00e215143a386aa8d23004c00f8e3d0d221a3c35d8c2d193939861bc8d0e9cbf12a40ec4e5d86ae32ea72dc37b0a71082e27d851a8407080c1054e5987c630ea72bc2a504e137a622e8de89cab1a4434d8da29ca70214703c3d3075d059e0b383e101fd04c60988e071c7939461b483f307e2393e6d8834299bb053466e4e4d81be0a4a725c02d052539261c68e48993b059464e806c9c9305b40364e4780da30bc02b4e4589fe30d2721c357077e02b405880bd1c830a940794e3f803e00c270ece1d00ad38f606880309c77142c61a4e39842a08640f18e37860a09023aec3930eb938d603980629c670dfc11580689c6332546d64e2f8d621a7a709c5ad1c2538b60b8874089430ddc250833e9c570e340b880709c53020c0074e27815616e40564e258be20b02711c3a70791388623b84289c3f020c3aa4e1d992a0cd270cc37b1c31049603f81251941386e0e981d7095a09c270cc5390a7a18442b84e1787e60afc08b4e15871a33da6fcc3771bf135ee27f83930aca35ea701c38d1c05384e15385dc9c2302141d74e0f89fe363a706cde300dd382e11481d69c130fc42cb472d8e5a1c0424a46138c2635b41b94e079ad2015a702c13f0766325a701c17100d938061bf8073045601926ffc69b00b9183630685969bfb0dec30885349bf70ddc1ab8df9895e0cfa6fbc3b3066537d615182709be712bc1a14df18cfe19f42f5863e9bdf0c242fb863e8e63121c26542758e6209d26f6c3a507b137061c78dc09bd70f7c0804de987ba101a615c0e91855379e35180569bcb07fc1204de3845e31c26f0c3051ab1377e2d8861699b318ac66c4ddd8412012a6dfc3570052013238ec5690e3a18ac6df4ddb8c56112a6ecc5fb0581375e14980c38186031c0074dd5985a01b26e9c6030a3d144e289840a9ba300340264dcf8ac615a463e4dcd89820d2a61ac3951869372e301851c9b9331cc1a64d939b260cd26e3cd7d0095371611380609b870de40314dc1803e30da6dfc3710ab115e62bc872c9b7b05146344dbb8776165a6dcc13f002e01726dbc4c5091536d628e8363081136ce0a28cdc9b63127c25885969b5f0fbc38e4dad87660cda6d5c62b0cf536a60148357009d369e34487629b4b0f7c03f81009b47004402b4da181c6012a6cfc375077e0d0a6cec50b1b370e4c6bdc4c10ab9352600f806c81cb088c67740dd81ba03941494d3187260d3224cc4991a0712f42454cf7803e01ba66ec083015933161f283e7093e165a64cc059000201ba637c17119421d9e003806c8ec313ec11a85468ebb13041a7475b803e1a64616806e8eb30dd419f47558052003a3a7c0111af515461bd8c6e875315441d4468580321a123a0c01719311cae1968d488e3f088c67b471d872a33722e1c3951a6102e62e180b8888f171c22344bb8b8212ea25bc5c1096d12e62e084b886670cb41994337865a0cda198c32d06610cd619683348573096415c45d18b7a17422e7c5bd0b9d0f462e183d08c4b16fc31246278b7e189a311c5bf0c4509a612b82688de30e4c66246ef872a340a35bc6f10d6d1a263aa868880171bbc00546ad8dde1ab21b2c75b06c915e63ae85788e031d7439541c98ec20722368c7610da11bfe38f87668ddb1c7c37646838e9e1a0a363c7590d8d1a063ac86808dcb1d643a046e38eb21c721b2c70106c91b1e37f836484eb1b9413a46898dc609d20e4c6c70391002e344800a8d071a0c00546818d02002a62fc32d0922005462f4cb3875632ca333c5c70ccd312e2e28c4a855b17141564c518b8a3142626c5c9189918de2e386368c7f171c31f46398b8e18e22efc5c50bbd176e2e285da8bb317142ec463d8b8e18f2045c263011517762e285dc84e3097c1384c1b8b92306a265c5c9099530662e58c1887b3172c1ec4c71845231da275c4eb18e136661d884249933049403f8c9900b9365e14980e51b2b09ac0554d938dea1a426c8c375077a12c41a14d8f87260dca6b6c3e71ad9363624681d69b17) (ReplayFast.packedGroup 6 0x1a6461689db071233dc51187411411276e5ce874116311a164c1806b07d20f9c01d815302aa105408d83e30b52261c679822f0cc21a145ce8b19173e08943a0468587c60fa41f3803b02a6055420a806b0b52260c4c38cf3045e198408d8685002e269602b89898d361c1c4c749878e8a239c33c468594ae2ba424682251b221a14570498380d600ec20a84ad114d25d624883348933159c75b42c18582239c0e2406b86e20fa401d815302aa0f8c6b3849900d6211e11482188e8338ac77586a7000637fa24cc3db131226944a9897513b205c410f874080d700ec0aa815300d6211c03a42b180323872035c37107d200ec0a981551ace33cc4ed822f02360f8c0e28313056212640358d6c85630f9c01d815302aa359c67982b113b60714189823d045e046c1f289831b620fa41f1806b80d6261a4c1c36d0966164c2438ccf0056260a4ebc0c5001d1f9e3f187ad09a61f9a158cd6719e600ec0aa8371043210540a98edd13ae0ac40ec4987927624e4779895c856308741f483e307b60dc44c3823d0932122c1588ee693af359c679803b082a054c76e89d703b13b760c38271054e330a423c3e507d20db40148755199a022c06288471ad9275e10483710076054c0aa8d6704320874679841513ae122c6288ee693af0fa41f183db130f35b44c38973129e38b44eb4d6787d20f9c01d84150e8a3564473867b0cf209e42b485de95a70dc41b689e98b92171c2b1403b87d200ec6ec89db87d20f8c44d80c30315228630785b5084d226e1858cf290fb0e240384847898a305a40ac3691a1d204e33c8d670cfd00ee1f18ee5084e0ec401d83c1077a16d42dc88a713b615a44f48ad310262c0457e8aeb092205c440d88a105be226a409c1c1084e0ec44f48ad307d20f9c47383e3102620545e14813824e204c76e849110fa211c163884c9dbb05c45f94ebf8dee1c244c74b9784423102569c3e907c62b4c59e4b17995a0e6a569c3e915a60fa45a08b27166212441c6801b073632b419b49e983820fa41f388e707c62fc44f48b3e95ff0e6c00d8ebe93d327a40938afe93d305c440949db9dca109c01d85ab03820fa41f388e70cee276c2ab8cf293b70da4687837106da157411e8ee5084e00ec2da85b90b56160c2bd81c106420c8c0df8edd13b608340ec49db86e20db42ae823d052635f44c1c00f018a305a4bfcb17172e01fc57048a786e20da42b3853480773b941b4803b0ace08a475b488189a62202330ca6b14ae01fc77644bd8032326c19943cb86e20db401ec5c90b8e156201dcee503820fa41f388e7037e0f941f1837106da12f433089e90ad219942b1822f047a0f2c4c1821912fe003c055803b004a00f412f81d1199e229c4ed497f801a02041ec83528797109c0e083e907ce239c18981bf06d23bc44bf83cb1dc126ae00f803287970da471a83e507ce0f8c1ed83711dbe0f2c4a0c941049e1b5c36a869b185a25bc715895e92df04ac02d4941935625bc71689409dbf0dc476f498f87120e6a4c1c3691dc125fe1f283e707d20dc41b4890f079735b41e5848a92d700ac1a743cb9b620f2a487c97f12d6263c48782211c6a093c49e86d70d363a1a487c90f13063bd600f8eb89de306fc1b48d0f04c61d5403a49e9838212f43308ee5084e0fa41f388e7064606fc1f2837106d20db433b855d0b8e08f477882191a9e3bd42458d6d04c6097c05589e91dbb3b7427949e984be0f2c0ec833f131b011c1064977931a27a477789769deb07043308323064219dc2e3842707ce0f940e88ef5052636c477c808101553be621383e507953bde660824e9ddb2a4c7768a569deb0db413180ab06960cec1e54b979dd62e5a778c6610cee171c1f283e319660f64065800e8cc30dc41b686610ce2156225ec5c903820c8c1f483e711ce3b9425e8d6d1dea3bc44c34ef584be098c0554ef187c617246b68973024e3bc2779c07f1dd53bc612f881302e2275a40ac171024e204a25eccf31dce12f42ef48139042204c16388149ddf01fc776c1271dd738ac774cc2719413b9e2ab854f0ced3b960e083e907c60dc41b684110c1e197c33685590b9213146b6825f0166275c4c3897302e2049c40e4ee397e62c047168b4080d727744d189d7130e08940b8806a9dc3343c03a4edf843a086276ec20900e923a645588e909aa23c276dc4fb070e1b1a76cc2230a393b5e3b380fe9dab04fc7608c3f080d0d961ee838506c93b4e34e869b0dee1c1c19983990762115c213442d87123522213c42706d210b2035c24f0dae1b5434d8c2d00b200040354691823a1a4264ec23519393b0e08f822300b5031e34d8c2d1d86015a026c0c7017a0132750c0191d413b46310843e9d9f1a8c3a44ccb99960172766c3ef02f611326d2cda5012e0b1c2054ecb8c12102a764c50504313b1e38c84069d8b0dfc031474f8022007c67b806d19c600c417b80b50486077c3a74ec3800201b2760c017027e015a75fccad06653af609687278032015a29fc63d0c6e09e42be85dc89e313c462845378a6e0dac29f46b783d6132a06cc0d908de17be35b87268bdb17b42f783729d770be4311475d86b200a43ae48ef86ea0dca475c37d02aa10922d3c67d0cf6169c6284685865a1a12473c2fd1ab122b62f88d59060a31c2454c57b0b120f2a160c1070581229e47388ad1152))) (q (ReplayFast.packedGroup 6 0x37ce1bb8df29e370d5c19e490d86fa243278ccdf701a93c5e23083989ceb0e3403645619cea1bf22adc56106de156a088c08302213c56016800e9e27030407740a78b72029c72b4f118b3613542e7c29f0b9d056605181589e1f0c3431e46258bc6189272ace971c5517a62f48624967b05b459e40338022007c72a80329e1b12341584f0b8b5a3c2a784cf0901fd1a2601080230d110a9e15382709e170a9c2ef46eb8dd61a7a784c35f00d93c1e32f84509e0b05c40b28b76988b094c622805a9e0716ac1954f0183d60902317c62f02fe114277fc28907b13bf60388e85049d33b6676824e9df704e402d4ef988ae1142779c2bb1a650a661268299049d2a8e10f8aa29de3053c0344eef843e050c02d4ce38712007c0fc8ce29ddb370411a8ee693b730b44ed4445871a1112773ce8504993ab618d8eac9dcb19b40e34ee3843a08526a3cd47081105a6010816900d9389e0418dbd07e2187471383c501593b86014834e9dbf0e2400f839b1d1e00ca671c39b1d1e338a76ec235188e016a756c60705cd3aa6043817702253a7e0ff81d2987f30fc02d4e8d895a12742cb4e7f99523b02725c459070a0e7270ec3691d5937fe30484fb199537e60f08de7890612ea6ecc387073937361208305108d1d8e3b186249b332c5c4ba4d938632094a091c3df024603fa6b3c13b08ba0f746b84d5d802a0cca68ac0190665340e1ad833e8a430dec1b88521085533ae2ff851899ab088c02c4cc38236366263ac22319d531be199871908092e7625185369633030465b49b58812379c38d43af87de0f4c04483ae930f0f8c2388e8c84e70d5419f40db86aa37e2069c0db04e6034a4bbc087128335740c4402b8056392a487c379067924360a78ea89153010c15780ea89d3007c1c486990d3a30b4349806f00da00cc27480b505ee077c14e8c7a8d9b04ac5044031803e0e2474f803084d31b34134470b8e160e62453cca900ad226e2858d8e8ba713540f985d2902b007c1c48d490d4a13a2409c11f0e4d1f9e1c98dcc8d1f0a2413c80f28c5b0d341c8847e8bab0dd41a145d187120e62222c1711a91105609e80568827089c03242c18b3a17420c5c445061e18f204dce7f07b101ae04d800e807701ac30782c106e20db401d865f0cda0f2c2ac84c51ad900ee01d806b0316104c20a83e507d2070c2ea807483170fa41f18dd91136062a2eac0e301c200e4045800e8b771d142af441380d6105440a418b817a062a208c0151b2613a2035c03b00d60fa41f3898710260db41f185bb18e60b04679823d1dce10441e58c17199d10462b4806b07d20f9c4c38cf31dce00ec40983210b7610441608cf3047a104c07188a91855104e1b683e318e60d741a544118c5a0efc208841300d600ec3478cc306461752347c62d00d610441f383e9130e33ca316c5bb06d21054687862c817f02fc05d800e8c5b0b0420a841307ca0f9c1f483e306d20d0c6d8829105160f2c33680750316070a209c03b07ca0fa41b480e301c2022c209833d0082003a2ddc06b00760f9c1f48427130e06ac409441387d20f9401d80e301c2022c07482c100d6104c208862d0cee159c2dd462d8b8e18b46be800e8b7701ac01d80e306d2319c16083e707d20f8c1ed8371130e33cc11785bb19860c4c10c821d1282243a160c06b00760fa41f1836904c6097c1308cf3045e0b042c9868f001e00e4020803f067a0cfc2088ee709521f9c4bb468f84c6097c160859304ee0a14078803a8b27054c1df80b085830984679822f0076033c16089bf0712007c03786a90d2626d4274c01500610b062c1837104c208642c982c1114e33cc117803b07d20f8c347875d09d11a5600c805889d324ac4868eef12110b0613b828504be098c01d82b3058203c4274868f81c6248a274c1f107c60a141f4828104c233cc0c5837104320874117827704c600ec067802f1a9e003c03a801d006a03c434a868f02a6330461681c30626092c4ce84dd871201ba159c25f03b101ae01d83e507c60db4159806b09ba054c2ef8c191632109c0538dcd09e213a40ec4b198ad20dc41b6865b19a9260e11e823f0525229e11484b289bb01ac26e803a8bab03c463a80bf001d137615985df07ca0f8c60c85c506da175427484dd0695175613883711a0635b41318285058203c2035c3e907c6183c2d585d50b5a16a421388a70236054c0aa8d9107b601aa2ddc23d047e30aa160c00f007e0762035c1db043a2c64771806b15d62c9c7168bc280d7016c34e86f70d3200644ba8b3f14122fc201dc3e907ce00ec0a9815507ca0b0401d811b173a16ec4c1822300b61a84660806b082a08bc6378d15198531be111805b0d4233042d685a9049a07c40ec4983973a0fa41b883e70076054c4c18c6f07c608fc6ac83db043208747714c6f87d20f9c01d815302aa0f94160ccf31ab20b04144807501161d525cec3e90076055408d83e316332a9c5588a710712288e50489db8e0a0e6a342c705073916ee03583e90076054c0aa83e307b61a142dd85ad13b528266148c2d071a31ba4edc9db151d1af635e870a93b7276c10e81da93b72e8c5728e2d163525fe34d86618e0e0e6a2ddc68500d6160c2bd837107d20f9c01d815302aa1054209811b07c616ec4c38cf3045e08fc6618661035e0c8c6c8821912fe08740e587271b8e) (q (ReplayFast.packedGroup 6 0x5c47684fdd8606157a750ccb5194e3a827cec25f1f393f6e00c80ea9ad3016434d87070d3230b41c48d691a923f660c885d081d70e246cc40bd817a03aa7ebcf7516d137c61178ef498a3098410d4b33828604ac599463f9be2169c628857d0c7d365e0a28d969fab18147b04fd39f461d1c3868eb09fa327fc3858a0c9f9f0e343634f579eae1a827e6c5b71cad3f2e61e840a9f9300a41a84fc780560f5c1a94fc589f614622adc5c70ab535be6b78eb09b1b263c38386f51b1a0cd27e1c4570ba13f061c4898f1d2e01c2584c13d02862c227dfc36308093ef630288049b2f020c6cb4fbb9b2e05e467c4d6999de35a471f4dcd87d23aa40a983e91b7a020c6e6467d8b8a171c33e4fb9999a30aa7dbcf1505253ed65e983b315e13ece6ff81188af3179c2bc4fb180323ebe1c48e429933050c64c4cc38d361bd46614d5b8272180c6ad4c958032108c21483b1023632522a1c5bf0b82150a7d6c3851d053eae1c38e429f5308241ac8755013201427d3c21f1c853e9627d8c409d97052479e4ccb87660f74765449582a6109a057c00d015d121609f86031995072624281c90929059e08f8166988f311c66a4fa3870e26127d0c0191b313e7e12d8ae88a1f143c10a4f9d85420a4a7cdc4e30ad93e661308cf29f2f02141e24f9588e60f8c2e145578aa6155c2794f938e6e0e5a7c8c5cb0b8e113a7c7c2210c12147a7c6c5ff0762109a7c5c609025e10227c4c149084d3e1e05382710b66109a7c2c3a7001d3e0e40583529f0303a47024f7f8e6e147a7bec2ff064d3dee2778f5a9ef317fc2134f7788ae24327afcf5f06693dd60688af082030adc0804f738cea0ca27b8c2210c1234d27b7c3030c793db61c38ba89ed713241a94f6986ba0d3a62bc80b016202b41528c569b2708846c94e8187c63a027b3c4c106a53d967588a3c9ec708843048f6189f614727afc48d1eb53d760f88f5b844e075a6dac4f91a451cb61108609097304ec6da448389061cb425c4d9586ba1f92081c07d0205039e0738d949eb30f7c76d4f578e7a147a7aac087001d3d4e2338bac9ea3006c6cc4f4f840a07fc14942e5863618141724d5584423552066c0df010203327a6c46119913d1e1028f469acb08846b2410399ea040a69ac4fb1a693d2e05e80870c393bc61be8ef09df30f7c7488d6f9db61c12100c2011add151e27d87070e86376477c85469e93021c08c4ef98c3e3be27a3c26b03a53d161be814f1a1d3d0e65286d69e83020c0a580ac9e7f053c79ec3e902293cee73583729e730c041924717827611746b387171a753cde1be8f369e6b1b9436a4f3388d23cc618e81989e4b04dc09e8ada9d8f0da41b8853a969b04ac0a18b4c8a430dec29b85210a792b760a1813d15b93a961d98ec71bed3a261d283c4992b017464a83329d070064721ce8907352e3e22c8465171d38b62e483528fbf0d9c3ef4e2784c6098408b4c0b88c211ac6054e05840a012a6ffc3f31c11378610c8de1042922b6456853c9bf31a6c4884de586d20dc429e4dcd82f23c546cb4daf8b9603241494dad8dca1c126c2c38b1b0932ce05e80ee995b05147134c99844a37fa2c3c5871d0530ee7218cba93bf0e2464c497792ee06124e2c3e11c591c761ca871c85d30894174462f88ea18ba20ac01b082925be112896e807711dc01d425b865a38120e4c25b039117a600d8dac85eb0bd42f4498189a237e24bdc17b1b5d24761be8ea4908f1414423491586f20d0a483c50d0915240e2d98cb09017172c65947df86de14ea341c80b0fbe19444064681995a0e6a12ec903120e0dec7988019065a097412d8c71045e1a0c10f80590d321a6c3408707003e242c1f48e0f13be3ac448e468392f624541f4801f18760e0c34149038452241c798801904aa240c10f80590d361c1c4e2898f130127166388505108e0c141bd83e91e6a383c6f2490398e214141bd825512f6240c1f48f331c1e07fc6e649a784523c92483c9070032269c10f80590d361c1c4c789c49e6f0fa46c74cad995a0cd279ac7551e66020c13f8e1a8d07097412d86830d5201ba799c5050eaa211c04481d7057e3a32798c12b0e4e1a6450489d5120e2734797c3911cb13cae1f4814908510c7e18f824e9d370bfc1204d43866a32b47584c978a0a14ea58bc20900a5261627d854492e30ec4394cb1706651256394849492231c1c725490782860cb44b88e9b0e4e350c00f86990d3624744838c290e0e0e247258e911e5624a4488870b121525c64b88ea10d361c1c65a89bc92e30cb464b87271a860ec434c8c291e5626144b889951e5b038c6d94f2b84ba09646f54e9b84ba096c00c8e9b0e4d3246648855889bf121c26f8c1a884b11cc2124d438032097412b8ec10766350a718c0191c623b02794c4a90681350e09f8d430d39330e68a8cc30e4d3c9e1968c969c5f0e24196825d04b6007c00a839b00161c3a67cc14d19f137a61ab833e85d3096412b81430c120ba2049ce2f012504d609a8de89e4b082425181d68d7b3a446538efa823b3c5c35e811c9e470e441b94f21871a08bc67b4d81803e360278fc099001d103e20783729cb7141472d4f17870a3c5a621c01f1c911cae111872a8ac307e42b08c429cd30df41138ea4823b04747344f1d845a14f2635c5ab0bb11c2e1f78c6a880f101c1c28c3d0e15) (ReplayFast.packedGroup 6 0x1e543f583ff0fed41f600681ed02260db41f7855d1bdd353627d8cd089c30a94138857d0af6097c17e81b9036a06840d58aa31a9a083c11482110396239c7ce85ad0dc203c46be804f03de138426481ee89c3138433b8f231bdd1386270856c95470bf415282710afa15ec47385b704be40c4078486984422a8a421c60902820ecc434483b9076087c1128bb690772a4c1108ac6907320ec42183fd107141be04c8f1498f70a8412f85c71bde260c68041e583ca003a019c015071a00cc12d80570d3a1a4c34c8c2d002231ea76ac3dd08b23b52820d04120dd41ee6178e48a0f305b47385017844e405a83bc5f30c6d3c9e1bd83e30c22162421483b102363c9a76ac3b31da941d60f182409e0b089c60f850f1b6116e66d88e4f0b2e16e40ed4c25984a016a753c36b1d4d2cf67828b3d162141ce2fd8de08b2316442bf83c496a305b40b28b508ac300542b041238712048c65a50718722349a806c17d02fe3d3a36fc6f50dbd357e1bb8f1a8937126c19f411f823e357a7f7c0011b313e5676d900c9abf282434c8812984f0c041934901824a309c22248c5828e343a45fcfef1bb122f62828de09133097c1518292912b18146af4893912622f444a843b1189224e45f88930866226245fc435086e22fa47ecf9511fa2404471506f80520d5c6df804f18e6137c7e4506b98c241ac719506d98a641ae0aa8078a0d3392474b8f16880b0ec4202503d86ea40f2825c357005201427cac61f209538861bd8e209e73067479c4f4d831a3d325c7c467171d1d861c7876091d711cc475448b893a122a183c083060d09b6103826c9ca70fac729444382fe3e52066c0250199032606484428ba716f42e94cbd805632f22a8c67d0aa139ae1b88e6aa0cf17cc1b94eeb845e3402094c07f02523baa832c6d50499418e2da83c89b67068c6d948eb87c623aa830c22f1b3937461c68c2d0d8e0024724405380a637440e580aa9c1b0e247064dc986ae00a410484a900a237a41a083671b9130c60148c30a0bf0d6c67d41238e0e048c382448b898a122a82ec6111d8e388282dc37d20b305546874f5f83e21bd47af4e8f87363a3c71f4d69802235a282bc559192217d282ac11b08193b6627d8ed8a0a70adc4234e71871e39c2828c34b1bdb25ac6f6504f837e070c15580f08887110c6f6504d871236640008eb8a09723f482589018c962402825c64311c124063288900a0932e4c5d083b315c91656142859507b13b9e773806e98f731ec71f4c3b810630ea710c6111c4138d60a38e34a08f123448a4ccb8282332a822c3950ac6157431585729e470fbc791504382a238ca091c6bb185a048a820c391207f00a41a784df009d40f61df8424a07703b43ba4dab88ea36aa6a2cd4520691cb62338e910e0e3434652872c9ab7088c77d86a10d3e1cf461e8dcb06c6356a6d1c12d1b45261e008805c8b130dec4c34583878e020c07385890b0635f471483c68b1315ec2c445838b2a160c1e25039a0722fbc22c8bdc8fbb190c3ee503988b6117c5e9450197ee2f542328be689171404245503783f23b7a81ac3751d6540ce61b8e97073d40c60eb82a31e9e35f47aa502f82a201e2816c3ab018a022a73ac01f1ce940ae1b5836906060bf42fe40ff8d7603fa814c5e102a24092813c3790e6540962c1859504be098c1e280b0a0470e2467b501d87de0984131901c9a5b0e5469650219d623a5c6e0501f8292401a3e3c7c70f7e0b0c3ea49dda032277280ec17b02313e661178f98a0370a0c13b825f043a076c0e984a90419064e0c9822f1346098411a8cf313c1265e38387050d3630b44ef41959d7200047d74193932e406c4d19015043a0e240ca89df00e21a8434d8cc10e0e093c0c9839c832b1a9c3558c2d0d363304382805b049e06541ce501b9a22253a769c03f001d0ac600c82b100b2046c769501984c2211a764c2611d91405e032836b1a9d4056141828104c2084c10c850b04813446140828304c2405428582411a2140561308d4e9d0b3a146aa501380f2354a465c2d3058a232a808c3630815403e0088e42818f1c1c0638704a01b1c146ec4e5f84be397a805c37b1c1d40260148ccc8f831f2c3e082c30fad401e1f48e26a00b02b415280b0984b3094105500380123b6a800c48d07620d026d3c13b1b4d3ffe1128fd49ffb0d547fd4ff99ff22f525f2cbe108ba2f927fdc4a90eb13fe622e8bd284db09b425381d4994f00447d54911994e3ac21b2c36512213e1e1528f8699d7123467542e78c0a0b9a0c5c80703161e8a6d3c60908190c5e18b8da69fef052c6e14ff58d361c1c78b4ff388d60e727f8c47f11f53fbe39b820a927b24f449d82929fdb29746fb8aae9fd70e1c1c28ac895ab04ac0a18ad49fcf006434d86f500ae0cd4199811b1fcd302e2338c0a97bf11a45ef46b58b0a1ad2478c137027a27ea476c3b9010a02b2455c8f111da134c45542e7863a0b9a6e6c1531b991d9e1d98bea824705943b381229fd30ec46c44fe7891a0ec42904fe5801e07a41494f0d86f614dc7638f0d0851023e37a808f0665360e0968a089a3b360c6f04c7b853a007c67b806d03be31ea212c3e302a61092303c6071a393f8e1b8842a9aff12346bf4c7b816a0bdc63d4f0d82363c327f0c3590699037e06f8dc68b1316241e24fdf985a33da768c38f07c2)))) (q (q (ReplayFast.packedGroup 6 0x1fc00b80931b7103ce10b80390146029c21380690af60a940798c1d064242245f745a180523c7a2cfc37706850bb61528217102e15ec145825f0b5a1774667875501e505be17a82170072028c034857b060224f442581ef03721df419486410ce621140e8887905da22242cf888710a22074445816f039620c20b7c5e504b205ba1fec6490d1d0bd649e88608583214c44682cb108105662ce85a11119028e0d58158807300e41be880d035632c405185b70f5107b614f82c0807301a40538039120638cc30c866d10ca00e42d989031c66186c2c686190cda19a4337825f0af60a2c66786410dc201a4180884b03de0ff442885bf03da173c443859d05e9173e2178c190dd507b649e883303d90bd62e6875119460bd444545bf808601e21fec9030f2100e6034884b00720ca40d581b5014e1e2419481ab036a06e43ca8e130f1a0ff45f782b98c9e19144474039842e097c2bd828b199e1fe401c8dc482df077c2df829f0b9e1d443748ca30d1a0ae40b786248073085c41088170072003a413c1cb0425208612f857b0516333c720481990e6208421b88908f1f20a442f477f8f1e1e4c26a877e8ff3028c0ad42178af60c040f782a5042e0dc408a81ab014603ba3d4c7a91eb51fc622e845916ad1ea60e588a900c91df60dc8f728e971e343be84370f2d1a3e2e6874b05e913de40c885a886721c443784d51055085e49e81ef043501a62bd8301127a07bc08d87f1086606e4194866f023624f40f780a70f52085c1b584f700d1085e0f7893d042e13de05381ef127a10cc0dc83290cde1ea42bd868f054a074421981b9065219d433981cb09ee20d478f80ee8d1f0a9408d837d0d1e03bc03180391e3d1ea608d8a690ff2086a219c11b0af60c0449e81ef014e10cc3d48111104e21ac53448499e9a2dd2413c11b101b07bc49e8227110601a227bc8e909ee21223d4c8270867046c2bd8301127a07bc0da84330f521fc668981148f53046c7c3901710491e960a08a568f3f283c09589f48877050c0978a6a886707bc425893d0af60c040da83211126384c08d8111014e10cc3ce879f08761e9407c8c87072217b207cc11b0fa241fc07c8b3a8f4b100416687cf0c9e2fba3cfc7cb0f4a11441f68c870f3d1e961b7821a8f3b0d9c1b484508867046c088843314ea3b1430c85010f4910ce2198c190b02163430b879d0f4b1f2c3cfc2cd0fed1e7621d84370fa60b34406443b8f3a1e943d483ff0c922fba219c43b0fe21ea4219879e9127046c053886b9d4e086a3f8c435086e1fc22bdc93d109607bc05382a5064a3e740dc81b5034206ac2bd82710222405c10d88931d4e21aa49ec1ef014e0a9417f8325037206d40d081ab05fe3e742bd827102223df44259017112621ac2138ea71b1219b401e8240902f0a9404c88168a0340e428049078c922242455c87110e621d63218874914b00b41c98f6a9127172c7c886eb13b1220e1b58216910304dc0958b0e90db0a947c381b901dd21ae43581430256262a435c28f0516256c097893c90c307bc109485990b2217c32788608ff30dac7f147ed8f021e1416587948f6f1edc3e882c90f751ede17082cd0f6d10ee3fc87ed08761e8242ec5c50b8e19da424c849162a04bc5c04849827604845a4483790c22124165883683db133405388e91156121c259833d03da0d9c1b5884b0abe132a42ac4c909fe0e4c425855e905320a4269885c906b010441a484b8b8e0c0c7ce43398a4a0ce41c04835837203ca419c0451839209e15280ee904b20944138a53025e297a413c127191d209609e8ad49047208c413883505962092411c44f14ea224c17082c91149206641484d510bd205e138858101151ad609e8aec89c3038c1ae44d19106134441942e39096214c324885483db07b478f41ef854a0bf40f78324842320c4440888683df0bf40dc81b5034206ac0f7809909c2208c40b82110d6a1bac1718f9d1b8a257a171c0a70372068417181ab036a206447385f11b8a2aec435908720fd21ae4398f1f0c1207a46388ac690470bf47c88f151f391ad627081a103de02640da82a505fa208c7ce86b511ce34644a9482389c2029c0dc81a103de0b8c0d581b51032239c2f888230a1e07a478f48239b8a08a4557812f210229e240cc28f04de097c63485fb07e2208c78f859703a207b448344e1837206840f7809909c23c5440c482386e23c7c0f4821490330bf47ce8f9113b1138605381b9034207bc17181ab036a0bf4217881704221bac0a184e113a63e72270c6eb0256050c1378f1f03d2138440c889305c21fdc3d3843710192066137825f03a20a3c0f688190bf631a459d481991ce31a44838e0884230bf42e38c7d0e8a199463d8f9d041e084483e8f1e902f07bc17e85cb20de3e72375c6eb102e21ac21d8874902f10dc21a886c8dd7206440b8433104513862f88c710c350b8e67c84950be2239a0f7c1ab034206d40dc82a505fa0adc053831304ca09c47c386e10af615f42db8f9d11ce3714551821d039608a410784e106d2044c00681ef21060d0453182e3028604f457983891c8600441ab8a0085c70b8c375805a94c7298c8428abf0282422683f878d210f0ff43c45085a1022aa41c48a9107361c3466086ed049e0b8c0a0823509922b02841c1ab03723e1c1c04a6394be298c840c60920ff) (q (ReplayFast.packedGroup 6 0xa642f182f1200610e43448762853f07744df89dd0a2215b44d1829f058224ca165c23513ba098461686e5186e3e8c00e84b504360dbc1a742c1846a06546888904853f408472f838913763a0c688896283db0c6c1274159937e268c0ee819313ba14442b681ed203e05640a9815512f225a449c891112dd05660c981dd13ba14444d1856d03da097c131829f0b2634240ee8193042e097c13180ab0566033c24680b10762056448284bd12310566160815912890b0625e8ca713750a7e4ee825f12f213ec14f851b091a076214fc193203e25a44ee87350e7e30b4351896f1272319c6e0890883db07b44b9421784be098c61c41ed832607b414f89dd13ce18244b1814300b61a8439e82c10a3d07b64ee8193042e0a7c4ab81ed02363094160c48d05650a7e0a881ec842f277427d8d650e6a33440f689dd032605440a2893b1eb20cb472f894483db397c81241dd9a22402413081dd129624145a38ef483bb277410b81dd03da271c7cc8c49123d07b60ee821704c20a7c49780e5003e07b434c429f842e338c4914217a012267449f891703df0e2480741dd8ad21d7468881dc83db30b40f641dd93ba07744ce894b1392247c0088cef003e1a6461681ef0c0a31d20f7c261168e01ba0eec1dd129d07b65a384dc83bb0984679822f124633bc34c8c2d204506ae35080f30e7a0ec47bc851e82e70d543f3836b0a120cf419f83a51b0d05be17b80b50d19056600f841081f32d743f88b5a81e7006464d8336814f10d43f740a38cea15ca049c3891d1d00fe41c8093007e230a049c403080222da01fc3ff117500e60f78039007e078c413403f854a00e412f803f0dc20264143828f00d300ac007403f807e0a9401c8287064a06d419381ef00d219c404982cd0f99024e1528039050e01a41938671054a00e41438325036a2012034c2a500720a1c19281b503de01a404987d1054a00e41438325036a07bc3e7803f054a00e41438325036a07bc3d582a500720a1c19281b5037207bc3e581ef054a00e41438327064a06340da81a108061e6432081ed0eae1c8c2368437054a00e41438327064a06d40f787d30cca1f32049c03f059a0a9401c8287064a06d40dc87f7054a00e41438325034206d43d3803f00d209641528039050e0c940da82f30f6607bc1528039050e0c940da81a1035606e405384270126044407c4093854a00e41438325036a063419381dd04e216642db83ff0c821ff440484d51e2216f4079829f0ea205cc3464069854a00e41438325036a029c3f5803f054a00e4143832503de029c0da82cd0f9100fe1528039050e0c940d581b5014e1e241528039050e0c940d581b9012601a401f8327034206d40f780a30cca1e42079c5cd0ea611b2051c78d0f2617fc0ac82ec812701a401f803903de0a941438325036a068419381ab0372029c3ca865f0f1a0bd42f24069854a00e41438327064a06ac0da86710f2100fe2668f0b007e0a9401c8287064a06ac0da877e807f0a9401c85b720de09c201cc093099a3c2c10b8817001e01a410b88170072028c04982c1007e05bc1a484f6807f0a9405381ef00d2085c40b80390146024c01f82c101e624f42db81d104e220dc41a842706720b8a160c4cd1da6318a079c093042e00e4051806901e613dc3bf804507f905be0b784d110f505be0b7882d099e20ba0b7c4d309aa21da079c2170072028c01f80a702de1df42138093102e01a42bd8301109607bc0e880f3064210cc1a382c11046134c4278885059620f2219c2a50b6e3c7c13843fd836a01ea190c349001d03ce15285b704e207440b7877d007e024c26682170072028c03480a7067a1e3c642873109320ca4071885901e505be04982170072028c034893d014e0a940b785b705c609c20b7c069042e00e4051809311d20844266857b060224f442580a7054a0d0c0b7827110da15fc2658393068a157c1b8845501de06e41908501086505be01f8093099a212c152816f106a3c7a0b7c67709c20ca201fc0930dc205bc2668c63007e3c7a0b7c0a7127a01a410b80390146024c2d986e102de0b8c47488330f210b8e266884b039e084424384cb10aa32141c9855f1e3e0dac1a4833c82df1b8404984cd042e00e405180690cda0ca40b785230ae505be05384cd054a038c10684f706ba167c2b94093842e00e405180690af60a2c152825f012616cc171816f07fa333c053807705e90ff615280930b660b8c0b782170072028c03480a7065206d417ac7890b3a1e4a171c6690bb905be04982e3042e00e405180690af60c04145884b03de097c0b783fd199e01dc17a43fd81260b8c0b782170072028c034857b0602212c0f78329036a0bd63c682ed8e9616843c242e3837219bc194416f80d2085c01c80a310e201a42bd8301042e00e4051884b03de024c429881f111e10dc2e781b5065219b44434093814e07bc425857b060201a410b803901460bd40e8816f05da024c426881b10fe218c43d886f086e05641fe409385da05bc10b8039014601a42bd8301109607bc053864f01260b8c2df82b910ea21c2327c59b0b46219a2f2c7850e96173e3c985a187fa1e5a049c16f01e6168404945bf8b7e2242049c2170072028c053816f084e0bd410e80690af60a94067826501de0c8404945bf903221cc1fe888c81272d1455c8b0517de) (ReplayFast.packedGroup 6 0x1cdc7b1482789223dfc1cd440f98e23d1c11e898301ae103a1a3cf6304420d1a411d073043110261ee8459081120861d68e8c8837141420d455b8b92156a07fc12701fd207e1f18dda903724741df81571cf6367a40cc1431ae1205e304851d0e763e4a2c0c58107e90d6e03c8c608223051408842b18c220dec786821d192a0ac41b8835a901b05c41c6812d1c8d202610f869487e70fcc739474d8b6a1d323fec3df19c11fc60ab83e90fe11fe623d87f28fe3020c08987bb860e030c0c4412596622bc45ea8125154d18ee323864b10110b7e74b907885b70b7c16d87ba8beb17d4833863a8d1b0a6c3468c8087430e8476d40e987c603a23f7c22f19da0e6a3f5c137044a016a28dc4fb068e146a3f2c01501251f4e5228a430ec228822bfc39b0afe1ca22aec1e30ab91d9e3b38b008fa32dec0688b008f9f051c68e47c984fe0a2c19347b3835201423d5c27d051a083214ac305108d07f614a81fc8f1b182454e4285850a1e323d4c37f1e391e9e00c833484e712a413941a1855606821ffc22907fd1e6605d88168f2f409c81443a587260e923c7c25f206113a600a84e88ba707dc2e9404180823ee2242c01709091e3613e8fc68f0b0dac735477f86f6417236fc3871fe51b4e80f8dcc8d7f00a47d4463982763cca2fbc17116210a8617e82a08b6f1afc36945b18b6204f40938a6c8b632b3c0958a588b5f384c0ec42ff85fe3f722d4c5f1190d164e13d8c5a8aa7154c63844c78d4e1b7c35444899a523ae222ac3b315fd0c36093801b0b250c262d784b284c703dc15b874501fa058c68241ad9e9a3fe20d1c0291fc103a61b483eb067e418c19e404d81c6013423981ad03461e143bf836b06d20d9c779902d01d21152026c39104c6038c070804d067e0cf43bf83bd074e0f8c477808b19ce12240a485b6809b0dac026817f0f3a03a6184830c809b0ddc674836904c6003407180e9185601343c681a9033e06d4226902d07560d3c1d284c31a66131c2b685f718f218e42d483411e0616c433f45a98b5216bc33f478d99d2098c00680e11e9e013a026cce904c603a43ce819f00991e16131800d01c603840748473036e013c611877f06ce3b823bfc33f067a16d4711430d861a086a2f7c3e9201511b61f183bd076e19ca069c46d0bde034a3bec2bf108d02a621180a908511d8e0598f9701551d6e1a683930e611d5e13180891d191d4e13d82711d3d05de0bb8f488ea30f7422d8c6e8d8f1b1c09b813b0266297a3a5cfb517751c8e1f68e8c8e073b246b646fb843e2eaa37cc0750fc9077611181dd046a000462345dfa0f632e22d4c5a91b0e177a375c3550fcd1ba66528d0d08ca180c7df8dca859b0b347b046c795ba29540a08a848c3717c430d46b1804a3d52346c0b505de1a3220fc27b0e6103c620f8c4e817f0abc05f8ed301e11a8e1f184288d1f25fc02d467580560d4a150c2a1064d07ae2ac81eb0abd19ce7318d4a809b00a4027804d1979126e1bb849a878313fc2b2855887730ee41e08d3e8ce30c6409b8c448cd311947c98dd28ccb3954725465b9b3e31b46c88cc48c9f006466a45e7871232aa2f2c8f711f2194446d45e38e562cfa2eec3751e360edc1de8de900520d5c1b683e7069640242c385968b9f312c63585d48b9b32a466a45bf985a13ec3638009186d16de6b68f3a8697172c2e4834a8b5b1c1c10e8fe68b4b34a482645a184fa09e40c44403844e100c7ad459f990e076a205c6f9187a1bec39e81410c12102c2cec3630a3116662d982708b2701fc1ef83b31bee1bcc37c8c290d6230f46d245498bda33fa21ec28704f208321e7c6211b0a15241b184b5087a0f3c7e4457f80023752203c45907ba101a2bdc62f18551426111820b0e6a1cfc61686a3186e000466a44f784463eba270c4591cfd135621f822f0c3e157a269c02906b20142268c389002e390a267c1511a1d13260099036897b0de482c4437802a3afc19a8433891a3d7476f441b9a3a14ea208cee908890f460f183d1041903fe222817107c201fc07f86a6881f02dc06644039bea076a200c4711e4d0ffe2828377108e12bc45643fd83f23bb21fcc01f0ac10f4613c8240874b00b4264834e87430fe476c435b891a37f21a4c01f13561a9461b4347846a1cd439f873d059a1b9436e870d0ec2093c3268dd8867302fc077433786b63fea181c41b081d0a9e32d8eb4834306846594269860617d206bc30b1bad032e2d682a6816f032c4eb4039817e00e2048c0b7074202441e88c7f01ad07f62d2826903f9026e1d2809a864341dc646853a85eb0ec482342f389f60e3c38142f1985e39d2171c62b19110b2e0d788e082b3056410e901484ab1d6c67741dd846a0e3c7734159937e05640f881dd13ba14442b684e709de0824141828104820b2c14f82e304aa0cfa171c99913760e1c11a801f1dcd0b2e1418281048224cc48b82350596419214fc0151dbd09561b58c5082b307744d18159137e2774288856f0c820a7c12a89dd03260e241cd82830502090413087070d363294743821b12c613e4633851d0c12279a12ac9dd04aa0b8c3728eb10e0e1c346528cc105db0b047b042e38e0a3ac2166c38709f61cd437285430e7e1b7461682350ec230dc038824f05320bc480184390d12179c3b142c1870e13ec2a18c2d046a1d8461b8071049e))) (q (ReplayFast.packedGroup 6 0xb843da41198f061e0416e8794821f01d401584af1b29032e21e82a90ab902ee32188fa807304640bb81791e9d00ae0f28029055e18ec0158529131600e405d815f001e042442340bb80520a8c138857d09fe382c6f08029054616646f280cb0726097c3c7855305ae0a841808114807300a415184ff0a5a072c0078e0f009600e43cc80bb021e1a0c61a828301dd0b5e2af82d68b3f00a41c9854d07520d4a294c1e5005218ec015898b0546166430b42a3840a0a9402541e5855e0794469852b072614a42f6859e83cb382c01587cb02be211c084898b0546079410647cb8c2e0abc705854b18ba00ac31d82d70aa6157a16bc8b105ae1e1c3ca81cb05a61e0a16bc8b10f0e1e5416b87808ca3201440186510fb10b163e587d7058a1fda363c11505420762157c02b072613fc2b3803d0fba1b1c0148e0b055e07fc0248d3101823c4c3ed9009199d1f6e36387dd0056382c1578049005234c478987db0ace36ac465c80b001d1f7631d802b11961b1c01487dd00951b1e31d85670d8d234e31d86c7929636520b0c6c702c21e42465c5670c2d0ace15982c791aa233c16388e091570c2c62a488d874a2aea31dce0b0c7600ac03a87dd840a1f6e2cc898a8d0713fc296800f0216363a337d02d001d18ee30b839300ea382c314c0470c1b18347704617845214da306c54f18e1157e341863b0fba1f6a187c1bf184e071a161c43b17410ae645582b9120e2232141c479038502660418f151b2d00ae015815901320e4c014840f04bf172c7164117810637fc08b4099931609ac705820d03c631c2034c31b11b500ae015839309fe00f44c5825f081d00ae034839309fe122c04c802b131609bc04e8999061600f415d8fb2805702641c984ff007a262c135802b1c52266204cc28301310ace46588d30586235a13bc67f0c52183204cc277041a0aca034c39309fe00f44c5825f081e01a427f83930616262c135826f04be00f4245855f00ea185c04280990b2e06f4187902b0a69185e245898b04be0e4c27f803d00d20c2c13788cd09fe2662187c1bf037a19bc30b830e8abf01a427f83930616262c137803d091601ec2af808314d21e422afc25f119a2662034c98b04be0e4c27f803d12c6103c4c5826b04be0e4c27f803d00d20204149835d074901a64c5825f04d60e4c27f803d00d115763d5855d04190c3e7be855e86170c3c185855e931708a40ed4963872613fc01e848b12c51576611855c9167262c4598ac29317050c0958b4e91bb2374554814114b523760a1813d15e52346599898b155123366ff81128c9723ec47b864b11b522ce0978a7c91632c24533814115850b3e45888b311a20b3c46e48b385ba0b5c46648b19162230c16988b2957736bc0158d309063302c41846a5803e0e344d586a500dd2a8e00f906894f708ac53145818ace160253ccbab08ca2e82032c37f197e40bc0324849999211644244a6398a6114c0a3807894bf052c65f4a2182823a92507c64108f128066ff8e0e93cf28245f149d7898a15624b1c37712c614d24e9cd6d201527262338a828c0f050430344d5871230b437184d510f9271e0978a0884970c4c12544e989d2368a361c17108b23a5208fcbd5023e2cc2360c6c30d821aec6168ed693771d745d249b987c205c408146858712117c50486848b07038c7968145195a05e42c1406786fe08ac431814700cd26762318f30933308a468e8536931704bc537497f8c5219da2fbc16d0bed25ce09e812b15a1258e4b1834292d3050c756417f82fe170a4b1c5ed1b75252e1bb84ff095e37cc42382290a7214f42f885671bbd15562aa882306e511a62348b6887eb021404183f48c2f17ac32e8616928b197475a45818bda160430b4941876629721d0c3a11bb124fe0a18a008f3f2834096879e927b04ac347493b93723eec5934939802e21e2499c13d15d524be1128fb0923f21e448cc01715d5245e3028d509213088c3474503843a12342814905843e04dc3474903845e087468048ef843e3a0a429c16310a523a61f4814d0f7633e2456c7051d5d22a62468f8e881f08a420745f587be3e2a2dbc2290a0731c4423830520ea075a1f6c50307d908ee64885f50ab105d611d85b702e9224e23285e68f7f0b4c3df444f82c6113a448cbed08b22fd2447c2d9049d221e304901119a1221600888789107050c303487f8a1634b243dc23d199d21e61118e4281fb0adc07e4877844e08240eb8d09094e09c43a982790482143c6ac821290eb31c44238109057621ce0078027048121be437901290e30f7422c8d471c9521be0a38e6090db07e46c942e3906a0b8a435c3951a16142c411486780e6354a431c37f10c50ee623983b890c708ac20d485982a22162430d04306b5217e7548d9690b718247df8d6487db0fb41b9405380a6018242cc0731b8903f635d80fc882701e4209483d8b3a0bd46d3459d8c12167441e485586ea349a429ca6b19f2295a428ca7b19f22992427c3e91a150ee61ca83e319ce0df4759815707723a9a426c0c31281212e1be907090830c6418e8baa897318242338e910e0e343465284b8907b182467e43cb872a0f2c673483987623d0241bc2f7047520d61ca8e62906711944534633872a342a2fec6330bf920c65c78b86905f08d475c482d8c0a117c7c9851e90573d1c4c148298736) (q (ReplayFast.packedGroup 6 0x2ecc5b0816d073a1c3c3628638818f0b4c14080c705c218841bd838508be1904015839d0e0e1a6c34a821d06423fc2170c281018e188402a845f0c8200ac5aa807704ee062e0b6818a818f117c01580c700320e1422f802b16fa04dc45340c7870a2d9c1ce816d026e031a16ac35918610b4e140864108fa117c02a827685730dec1e042a185c20b5432a428384f223ec1898c8d0a7e179213ec21f04f90a06320851113ba00e213ecd610d2909e647d8f6f11b508461788cee83cb00ac5ed41cf823610220dec64b037a194c32688fe837b192c471864911bd00e60158039108e08a463885f1060a0904146828f04f606f472d83ad0eae3f920dec8470be2322c13e4161802200645124119936a0d7c419403983ca00e205fc7b10fb2091c3de403980720dec02440bb86f60dc41f383e51d1a14d2024c505045214ea023cc7100830a5483a403980720dfc1168c96807308a40208dfb005200ac0b082ad0fbe14dc763825f093a12b4023903f1f0211e40de84df039e0124140832706a60bf44058e890072355a023c02904be3dbc0d281bb035e164c3988ee106a6011c40588cd017622cc1088bfc808308a402040bb8572234453a845f017501060b08c5d005605847b7859300ea3a6c05f8bab00820a0c150811882c308a40b042058c7a18dc13c857d0bb506ce3ec82d30f85058629b84ad02c2073c10241618bb2140423c85e502c101060d781b300810926124884686db0db482b440f8442245a1f5c50513310f5602a879e879f04f449f43c18452106a1d6c37b08350b9671d886a84c30884172420784c2081a087cc4b021d030e32080c287570dc4839432b88ca11a2192c42f03590c462e5874c861f0dc4411428587220a12185c3eb1c0d0c061c583ce85ff0e1c2a342dd90ba34e216bc59b0ba50b3e1ba846c857b087c33842af80564112153c3871df10a5e0158e1885170cec82042818b260ca4154898d00920c3a13fc27f051e083213ec8470b52262a13bc0770fe505860b08baa822b04541b9427186521b1c76582fd1a35092615081d2840f17ec1d68596840b11e428082ce84031fa43df87d4807b11f407c87e0805700ac1029019072613041e0856509fe324401e84a3040e0a1431582010b5e13ca103c565072613fc2608c91078200f42518d7b09163ad44a282a70cbe155c13b820704020f5433a4205805615940f2c229173907560d781bb085106f67c08da11c3506e634a805b02562cba085ca71024e2972015c1b9045200ac2f784ff02160dec24583930a7214f40ac861282170a2c08541b9845212b4015848b03720a2c14089d2837312b401585ef0916042c381900b0055042e2c28d59108d03e608580c301f22f7c5b641878bee2d940b28b2a82f30e4c014825f074a30ac02840bb91ee02ec47c416191b6230412488ae822b0fac391410f9906152c0ea410b90622f945b940f988c6116c5b540c388d62e3c22f8b7e817f1ec43dc82430f7902de07c84611ea5010602087f28123200c40386431009013e47d88f90c8e236a020c8070c8a2012015c48b072600ac1bf8c611c6608b4707804100524024039825f009e39141f5883502b63a342cb826f03b5013e0158c61008201cc719837f1c1e013c0ad810b0ea9013e6308073201200a41bf8e0f045a38cc1c984ff14be41cc0c2804f01223adc24c859f193e02dc0238177001d02de1c9802904be3b841d28ce50a9e0c4472682da81230e4c2f6827c809f08b41bf84ff0f52160429c404189fe00ac116837f1c1e38cc020814720e6353a020c35b005700ac256810f03ca04540618041095a00a40278f8104e2122c292817902be149c2b3839303a60244024860c81230c3c4358478809f122c256852502f2057c29185270ace0e4c194804f1f9a074c0248ee10a9a0b5a027c0290096073c08c4041872600ac256810f022a030c0f2802904be13fc05f818705fe0abc7c08327012203840dc8041039a3b247a74041895a030c014804f072600a412f8041057a3a7a048c0290726097c2568187095e012c0e68ec91e9e1ac40af8825078e00bc05b87830f261dcc3c4878b052e024205fc02b021e04540f280bf02c1030e195802909d6012a05fc0c301c200a40de80491a6202fc1d582dd011506f625680291f0209c410240c380523e041c9825f095a122c27f804b03fe073476480c302be05e43588dff001e14bc1498757021217f2061c1bd0616030c7a74161822a07940b042bd8a6614c44bf827d872600a412f9009001e2084707411583ca043c0158115005212b4138827d03a213fc00782bd05bb0e4c014825f0efa1d5a15ec08b0b1a378208ac10f0056045415e83930c510af629381d2822b043c08a8043040b08a40e94115821e01dc0f28029005612b4245811502be066c0d8817920120da429981d3008e003c69882db0b86202a08ac3930052097c27f82291d92074c1028047001e3b8469882db075622ac405902d1d1a0fbc15e811485b70e4c014825f00a234c405b8f4e855f0c9468f8e0483cb043c1c9802904be33342074179872600a412f90091401043e087856703ca1f240bc42838f6e1fb20f2c02b021e148c2b3807502f217142e3855f175624dc4e589eb19c6259a0bcc02b021e14942938159095a122c27f8a011046383a0bbc09d03a5046608c82db0f8a) (ReplayFast.packedGroup 6 0x6bc44d843d0c7d0c961908a31154e0e2c5eb80b183f2039434e8693002226aa055c80b015602c20d9c143036507be0a181ee864303d41c5808a83df30fc40c40f596d207bc07a8321064a178407684990ef50c9607a80788643026407a807909ad03d60f7837907160264804802906ae37a478d8587064a0c844c98755044e343c04f83a701ea16e2192c3791bd20d5c0148e5d044213fc0e6800f2096202c19c8fc91a62107a190c47b064a0c82298c3791bd2314c0e68da88a5f17dc3d144d788f6135a27fcef109eb17dc0c2889688db08844604343830a227a0f7c38b013213fc553807b068607bc1df846c8687088c03d87b903de0dd42ea8343091a1ec427a8b6f03f2285227acbd703f205b428487a3109a28ca0f7c1ef09e913fe27f835706ea1d6478d807708120a2a1a1c1cd068513fe04c847b00ee135e0f787f2871739dc1c54117857e045a1c5cdc901320d54254834106e23ff426b89f1155a2aa41c584fb07ba01d43b48e791b8113d603d87f889af135c51844f38d3230b4350874719820dba26bc0e50d3230b4350874719820d541b787e70b9616540b98f211b3502ae63980aa89333dd4518446d81da1dec7eb8a3088c703e43f9438382da1c5a1b7c9bd138207845ed41ef864a2da204ccba303de2f541b780990706304c5e684ff14910e0e04c836f03de2f5423184f309ea124423681f90ac20a8426b801d070612d47c1800e88db413411782351a4a292a231c46d01332fcc1b7846303de02645f8822106f2089c6878c5314c605540d881af061e230451b81f9114610f4280889b0c7d06ce7c79001110d026624c836f17aa118c0f780750366257c4ae89f703f23bd481b87b1045e08d4009843d0f562b2453083930a1633cc04c85ba8367088c3dc852f0a6207e40088d630f6221e418981cb03661c7a298ca4d125a24ac23b8faf0cb6005c501452f8446338c52081430a5b0e24347452999a2050c1b0868e89ef004427b45279a7a36da1b7c46306de2fcc291c07308d3088411387b886df0dbc5ea8469158e2f3400c883b1f5d11a61b78bd503de00a45f88469153e0e248268f51045e08d45308ac91c520e4c28bc50b18410dbe23181ef01170d5c01487552012202c6988fc9069a17241b3836f067e0cf424384b109be313439883a70b2e412c10d828d057e038c045446388c62fca27fc015206d13d65158ef5045e08d46928bce89e72f2c21b8a468917413411782351a4a2e32231c46309162f5424c822113aa2f0c248904d0a3608bc6928bf489d706145a8889689172f5423181ef09322ddc24584eb109228dc0fc886d0db21a4c01a80cf01a2206c57e44eb873e1c34660886d146d10361d8833b081a145c47a44a3805219ba245c3791bd23c6c1ab802903262764245449983de2fc2245c75510160e9c1a88d31189a3c12231cbf308c611b60f78ab117e211a63958bc288c72f540f7846315622fc46718a3688c72f54214c42905f70d5c03b82d306ea0bec3ac442980ee0b4c204c02906ae36fc72e8b191a610bc6639834083df2e8c0f782f117aa0eb4204441da0c23ae2204c409146e106e00f8488881328dc8108bf48783000441743ad80e60b521b8c35509820e4c6f686ea83df2fcc5ea83711562088c0f78a36849b093479a8fa286e32fcc1b88bd4864f07740f8832686e31d741ac820917ea2ac4193c2350446142424684f5096a3e8c3a187490d361ab44ef42f197462fcc5bb8bd5064e0bc41b880791cde061459e87a286e308843ae835917ea08d41048d550dae1b5465286e5041635fc7d1432797e62f5419382f086bf08d47d1432788f62124190c221044e230218ec079060311ec42487f285e32e8c1788bf285fb340c3ae82fb85163c6a178cbd505e201dc16a8ab104463ec45b28d6914550bce00c887885e33ff45ea82d388f6212413b41e1844613ec11a838f0a12077461b87611ce20a642a281e11302008417d8274858f03443bd42b987260ab601d8d0a840b1ab417941e58032088c7ab8cd483170ddc6f4828b1abd013e32088f90316013c32182ad11ed062e32088fb1ede32340c5404f8c82013c0c5c2050bc901a6320828100d209e415c818b03ca218a0c5c18b16d90ae613c82c703ca0ae20c5c0f9031509e6140864104f20ca442080770fb10ae615c82c78502190423e827908d60b82150c0150d0109e6140806916ed0796115814f197d01a603482810542079432088410c42118c015847f04f10a86140806916d10a0e23f82e083a319040c5c47d05c1031e38687050e8e1b8c18040698502062c063837f08be190403483290636236c282822b1c66107429d40698c8211f419480688317031c140802b0316117c320847f0c820b820c5c38508be190403b818b073a1c1c34d88091516188411a88071e1e1ef20c5ca8116ce087c11a89971bb1031e14080c705a6062c141837b0c8200ac1788621065221044718def20ee3234190853503a20b1a141c02b16c208ac310837b0c820c8415088c8831719040158a990c420a0c53f807703150a8622f8385073a188438687050dfe1b8c1508ed11116053c58842c7863a0b1a141c45f0c820a0a178cb61070a08ac0b68cbf1de2046c591899d07c21b02169c2810c8200ac23e82d285c30ca442088da85a7117c32082d30c420a0a169c38508be))))) (q (q (q (ReplayFast.packedGroup 6 0x28d414dc01508660a8205cc309022e0264196805f017201e40d3c365044e37143dc811b0a2a21c205cc11701320c2402f80b91c961c141ee832d185a0e147e785bf09f2348c11784dd003a007c0078a3d101603561c98f668173063404c8e4b0e0e1bd46528d0d07ba116419680031b2a0d746fb88e506ca3e540dd81b7034e13f446c8811113a0a6c05a82ef01aa1acc65187130c46324c05c885a8613045c04c805f06120db4104875d074e1afc68443a79c961c143838d0d070a1cb41ee85bf19962b7a1b6c38506d90e0e117866486db088430484b9104e2de219fcfef20d10c26196807306ca13e411086090611045e0018bbb022e2f4a102cccb0e3237da08bc09907ba045c02f8a31040a0cfc1178d2517b5081619682051b810cfe00f8015071a01bc3528f5f0d4d045e001811717750c261138dc50f9e231a08bcbd300be000c04c811707ba0cb41c683831ee22dc43ae8b6f09223e3c39a8739138e1bdc3aa8b110bd2020c56d411780e60eb43048bd709221fec4028d2f061103d622c83dd03dd017e1b68aaf067e0db407a805f0132392c38283dd070a146c7258707194a1d7408b8ab286db03d419f805f01320e14111872b00321a542e686a10d3211646608747185a0db45f689cd13a207821b6c75d17d103d619f805f0132000c07a8a9d1c961c141ee845900520e142df8aa50726142c26a817114da38a452c878d074d03d602f8099000603d219fc05f00060e0404c833f00ea101c1b689f507f2408400f8abd083a2b021b6c32d06ca13e422c8d950a721fcc1c984c11b1e15641b6865d081718244024407870a0bca19fc05f0006026403a876901ea2a744f7845907ba392c1b2801f1f2a1c1427c8aa5185a13741178d9b1b2903d65e084d71c95017e02f800301ea1d745dd8aa7044613cc34a42fb88da16fa07ac05f000602645dd80f515562aa4248875505f6020c19f87351f1d0cfe53788d114110bee5548a5b0766058620585e881eb00a45e982230d2a1a6407a8d8302c238a459a416184461a54350873d022d03d61ee82230d2a1a7c61e86a10e7a1a641968fcf01ea2bdc08bc4911f1d03d609f8e310766144a02fc05f00060264553816119aa1a8434c8cc10e8e30b4518836f071a418467b405f80060d7437c400385f6000c82f837906ae0cfc78d85b50a6200a429d8e5d0b0e39840a7805f09461d4c7e48d310995027e014809f001d000e08b8ffd05f6045c00180f50132101c2ab8079073e1784384869314762fe43e88d6a880f0554229821d06f228ec5fc8c0107fa0ae45ff4117813203d400189dd05f613241aa890f06e22fac1d88c1f092e12942038e4b02361c146168547077615144988a511b0e08d433281171421151e5f58355121e0ec42038e4b0e0a30b42a28141140915166e08544899303d418e80f500060bec2648bf88a7b114c73d891489930de42678a3b09922c0217dc53d0a8e0cdc29e85470006277407a808b05f6157e1ba8f1b076e0d5c19f85b50bba0e4c1a58e728abb1c146168b7b188628ea2abc46116f5151e0018ab501ea000c04c8385147600447d3453d8a7a37242a3455388b211845c1454781ea0b4c045853c8a8b0dc45ff453d81ea000c29e8099070a0e74383869b0a8a2afc521821f19dd15167778ab48a7b03d4001809908b22faa214c16d1a1e046c69d40038852000c29e833706f23c6c72e8de90b6a0d5c0148755044e202c3a9875b1f9114f600184290a770de478d838b1bd216d43aa8d0f013e0f2219dc15508a6087419d839b0e6e24546bc842688db1d8421c8e708853000c809800306f24164001837904e603d404c8429044e107c23642f59f1e0bd442d442988b212f45f4822107fa3bd46948890839709ec12040038006072c21480f48397072c00142f1a07e0bc2160c94d156e0b04166451b8b7e2ada163c51b156d072e6e4808a800703d404c81cb000627cc1c28167073a1c346608a8300f60c04163835510da2aca163ccbb01da0b1c52e416788c22a0a001c0f5039601ec18080990a76088c1c28327073a1c1c34d805b02361aec2e68017000614f40b38a0d11e214fe61d8cf88a7b36441ba8193122627ec6cf83bf091a127c62b88bf1ada38447398a1c864f118450b41cb83962ae407a81cb013214ec51f41cb839603d419380988a770e14442432789523ff4139835506ce0da41a0807506e21da41938539955e2adc27d8364864f0d2c1c28223064e12f41ce870720a21a6c261805b02360f541e78e270a6b0c1c42f44bd88b228d2193c385002217341938890839703d404c81cb097a27cc25e8477070a0e6c384869312a6253c559865b03f2297400989aa897b0e1444284771246249432d893913fd072e07a8099097a115c29a8aaf08ae14d44f984570a6a0e1422b839d0e1a330403a8ab303f208843dc82530f62072c30487c305a221c229ac385073a1c1c34d822319de28d41c28533873a135e383869b1ddd12f607a809909ae12f455744d7870a0e6c383869b044633bc51a84bd88b201d43f943a7828221c21c5c0291f090c961b38f1a81eb03d45ec432186f2089c6858a63061d03d607a8325097a0c8451880f5064a0884190838b074e2f8430c8609044e231a1d3c3a7083f0de41138d0f0362314a1d3cbd704420de40fc82271a1e314c53188a3061e) (q (ReplayFast.packedGroup 6 0x2e8423b838517520b7c1698d9f067632ea16fc15508a608741bc890d07d23cac1db8ea90bfe0f647b087350e7a30b43868e751bb210d4218876f1db50ae61bc82b917410b4e57280ff16350a8e04c8003004a061c0e78b991c961c146168379088a231458d41cf90ce287a0c3c099000600940c38b991726287c1c2829a830f026400180251732319c5d080730c12392c3838d0d039e3712029c07302a2038c02941279f422e9207ac46116b1010e6df802906ae1d7417e836705e20d32012c0031756026407a80251732010c0c3812683572d6450f80d115c9061e4d1818706ea3c6c2af8de900ee0a2a0c3ca8d16aa3fd43f5404380862e64093ca8f044a0e148078a1e808700944d18b93151e0dd42ee835700523c6c6f483b70116010c1ba847702923cac754860b07b2361c08ec5c906a100965478025173103de1c2833e81eb000c07b80f48037006c093807f12ea1ae465040f7925e2a3a021c043163503d60018b98814f06ac34a40259742089407a400993762ea2001c003004a2f1408e80a70006009400480f700f23d140c3411d8012416c07bc09900060094053811d01ee002403d8869030e23a41518a81154627ba151c98905450a463b88f9481ef029c012800300120264148807502921e4407b8933153508ee6608747185a078207bc3e902923aa480f80f7010638a4016893a814f0024053823a85a3088c74342c19e9e05e2155c88100b5039e0738fb685473a1c3f58ad88477000c012811d013208ec148ca9b00862c9a11dc869153600a471481a789a22baa0d0c46116c5067e73884390b7d061e0c281870f45047600180251775010e366869912dd0096021819f004a002404c81a700f206847a285e10bee04742ab8e94823b286c508811d1409069e004905b034302640128043156a087c7d6419f813200240128043033e06842ab837d070a0e7438786c508522dea0d0c38516f6241455a419f870a319c08bc8ef15690416230811680870024021837d020a059e82d8412823f0e4c260850b0475042e10483a6814f029c04c4105813200240538042820717dc03640a78442089c63384fe808702640128043014e101c0018077070a059c6ca839d0e0a30b4541816d022e310c038906113f1029e1108025008601dc04c84070eaa0e140b3839d0e1a1d1c660870515060b040b689770f45010e012804300ea000c04c8d9504423eb44f99021003e107455b4043804a02640048043014e101c55c40a788ee101c0818221014d040e04480bf06b230c40d4819f14e205c4085881c81130e14196839b0e0e1c1435d8c2d01123d446cc8a530002380a053c385065a038c0a980bf07361c1c38286bb0dea022424888271f1a0cc2044cc2d14ee0f840b88e2b0eaa3b6c11781031595010e0128099001208840218ab90442052439580190bce2ff44f184570da6069a021c477029204140718f8700861e443f987c3014e068416887d8808700a4071814908ee3e1c80f819f008a010c0da8d751d96076433e80891142161c6c540a79aea1e8c40580a6820b0e141798477070a04140b180bf02920e142bf83b1084e17fc084c8271565041623b81491aea07044058313017e1fbc0a4847703820c4c67c83e91d52407c1cd870d1982093c11a80ef0ab6229466740ef95963d4453240bd8d1201ba012cbd901320424012807905a602640048109004a01e407785a100f22da45898319020a126405e8776820b0fa40a687ba81df2da40b68cf9093240ea06fc3190f35009604c8009021200941be822105be343a05fc20909a5021e57b875d15f1009608f8077004a01dc5b4816d0eaa04143d1402585a6017c80383e90412021c2d080bf1966377400680251cc902fe2d0830703120a4406f408784120fa4634861d1e7a00340438ddd01de0a8c15581d3041e02fa08fcaa7023e2da216fc14f0bee061439284fe85a70614297410997ba002482d80990012042403a8aa7071a11dc111801900b21a6434d8c2d146211146c08149166104260848009026a088c00c80590d421a646608747185a1d741b741a78412134c7c3875503b2202c24681a31fd203ca0a0c3b11f1104d66338aa682130024633805f954e1cac5eb4009800600245e2800917d6002404c805f021204d42ae8e4a826b042404c805f001211ec22c838505a62dec0b688e50602048c09a857f008a2d0441c8b00822f0b7c6ec41098132017c00480030212116472587070dea28ec00a86c31d2a35740188b4102c61d9c0678cac8213026402f8009000611641c283dd0736288438289c701732c042c18b4080bf2f64004c00301722f0405c81170006017c04c8009021201e40d341098eaa00a41138e4b0e0a0f7422c838505de142c1c98d4f09aa05b42fb8e2902122b641108141107d002604c81170172000c02f83091c961c141138c2d08b20c7400487690ee21dac0dd876d048a137218ec2271c961c1461683dd1f9e13e410a8d4f045e199426e801d003e003c50581090106088441f814113f90c2603981a78ed2069a177c5bf0e5a2d9a05cc1170132017c05c82ef063a0db418443a79eb634247148fcc86db08247ad8d09094e134c35f8e5686130e141848d99209a0004117823520d234945c24309870a2e0478b816d0e0a30b483c80711a523032177c0b9022e026402f8523070a) (ReplayFast.packedGroup 6 0x273c0ee817f17d9034e05c803901a6277481e84750e16038c014839106ae336c825834d04be079c1eb817f199e137c6f483690c5e080c60d8d2f012d034e01080b90072034c110860900520e4412f894f129a05fc1668ab681a7078c01040b9841e02e401c8475085e038c046818d005e1dec06987f2841f00840df80e30042088430481e315360e2405f810883c7088429441d584463ec205cc021017206fa0bcc22f10f902f610f8fb0817302e401c802102f22a6c07180bf0722088423a870b03aa02f41c4839b0e0e1c343828ca519821d1c0f181eb87361c1c37a8491104e0cc42ff81ea83c725841768aca83ab2af4826822f046a145c560417982f226244b7417d8e562fa20bcc70b14e21c2c07180bf0bc62c9a05ec153042e038c47680bf00520e4412f84750e1618ac22186ef103e0694806809702f2183c1a28d2a81730fdc1c0802101c600e405c83df017e02f40be81bf837e087c55a41bf978a061e7d88ab482fb0884304817d030e2a944a182cc830f334427d8bc682fb1824110832d02fa0e244138d35159505f600c872b19322fea05cc3f70e16038c04680bf017a0e2405c82210c1205f45368d4d165905f64138b3e817b0fdc3aa808108ea1c2c1ca83cb030e145c171821710f500865cc802100e6019c05e40d98cde0d3205ecbdd0042219c01c802118ce2f4c029806105b2319c1e380bd177e088411388b8817b02f4578406180e6051c71a817b1a6601841b5820f1a4502f61868b3080a711d4039873301c61c2c0a8879700a60d9c1b4836b19d2071c0df862f064605f41498dc71afa078c0f383530892086c71288e70cee15f427840219732008455340978cf619fc3a28f0b0565008605e80390042046c04b83e31c42075204bc021053200e2010c0bd00723cbc0104095850e1cc2010cbdd017a0b3c02480bd059e00ac5ed83c7043e016c34c869d185a1abc61b8001000e00845e9803908ea10bc0c6802f05b22bc404b809504ce036411488b685b32bc41d98bba859f00e405e802b01c60b3c1bb839119b6412c26f8de8859f2eec5e9821f059e006402e802b17b61a646148c2d186e0b4e00390531bd50b3e3858b30817b02f45cc417f88ea0d5c12583a501c630ac074817e817b02f455342c586ea0b0e167833c8533234438588dc849f00a41ab8cdb0eb23c0481f84df0f662112125c75d0c5600a423a8357209634c41d285a707ae333a05ec0bd17b90756095813d16721c2c57d40bd97b200e405e822303aa04ac09e824b09f608d41c781cf00de000466a8cd30d420b6477b424b966e1c2c57c41eb876212520eac22309e6016a05ecbd90072088c4bd81eb017a1a8402d896f12e6234472e8b24817b02f401c81eb044625ec315847507960e54660824b005233340ea424b807218ac23a83cb072a2ef44d886ef103e110c12541eb8eba00e4315839508ea07aa125c17d1e9e05e41a2850b0ab107ae11186950d42330439e832f17ae07ac62085ff09f2345a0f5cbd7177612440f240bd817a2f620eac75d0a16145c0f5822f047e30ac82581f10496169a05ec21f07ee00e44bd88d100b61a8437682e90d3e30f434c8c2d19820e54217818d0a2e08bc10f89c1166217d42378cd1049e0a643908361062a02f20e7c235043e1a9c3558ca51982223c76c41998dde3acc0ce84211b55061e0d782e28073009401c807300cd00e60128dfb007106162ee8377094211dc3088e2103aa06a42a8904a80930ddc78d8de909560e2c1e4403980722a3c01c8049153502ee3088f2a809300e4024802500563fac28889dd030a061c1bd84770c2221740cc8ac9105e000439480bb0ebd0666308837b08ee3cac55b8a71046a3954758418780722ac40128039009200ac7f58aaf156e08d44178665000229c43948583128101265538039830e00940cc803906f601245e44039804a00e45fb8389039d00e6012838500710ac608d8d76807314444ee8039039f11dc158419983322e8c0cc8187172600641c28ba108b2096c4538ae50b060b0a0ccc187004a00ac0cc8bc3039e2f9c12d8afc839f00645fa8d430b06041a0ccc187004a06640e782b9870a2bac2708bc0839f00ac5e08bc7046a19942c18b268333061c012802b03320e140e782a38032350c2818e82839f2c0c76a8bec8333160c00c810b020e350a0c3c02517ba2e640c3837b00931844024418797aa00ac5ed8bd3046a061c5dd825b15e1061e2c188d1043e1d045984129846a04a20c2c965007105a60a186b48243050c0958b28821700645a689a4820f12341f5409995462e7a012c02500062e9a012c0250216061c0018099020e2e645ac816d024201e473785e1030a03b40d58774824305b407a83791e3639840a784190685041e0c3847b0132000c012810b02422d6405b816d02d201e46e187a1030a168479c8ff7020e1f042cc82c482d3009429d810a8243061c0018099133e266c5ab81691735042e0018b930132000c012818717322d6407a816d02163a5450f410b865a03d407b810b02421d7458d8ba907c23e52090cb1f1e2e1c140908a0882172e94014810b017d05a61c6845d07ba359c0b4871509f637420b4c16d07ba359c09d87150e3630b43718dd10d8a39240b48071087e13f40cc80231d760be418b4187804a000c5d580991732061c15181cf0572))) (q (ReplayFast.packedGroup 6 0x2f7201bcaa7043e011c3a58037004215b4079848d0b6d011e01b80210ada00642c188d1043e017434e86f7008e019c3d3405f89222f5a01bc02b00be2f62010c03700420a041c88e5901dd042618d827c81df008401b802b01dd041e4a6868c81df190463888470452269c0208e6703a6043c12485a911f9021e1c382a280cf1234705403780ce2e9c03389dd006e0d5c04383750bba1d6478d85b5076e3ff4014808b0722097c3394087806e219c0338ab50042019c0438beb018e0e2429940c788ca2faa05cc46508be301a043cbd900cf00843028037010e0dd403385dd1bd23c6c44d828a80cf008401b80870c820cdc2e78d9106ea0d5c2ee8e5d1bd23c6c24f83b700ce185420b85850b1e17c42f581bd0b2606947398ecb0996128c7e440878042225401086410c3200dc033c35711e5015e40b873b06c6351c1cb4037804200dc633864100e6186444a8804806f015c5d380571726015c5478037004208947ed801900b21a8439e8fff0011015e02b8bc500ae06e401b4061846a031a02bc057153600dc02b8869071200a4721868f002e04ac5758e29164d015e01b8057044200847d8831b0c0a01841048359017e30c43ae80e3035206dc0da8f8703b2233c2468257058d018601086410c32238440281b5017d015e01b802104423ec41c486050211014e1c48108809304fc3018db9090a1a7c1b18fca806f2e645ec803700e6008463386410c323ef201bcbd9154e008430282210636012401b897300b61a8439e8cc10dda147c12982eb091a07c413281d8806f0084302831b006e01245dd814900421814110831b0c8209f40f28695046a123424886a11982094c0f88053010e04f442b86e103b1014e0a483e9100a23840d2827080930084017808d17761814110831b003209f40f2869519a608bc11884910d4213e466086ed04a607f46908260806f008432086190092201401b858311a1012630c88dd006e201201cccf3056e103a01bc2cb11110086010803700e6019c633807317de18642058c00806f00e4010839100a611d40398061044e405c3aa8745075640b42254021804200dc0248ab900562eac601898f046a1bec4cb4049807200dc015804900ae008401b802b00720e445478e5917523ac4383869b0dea02e48248d1515c23b045ca40b98e16263c383869b17262e8475e8b1a80af00e401b802b00ae01261bb8de90722062c66d818509be0124071904a80af00e401080370056015c05c8a9b07122adc75887070dea03bc1e0872881df0ec42c48fec81731c2c54d8389156e20bc00081070d01015e01b8021005602e405e898f0e0e1a6c5e38235105e265c000821d00ae046c3bf8168817300e401080370056038c1c8870b08ea02e411a8eb1105e3f044cb87070002058c10e869b00ae046c3bf81c10242350c2468e1d1e0e14da05cc3890e1602e4596821f127902e6200810a809b087c4cb4037806e2e9c01b80b9004200e45478bab072203bc1ab80e90c5e0e440148357069a0f5c12f89a3009a1d52077c0290722097c4d18b931fb62e943aa8359034602fc770902d09860fbc2bd4037817200e4077803713ba30041c8835700520d341eb80e904be18bc007804d9e9e013473e4037804203bc05c8039006e2ae41c8835701d211d4317817f034e0e441ab8029069a0f4c014825f06ae253c55b8aaf046a0dd4127875906e6046c24f8784834f05fc1c88cdb096a2adc1af8743032b32947b140378072008405c803701dd05fe014839104be33340bf4037834e00a41c8835719b6097c07484b503c600dc0ca82d10d421d1c1af8c1113da0b120cac195161900de01b8bee834f00a41c8835719b612d40f181bf05a21a843a381a706be07520eec4c3040630ac82541d58722097c4f082c517d906fe014839104be0d5c0d3819512f206fa0cac223032906fe1628b06834f00a41c88357069a25ec2514195846a0652077c021037e02e401080ef1572088c0ea84d115dd03be01c802101de02e40d38a9b155e0f8c1c8862f071200a41c8825f14ba253c7a88ab306b2068c1a783d70986080c61584d2834f008405c81d50446069a077c02101de06fa0dcc0bd156903be1fb8381017200e40778ab907ee22c430c860919a2222427c8f2302bd03be01c847507ee02e41e38021070200a41c8825f03722a6c0ee80ef203a0fbc0bd8f23075e3b341ac862f08a217cc1eb8ee10406130c25f8ccf18560a4c16e85970bae16cc15a40ef872211d40ee83ef02f625ec22883890c3e0e6c077870d0e8e1d820eec3f702be20944a08864837311d41fb82230372069c111832d0d2a1a8434c869f0d361cf461e870707422c0c09f83b3110d06e61ca897b104a016c17186a10a2e0c4c36d40b9807202e40dc903d174202e45d380b9007206e45d5870b0876038c54786091346089402d86a10e7a3d84014839104be092c5d441b981722e9c05c8021151e2e4c0718fdb017e2e92069c3891c8d02e601c80210172034c81e8bef1802078c55c40d38172300405c8ab90172088401080390e1626240dc40b9807202e481e870b01c6034c0ee89dd16962afc4f2904b0256087c0bf81f11dba303a0eec0d3004200e405c903d01c607744ad895704420e4466d904b02fe12d40f88ac1046a09320eec0d3007202e481e80e3209607c4014839104be) (q (ReplayFast.packedGroup 6 0x116400f880d01c62c820adc6c314d503860ad83ff00af05d402b8a8f002200ac0bc86f1001a05f40bd897b19e22eac5d3811b01c105f60158bb7044a224c042c085175505e6008802b0a820634077897b17562e9c112889281df024c5da405780ae142c0088459070a392c6558705043a30b4790821480af142c0158a9708b2268c77a8e4b045e1c1c38282151a1a30b410e8e750c12058c02b80ef0f4905d609a815b951e00445d38c99175105060128a0f0fe504d606d812598e212bc11483d103ad04860158a3a823300ac51e4117873a1c1c6868ca5107a17d4588411588ce285a086c459146d042e0b287fc81e70eec72940938022007c1c4898f1dea1c1c38280931dbe1a6c61681f51b4601b417b80b502e903be6de83db15a6101472840e3844a07ba070c4650c06046206bc02b156903360158b7a818b0f746e840bd80ce11f423140a99ec608d439f86dd1aa9022e32080858ad20092029c847057e1ac43ab8f4f1c1500de1168e3318e221d4020829502b605dc4394021804200dc250875d0151008601b8021010a0084033803702b2014c1c98cdb0a9a056404540a9806e0d5c01081590ada15bc02f904b01c2026c2e484db03ba37a41a0836706d2068c3178c7281370d5c0148cdb1f92026c192408b811600a41ab80e300a20e4c12f8d31074a11d480683d70f3a333c78d809f0381029e1c88e628113050c10f805b0d421a7c39e8c3d036502166fd856c80bf138c2738cdb06ce37a2029c08b06ae00a4698839307ae03a4317805e809733441b181ee808b011c168403b9e9e012a01bc085006e01cc022802110b2014a01bc037008a00ec547801907123ebc340821d091a08240eb4087844a3eba022c0871c0200dc0228a8e810f00dc010856d008a03bc5474045808a021601b8b92808b00ec0428037003201140158505045238e46c64085806e2e92022cfdb174d00ee5cc8037804200dc01d89a7008a15bc23b82090179017602d81cf13bd01163ae803b806e008404480a7010a008401b8c6700ba0e4c1c480291292019c0ac850b0eaa00ec043839b0e0e1c1435d8c2d018a2a7c087880b06a6153c6798045137229b2022c47702923aa40868ccf0089029e01b8021010a008401b805d011200ac5e282230a161d54043898f0e0e1c1434d8c2d19aa016c000811b00520e4c12f80370042019c23b805d18ce05641c480c500da043c4058163008a333c06686b10b6102265dd805d806e0174104802105aa02fc1ac80f301c206dc0534045838201140e1405d806e0084054805d010a008404387550a1600a41c9802b0042019c23b8c6707120e6c3828c2d018a202c1a9854f042a08740448116818b207c377834502c605e4157408987120e6c38386f518ce2acc7a88491104e07ac53083310bfe050404440bd85aa02fc1ac80f301c2029e0d48f87014e136c0ec40a9806e017409a40a780523b847e4809b1b11017605e805c810f1d5401481591a62031402f84431015017e014839304be0b0202ec03700be008404289a7043e0172042c15900ce15b423b808480bf00dc01081590eba019c0158bd9043e1a5434c8c2908ee00a41c9825f0eba142c3aa807d18ce017c04381530102029c2468491166a04ac4f384430dde098c7a7821b03b208f413580d6810f1a5434c8c29205a207c092405f88ee1d740a4805f014d02161bd8505045231c430882971c720a5412084ad093a074c147827b1ada02a470d4037806e01cc630803700e60b5401b802101de15b2029c2091eb634242728fcd162d00de0298a9b010e014c01b8021010a042c09080290722097c0ac850518e208a402081d70a4a0452090c2b91785042e02980370b06048410f852c810b021c0298021178a15b4042891904460164350869919821d1c61689b3136e07845e3408780a600ac5e280370712247c029802b006e0e242c18bc502422422029c053155e042c4d380868217042c029801913a227345f5812f17d9042e3ae8087806e014c010810b0ada021c5f6410b80a600ac5f4872b17d5014e029803702160e2422a8a5c825f088c0238058821702f401b40b3985e39c2029c05301662aba029c053005600dc05983890b060e6c38386bb156e29c4417812f05a502ce01b8053005600647d8821d0712141405986808203087c7d540b3891a38e40eb405380a6021607180be80a700842b68067006e0e0407181590a16160c02980290726363c12f875507b601f408580850166046c5f5817d157a29cc1c4904d073608bc3838cf30d760402029c0210ada142c033838101c600dc0ac80290726363c12f8755061e0874042810b0166046c0c3860900a6006463a8908821702041c9850b04de09ac4c18cf30e8a081c2628562810b02140408c590b2202841e28c4f07ea31940ec85ab08ea18ac0ff8ccf0cf100de01b807318c2042a0b4c66b1dc9042e5e98bd9021600dc03982090442182442c874b078e3d6c80b8227094e186c45d410f914a202c78a410b804215b401b80ef80e6142c80b8d231b8a0c140a881471ab215f42c584b3080500de01080370c82019c4d380ee81e7038c26940ef804200dc32080670eba15ba033c573005615c201bc0371775011e350823b0d3100de553821f004200dc023805d0ad62f7202ec6950d3230b4350874719820dbc5ec40478ad2) (ReplayFast.packedGroup 6 0x6c02b854100f20cbc07a84cd0712007c14f87e507363ae40ef829d0e0a07ec61686c91a921b4441b40699eda02340344099806600c44d18099034e021a07ac0671b29026602b80310285006e02b838907361c24349801b006601e404385e1002a06ac71f408d87363a0c383869b011a1c9a047cb5f01322eda043c057006200545478087174d0236112813716bd006e019905b006611dc32080570062005403a808d07120094394839b07621c1c34d808f011603d43368153003606a20a9c05702a600ca07ac495084e006e08d81490e4e2a4c54b8a5714d6006c54a408d80ae005404683b107121ca2046c03307c6015c018807508ee0cbc4d1808d011e0e5422186ef103e25ec2b48ce701ea183c3368e2502be40b41858d3d06ba22343e38eb3054a10840b4415f8cda11dc0a9c153035103d601980570062023404786ef0ad218ac03a8477065e109c0ce867906ba3c2c100408f802a3db4034856d07363ebc26687050e12089461686931c5e26bc3a7408d8066015c018847713460234307860b011e0e5440f862b079606fa047c057006600c4046807508ee0054034808f07c601a400a80f50f223ebc09e822515d103d60348f6d0842330c330408f8c160f8c21281530e160d9c3178d590f223ebc16487cc811b0f8c23b84270846046c1b581991eda35dc034ca9903722a5a018c033011a015c0b8808f00620054015815f065e2eac034872907620a84246815501ea14ac65f40f582aa03d2047c08d00ae00cc015817102be0704018c1710066023403c85e100ae00540d5808f00610706308801502aa11dc0e140f584561482047c0f517450236015817102be00cc02b832f011a07640e08bab04f215c41cd84cd0e0e023c34d8727026e04ac4748b1083b32a4c5518a7e8383184400a839b0b5a3eba046c02b02be1444197808d175609e42b8839b099a1c14616801f053e352426e81df0381023e1cd87090d261c1461687070d36005412e8faf082a25b43a7408d811a00ac0af837b08ee184479581d91526295c0478a6a83b30ac40ec408d8056057c197808d03ba2eac13c8571073613343828c2d03c22a4c22288531a9107861cd87090d261c1461687070d36005439483b106f609747d78727025607847558db319f107864be874e83bb054c015815f03b3005423b8611038725c421341719e5e00ca047c015088a01fc0b886a70822023c40a4033806610dc02b41b78c5615a42ac4143975206e45d340338066015c5478ba11d422d62019ca8f174200cc0a1805680672a3c0198a7900ae2e841c4825b07321c1c572869b0e16368c58d415f870e0e145dc414382861c9c6fc8ba2806700cc015805717422a3c0a1872712222ea2019c05702be06340db8bb1152e26bc4d68bb7028600ca0dbc0150712007c3f28eb9053e38bc6cc839b03be0a74383870503f61bd461686c90d9e3524345816f016a3c644d441a9838606a40e3415f80ae01d40ec815f17623e7c54b415f83720cbc5d4904912f635740af81b683b3015c0c6808d0e1607645d88a97135e26b42748b2083b3015c197838103720e445d4862b0a160b9410e8c5f19ae2e92068c633002a076419983b116fa2c0c068869100623ddc5a141d987121bcc37e86f7185a1a5c3848d491c7e3f645be41a788e60f8c1ca8ce7034d075600a81b11569073e0158ab683830e2400a829f0fca38bc1508729053a168c0fd87010d9215d40b741bf87a6165c69e89d6837313ec1c38eb10e1a1d1c2a18705185a00546cc801f053e1f947178eb91a9202d414e8239046e30ca0dbc389002a1bdc37a87091f8636020dace3d076906ce5c29069181106c60758ab2835f0e2400f89db1c1906a60b180cf1029068e6c8839306ea142c68583e70345015e02b8a1e834f0df47598507072605544758473195e1e142a483d3103d015e02b8b92830b08a414b4057830a015c0c5c3791a1e089c8364185831606120d1c3e51ada36c46db418b803e0e2454780111c86240c75c418786ea1bac1aa85cb067a35141b8418580ae06147fe8125174d06167b68a8f044a403a0bfc35506e23ca202bc057174105f6638822f1e5e28ac48d86d3141605c47e040bb86f6179c4e2845708be282c05d8a2e82f30c9c51b4175829a14fa0adc4bd148103ce41a80f3014103264878379029e3cfc3518e811d3a0324006862c823b2b145518a8682272ac42228a7081e30dd483840ef87220d541a5835506ea0e4416140e386ea0efc6cf8ceb08550386558801f20d22a0a069c5cb023902f656b84451615015e50f8057172502867278db10786149c6dd409d801e02743cc80a10a79025e2b680250c8202f2042c80b07b20fc40894057810a106c02b409380562e9a042c0572026015c1bc8085012609cc7b6856d01a60e445d4822707361c1c6528d0d06f20fdc6298453035e06c408d8ba70c1213ec7318f610a32123460f8915081a03c404b8a7881a7034c2b68b1d044e00945db8bb907be314c229846503620a42069c56d085e089c725802508a61c1c08d81511a1a1a143038acc812721bc02b408587fe29ec02bc057151e0e240088d7316b1015e02b80e10056038c54780110a8206341c4801f010a024c5d284c1163604b4069883302c61c745d54085871200440158541163a03bc09688330109038e0ad801107ba)))) (q (q (ReplayFast.packedGroup 6 0x27740088063015a023c1bc82270316343c5318c53023601e420f815103360c3c05c800700ae006c1cf87050e1230b434980bd17e6004c00f8a091a6e2d4a05cc391014e3e442268d4107a616e2056c0111cee023a04cc91d1de240b2047c007178a018e008802b0456019401ecc7100820a54018c1cb1c3500460088031156900460038057006200446718bf8806300440158125000e015c03a801f005600c45528aa1186e08d40fc83fd0d561aa48198349043a33043498457002600b4128803518e201040078a590626065c0678177038e2a02018c00700ae00ac00f8ce3105e2f42008c00700ae06bc5e28ab513ba004410f8cef0d321a6c61687071b82408c11780310bce00f40c38bfe807b02e4001803d072613042858dcf19e500f66078e4b182900c60088cef0d3230b46e089dd01de179c5ff84c10a1602bc0638c0080372fac22c8bf280172f1c003c0ad007a023c0318085003600c41c4800b000e0264527856d149612440018221105902161c9837d0a16342c1138f37061d006e00d8393013202b40458063011e0df4685811f07ca021427784e51eb5021626083930fce25ac1ec4063801628d4018803d00c60e24005872d142d018e0058a35006202b404780d5028e0e241cd8705185a03441978d251a1e08bc1b48eb910fa3aa400e8163010a018a06ac00b01a2023c51b8d2507062832068c00b000e0cb452583651c9613e43838ca5007a023c1138e391152075a057c395036d02b600d80ad007a023c00585a5147102b600d84c107120e6c38386f50036023c0568001091102b6047800b066a2494113848d1a4a076c0eb823f047a0a1444c408f806200f41c4800b07361c1c34d864f13e500f600d800b0241006e00580071479002e003809900360e240058079007a023c2f080ad07361c146168d491cde2cf2056c3e306fa0342047c08f01c2023c00a8ebf066a007c1c4842f156a3ae4717829f0fca0e6c1188233048e1c3438286ff185a35240b18ab70dde02d40fb895105ae2a0c55c86e70322196432b87650c02189a01ec437007901f65bd8beb02462d0201ec01b0132002c03c808f002a3afc19a9037003e001c55b807d023a38bc14f87e51d72022c119847d01f200f474a827709da02d416b87f480fb001c00d809900160cbc1c08079003e3ae414f8247045e023c0808e3b014e33cc0ae8a6911ce1e1a005c43700fa006c04c800b000e023c55b839307120e6c3828c2d03aa130404583891a92058c00f84dd045e142c2b18c7d1d96044a03ec437000e006c00f83890132002c1cd8705185a13740478101072601f46a48163045e1f940678015065e01d41c0850b1a1606c41c984c10116158c23c8269038901f6003801b0132002c04781010fca033c75f8d5d07620cbc3b38ab502a202b4006c00d1016018e69880d506b9002e00d8ebf1aba0ec400a8335206e007c1c48007065e002c43c8eb9091e38bc14f87e5073608c411981f70e0a30b46a48163016a01f44758075156e1bbc07a80630b8209d425b407d800e006c0058389002a21e400f8eb902020e6c3828c2d1a92058c3f280cf045e3afc6ae809900fa10dc1d8832f070204340d883910a1627a468584c11b3a1c742b18441075218d40e288a501aa305c7ce80ae820310dc55b407d886e01d2005c01b1d7e357400a83350b460ec481b801f0712001c04c832f001623ac03a8bff1c5e0a7c3f2839b03e61c142418c2d09ba35241198163016a018c37780f480c713043f187ff09da018a005c015003640dc04c8bf90132001c00a801b17fe3afc6ae83350b4640dc00f83890982002c717829f0fca0e6c0f98705090630b43f187ff09ba35242768233016a018e16b880080170264003801500362ffc75f8d5d0ece0cd42d183b1206e007c196807502a2018c60080c7073e0a7c3f2870f03e6033c056807d0392002a031c15100c503ee1be8d0a80c7130423a85690e3a336403181a505c5001e0188235000e054c0a1832d1d6235bc7e9870d0e0a17043a38c2d029a1d8473884391251001e080800700f203ec1be8e6d006208d400381530286285c50681651d0a39c20adccc11aa903ee0188153028624841a38a34800f040482d80070e1600c411a815302863f4c2e0814d02b6249a003c031046a054c0a1832d1d6220bc6b78fd30e0e1c1400385c10d7630b40a68e7104b2249c48580fb1bd5054e04c8143147504060a18100829b08d48268387065a3ac44178d6f1fa61c3400080230e8e1a0439487610926123c6f383a30af102ce4098165016504661f4814d01060c1c78a900519ba3d2c14940998232054c1ad815301320554719409982a60d6c0a98099208628d40adc38707361c1c37a8df713fd045608a8a3482a7054c08cc0990231054e04c810193e60404018402d8a0a00b410c8e3718ed040600c81008133050c1c4829b0132073a0a1d0210035043652e83b3155d026600d808f811e00547d7408f8712263c14f870504863f7a046c10d02b5021e7458c4080d3058c17f403382562832018ca1f003700cc1fb8057002a00c400d838900d2023c6cc82a10e520e6c2d187050e1230b4349801f1c5e0a7c3f28d491d72077c14e81fb0d921b2c0b787110aee06d44c840698066416c043401b80ae02640198079003617840d587e48037015c018809900d2) (q (ReplayFast.packedGroup 6 0x3abc10e870708a6343482a4013800a0d5c4878c1f005215b402f84db00a231cc7e44011832600140038077000a0d5c1c88029069a0f5c6df903f196e01ac1a0400b93922aba003c35700520e441a683d319b6034c1bc8c1f121e121c2da8e630b2d001600280070016289a002c389000a004428883930026005c00e8375005a02d403d80bd004900b6025801d802e004c01a800b011a00cc02c8a34802f004c0028393005a215400e4013800a0e4c01a805500ea00442888013002e0dd442a807b055a142c68580670b9e0f9c01287f3060602443338650802f004c0038057002200d4111839d0e0e1a6c02d805500ea002c288805d002e05040ac8011000e015c00580350b9a088c1ce87070d36016c02e811b0e0a30b400080050726142c4cb806d045e058c4f483cf0106385c634836907e2028202ec00700ae004401a82230e0e1a6c02d800b07a9005e38583ce8027001c02b8011006a0e74383869b0b9a005c00080050016064c009804b00ba244c0d1405d800e015c008803500163b0c506817520d2280a025c0f10009004e01a800b000e015c0088223073a1c1c34d805b002604dc50c4013800e015c0088223009500161c48035000a0044288801300ba018c05a80251ffa15b2031c00508ae001c02b803500c6004202ec00700ae0044111800b011a0e4411a805d000e015c11a80110d321a6c61685bf1ce20f6c034406380c6046c019406386ea13ec11186a30bfe3b646698735000230b461b4033806600d202cc00b025a04fc7e84033800e015c4848010800b001c02b80350022088c00585d10e0e1c1434d8ca5185a3a1c02c805b000202ec1c4800b0022001c02b85d104461c1c34d8059000a3e547438a07126a016c03181ef00661b4c52240bb82360d8c1ed851d07f630dc50380e31489018e0038057001600442e6839d000a1c1c7ca869b0fd6287201ac03500c6002c4f940638316018a05ac00b08be28da056cc2d05f5018e05d800b011a002c1c4800700ae0044288839d0e1a1c143a38c2d015a2904522819f0fa500d600589f3006a0e44190403586f20e440058011202600d41f18155195e0dcc22985ff09f2087428e873d0e1a3d9201ac00b146a002c51e800b000e015c0088921068d00b60058178803b002c08a4013947a002e00380570016338c063400b805a002c00e800700ae00442888aa1128e250c0fc83891dea40dc118839b00261c343828709198230b43498869085a00d46c98253016a1a32016c00700ae031c671802d0016001c02b80c707120e6c3828c2d00c6007c77a90371b8210b4117801302c6032c1c9850b18a227a40d140cb9592380c4284063818e001c02b81f9002200b4005838907361c243498035019e1c14616870d0d0e330403a801d0a220344031818d028215b403383930a163bd481b8231085a08bc0098163016a3b8c1298313038a198c2b184b509b216f40834063801600b406880c7000e015c0fc838907361c24349803500ea0074031847b01aa10f43d58189021e1e8410682a90fae063c541402d872200b442a800700ae031c671802d0722002c03a80c7003a038428580ef01960564033862b08ea00743d5843d07123bd41cd822f0e0a158c6168c23085a058c1e640cb819637c443f40cb8a16002c03a801d002214442a5894f1572032c30c865081df0e44005800700ae01d40fc801d0f621eb4033862b08ea0e2477a839b045e1c142b18c2d068a113c21640e18016001c02b8011155e2a0c06dc3890e5900b60038057001601d40088511003a15b406381f90f620f443de827f087a0e44016821d2036091410a850f0fb20dac28682a90b72306c1e98674805b001c02b800b005a3bb455b40d58016001c02b838907361c146168dc1156d034655784591561031e016801d1566002e20d800a817b0ab403340bb87260c8205cc2210171002e0088511003a001c02b856d00160df4234905900f1002e05d8143001502ee003805701760e241cd8705185a37045f640bb8022001c02b80bb070e20a205dc379000e015c80980bb206e004c2678b02817700745fd407b8dd616540c3401d803a02ec05e817f00f502f606880bb883639dc00e80bd0176001c00f906906fa41645b140bd800e015c8108bce80df089c063401d817a01ec1aa802d00223ff41398f29076203543788cd9003a2abc55c83891d5e1c1c38286e9185a0874775806e81ab02f4068c07b1ffa00b4003805700222adc557894d068d02f605e837d02cd031e04c800e817b001c73b80bb0982142c69280af045e007c1c484dd185a2f044568bc8817739dc008800700ae2f044d98347178d02e6396813b0e7502b6008800700ae0e743838d0d194a0bd2047c395044e342c71d830e80f7001c54d802d8022001c27b8056802300b40088a3a809b13040b98569015e0092016c02d20d600b40158011009a3ff4092404d9e5e00ac003805713de28b45158105142605f44fe8017043e02ea016c02b002200b46308e3310c201e40a3804d026a001c02b8a2d145228ac4fe81291415013663080791c66051c116837f07220fb445e402d805600440168135000e015c01589ef145a28a45158235009a392a016c02b00f6049403d8391005608a44238c71005a0c147808f6880f7036c0038a2680c701ec23d88490f5d006e0d08bc28023) (ReplayFast.packedGroup 6 0x4cc1cd8aff0e0a0ec4616801b168224340a784710ae60ca442b401b82ca39c40428bfe802f0014010800116f500260008ba6800f000455a40038002000c5e2400180020e2400382f3000a0004003802900420e24111800300961af40128017001211ac5e0801b17921d543778e290102060a004c005005200841c48223073a1c1c34d80030011009600080070712000c48f4017800e012c0018033178d002671482aa800f00041c48055000a008403b82d5024e00d2000c005000200840038009000900461b68004801302fc1048d090d7e0a9419c4007800a008403b800105aa0012000c0250012001c008800101ee3c5c3828c2d02da21f41178017009e04140218d251819013e5d780439b6a031200bc0050042000400b8ba4804b016400340178442089c0428ef10ada13d2000c02500022ed400b800500422ed41108227010a3bc42b684ea800300941c480eb209a0e6c000822f0e0a30b4749804307120e6c3838ca51a1a413411780eb000212440028021009e08d43968d250365013e0028021175a02dc2ce40439ea200140108043044236d4043404395ce1fc458e4025800a00845ae848b1711005e06d8c048023001400380090712005c010807715620044543816d08c20414565875512ee1e8c3d080a301bd004600280211b320e6c7a880010e0a004461680291c52040a00bc005000e00240108a9314fe03dc54a401181ee2952003c009006a001c00280210022000c025805117810046025800b802215b41be82271a4a142c77885548013010c00480db0086002400b800b000a009401483910eba0d641a784b5041202fc002802917da13ec64e83a71675009600b8aae8013010c00b800b004a2e84547800500520cb42668209017e002415383a71635010e00b800b000a00843ae804f008626541a38b7c808700140108b74804b010c0028021004a00d406d8003000a00a41c8875d06b20e241a78b67073a12d46d6835e8017015c02c800b08ce02e45d28467092232d43838d0d194a1672005c01700ae002c5d08be9209a08bc11a8d2517d9002e02b801700b2001401080030702002c548895512b22af41cf814d07121c145608d99185a38ec0008e9314e5016602c804f000a00845bc904d045e08d46928b7c80b300140108a8280af005c0258035008600140108051804a02e2027c00500422d62025c003000a00845b1404380062f02012c00319bd005e1f18025072a03ec0038025000a1d7400b838907361c14616875501062acc1c48395209a366411780010a2e01b474c8066802f0e2400b4025804a00141138ef1123a0e44014837d07c6029c43b806f1a820d4c35b84cb04260a1c6ac403580062e4a019c2351d62056c3864025803a0014012807705a9009655b800500520e4412f801d03260e1c27d80071d621c1c3868ca50e8e150c01280331d621c1461687070dea0e1c01a84911b3241341988001046a0ec4749811914d500d654a8961029900ce5598f511882088452b402594fe2e5c543401795663d4452e40079536000e00280210006064c0168077004a36a40f88007057a005a016c39319b6131401483571a620de460f890f06220e2c41a8c731dfe0b6a003c003000e035a012c0050042000c00380cc802f000c0498007800a008400b802500aa01dc6d481f1057a0014010802500aa01dc00b8389000a000c0108409000e2e82012c003000a0e4c66d84c500520d5c0698d310042064c0128379183e243c258838b062220d41f984a3013a027c0554025802e0e24002802100ee00943968a8e804b000c002802108122aba00bc0050042000c1ab801700aa01dc5ac808908122dd200bc389002e0fdc001800500420e4c66d84c500520d5c0698d3103262a0c1bc8c1f121e12c41c58311106a0fcc4248116802f00140148357000634c44658005004200a41ab80d30326000c00b8e5d150a0de40794017800a00a41ab80031a620f4c1eb80d30042064c65b80e900ee0de460f84b11ce5004e1ba8e5d1bd2412c24f80168023001401080108007004c00284a1000612bc2828184802f0d5c00b8f13018209ec265809a802f3f24016873080270014010819300060dd41ab80291cba177478d8de901a60ef41db828b066e36c42b680770026009432083290bb211fc0de84470c7a02547e4401386ea0e442f680d906e617e40644011804a19042358282800f089435e4003806a007400380030022303c00b8bb11706301c03b9079002630b401287050dbd000e01a800300aa00740038077002d000e0198035003a001c008800506ae2e2c5448b5f1722154c0098dd900c2000a019c033006b37ec0024033800e0074233801700ee004c0e88024800f0074008803317d600cc00e801116f600d409c8033000a00740c98007000a0d5c0148391069a0f5c66d80771b7e36a481f8cb71f360d040528790806b00d4019c00506ae00a41c8834d07a600740c980d3006500d600e80050326001c0088ab480670ddc1f6849a805b09ec19c401d8042001200bc01d000900462888005002200b400b8011198e14440028357183e004c24680250c82030c23e839d0e0e32947e285ff20be013a00bc0110a22001400b802d80ee00760218096802f00446638511000a0d5c60f890f091a0ec400980250c82030c23e801705c22e1200bc6690c06))) (q (q (ReplayFast.packedGroup 6 0x3c0f48240803b005c014838f0056001a00dc00d004e009401a801b00be0114003401b8036001400e8009021601a465c8699185a003401a838f00c2019c6f18cf700a6005a00ec01b000a32e434c8c2d001a00d4797805920f2001a00dc0290036007c0038c37003a1a9a015c235043e0952014c00d0069007634d813d0121006e0108016802b0014003805f0442089c00a891d01da01b440740158ada33ec2548f7a801b0034009c007003a000c0158021002e004c058801a8027007400180070056008400b80e50d421bb439e82230a1600540169035001200a4009822f04360adc4b4402d82fe0052015c007003a000c2858015000a00ac00b801f01ca1a646168e4900b240d40048d5b0052006c0fc82bc805300a403380610a22013400a402b803a01dc0038003002a142c015903500120d5c044402b800a01640b6802b08f606b442687a08057019c03081a30029007600a83791a1e0074010808f02a2051c00b805900d600ea00ec015005a404a009c2230026095200ac05700030004006c02b00bd00060068019002a00840038017044633541fc86a10d32006c66086ed185a1304285800100d2111402c80af005204ac04c840f045e33d2000c4c10042005c1c980010e1601641088e1502c608bc01c8110802b003400c8005000e3354350869919821bb461680150e56006a00ac50b04461d742608017188601640578029063e08bc67982b70029003600e80070002018403380030042054400b83f9003613040178069001a0ee403e8151044e349411e823f13060374135826d0ec500360108017003e000402c800d098e380a017c50b00ce14443858f37010e186400484790a02182402e401d800e14440008003005e005c03c83f90bc2007400d80090982142c057802909020cac30186190fed00be033806100021d541138d25010220aa00ec00500b205b473487170011005609b82e6800300ac02b800100bd004e1b08dca800300ec000808500360fe40034001810a00f402a801d005e00fc03a80070982004c00480010066025c0144013802a001c66a8699185230b41ca801f005e11cc2218013027a01a403f8f0902c6341c3778631005235645a38108807f021401e801f0262001201ec01d010a00f4001884b00120f1c01f830d00d100fe425807b001100f60178003000a212c00083c7012500ce1118048803b00cc0428015003a0254028804f007a0fe466a80630d3e022c61e8883008500760428095003a018c1fc803c803b021404a80510066013c045804308b600fc00e84450d4e34342fa403f812a0144019804f0096022c0218603010a00f404d8041002a051c30c822106361d441d882271b8a00fc0dd88b48137310c3538d0d1acd025604a8058813308840f640958066081400440338076021400383f90036021404a800700660164111802f120208440b1800d1aea01a2019c085012a007c019813100b500ce00a800719aa1a6461686a10dda007c2ef8e15045e00ca04ac0850076000c02c837d0726213c035c0ff00d100e604a85628067022c019806b00710216042801700ae1d7402f801b0e56001a042c0170eba02141fb805f003600ec02b800109220582042c009010a000a03dc14712f61864421405d828e343c113810f06d2230c03d822100b9025e28580ae812b021c63e402389f608d41c783190442355477e86d70daa05b40b58ca5185a1b9428e8fd5041630dc4c28761091e008c312872f0975024e03c80ed00da1de2046c6e50119024610f898680631414114884718e238e4182803080df0f7c037408d871e02b2043c02b011500b6804802c80fb0a24142407b828a14d2037c38f0b7d004600d8011000e08d402b806f00be38cc08d814f02ae01a401d816500fe39c435380fd108d01be1108d551e863e92008c18b0a82063400840538eaa211c15d8052800300043a5406d80021262035c0011e4901a60008b3080cf00044df406380022bda030c0011385017e0008bd880bb00044d0405b80022db202cc00117a9015e0008bba80a3000457a404f80022bca025c00114b5010e0008afa8083000456d403d80022b8a01dc00115e100d60008bda806700045b9402980022f72013c0011379009600089c0803b0004568401b80022f5a00bc0011461004e23983e302923aa40bd904e801700045e9800100162da2008c02906fa37a41ab8013093e07340078c1b01323f22005d05b000500260008bd2800f00045cc400580022da2001caa70003000400480028003000400880038006063403b800700160014000851113ba00ac6388041052a074c120828d051e009c78f803a8017001c00540098002000c0c6800900090046116891d00170004015803c800f08a400040038006012c00c801d0712390c10f8b58800700140038021000601dc000800500420fdc004c02b006d001e002802100062dd4002802100ee001c0028021000238cc0a78b1102360e245118b76800f3cbc0004003800a00840008c61150500061c48001000623bc0044001800200440034001802e001c0008005006a387c01240018016001400089dd003600d40198024806b0014010800100f900ce014839104be052c751808307de0c1c0c080e6804b0004001876716020e2457f80028037006c73480011601006e002800900020c641c480030042) (ReplayFast.packedGroup 3 0x1400080110015001600080030052001c11a8005071e006c00b800f1d46058c03881950d4d003e00b800700523d8c00780a90e6a023402d401b800e00a400b8f63001e02a439a806f1621005e002800d07ee017c1158e3300ca054401b40058032005c003805f005202a40024017802e017c00cc00d0061005e003800f804200a47b18735185a370400b4001803a006c00f832f0002006401d80350042001c00280b300d2020c00740198052007c003805f046a0e3c00c80250b82009c09740258c9e3b3c4c2401f8052001c010801b007600940138057000a37ec02f85090446011c2468efb1b3e0022007cc71052a)) (q (ReplayFast.packedGroup 1 0x15c82f800d0026144400a805680070004001400d80be000400180111c66003400b81510061005e0068c6100f231840398036802308b448e8018801f) (ReplayFast.packedGroup 0 0xa0024001800d000a0004014800b001e063426680070046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23441 : (runProg 6 (evenMask 217) (s23441,get4 s23441 0) p23441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h30 h36 h38 h44 h56 h66 h71 h82 h85 h88 h94 h99 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s23441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4895 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1019 82),Z6758,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2345,(R (R Z7831 u44 44) u108 108),Z2345,Z2345⟩,Z3160⟩,⟨⟨(R u65 Z434 65),(R Z5183 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),Z6936,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2487 u104 104) u108 108),Z3317⟩,⟨⟨(R Z643 u5 5),(R Z5871 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1585 91),(R (R Z7275 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),Z3663⟩,⟨⟨Z763,(R Z6261 u104 104),Z763,Z763⟩,⟨(R Z1957 u104 104),Z7475,(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2933 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5071,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1110 30),(R Z6823 u88 88),(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z2375,Z3219⟩,⟨⟨Z495,Z5301,Z495,Z495⟩,⟨(R u91 Z1421 91),Z6997,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2579,Z3378⟩,⟨⟨(R u30 Z674 30),(R (R Z6001 u44 44) u108 108),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1642,(R Z7340 u88 88),Z1642,Z1642⟩,Z2781,Z3760⟩,⟨⟨Z809,(R (R Z6464 u88 88) u104 104),Z809,Z809⟩,⟨(R u57 Z2067 57),(R (R (R Z7667 u44 44) u88 88) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2952 57),(R Z4777 u8 8)⟩⟩,⟨⟨⟨Z176,Z5099,Z176,Z176⟩,⟨(R (R Z1199 u71 71) u88 88),Z6869,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,Z2411,Z3264⟩,⟨⟨(R u91 Z548 91),(R Z5490 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1496 u94 94),Z7025,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u99 Z2626 99),Z3469⟩,⟨⟨(R u30 Z690 30),(R Z6056 u88 88),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z7380 u44 44) u108 108),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2806,Z3818⟩,⟨⟨Z826,(R (R (R Z6603 u44 44) u104 104) u108 108),Z826,Z826⟩,⟨Z2162,(R (R Z7748 u44 44) u108 108),Z2162,Z2162⟩,(R u57 (R u27 Z3014 27) 57),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5155 u36 36),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6912,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2444,Z3297⟩,⟨⟨Z596,(R Z5748 u56 56),Z596,Z596⟩,⟨(R u30 Z1520 30),(R Z7228 u88 88),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2679,Z3572⟩,⟨⟨(R Z723 u94 94),Z6085,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u37 Z1880 37),(R Z7432 u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2857,Z3881⟩,⟨⟨(R u27 Z945 27),(R (R Z6646 u44 44) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z2291 37),(R Z7807 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3103 u108 108),(R (R Z4861 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4901 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1031 82),(R Z6767 u88 88),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z2353 u38 38),Z7835,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u30 Z3178 30)⟩,⟨⟨(R u65 Z450 65),(R Z5188 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),Z6943,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2519 121),Z3327⟩,⟨⟨Z650,Z5962,Z650,Z650⟩,⟨(R u91 Z1592 91),Z7282,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2740 101),Z3691⟩,⟨⟨(R Z775 u71 71),(R (R Z6268 u44 44) u108 108),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z7479,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u121 Z2937 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5078 u36 36),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z6842,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,Z2379,Z3239⟩,⟨⟨Z504,(R Z5377 u36 36),Z504,Z504⟩,⟨(R u91 Z1425 91),(R Z7010 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u82 Z2583 82),Z3385⟩,⟨⟨Z678,Z6009,Z678,Z678⟩,⟨(R (R Z1656 u88 88) u94 94),Z7356,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2793,Z3775⟩,⟨⟨Z814,(R Z6471 u88 88),Z814,Z814⟩,⟨(R u121 Z2102 121),(R (R (R Z7671 u44 44) u88 88) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2974 121),(R Z4783 u8 8)⟩⟩,⟨⟨⟨Z187,(R Z5128 u36 36),Z187,Z187⟩,⟨Z1212,Z6875,Z1212,Z1212⟩,Z2427,Z3270⟩,⟨⟨(R u91 Z557 91),(R Z5505 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1508 30),Z7029,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u99 Z2639 99),Z3508⟩,⟨⟨Z701,Z6064,Z701,Z701⟩,⟨(R u99 Z1801 99),Z7384,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R Z2831 u56 56),Z3825⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z6626 u104 104),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R Z2166 u108 108),(R (R Z7753 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4840 u8 8)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5163,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1331 u18 18),Z6917,(R Z1331 u18 18),(R Z1331 u18 18)⟩,Z2451,Z3303⟩,⟨⟨Z608,(R (R Z5775 u36 36) u56 56),Z608,Z608⟩,⟨(R u30 Z1525 30),(R Z7235 u88 88),(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2687,Z3589⟩,⟨⟨(R u7 Z729 7),Z6170,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u101 Z1891 101),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2890,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u91 Z979 91),Z6674,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z2311 101),(R (R Z7819 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3118 57),(R (R Z4866 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5017 u36 36) u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1077 85),Z6776,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2361,Z7842,Z2361,Z2361⟩,Z3198⟩,⟨⟨Z475,Z5192,Z475,Z475⟩,⟨(R u91 Z1392 91),(R Z6976 u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2553,Z3352⟩,⟨⟨(R Z665 u69 69),Z5969,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1603,(R (R Z7300 u44 44) u108 108),Z1603,Z1603⟩,Z2753,Z3708⟩,⟨⟨Z784,(R Z6303 u88 88),Z784,Z784⟩,⟨(R u101 (R u99 Z1995 99) 101),Z7486,(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u121 Z2942 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5084 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u7 Z1154 7),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u7 Z1154 7),(R u7 Z1154 7)⟩,Z2386,Z3251⟩,⟨⟨(R Z510 u66 66),Z5436,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1429 91),(R (R Z7017 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u82 Z2587 82),Z3417⟩,⟨⟨Z682,Z6020,Z682,Z682⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7370 u44 44) u104 104) u108 108),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2797,Z3789⟩,⟨⟨Z818,(R Z6538 u104 104),Z818,Z818⟩,⟨Z2117,(R Z7675 u88 88),Z2117,Z2117⟩,(R u121 Z2978 121),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5134 u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6881,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2432,Z3277⟩,⟨⟨Z576,Z5636,Z576,Z576⟩,⟨(R u30 Z1512 30),(R Z7180 u104 104),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2651,Z3536⟩,⟨⟨Z708,(R (R Z6075 u44 44) u108 108),Z708,Z708⟩,⟨(R u99 (R Z1815 u97 97) 99),Z7388,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2840,Z3858⟩,⟨⟨(R u82 Z927 82),(R (R Z6631 u44 44) u108 108),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7764,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,(R Z3075 u44 44),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z5175,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1356 u94 94),(R (R Z6925 u44 44) u108 108),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2464,Z3308⟩,⟨⟨(R Z615 u108 108),(R (R Z5783 u36 36) u56 56),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1560 27),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2693,Z3620⟩,⟨⟨(R u7 Z739 7),(R (R Z6205 u44 44) u108 108),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u101 Z1901 101),(R Z7466 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2910 u88 88) u104 104),(R Z4659 u56 56)⟩,⟨⟨Z989,(R Z6723 u104 104),Z989,Z989⟩,⟨(R u101 Z2320 101),(R (R Z7823 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3138 121),(R Z4882 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5066,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z6787,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,Z2368,(R Z3208 u94 94)⟩,⟨⟨Z488,Z5221,Z488,Z488⟩,⟨(R u27 Z1399 27),(R Z6980 u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u82 Z2571 82),Z3372⟩,⟨⟨(R Z670 u69 69),Z5990,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1620 30),(R (R Z7335 u88 88) u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R (R Z2774 u38 38) u56 56),Z3746⟩,⟨⟨(R Z801 u8 8),(R Z6454 u88 88),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R (R Z7660 u44 44) u88 88) u104 104) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2946,(R Z4772 u8 8)⟩⟩,⟨⟨⟨Z172,Z5093,Z172,Z172⟩,⟨(R u7 Z1168 7),(R (R Z6865 u44 44) u108 108),(R u7 Z1168 7),(R u7 Z1168 7)⟩,Z2398,Z3259⟩,⟨⟨(R u27 Z531 27),(R Z5477 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1473 u21 21),(R (R Z7021 u44 44) u108 108),(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2616,Z3441⟩,⟨⟨Z686,Z6034,Z686,Z686⟩,⟨Z1750,(R Z7376 u104 104),Z1750,Z1750⟩,Z2802,Z3813⟩,⟨⟨Z822,(R (R Z6544 u44 44) u108 108),Z822,Z822⟩,⟨Z2150,(R Z7680 u88 88),Z2150,Z2150⟩,(R u121 Z2982 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5150 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6907,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2437,(R Z3290 u56 56)⟩,⟨⟨(R Z590 u44 44),(R (R Z5713 u36 36) u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u30 Z1516 30),Z7192,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R (R Z2672 u36 36) u56 56),Z3547⟩,⟨⟨(R Z718 u94 94),Z6079,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u99 Z1854 99),(R (R (R Z7427 u44 44) u88 88) u108 108),(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2853,Z3866⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R (R Z6636 u44 44) u108 108),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R Z2219 u108 108),(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3099 u108 108),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),(R Z5179 u56 56),(R (R (R Z404 u71 71) u88 88) u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1379 91),Z6929,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2482 u104 104) u108 108),Z3313⟩,⟨⟨Z621,(R Z5848 u56 56),Z621,Z621⟩,⟨(R u27 Z1571 27),(R Z7270 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2700,Z3637⟩,⟨⟨Z753,Z6226,Z753,Z753⟩,⟨(R u101 Z1938 101),(R (R Z7470 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2929 57),(R Z4742 u8 8)⟩,⟨⟨Z1008,Z6729,Z1008,Z1008⟩,⟨Z2332,(R (R Z7827 u44 44) u108 108),Z2332,Z2332⟩,(R u121 Z3149 121),(R Z4888 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4898 u8 8) u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1025,Z6759,Z1025,Z1025⟩,⟨Z2348,(R (R Z7832 u44 44) u108 108),Z2348,Z2348⟩,Z3172⟩,⟨⟨(R u65 Z437 65),Z5184,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),(R (R Z6939 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2490 57),Z3321⟩,⟨⟨(R Z644 u5 5),(R Z5906 u88 88),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1586 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),Z3670⟩,⟨⟨(R Z771 u71 71),(R Z6264 u104 104),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1958,Z7476,Z1958,Z1958⟩,(R u121 Z2934 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5072,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1111,(R Z6824 u88 88),Z1111,Z1111⟩,Z2376,Z3233⟩,⟨⟨Z497,(R Z5323 u56 56),Z497,Z497⟩,⟨(R u91 Z1422 91),Z6998,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u82 Z2580 82),Z3380⟩,⟨⟨Z675,(R (R Z6002 u44 44) u108 108),Z675,Z675⟩,⟨Z1651,(R Z7341 u88 88),Z1651,Z1651⟩,Z2790,Z3762⟩,⟨⟨Z810,(R (R (R Z6466 u44 44) u88 88) u108 108),Z810,Z810⟩,⟨(R u57 Z2070 57),(R (R (R Z7668 u44 44) u88 88) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2954 57),(R (R Z4780 u8 8) u56 56)⟩⟩,⟨⟨⟨Z184,Z5100,Z184,Z184⟩,⟨Z1202,Z6871,Z1202,Z1202⟩,Z2415,Z3265⟩,⟨⟨(R u91 Z550 91),Z5492,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1501 30),Z7026,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u99 Z2630 99),Z3470⟩,⟨⟨(R u30 Z691 30),Z6061,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7381 u44 44) u108 108),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R Z2827 u56 56),Z3820⟩,⟨⟨Z827,(R (R (R Z6604 u44 44) u104 104) u108 108),Z827,Z827⟩,⟨Z2163,(R (R Z7749 u44 44) u108 108),Z2163,Z2163⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5159,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6914,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2445,Z3298⟩,⟨⟨Z602,(R Z5749 u56 56),Z602,Z602⟩,⟨(R u30 Z1521 30),(R (R Z7230 u88 88) u104 104),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2680,Z3575⟩,⟨⟨Z724,Z6094,Z724,Z724⟩,⟨(R u37 Z1885 37),(R (R Z7446 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2858,Z3883⟩,⟨⟨(R u91 Z967 91),(R (R Z6652 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z2304 101),(R Z7808 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3106 57),(R (R Z4863 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4902 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,Z6769,Z1035,Z1035⟩,⟨(R Z2354 u38 38),Z7836,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3187⟩,⟨⟨Z455,(R Z5189 u56 56),Z455,Z455⟩,⟨(R u91 Z1389 91),Z6944,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2537 u81 81) u97 97),Z3337⟩,⟨⟨Z651,Z5965,Z651,Z651⟩,⟨(R u91 Z1596 91),Z7284,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3692⟩,⟨⟨(R Z776 u71 71),Z6272,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u37 Z1972 37),Z7480,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2939 121),(R Z4760 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5081,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1131 85),Z6843,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2380,Z3245⟩,⟨⟨(R Z506 u66 66),(R (R Z5378 u36 36) u56 56),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1426 91),(R Z7012 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2584,Z3388⟩,⟨⟨(R u30 Z679 30),Z6010,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R Z1658 u88 88) u94 94),Z7357,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,Z2794,Z3776⟩,⟨⟨Z815,(R Z6476 u88 88),Z815,Z815⟩,⟨(R u121 Z2106 121),(R (R (R Z7672 u44 44) u88 88) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2975 121),(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5131,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1222 u8 8),Z6876,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2429,Z3271⟩,⟨⟨(R u91 Z558 91),(R Z5594 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 Z1509 30),Z7032,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2642,Z3509⟩,⟨⟨Z702,(R Z6070 u104 104),Z702,Z702⟩,⟨(R u99 (R Z1812 u97 97) 99),Z7385,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2834,Z3830⟩,⟨⟨(R u82 Z920 82),(R Z6628 u104 104),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z2167 u108 108),Z7759,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z5165,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u82 Z1347 82),(R Z6920 u88 88),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2455,Z3304⟩,⟨⟨Z612,(R Z5776 u36 36),Z612,Z612⟩,⟨(R u30 Z1526 30),(R (R Z7250 u44 44) u108 108),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2688,Z3602⟩,⟨⟨(R u7 Z732 7),Z6172,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u101 Z1892 101),(R Z7462 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2896,(R Z4355 u56 56)⟩,⟨⟨(R u91 Z980 91),Z6700,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2313 101),(R (R Z7820 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3132 121),(R Z4874 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5060,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6783,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2362,Z7843,Z2362,Z2362⟩,Z3201⟩,⟨⟨Z480,Z5214,Z480,Z480⟩,⟨(R u91 Z1393 91),(R Z6977 u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2558,Z3353⟩,⟨⟨(R Z666 u69 69),Z5972,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1606,Z7301,Z1606,Z1606⟩,Z2758,Z3716⟩,⟨⟨Z787,(R Z6320 u104 104),Z787,Z787⟩,⟨(R u101 (R u99 Z1996 99) 101),(R (R (R Z7645 u44 44) u88 88) u108 108),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2943 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5085,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u7 Z1156 7),(R Z6861 u104 104),(R u7 Z1156 7),(R u7 Z1156 7)⟩,Z2388,Z3252⟩,⟨⟨(R Z511 u66 66),Z5457,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1430 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2588,Z3432⟩,⟨⟨(R u30 Z683 30),Z6022,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7371 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2798,Z3799⟩,⟨⟨Z819,(R (R Z6541 u44 44) u108 108),Z819,Z819⟩,⟨Z2135,(R Z7676 u88 88),Z2135,Z2135⟩,(R u121 Z2979 121),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5135,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6901,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2433,Z3283⟩,⟨⟨(R Z587 u44 44),(R Z5648 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u30 Z1513 30),(R (R Z7181 u44 44) u108 108),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2656,Z3542⟩,⟨⟨Z710,(R (R Z6076 u44 44) u108 108),Z710,Z710⟩,⟨(R u99 (R Z1817 u97 97) 99),Z7392,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2841,Z3860⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R Z6632 u44 44) u108 108),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u99 Z2207 99),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R Z3076 u44 44),(R Z4848 u8 8)⟩⟩,⟨⟨⟨Z390,Z5176,Z390,Z390⟩,⟨(R u27 Z1365 27),Z6926,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2465,Z3309⟩,⟨⟨(R Z616 u108 108),(R (R Z5784 u36 36) u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1565 27),(R Z7266 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2695,Z3632⟩,⟨⟨(R u7 Z742 7),(R (R Z6206 u44 44) u108 108),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7467 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R (R Z2911 u88 88) u104 104),(R Z4733 u8 8)⟩,⟨⟨Z995,(R (R Z6724 u44 44) u108 108),Z995,Z995⟩,⟨(R u101 Z2322 101),(R (R Z7824 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3142 121),(R (R Z4885 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5067,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6790,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2369,(R Z3209 u94 94)⟩,⟨⟨Z489,Z5241,Z489,Z489⟩,⟨(R u27 Z1400 27),(R (R Z6994 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2573,Z3373⟩,⟨⟨Z671,Z5992,Z671,Z671⟩,⟨(R u30 Z1621 30),(R (R (R Z7336 u44 44) u88 88) u108 108),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R (R Z2776 u38 38) u56 56),Z3749⟩,⟨⟨Z805,(R (R Z6461 u88 88) u104 104),Z805,Z805⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7661 u88 88) u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2948 57),(R Z4773 u8 8)⟩⟩,⟨⟨⟨Z173,Z5095,Z173,Z173⟩,⟨(R Z1170 u21 21),(R (R Z6866 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2401,Z3260⟩,⟨⟨(R u91 Z541 91),Z5479,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1487 85),Z7022,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2618 u35 35),Z3443⟩,⟨⟨(R u30 Z687 30),Z6038,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1752,(R (R Z7377 u44 44) u108 108),Z1752,Z1752⟩,Z2803,Z3814⟩,⟨⟨Z823,Z6562,Z823,Z823⟩,⟨Z2152,(R (R (R Z7741 u44 44) u104 104) u108 108),Z2152,Z2152⟩,Z2998,(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5151 u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6909 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2438,Z3291⟩,⟨⟨(R Z591 u44 44),(R Z5734 u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u30 Z1517 30),(R Z7194 u104 104),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2674,Z3550⟩,⟨⟨(R Z720 u94 94),Z6080,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1860,(R Z7428 u88 88),Z1860,Z1860⟩,Z2854,Z3868⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R (R Z6640 u44 44) u108 108),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z2276,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2276,Z2276⟩,Z3100,(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R (R Z405 u88 88) u104 104),Z5180,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1380 91),Z6930,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R (R Z2483 u104 104) u108 108),Z3314⟩,⟨⟨Z622,(R Z5849 u56 56),Z622,Z622⟩,⟨(R u27 Z1572 27),(R Z7271 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u37 Z2703 37),Z3639⟩,⟨⟨Z754,(R Z6245 u88 88),Z754,Z754⟩,⟨(R u101 Z1939 101),(R (R Z7471 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2930 121),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R Z1011 u18 18),Z6749,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z2339,(R (R Z7828 u44 44) u108 108),Z2339,Z2339⟩,(R u121 Z3150 121),(R (R Z4890 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4899 u8 8) u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1029 82),Z6761,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z2350 u38 38),Z7833,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u30 Z3173 30)⟩,⟨⟨(R u65 Z441 65),Z5185,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1385 91),Z6940,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2497 57),Z3322⟩,⟨⟨Z645,Z5954,Z645,Z645⟩,⟨(R u91 Z1590 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3689⟩,⟨⟨(R Z772 u71 71),(R (R Z6265 u44 44) u108 108),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u37 Z1960 37),Z7477,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2935 121),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5073,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1115 30),(R Z6840 u104 104),(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2377,Z3234⟩,⟨⟨Z498,Z5361,Z498,Z498⟩,⟨(R u91 Z1423 91),Z6999,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2581,Z3382⟩,⟨⟨Z676,(R (R Z6004 u44 44) u108 108),Z676,Z676⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z7354 u104 104),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z2791,Z3763⟩,⟨⟨Z811,(R (R (R Z6468 u44 44) u88 88) u108 108),Z811,Z811⟩,⟨(R u121 Z2093 121),(R (R (R Z7669 u44 44) u88 88) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2955 57),(R Z4781 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z5111 u56 56),Z185,Z185⟩,⟨Z1203,Z6872,Z1203,Z1203⟩,Z2418,Z3267⟩,⟨⟨(R u91 Z554 91),Z5493,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u30 Z1504 30),Z7027,(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R u99 Z2632 99),Z3475⟩,⟨⟨Z698,Z6062,Z698,Z698⟩,⟨(R u99 Z1799 99),(R (R Z7382 u44 44) u108 108),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2829 u56 56),Z3823⟩,⟨⟨Z828,(R Z6605 u104 104),Z828,Z828⟩,⟨(R Z2164 u108 108),(R (R Z7751 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5161 u56 56),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1307,Z6915,Z1307,Z1307⟩,Z2449,Z3299⟩,⟨⟨Z603,(R (R Z5770 u36 36) u56 56),Z603,Z603⟩,⟨(R u30 Z1522 30),(R (R (R Z7231 u44 44) u88 88) u108 108),(R u30 Z1522 30),(R u30 Z1522 30)⟩,Z2685,Z3577⟩,⟨⟨(R u7 Z726 7),Z6098,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7448,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2886,Z3886⟩,⟨⟨(R u91 Z970 91),Z6664,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z2307 101),(R Z7811 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3112 57),(R (R (R Z4864 u8 8) u36 36) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4903 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u88 88),(R (R Z6772 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2355 u38 38),Z7838,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3195⟩,⟨⟨Z459,Z5190,Z459,Z459⟩,⟨(R u91 Z1390 91),(R Z6972 u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2541,Z3341⟩,⟨⟨Z656,Z5966,Z656,Z656⟩,⟨(R u91 Z1597 91),Z7292,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3694⟩,⟨⟨Z777,Z6278,Z777,Z777⟩,⟨(R u37 (R u7 Z1973 7) 37),Z7481,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u121 Z2940 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5082,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u82 Z1140 82),Z6846,(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2381,Z3246⟩,⟨⟨(R Z507 u66 66),(R Z5379 u36 36),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1427 91),(R Z7014 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u82 Z2585 82),Z3390⟩,⟨⟨Z680,Z6012,Z680,Z680⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7360,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2795,Z3786⟩,⟨⟨Z816,(R Z6481 u88 88),Z816,Z816⟩,⟨(R u121 Z2109 121),(R Z7673 u88 88),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2976 121),(R (R Z4789 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5132,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6877,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2430,Z3274⟩,⟨⟨Z560,Z5601,Z560,Z560⟩,⟨(R u30 Z1510 30),(R Z7176 u88 88),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2647,Z3512⟩,⟨⟨Z704,(R (R Z6073 u44 44) u108 108),Z704,Z704⟩,⟨(R u99 (R Z1813 u97 97) 99),Z7386,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2837,Z3835⟩,⟨⟨(R u82 Z922 82),(R (R Z6629 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z2169 u108 108),Z7760,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R Z3073 u44 44),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z5171,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u82 Z1348 82),Z6922,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R Z2458 u44 44),Z3305⟩,⟨⟨(R Z613 u108 108),(R (R Z5779 u36 36) u56 56),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1553,Z7251,Z1553,Z1553⟩,Z2690,Z3603⟩,⟨⟨(R u7 Z733 7),(R Z6187 u88 88),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u101 Z1895 101),(R Z7463 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2908 u88 88) u104 104),(R Z4539 u56 56)⟩,⟨⟨(R u91 Z982 91),Z6710,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2316 101),(R (R Z7821 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3136 121),(R Z4876 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5061,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z6785 u104 104),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z2365,Z7846,Z2365,Z2365⟩,(R Z3206 u94 94)⟩,⟨⟨Z481,Z5215,Z481,Z481⟩,⟨(R u27 Z1396 27),(R Z6978 u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2563 u18 18),Z3357⟩,⟨⟨(R Z668 u69 69),(R Z5981 u88 88),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1608 30),Z7303,(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2762,Z3742⟩,⟨⟨Z793,(R (R Z6321 u44 44) u108 108),Z793,Z793⟩,⟨(R u101 Z1998 101),(R Z7646 u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2944 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5086,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u7 Z1158 7),(R (R Z6863 u44 44) u108 108),(R u7 Z1158 7),(R u7 Z1158 7)⟩,Z2389,Z3257⟩,⟨⟨(R u27 Z518 27),Z5462,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,(R (R Z7019 u44 44) u108 108),Z1446,Z1446⟩,Z2594,Z3437⟩,⟨⟨Z684,Z6024,Z684,Z684⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7373 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2800,Z3810⟩,⟨⟨Z820,(R (R Z6542 u44 44) u108 108),Z820,Z820⟩,⟨(R Z2140 u44 44),(R Z7678 u88 88),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2980 121),(R Z4800 u8 8)⟩⟩,⟨⟨⟨Z247,Z5137,Z247,Z247⟩,⟨Z1254,Z6902,Z1254,Z1254⟩,Z2434,(R Z3288 u56 56)⟩,⟨⟨(R Z588 u44 44),(R Z5659 u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1514 30),Z7182,(R u30 Z1514 30),(R u30 Z1514 30)⟩,Z2662,Z3545⟩,⟨⟨Z712,Z6077,Z712,Z712⟩,⟨(R u99 Z1847 99),(R Z7424 u88 88),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2842,Z3861⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z6633 u44 44) u108 108),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u99 Z2211 99),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3089,(R (R Z4849 u8 8) u36 36)⟩⟩,⟨⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z5177,(R (R (R Z402 u71 71) u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1377 27),Z6927,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2471,Z3310⟩,⟨⟨(R Z617 u108 108),(R Z5839 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1566 27),(R Z7267 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2696,Z3633⟩,⟨⟨Z747,(R (R Z6208 u44 44) u108 108),Z747,Z747⟩,⟨(R u101 Z1936 101),(R (R Z7468 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2920 57),(R Z4734 u8 8)⟩,⟨⟨Z999,Z6725,Z999,Z999⟩,⟨Z2325,(R (R Z7825 u44 44) u108 108),Z2325,Z2325⟩,(R u121 Z3143 121),(R Z4886 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5069 u56 56),Z88,Z88⟩,⟨Z1095,Z6791,Z1095,Z1095⟩,Z2371,(R Z3210 u94 94)⟩,⟨⟨Z491,(R (R Z5273 u36 36) u56 56),Z491,Z491⟩,⟨(R u27 Z1402 27),Z6995,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u82 Z2574 82),Z3375⟩,⟨⟨Z672,(R Z5997 u104 104),Z672,Z672⟩,⟨(R u30 Z1622 30),(R Z7338 u88 88),(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R (R Z2777 u38 38) u56 56),Z3750⟩,⟨⟨Z806,(R (R Z6462 u88 88) u104 104),Z806,Z806⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7662 u88 88) u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2949 57),(R Z4775 u8 8)⟩⟩,⟨⟨⟨Z174,Z5097,Z174,Z174⟩,⟨(R u85 Z1187 85),(R (R Z6867 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2403,Z3262⟩,⟨⟨(R u91 Z544 91),Z5481,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1489,Z7023,Z1489,Z1489⟩,Z2621,Z3446⟩,⟨⟨(R u30 Z688 30),Z6040,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7378 u44 44) u108 108),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2804,Z3816⟩,⟨⟨Z824,(R (R (R Z6601 u44 44) u104 104) u108 108),Z824,Z824⟩,⟨Z2160,(R Z7742 u104 104),Z2160,Z2160⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4822 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z5152 u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6910 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2439,Z3293⟩,⟨⟨Z592,Z5736,Z592,Z592⟩,⟨(R u30 Z1518 30),Z7196,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2675,Z3551⟩,⟨⟨(R Z721 u94 94),Z6082,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7429 u88 88),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2855,Z3875⟩,⟨⟨Z936,(R (R Z6642 u44 44) u108 108),Z936,Z936⟩,⟨(R u37 Z2278 37),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3101 u108 108),(R Z4857 u8 8)⟩⟩,⟨⟨⟨Z406,Z5181,Z406,Z406⟩,⟨(R u91 Z1381 91),Z6931,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2485 u104 104),Z3315⟩,⟨⟨(R Z639 u5 5),(R Z5869 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1580 91),(R (R Z7273 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 Z2708 37),Z3641⟩,⟨⟨Z757,(R Z6247 u88 88),Z757,Z757⟩,⟨(R u101 Z1940 101),(R (R Z7472 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2931 121),(R Z4751 u8 8)⟩,⟨⟨(R Z1013 u18 18),Z6754,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2341,(R (R Z7829 u44 44) u108 108),Z2341,Z2341⟩,Z3155,(R Z4892 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4900 u8 8) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1030 82),Z6762,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z2351 u38 38),Z7834,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u30 Z3174 30)⟩,⟨⟨(R u65 Z443 65),(R Z5187 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z6942,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2516 121),Z3326⟩,⟨⟨Z647,Z5961,Z647,Z647⟩,⟨(R u91 Z1591 91),Z7281,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2738 101),Z3690⟩,⟨⟨(R Z774 u71 71),(R (R Z6266 u44 44) u108 108),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 Z1961 37),Z7478,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2936 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5076,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z6841 u44 44) u108 108),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,Z2378,Z3237⟩,⟨⟨Z501,(R Z5376 u36 36),Z501,Z501⟩,⟨(R u91 Z1424 91),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u82 Z2582 82),Z3384⟩,⟨⟨(R u30 Z677 30),Z6005,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z7355 u44 44) u108 108),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z2792,Z3764⟩,⟨⟨Z812,(R Z6469 u88 88),Z812,Z812⟩,⟨(R u121 Z2100 121),(R (R (R Z7670 u44 44) u88 88) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2973 121),(R Z4782 u8 8)⟩⟩,⟨⟨⟨Z186,Z5121,Z186,Z186⟩,⟨Z1206,Z6874,Z1206,Z1206⟩,Z2420,Z3268⟩,⟨⟨(R u91 Z555 91),(R Z5504 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1507 30),Z7028,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u99 Z2636 99),Z3477⟩,⟨⟨Z699,Z6063,Z699,Z699⟩,⟨(R u99 Z1800 99),Z7383,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R Z2830 u56 56),Z3824⟩,⟨⟨Z829,(R Z6614 u104 104),Z829,Z829⟩,⟨(R Z2165 u108 108),(R (R Z7752 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4839 u8 8) u36 36)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5162,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u30 Z1319 30),Z6916,(R u30 Z1319 30),(R u30 Z1319 30)⟩,Z2450,Z3300⟩,⟨⟨Z605,(R Z5774 u36 36),Z605,Z605⟩,⟨(R u30 Z1524 30),(R Z7233 u88 88),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2686,Z3579⟩,⟨⟨Z728,Z6100,Z728,Z728⟩,⟨(R u101 Z1889 101),Z7451,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2887,Z3891⟩,⟨⟨(R u91 Z971 91),Z6666,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z2310 101),(R (R Z7818 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3117 57),(R (R Z4865 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z4962 u56 56),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1070 85),Z6773,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2358,Z7840,Z2358,Z2358⟩,Z3196⟩,⟨⟨Z472,Z5191,Z472,Z472⟩,⟨(R u91 Z1391 91),(R (R (R Z6975 u44 44) u88 88) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2547,Z3351⟩,⟨⟨Z657,Z5968,Z657,Z657⟩,⟨(R u91 Z1598 91),Z7297,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3696⟩,⟨⟨Z783,Z6284,Z783,Z783⟩,⟨(R u37 (R u7 Z1974 7) 37),Z7482,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u121 Z2941 121),(R Z4762 u8 8)⟩⟩,⟨⟨⟨Z141,Z5083,Z141,Z141⟩,⟨Z1148,Z6847,Z1148,Z1148⟩,Z2382,Z3247⟩,⟨⟨(R Z509 u66 66),(R Z5399 u56 56),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1428 91),(R (R Z7016 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u82 Z2586 82),Z3415⟩,⟨⟨(R u30 Z681 30),Z6014,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1712,Z7361,Z1712,Z1712⟩,Z2796,Z3787⟩,⟨⟨Z817,(R Z6483 u88 88),Z817,Z817⟩,⟨(R Z2112 u97 97),(R Z7674 u88 88),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2977 121),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5133,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6879,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2431,Z3276⟩,⟨⟨Z565,(R Z5604 u56 56),Z565,Z565⟩,⟨(R u30 Z1511 30),Z7178,(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2649,Z3514⟩,⟨⟨Z706,(R (R Z6074 u44 44) u108 108),Z706,Z706⟩,⟨(R u99 (R Z1814 u97 97) 99),Z7387,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2839,Z3854⟩,⟨⟨(R u82 Z924 82),(R (R Z6630 u44 44) u108 108),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z2170,Z7761,Z2170,Z2170⟩,Z3074,(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z5172,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u82 Z1353 82),(R Z6924 u104 104),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R Z2460 u44 44),Z3306⟩,⟨⟨(R Z614 u108 108),(R Z5780 u36 36),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1559 27),Z7256,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2692,Z3613⟩,⟨⟨Z737,(R Z6188 u88 88),Z737,Z737⟩,⟨(R u101 Z1896 101),(R Z7464 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2909 u88 88) u104 104),(R Z4635 u56 56)⟩,⟨⟨(R Z985 u81 81),Z6721,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z2317 101),(R (R Z7822 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3137 121),(R (R Z4879 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5065,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6786 u44 44) u108 108),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2367,(R Z3207 u94 94)⟩,⟨⟨Z484,(R Z5218 u56 56),Z484,Z484⟩,⟨(R u27 Z1398 27),(R Z6979 u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2570,Z3359⟩,⟨⟨(R Z669 u69 69),(R Z5982 u88 88),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1618 30),(R Z7333 u88 88),(R u30 Z1618 30),(R u30 Z1618 30)⟩,Z2771,Z3743⟩,⟨⟨Z796,(R (R Z6322 u44 44) u108 108),Z796,Z796⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7647 u88 88),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2945 121),(R Z4767 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5092 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u7 Z1167 7),(R (R Z6864 u44 44) u108 108),(R u7 Z1167 7),(R u7 Z1167 7)⟩,Z2392,Z3258⟩,⟨⟨(R u27 Z522 27),Z5474,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,(R (R Z7020 u44 44) u108 108),Z1447,Z1447⟩,(R Z2615 u35 35),Z3439⟩,⟨⟨(R u30 Z685 30),Z6028,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R Z1737 u38 38),(R Z7375 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2801,Z3811⟩,⟨⟨Z821,(R (R Z6543 u44 44) u108 108),Z821,Z821⟩,⟨Z2148,(R Z7679 u88 88),Z2148,Z2148⟩,(R u121 Z2981 121),(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z5144 u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6905 u88 88),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2435,(R Z3289 u56 56)⟩,⟨⟨(R Z589 u44 44),(R Z5703 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u30 Z1515 30),Z7185,(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R (R Z2670 u36 36) u56 56),Z3546⟩,⟨⟨Z715,Z6078,Z715,Z715⟩,⟨(R u99 Z1848 99),(R (R Z7426 u88 88) u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2850,Z3863⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R (R Z6634 u44 44) u108 108),(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨(R u99 Z2214 99),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u99 Z2214 99),(R u99 Z2214 99)⟩,Z3096,(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),Z5178,(R (R (R Z403 u71 71) u88 88) u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1378 91),Z6928,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2477,Z3311⟩,⟨⟨Z618,(R Z5847 u56 56),Z618,Z618⟩,⟨(R u27 Z1570 27),(R Z7268 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2699,Z3635⟩,⟨⟨Z751,Z6218,Z751,Z751⟩,⟨(R u101 Z1937 101),(R (R Z7469 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2921 57),(R Z4740 u8 8)⟩,⟨⟨Z1006,Z6726,Z1006,Z1006⟩,⟨Z2329,(R (R Z7826 u44 44) u108 108),Z2329,Z2329⟩,(R u121 Z3144 121),(R Z4887 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5070,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1109 30),(R (R (R Z6822 u44 44) u88 88) u108 108),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2374,Z3211⟩,⟨⟨Z492,(R Z5294 u56 56),Z492,Z492⟩,⟨(R u27 Z1403 27),Z6996,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u82 Z2577 82),Z3376⟩,⟨⟨Z673,(R Z5998 u104 104),Z673,Z673⟩,⟨Z1626,(R Z7339 u88 88),Z1626,Z1626⟩,(R (R Z2779 u38 38) u56 56),Z3756⟩,⟨⟨Z808,(R (R Z6463 u88 88) u104 104),Z808,Z808⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7664 u88 88) u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2951 57),(R Z4776 u8 8)⟩⟩,⟨⟨⟨Z175,(R Z5098 u56 56),Z175,Z175⟩,⟨(R u85 Z1189 85),(R (R Z6868 u44 44) u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2406,Z3263⟩,⟨⟨(R u91 Z546 91),Z5487,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1493 85),Z7024,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u99 Z2623 99),Z3465⟩,⟨⟨Z689,(R Z6054 u88 88),Z689,Z689⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z7379 u44 44) u108 108),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2805,Z3817⟩,⟨⟨Z825,(R (R (R Z6602 u44 44) u104 104) u108 108),Z825,Z825⟩,⟨Z2161,(R Z7745 u104 104),Z2161,Z2161⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4828 u8 8) u36 36)⟩⟩,⟨⟨⟨Z287,(R Z5154 u36 36),Z287,Z287⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6911,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2443,Z3294⟩,⟨⟨Z593,(R Z5747 u56 56),Z593,Z593⟩,⟨(R u30 Z1519 30),Z7200,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2677,Z3568⟩,⟨⟨(R Z722 u94 94),Z6084,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u37 Z1879 37),(R Z7431 u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2856,Z3880⟩,⟨⟨(R u27 Z941 27),(R (R Z6645 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z2285 37),(R Z7803 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3102 u108 108),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5182,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1382 91),(R Z6934 u88 88),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R (R Z2486 u104 104) u108 108),Z3316⟩,⟨⟨(R Z640 u5 5),(R Z5870 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1584 91),(R (R Z7274 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3661⟩,⟨⟨Z760,(R Z6248 u88 88),Z760,Z760⟩,⟨(R u101 Z1941 101),Z7474,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2932 121),(R Z4752 u8 8)⟩,⟨⟨(R u82 Z1018 82),(R (R Z6757 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2342,(R (R Z7830 u44 44) u108 108),Z2342,Z2342⟩,Z3158,(R (R Z4894 u8 8) u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23441 ok23441)
