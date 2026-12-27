import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 891820483057057852) (lf 57349)) (node (lf 125906229436579) (lf 1008911878976176192) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 98417296883748) (lf 1859779) (lf 1859779)) (node (lf 1099004218327990436) (lf 792711605111881742) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 40134926082057) (lf 3359067) (lf 1071978764487606352) (lf 40134926082057)) (node (lf 59926403964941) (lf 1135032463510175844) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465167) (lf 15972810803) (lf 5436465167) (lf 5436465167)) (node (lf 8657952817) (lf 990873288056471572) (lf 8657952817) (lf 8657952817))) (node (node (lf 5704687637) (lf 963853892469833752) (lf 5704687637) (lf 5704687637)) (node (lf 483379) (lf 7084387492795500675124) (lf 483379) (lf 483379)) (node (lf 14430150809) (lf 8191246156226359771144) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 8707745992987516633114) (lf 17249018101) (lf 17249018101))) (node (node (lf 499725) (lf 1035935128222482476) (lf 499725) (lf 499725)) (node (lf 137451705688242) (lf 891789696731340812) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690001951) (lf 792710505600253964) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083937) (lf 9445795905419894161444) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1204363) (lf 3391797) (lf 17180917820) (lf 1204363)) (node (lf 2751782947) (lf 1008916280780783688) (lf 2751782947) (lf 2751782947)) (node (lf 98531217785703672605851654) (lf 140749501890602) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 8707745986390446866446) (lf 8255299691) (lf 8255299691))) (node (node (lf 106507) (lf 3195245) (lf 140753327095916) (lf 106507)) (node (lf 129754184655012) (lf 9150395792063801491480) (lf 129754184655012) (lf 129754184655012)) (node (lf 5839167571) (lf 8781280757807751200776) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 9445624759837960749076) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 837756396606275614) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319124) (lf 9298185936127558189114) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711753881) (lf 8781713103371979554824) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 122056126218266) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 1035935128356700206) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723839311925) (lf 1062926485860220940) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 8191246158425383026700) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358969537) (lf 1062957271447273514) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 9445723865418042146884) (lf 4630683653)) (node (lf 31339370061861) (lf 1026937272601968724) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 2023484) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900350637) (lf 129751902421006) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 81605370723245044522893318) (lf 3424633) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 8412490009113151242280) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308438262509879316) (lf 8781316786604770230280) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 738675005310926874) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893333) (lf 1144001176099864606) (lf 10268893333) (lf 10268893333)) (node (lf 2023575) (lf 9372081002112122585152) (lf 2023575) (lf 2023575)) (node (lf 104576584825608357357961242) (lf 8781316788803793485836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 1153011673150603300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362330137) (lf 1008913530995081268) (lf 4362330137) (lf 4362330137)) (node (lf 8523341855) (lf 999877190588547086) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 140746884644876) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 15972810794) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 122059079008326) (lf 4764803079)) (node (lf 828759099802157192) (lf 1135024766928781398) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794243) (lf 135802974240838) (lf 1794243) (lf 1794243)) (node (lf 8523735143) (lf 8191093040436098662420) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 9150395803058917769260) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 1062924286098227208) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 8191147086930162090010) (lf 16443547829) (lf 16443547829))) (node (node (lf 981871590588432522) (lf 1116999921246863400) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 98415417835528) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 738667310071709708) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887615) (lf 107763145932836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528088969251) (lf 963872584167505978) (lf 55528088969251) (lf 55528088969251)) (node (lf 8657575985) (lf 12013699092) (lf 8657575985) (lf 8657575985)) (node (lf 64328745918533) (lf 693632413309550606) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244303) (lf 108863462883376) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3424553) (lf 1071964470836232252) (lf 286739)) (node (lf 125906229469349) (lf 1035935129564659776) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 990890335318802468) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 8707655914397899292686) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205152083657170950) (lf 3277151) (lf 122060555403356) (lf 9740205152083657170950)) (node (lf 33538393350157) (lf 1117019164512288870) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 1153057310265835630) (lf 7449862223) (lf 7449862223)) (node (lf 7315529777) (lf 7305793440084505690132) (lf 7315529777) (lf 7315529777))) (node (node (lf 810731505810817156) (lf 1026927927625547800) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 7379562419573154644020) (lf 1532083) (lf 1532083)) (node (lf 16711868617) (lf 9127460872) (lf 16711868617) (lf 16711868617)) (node (lf 2056315) (lf 108861986488346) (lf 2056315) (lf 2056315))) (node (node (lf 6241296397) (lf 1135014320024813612) (lf 6241296397) (lf 6241296397)) (node (lf 35738222026805) (lf 76971183071244) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 8781442889593360089100) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590849) (lf 11811553322) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597587) (lf 3408183) (lf 108864805060676) (lf 1597587)) (node (lf 11342766243) (lf 1035937878545055816) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 16577331248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 108861181181966) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 26941189349391) (lf 6862963501421172195358) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430150867) (lf 6493893499862860808200) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 1071938082557263892) (lf 2007219) (lf 2007219))) (node (node (lf 10671546515) (lf 954849991749959710) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 9150485886046581620800) (lf 1515699) (lf 1515699)) (node (lf 1117010369560772760) (lf 639588118269378572) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 129752707727386) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 1144009972192886830) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810925) (lf 1112519959240359948) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 999876089399083020) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224555201) (lf 13288128554) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 129755526299716) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 1117009268907638868) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876623) (lf 107764152664132) (lf 876623) (lf 876623)) (node (lf 130307497500845) (lf 9445804900524521013262) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600842271574514024582) (lf 3539321) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 7084387486198430908456) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 693629114774667272) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 8707601877799440515098) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393365) (lf 878300894658461736) (lf 12416393365) (lf 12416393365)) (node (lf 3825639465) (lf 9371972920119112007752) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 7231817308207136849932) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606975708) (lf 8117360116132747804708) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 794649) (lf 1035935128759353396) (lf 794649) (lf 794649)) (node (lf 17114341567) (lf 16577052686) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 6493920524759159963662) (lf 6913040483) (lf 6913040483)) (node (lf 3383707) (lf 11811651632) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 129755660517446) (lf 9597689991)) (node (lf 90068884532267570048622602) (lf 1026943873429831776) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1925259) (lf 1466448) (lf 1925259) (lf 1925259)) (node (lf 140203773485231) (lf 81369229508628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 711652313336627224) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 9150422824656682041388) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248672278) (lf 96766150443016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040503) (lf 882790193923850266) (lf 1040503) (lf 1040503))) (node (node (lf 221205) (lf 1144021519011135528) (lf 221205) (lf 221205)) (node (lf 12416524441) (lf 1112497968739041288) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928845) (lf 8707601870102859120652) (lf 123709890928845) (lf 123709890928845)) (node (lf 9445881521099734106302) (lf 8707755005684329529380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894308389) (lf 1035935129162006586) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624272048) (lf 1071938082557026324) (lf 106115624272048) (lf 106115624272048)) (node (lf 13134604257418382426148) (lf 9445426598155821203470) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391763) (lf 1071953475720052784) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 655420) (lf 1138821)) (node (lf 125906229436549) (lf 1135014321366990912) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 108856349188138) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 999877188910546958) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13490004103) (lf 3375461) (lf 130856648556636) (lf 13490004103)) (node (lf 59927477723173) (lf 1135043458626453624) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714439) (lf 6051162634893771505672) (lf 16040714439) (lf 16040714439)) (node (lf 1657395038864932912) (lf 8707745989688981749780) (lf 1657395038864932912) (lf 1657395038864932912))) (node (node (lf 954862087049461892) (lf 1116999920173121560) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661720085) (lf 9298023803242437673012) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950549) (lf 8707854069482969071624) (lf 16711950549) (lf 16711950549)) (node (lf 8523833451) (lf 990876586591518746) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080595983) (lf 864786795295408174) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504365) (lf 990868891822161932) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 9395732492) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658034785) (lf 120952453562410) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 872488965) (lf 3391803) (lf 990899676335702084) (lf 872488965)) (node (lf 15503515811) (lf 1135017070347386952) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 135802839924796) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 1062927584633421838) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988890263601156) (lf 3482023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 25841409253391) (lf 7379562407478526738462) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 6051198663690790535176) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 122055723565076) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 1008893187278503966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 9150539929242110165056) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 8781289767206029213708) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658288700) (lf 9445795899922336022554) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999886538786652302) (lf 878307492533633076) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592315) (lf 806234502782550030) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 8191345237617185357836) (lf 6510338129) (lf 6510338129)) (node (lf 9482770506747171569856) (lf 655402) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 9445804930211334963268) (lf 13221601413)) (node (lf 92919941079177) (lf 1144030866671910996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679555) (lf 999906881429028932) (lf 1679555) (lf 1679555)) (node (lf 1067481769849749676) (lf 693635711844433940) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879424137) (lf 3391869) (lf 11879424137) (lf 11879424137)) (node (lf 1071961176731410574) (lf 8265096200508301541416) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804037) (lf 7305649318299359805448) (lf 14832804037) (lf 14832804037)) (node (lf 16980582645) (lf 882790193923702810) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959676955) (lf 900827139132686376) (lf 3959676955) (lf 3959676955)) (node (lf 4362543129) (lf 9372063005305799114848) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 8191048000041778364428) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 882795691481989156) (lf 2089087) (lf 2089087))) (node (node (lf 2885984291) (lf 1135014320561684532) (lf 2885984291) (lf 2885984291)) (node (lf 12819226783) (lf 98416223141908) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 8191020979543525720078) (lf 15504023779) (lf 15504023779)) (node (lf 3326217) (lf 882802289357127728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3473749) (lf 9445795924111591833670) (lf 10134610055)) (node (lf 33538393350187) (lf 1135030260728823904) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758931085) (lf 14764703795) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983726) (lf 7231916391796985692180) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 878300893584719896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702697) (lf 9371810775139363586092) (lf 11879702697) (lf 11879702697)) (node (lf 14967038151) (lf 891787497708158984) (lf 14967038151) (lf 14967038151)) (node (lf 2089207) (lf 1062934181703024666) (lf 2089207) (lf 2089207))) (node (node (lf 1812111373) (lf 878304193461829676) (lf 1812111373) (lf 1812111373)) (node (lf 1531963) (lf 16577003528) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329612) (lf 76969840820236) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2105473) (lf 999889283538616356) (lf 2105473) (lf 2105473))) (node (node (lf 88255274378863047984037892) (lf 1144016569262653498) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 882803943590625306) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 125909316706469) (lf 738668409583337486) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490073) (lf 8781641067768174051376) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 14898937916) (lf 1138823)) (node (lf 8412526037914533249156) (lf 954873085252239432) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 122057803939882) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 7305793436785970806798) (lf 1925227) (lf 1925227))) (node (node (lf 11342651529) (lf 3424615) (lf 140752387571806) (lf 11342651529)) (node (lf 130304007577765) (lf 1144052856904466556) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714383) (lf 630578719991365640) (lf 16040714383) (lf 16040714383)) (node (lf 1007699) (lf 8191246162823429537812) (lf 1007699) (lf 1007699))) (node (node (lf 5838675991) (lf 1144021517937393688) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 9150449853951027707962) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852185) (lf 8707863076682223829000) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 1071941381092147226) (lf 16980599003) (lf 16980599003))) (node (node (lf 6375596047) (lf 963865987097739310) (lf 6375596047) (lf 6375596047)) (node (lf 68723570860077) (lf 12013633548) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 107761535320076) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002361) (lf 891820483057057834) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1071964470836330564) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1144024269602144328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 135804450734140) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 122055320911886) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 9150449838557864919070) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132995625029) (lf 8117233999950018412552) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 130851816718356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31337759285257) (lf 1116979578335592478) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564839) (lf 9298167925027583557696) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 8117234002149041668108) (lf 8255168603) (lf 8255168603)) (node (lf 141304224768221) (lf 891802890870800420) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341791) (lf 891811142040076302) (lf 4228341791) (lf 4228341791)) (node (lf 8657838173) (lf 122055186694156) (lf 8657838173) (lf 8657838173)) (node (lf 3162371) (lf 1071977664975962154) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 1071965570347958342) (lf 7231862348606289805445)) (node (lf 6789194545579406164104) (lf 1035945575126450262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 16577495108) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 8707556838504631844884) (lf 1957999) (lf 1957999))) (node (node (lf 11812323468) (lf 3359103) (lf 11812323468) (lf 11812323468)) (node (lf 26941189365801) (lf 6862999537914772619308) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295802005) (lf 792708304429465608) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 7231916395095520575514) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957989897410068490) (lf 1008913530189774888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639513) (lf 806222407751811080) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 738667307521572876) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138711704186634616894) (lf 1062939679261163556) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 4362592305) (lf 98416223453204) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 6051225688587089690638) (lf 15772442787) (lf 15772442787)) (node (lf 3293453) (lf 8781532981377116962864) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 1062970465587003472) (lf 13356032135)) (node (lf 24741897609229) (lf 1035953271707844708) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1071977665580089436) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 8191147083631627206676) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46730922074131) (lf 900803497686532120) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460909) (lf 7084360467899201519662) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 1071931485487333384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756623476) (lf 882790194729222170) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 6241624091) (lf 900827139401121836) (lf 6241624091) (lf 6241624091)) (node (lf 94905178124558541550665770) (lf 76969840893964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232471756) (lf 9395585036) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70927023841345) (lf 122056797306916) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517145063587) (lf 954868683447631936) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 10335739930) (lf 581699) (lf 581699)) (node (lf 134705543946405) (lf 891790796242894862) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277089) (lf 129754184122416) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 990899676335603772) (lf 286725)) (node (lf 99517413531813) (lf 1008913531800387648) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 98417297031204) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 8117360104038119899150) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740061028098481635332) (lf 3539291) (lf 15838576720) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 1144039659006836836) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 15973376110) (lf 6375989319) (lf 6375989319)) (node (lf 7449747505) (lf 9932603412) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516071190675) (lf 963877532842246168) (lf 99516071190675) (lf 99516071190675)) (node (lf 417827) (lf 8264979113515059462196) (lf 417827) (lf 417827)) (node (lf 15101255881) (lf 108860778528776) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 8781532969282489057306) (lf 16712114361) (lf 16712114361))) (node (node (lf 761869) (lf 1116987274916986924) (lf 761869) (lf 761869)) (node (lf 1126004372998078618) (lf 891811141905858572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 8191147079233580695564) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658083905) (lf 9445804912619148918820) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1335435) (lf 3506485) (lf 1153051255569743932) (lf 1335435)) (node (lf 3154452519) (lf 1026930675532202056) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 1112497971423395888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 8781532962685419290638) (lf 7449960491) (lf 7449960491))) (node (node (lf 122891) (lf 3244397) (lf 140753461313646) (lf 122891)) (node (lf 129754184654988) (lf 7822284261949826400280) (lf 129754184654988) (lf 129754184654988)) (node (lf 6107603027) (lf 9445363544462503018504) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 990873288056635412) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 864777999202385950) (lf 10671562903) (lf 10671562903)) (node (lf 1098977826827436180) (lf 7822320312737077985344) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867253227720) (lf 9445804897225986129928) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846250171) (lf 8707863086577828479002) (lf 16846250171) (lf 16846250171))) (node (node (lf 87421577519247) (lf 1116999921649516590) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311917) (lf 1112518859728715788) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 108861046964236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358772929) (lf 1071964470836232234) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 122058944790596) (lf 4630814725)) (node (lf 26940786647049) (lf 1026937276360065108) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 129749620326451) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 130851414065166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 131404458762415) (lf 6862999535715749363752) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308434414017740820) (lf 6493947543058389352456) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 738675006653104154) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 878296496611885096) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361316282518) (lf 9371900862525073948744) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 6051225687487578062860) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527069) (lf 7231916400593078714404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509813785) (lf 1026919680415924276) (lf 6509813785) (lf 6509813785)) (node (lf 12953575611) (lf 9529876494) (lf 12953575611) (lf 12953575611)) (node (lf 17248821469) (lf 9445795892225754628108) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 17180917802) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 8707863110767084290118) (lf 1543626759)) (node (lf 32438747504683) (lf 1144031962425442390) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925315) (lf 13289021510) (lf 1925315) (lf 1925315)) (node (lf 7449927727) (lf 90169885884436) (lf 7449927727) (lf 7449927727))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703017) (lf 9297969755648862617644) (lf 3288703017) (lf 3288703017)) (node (lf 9003002017000365523092) (lf 1071931485487185928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 96767358402586) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983952621706) (lf 1134999474403246120) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953526441) (lf 1112485874110955528) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 8117306059743079727116) (lf 123709890978005) (lf 123709890978005)) (node (lf 140204578824415) (lf 8707745998485074772004) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528357404707) (lf 1008908580441292858) (lf 55528357404707) (lf 55528357404707)) (node (lf 96718788228421268288241712) (lf 9933086740) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 59930162274341) (lf 8191048001141289992206) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260687) (lf 8781541988576371720240) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3457321) (lf 990900775847247932) (lf 548899)) (node (lf 125905424130181) (lf 1116998270033264704) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 12013830180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012121219110) (lf 8781442890692871716878) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9740205152083657170948) (lf 3318163) (lf 8781650099156684619868) (lf 9740205152083657170948)) (node (lf 59927477755949) (lf 1135033563021803622) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 5239505895649074839560) (lf 6375989263) (lf 6375989263)) (node (lf 8657707057) (lf 882786896194338836) (lf 8657707057) (lf 8657707057))) (node (node (lf 954846693886673028) (lf 1035911486507892760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466531) (lf 7822284277342989189172) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 1062924286098538504) (lf 14430052505) (lf 14430052505)) (node (lf 8523849851) (lf 8707755000186771390490) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241624085) (lf 1144008872681259052) (lf 6241624085) (lf 6241624085)) (node (lf 35738222026797) (lf 76973800554508) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 882782497342455820) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658067553) (lf 1062946276330831914) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597603) (lf 3424567) (lf 8707755023276515573828) (lf 1597603)) (node (lf 11745435815) (lf 1117002668079775816) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 1112518862144634928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 8707754993589701623822) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171595) (lf 3375473) (lf 1171595) (lf 1171595)) (node (lf 61026184060971) (lf 8412490003615593103390) (lf 61026184060971) (lf 61026184060971)) (node (lf 14698586323) (lf 78074452492296) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 1153002877057892372) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 954870333990141982) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 9298059838636526469184) (lf 1564857) (lf 1564857)) (node (lf 1117015867253129368) (lf 8190993956846249820172) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889361469) (lf 130852219371546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218043535) (lf 1144021519413788718) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389107765) (lf 806225706689396750) (lf 8389107765) (lf 8389107765)) (node (lf 70925010329693) (lf 9395896332) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956119745) (lf 1062958370958917674) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 130855037943876) (lf 13221568645)) (node (lf 10920724719606218145800) (lf 1135023663659057236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876635) (lf 135802840023108) (lf 876635) (lf 876635)) (node (lf 139104127393965) (lf 6493947549655459119124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722761) (lf 3187075) (lf 9597722761) (lf 9597722761)) (node (lf 855780697969049742) (lf 7379535391378320605224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916693) (lf 84671522357256) (lf 14295916693) (lf 14295916693)) (node (lf 7852564565) (lf 9445471640749164757018) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393353) (lf 864783496760524840) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 9371981927318366765128) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 7305604284502109274124) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609606910172) (lf 8191147092427720228900) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 794689) (lf 1116991672963498036) (lf 794689) (lf 794689)) (node (lf 12819325103) (lf 1062947927880466446) (lf 12819325103) (lf 12819325103)) (node (lf 7181475939) (lf 666610814203101198) (lf 7181475939) (lf 7181475939)) (node (lf 3178761) (lf 1062946276330930224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 130855172161606) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 1035951072684589152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478226382986) (lf 2023504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773452463) (lf 999880487445282836) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 878288798956634136) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 9297996777246626889772) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 8707655911099364409352) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974951) (lf 891797393312808986) (lf 974951) (lf 974951))) (node (node (lf 221197) (lf 878297596391964716) (lf 221197) (lf 221197)) (node (lf 16711622825) (lf 135798813491208) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 8781388846397831544844) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099733975230) (lf 8781541981979301953572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 1116999922454822970) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 806234503587856410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604257418382180388) (lf 738668407033200654) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522835) (lf 8191345257408394657840) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 129749620490300) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1144019867797536832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 108863664209962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 9529950222) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 110511187370119) (lf 3391845) (lf 140752253354076) (lf 110511187370119)) (node (lf 59926403915789) (lf 1144050654123114616) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 630578717441228808) (lf 13893165199) (lf 13893165199)) (node (lf 1007733) (lf 8781532965983954173972) (lf 1007733) (lf 1007733))) (node (node (lf 954862087250813060) (lf 1134990678310223896) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93091568025198314593337380) (lf 9371810779537410097204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239449) (lf 8781641045777941495816) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 999883785980477466) (lf 8523833403) (lf 8523833403))) (node (node (lf 6375596059) (lf 878307492130979886) (lf 6375596059) (lf 6375596059)) (node (lf 4094124085) (lf 1112510063635562508) (lf 4094124085) (lf 4094124085)) (node (lf 123710025097375) (lf 1062926485121630220) (lf 123710025097375) (lf 123710025097375)) (node (lf 8658034753) (lf 491562) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 999906875724660804) (lf 1409359877)) (node (lf 11745419399) (lf 1144024264971190283) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 108863664209980) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1152999578523009038) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 3359091) (lf 11610988677) (lf 11610988677)) (node (lf 34637770743823) (lf 7822284265248361283614) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698569875) (lf 666607515668217864) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 8707863083279293595668) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1008893184392585246) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 8265105220901695832128) (lf 1564851) (lf 1564851)) (node (lf 6241869907) (lf 5682263784414951669772) (lf 6241869907) (lf 6241869907)) (node (lf 114852675792889672121417788) (lf 9445804907121590779930) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581552459926) (lf 900818890849321012) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 98415820488718) (lf 4362592303) (lf 4362592303)) (node (lf 8657838175) (lf 120955675049996) (lf 8657838175) (lf 8657838175)) (node (lf 1157564759124213952) (lf 140746078945322) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 999907975236288582) (lf 11074183301)) (node (lf 101716705222821) (lf 1008923973604081750) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 1112511166905303108) (lf 1794253) (lf 1794253)) (node (lf 1135037413930401964) (lf 8117261028144852451348) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96766553849992) (lf 3416479) (lf 96766553849992) (lf 96766553849992)) (node (lf 8781505959783715618958) (lf 9298113868637915480104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482325) (lf 90169080578056) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 84667764391962) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959644179) (lf 954870334661230632) (lf 3959644179) (lf 3959644179)) (node (lf 8120705081) (lf 9372081032898448162936) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 84671790792716) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 891802890870947876) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2886000675) (lf 1144013270727770164) (lf 2886000675) (lf 2886000675)) (node (lf 17114325167) (lf 98416223289364) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 81373390077966) (lf 15772459235) (lf 15772459235)) (node (lf 3178765) (lf 8117450194722365145136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 9445804931310846591046) (lf 11208351879)) (node (lf 26941055131661) (lf 1135030264486920288) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906611405) (lf 14765416540) (lf 15906611405) (lf 15906611405)) (node (lf 1076488969238724782) (lf 7305703368091958116372) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1220629) (lf 837753102903230488) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 8412616112101741101100) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 990866690986704904) (lf 14967038103) (lf 14967038103)) (node (lf 2023655) (lf 1071941381091983386) (lf 2023655) (lf 2023655))) (node (node (lf 4093861909) (lf 864785695783780396) (lf 4093861909) (lf 4093861909)) (node (lf 34638710399019) (lf 806222408020246540) (lf 34638710399019) (lf 34638710399019)) (node (lf 1135030266232520916) (lf 882782497342308364) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70927023841401) (lf 11006509092) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274414894044026257412) (lf 1144021520219095098) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441873584) (lf 990890334647713818) (lf 140750441873584) (lf 140750441873584)) (node (lf 134706081079493) (lf 8191093037137563779086) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195163) (lf 122057602613296) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1062971565098647612) (lf 1204359)) (node (lf 8412526040113556504708) (lf 963880280748900424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 1466410) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 882783597659455502) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490135177) (lf 3457383) (lf 9445795937305731367006) (lf 13490135177)) (node (lf 130304007577741) (lf 6346436649659320827928) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 8190984947447971807240) (lf 5436465225) (lf 5436465225)) (node (lf 1007667) (lf 108861583835156) (lf 1007667) (lf 1007667))) (node (node (lf 5838659603) (lf 756691608145297438) (lf 5838659603) (lf 5838659603)) (node (lf 134702322458773) (lf 9298023806540972556346) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950537) (lf 129751499767816) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 1153006175592775706) (lf 16980598971) (lf 16980598971))) (node (node (lf 6375858207) (lf 963877534318641198) (lf 6375858207) (lf 6375858207)) (node (lf 8389107771) (lf 9396215820) (lf 8389107771) (lf 8389107771)) (node (lf 9371954918371161194702) (lf 8707745985290935238668) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002337) (lf 990899676335603754) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 120959433146436) (lf 2483134469)) (node (lf 1384489) (lf 963886877818667092) (lf 1384489) (lf 1384489)) (node (lf 1477220814650114056) (lf 122057803939900) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8389500973) (lf 8707863079980758712334) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 91277957943850287122137102) (lf 9371846796239801221150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 8191020976244990836744) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 140747421515796) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 1116999920575774750) (lf 3825410057) (lf 3825410057)) (node (lf 1564823) (lf 9371954901322555981888) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 8191020978444014092300) (lf 6376087579) (lf 6376087579)) (node (lf 139105067180253) (lf 90165322530852) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 253977) (lf 963869285632622644) (lf 253977) (lf 253977)) (node (lf 8523341883) (lf 1112497969141694478) (lf 8523341883) (lf 8523341883)) (node (lf 8657838161) (lf 8707863078881247084556) (lf 8657838161) (lf 8657838161)) (node (lf 3195139) (lf 14898937898) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3244363) (lf 120959567364166) (lf 1105927)) (node (lf 828759099802173604) (lf 1117010364661170262) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794255) (lf 1062957276212330564) (lf 1794255) (lf 1794255)) (node (lf 7449960551) (lf 9445426601454356086804) (lf 7449960551) (lf 7449960551))) (node (node (lf 11812323464) (lf 3383707) (lf 11812323464) (lf 11812323464)) (node (lf 3288719405) (lf 7084360466799689891884) (lf 3288719405) (lf 3288719405)) (node (lf 16443416725) (lf 74770817564680) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 7305703371390492999706) (lf 16980549845) (lf 16980549845))) (node (node (lf 102815008776339) (lf 1026913083346157608) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 806225706286743560) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 6493992581253686394892) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985967) (lf 1071946878650122276) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15235080355) (lf 900822189384204346) (lf 15235080355) (lf 15235080355)) (node (lf 4362575921) (lf 990890334245060628) (lf 4362575921) (lf 4362575921)) (node (lf 8634112179769926238370) (lf 6493947546356924235790) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326221) (lf 891809488611885104) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 1071977664975962192) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 1117018061242564708) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465223) (lf 16577708126) (lf 5436465223) (lf 5436465223)) (node (lf 7449976913) (lf 96766955749396) (lf 7449976913) (lf 7449976913))) (node (node (lf 3556974613) (lf 900827138058944536) (lf 3556974613) (lf 3556974613)) (node (lf 12953460905) (lf 7084387489496965791790) (lf 12953460905) (lf 12953460905)) (node (lf 15101255893) (lf 107761266884616) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259515448) (lf 8117450182627737239578) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 172045) (lf 1008900883859898412) (lf 172045) (lf 172045)) (node (lf 94905178124558541550665754) (lf 76973800390668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 1062926485121482764) (lf 1826911) (lf 1826911)) (node (lf 8658083961) (lf 8707863092075386617892) (lf 8658083961) (lf 8658083961))) (node (node (lf 125905424130211) (lf 954870336271843392) (lf 125905424130211) (lf 125905424130211)) (node (lf 1614019) (lf 16577151002) (lf 1614019) (lf 1614019)) (node (lf 1099008066820260036) (lf 999877188910399502) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178789) (lf 130853695766576) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286727) (lf 3375401) (lf 13153894460) (lf 286727)) (node (lf 95119098552453) (lf 1026926277485690944) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042054213) (lf 882803944261713956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 8191147080333092323342) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740205143286557491204) (lf 3162463) (lf 15972810832) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 1144039662764933220) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 16577839214) (lf 7449731143) (lf 7449731143)) (node (lf 8657936465) (lf 1062930883168141332) (lf 8657936465) (lf 8657936465))) (node (node (lf 99516071190661) (lf 1008889888743620632) (lf 99516071190661) (lf 99516071190661)) (node (lf 417811) (lf 9150422829054728552500) (lf 417811) (lf 417811)) (node (lf 16711950551) (lf 8707754990291166740488) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 9445615755937240875034) (lf 17249018041) (lf 17249018041))) (node (node (lf 761917) (lf 1116999921515298860) (lf 761917) (lf 761917)) (node (lf 137451504287898) (lf 891789700019830796) (lf 137451504287898) (lf 137451504287898)) (node (lf 69825364418591) (lf 96766418878476) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 96762392346666) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597579) (lf 3522869) (lf 8117459212916736180292) (lf 1597579)) (node (lf 6912548903) (lf 1026930679290298440) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 12013928496) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181459499) (lf 9445615749340171108366) (lf 7181459499) (lf 7181459499))) (node (node (lf 221195) (lf 3309933) (lf 9445804952201567518828) (lf 221195)) (node (lf 129753983254668) (lf 9298023787849274884120) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107619411) (lf 5460875831733246869512) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 9932767252) (lf 2007267) (lf 2007267))) (node (node (lf 10268893319) (lf 900806796221415454) (lf 10268893319) (lf 10268893319)) (node (lf 466967) (lf 7896107289032050409536) (lf 466967) (lf 466967)) (node (lf 1008923978503880856) (lf 5682236762817187397644) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 8781650062872800903194) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014032031887) (lf 1135002772938129454) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389140541) (lf 1071933684510515212) (lf 8389140541) (lf 8389140541)) (node (lf 9371950412022486253726) (lf 8707754992490189996044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751841) (lf 1153029265336860714) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 8707863109667572662340) (lf 9463472261)) (node (lf 31338833158153) (lf 1035944475614822484) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 129750358917180) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 140747018862606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745353871) (lf 3473785) (lf 11745353871) (lf 11745353871)) (node (lf 131403519221903) (lf 7084360464600666636328) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509764628) (lf 693629113432489992) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566565) (lf 8191093043734633545754) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094446217) (lf 878297596123529256) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 9371909869724328706120) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 6493947545257412608012) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513900345131228) (lf 7305703376888051138596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092319) (lf 1026927929504596020) (lf 6510092319) (lf 6510092319)) (node (lf 12953575599) (lf 12013649934) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 5682263785514463297550) (lf 140752589668572) (lf 140752589668572)) (node (lf 3514795) (lf 1071986461069115434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 8781650087062056714310) (lf 2617368583)) (node (lf 90067113590792198824411146) (lf 1144031966183538774) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925339) (lf 16577511494) (lf 1925339) (lf 1925339)) (node (lf 8523735087) (lf 8707601874500905631764) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 109964249595915) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 7084387488397454164012) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 7231916385199915925512) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8707655920994969059354) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983751221386) (lf 1135014319756378152) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526425) (lf 98415417982984) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 8191093036038052151308) (lf 139103322218715) (lf 139103322218715)) (node (lf 140203773386943) (lf 9445615761434799013924) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29140078370853) (lf 1026922978950807610) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 1062947928283119636) (lf 141300197744817) (lf 141300197744817)) (node (lf 64328208785445) (lf 84671925010446) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293455) (lf 990888681219424304) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 13288128572) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1116999922857476160) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 12012978218) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 882783596854083598) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10268778631) (lf 3342687) (lf 9445732885811436437596) (lf 10268778631)) (node (lf 59926672416781) (lf 1144040762276560998) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 5460866824533992112136) (lf 7449731087) (lf 7449731087)) (node (lf 1657395038999380016) (lf 8117450179329202356244) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 954862087250813074) (lf 1035935126880305176) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466515) (lf 8265006135112823734324) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 8191345235418162102280) (lf 16711868569) (lf 16711868569)) (node (lf 8389615723) (lf 8781541976481743814682) (lf 8389615723) (lf 8389615723))) (node (node (lf 6241624077) (lf 1144021519279570988) (lf 6241624077) (lf 6241624077)) (node (lf 4362575931) (lf 990868890009886732) (lf 4362575931) (lf 4362575931)) (node (lf 105785658228184424395685918) (lf 891789696731414540) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 8658067521) (lf 107756703416362) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 8781541999571487998020) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 1117002671837872200) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 1112519961656279088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 8781541969884674048014) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269899) (lf 3441009) (lf 1269899) (lf 1269899)) (node (lf 26941189316623) (lf 6862972508620426952734) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 8707502788712033533960) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 120956211920916) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 963857191004717086) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 9371846814931498893376) (lf 1515687) (lf 1515687)) (node (lf 1117015867118911640) (lf 78074720927756) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68726792364093) (lf 140747824168986) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592719) (lf 878304193998700596) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389107757) (lf 806229005224329230) (lf 8389107757) (lf 8389107757)) (node (lf 6510338141) (lf 1062926485121794060) (lf 6510338141) (lf 6510338141)) (node (lf 1157564759124410592) (lf 1153030364848504874) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 140750642741316) (lf 10000375941)) (node (lf 10920724719606218129416) (lf 1135023667417153620) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12175328519692063621130) (lf 990899682174271556) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135037413930598604) (lf 693635710502256660) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11879440525) (lf 3219847) (lf 11879440525) (lf 11879440525)) (node (lf 1071961176731410598) (lf 7379562412976084877352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785989) (lf 8707556831907562078216) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852564533) (lf 792718200034115610) (lf 7852564533) (lf 7852564533))) (node (node (lf 828746454143238280) (lf 878307491728326696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639541) (lf 9372081006510169096264) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 693631313797922828) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054703836) (lf 96768029491236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6510092313) (lf 1116999922052169780) (lf 6510092313) (lf 6510092313)) (node (lf 12819325087) (lf 806229005626982420) (lf 12819325087) (lf 12819325087)) (node (lf 6778806307) (lf 7231790287708884205582) (lf 6778806307) (lf 6778806307)) (node (lf 3211529) (lf 1071953475719888944) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 140750776959046) (lf 11208302727)) (node (lf 1417261) (lf 1117015862219309152) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 129754385449040) (lf 14832738501) (lf 14832738501)) (node (lf 140203773255855) (lf 9932455956) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161207443) (lf 774702708119928856) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 7379562415175108132908) (lf 11879702701) (lf 11879702701)) (node (lf 14967038163) (lf 8781442887394336833544) (lf 14967038163) (lf 14967038163)) (node (lf 974935) (lf 990876586591354906) (lf 974935) (lf 974935))) (node (node (lf 499739) (lf 878300894926897196) (lf 499739) (lf 499739)) (node (lf 16711622809) (lf 990890333439754248) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 9445471633052583362572) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445881518900173848766) (lf 9445624768634053771300) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88253503491431971867082756) (lf 1135009370007896122) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 98416625795098) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307497681093) (lf 6493992582353198022670) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375385) (lf 120958090969136) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 999920069864292412) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1144021520621748288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 108859637678122) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 1062927584633257998) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10268778629) (lf 3457381) (lf 129757271130206) (lf 10268778629)) (node (lf 59927477723149) (lf 1144050657881211000) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040845519) (lf 630578718649188360) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 9445615752638705991700) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 9371846808334429126708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711852233) (lf 9445723832432693313544) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 10335420442) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080563215) (lf 900827139535339566) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 999897532962947084) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 1071933684510588940) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926620958785) (lf 129749620326442) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 13153992772) (lf 2483101701)) (node (lf 15503581351) (lf 1144024265844047944) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 135802974158908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 120955809267726) (lf 7315742821) (lf 7315742821))) (node (node (lf 13758734477) (lf 3391859) (lf 13758734477) (lf 13758734477)) (node (lf 61027123585067) (lf 8265006123018195828766) (lf 61027123585067) (lf 61027123585067)) (node (lf 8043744303020015894674) (lf 7305577260705321746440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 8781650059574266019860) (lf 1859763) (lf 1859763))) (node (node (lf 1677910025) (lf 1026907585788018718) (lf 1677910025) (lf 1677910025)) (node (lf 1466535) (lf 8412724209487914467392) (lf 1466535) (lf 1466535)) (node (lf 8255152219) (lf 666609714691473420) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792886373586534460) (lf 792723697592254500) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581552459918) (lf 900827139937992756) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 98415820636174) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 8707854071681992327180) (lf 70925010313297) (lf 70925010313297)) (node (lf 1157564758855778496) (lf 14764703786) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 13288210502) (lf 13221666949)) (node (lf 97318121808009) (lf 1026938372113596502) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 13153894451) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 8191048004439824875540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9530605704) (lf 3441021) (lf 9530605704) (lf 9530605704)) (node (lf 1071961176664227982) (lf 9298167911833444024360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832803989) (lf 8707601867903835865096) (lf 14832803989) (lf 14832803989)) (node (lf 16712114389) (lf 10335109146) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107389979) (lf 963877533915988008) (lf 6107389979) (lf 6107389979)) (node (lf 3825541145) (lf 806221308240166920) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 8707556834106585333772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826438225983) (lf 990882084149493796) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6644129827) (lf 1144021519816441908) (lf 6644129827) (lf 6644129827)) (node (lf 17114325151) (lf 882803943187972116) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 8707529813608332689422) (lf 15772475619) (lf 15772475619)) (node (lf 3195149) (lf 107763951239216) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 999920069864292432) (lf 13355835527)) (node (lf 59926672416811) (lf 1144037459983581280) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738445) (lf 14764925020) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696787118) (lf 792714903646765076) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1677893651) (lf 864774700667502616) (lf 1677893651) (lf 1677893651)) (node (lf 106114751766697) (lf 9298059827641410191404) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430036119) (lf 9127297032) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 1153006175592611866) (lf 2023639) (lf 2023639))) (node (node (lf 4093861901) (lf 878307491996762156) (lf 4093861901) (lf 4093861901)) (node (lf 33539064422427) (lf 806225706555179020) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520908) (lf 891789696731267084) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658083965) (lf 120957285662756) (lf 8658083965) (lf 8658083965))) (node (node (lf 88255274414894044227608580) (lf 900825487919087680) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 10335182874) (lf 1597507) (lf 1597507)) (node (lf 134706081079461) (lf 90169483231246) (lf 134706081079461) (lf 134706081079461)) (node (lf 3178785) (lf 8707863098672456384560) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 15838576700) (lf 1335431)) (node (lf 8412526040113757855876) (lf 963880284506996808) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 129754385449002) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742819) (lf 8191237152325639897102) (lf 7315742819) (lf 7315742819))) (node (node (lf 13490266249) (lf 3506535) (lf 9445804944504986124382) (lf 13490266249)) (node (lf 130303739076749) (lf 6641584554839210524696) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223433) (lf 76974940848136) (lf 6510223433) (lf 6510223433)) (node (lf 811091) (lf 8707754996888236507156) (lf 811091) (lf 811091))) (node (node (lf 5838725143) (lf 810734803673841694) (lf 5838725143) (lf 5838725143)) (node (lf 828761849185206420) (lf 8265042167208377647162) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101141145) (lf 130851011411976) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 120956614574106) (lf 17114816747) (lf 17114816747))) (node (node (lf 52228882915343) (lf 1026916381881040942) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 16577036300) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 8781532961585907662860) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002305) (lf 999906875724562474) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8707854102468317904964) (lf 4630618117)) (node (lf 22542605918217) (lf 1008922874092453972) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477224663142137864) (lf 491571) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13429788191944845590572) (lf 8781650056275731136526) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524477583) (lf 6641602578033813061672) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995510293) (lf 81372987424776) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 8781713109969049321492) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 1134993976845107230) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023615) (lf 9298276011418640646208) (lf 2023615) (lf 2023615)) (node (lf 6107586587) (lf 81373255860236) (lf 6107586587) (lf 6107586587)) (node (lf 141304224719085) (lf 11006197796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 532511) (lf 963877534721294388) (lf 532511) (lf 532511)) (node (lf 4228243487) (lf 990890333842407438) (lf 4228243487) (lf 4228243487)) (node (lf 15101321437) (lf 129751768203276) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 1153043558988234794) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 8707854103567829532742) (lf 1006706695)) (node (lf 792726454291169416) (lf 1117010368419266646) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925327) (lf 1112519962998456388) (lf 1925327) (lf 1925327)) (node (lf 8523735147) (lf 7231862348601457147924) (lf 8523735147) (lf 8523735147))) (node (node (lf 11812307080) (lf 3408255) (lf 11812307080) (lf 11812307080)) (node (lf 35737416622121) (lf 7379508371979579588652) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 891787497708011528) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 792718202181648410) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073901723) (lf 1026927928699289640) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622761) (lf 806229004821676040) (lf 12416622761) (lf 12416622761)) (node (lf 6510321749) (lf 738667308729532428) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985951) (lf 7305793448880598712356) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1017911383462019235) (lf 900827140340645946) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575997) (lf 999880487445356564) (lf 8657575997) (lf 8657575997)) (node (lf 1876069) (lf 693632411967373326) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8117459201921619902512) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3490135) (lf 14898937936) (lf 1122313)) (node (lf 33538124898317) (lf 1117018065000661092) (lf 33538124898317) (lf 33538124898317)) (node (lf 6376005711) (lf 15839158380) (lf 6376005711) (lf 6376005711)) (node (lf 7449976881) (lf 8707655917696434176020) (lf 7449976881) (lf 7449976881))) (node (node (lf 5704458261) (lf 954846693215076376) (lf 5704458261) (lf 5704458261)) (node (lf 864788446912544936) (lf 7379562416274619760686) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430150857) (lf 8707745983091911983112) (lf 14430150857) (lf 14430150857)) (node (lf 1693419988264583224) (lf 8191237158922709663770) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 499733) (lf 1026915282369413164) (lf 499733) (lf 499733)) (node (lf 138001528610971) (lf 135799081762828) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690034775) (lf 1071933684510441484) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023808609) (lf 130852890460196) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517413499043) (lf 963875882702389312) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630403) (lf 1062947928685772826) (lf 1630403) (lf 1630403)) (node (lf 1099008066820260004) (lf 9529802766) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195173) (lf 140749300564016) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548871) (lf 3408169) (lf 1062957271447273532) (lf 548871)) (node (lf 125905692598437) (lf 1026927930309902400) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868501719538221060) (lf 891811143516471332) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 96766553096206) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3211615) (lf 17180917840) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 1117019160754192486) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302181903) (lf 17181892736) (lf 5302181903) (lf 5302181903)) (node (lf 8657936433) (lf 1071938082557100052) (lf 8657936433) (lf 8657936433))) (node (node (lf 117110136316053) (lf 1026904287253135384) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482931) (lf 9297996781644673400884) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 999873890375827464) (lf 15101255833) (lf 15101255833)) (node (lf 1153058410315284664) (lf 8191246166121964421146) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093812749) (lf 1135001673426501676) (lf 4093812749) (lf 4093812749)) (node (lf 1126004372998078618) (lf 1112497969007476748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 8707655913298387664908) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658067577) (lf 990888681219162154) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8191246189211708604484) (lf 1335443)) (node (lf 6912598055) (lf 1035937874786959432) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 11812134960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266859) (lf 8191246159524894654478) (lf 8255266859) (lf 8255266859))) (node (node (lf 352267) (lf 3342701) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 9371846792941266337816) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 5682236760618164142088) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 1062930883168305172) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 900827138461597726) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 8265042170506912530496) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253227672) (lf 6051171644292049518604) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 9445732849527552720922) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218076303) (lf 1135014320159031342) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094074925) (lf 1071933685114978316) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 990868890010124300) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 999907975236206634) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8781650085962545086532) (lf 10000343173)) (node (lf 10920724719606218145828) (lf 1117009265149542484) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 110514207752328) (lf 1112497972765573188) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127590573) (lf 9445795893325266255886) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892837519) (lf 3506553) (lf 13892837519) (lf 13892837519)) (node (lf 131403384938639) (lf 7379508369780556333096) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 7231817306008113594376) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 90170288537626) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268876937) (lf 810740296400142376) (lf 10268876937) (lf 10268876937)) (node (lf 4362543157) (lf 9371954905720602493000) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 693631312455745548) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975724) (lf 792723699739787300) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 532505) (lf 1035926879670681652) (lf 532505) (lf 532505)) (node (lf 12953575583) (lf 9530433550) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 6051198666989325418510) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 1153052355081388074) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3260753) (lf 9445732873716808532038) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 1026943869671735392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794187) (lf 1112519963132674118) (lf 1794187) (lf 1794187)) (node (lf 140203773485287) (lf 891794094777778196) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10403094675) (lf 126456924258315) (lf 10403094675) (lf 10403094675)) (node (lf 4362477609) (lf 8264979109117012951084) (lf 4362477609) (lf 4362477609)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 8781442897289941483546) (lf 991351) (lf 991351))) (node (node (lf 8043618172539877081226) (lf 1144006673658003496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 882803942382665736) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 90169349013516) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445881521099734106334) (lf 108862657576996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 1026927929907249210) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 1112518860265586708) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382426180) (lf 8781343811501069385742) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326223) (lf 11811815472) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1062958370958917692) (lf 1106053)) (node (lf 125906229502117) (lf 1135012668542779456) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 107764152565802) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143297191) (lf 990869989521588238) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11342520455) (lf 3514795) (lf 129757136912476) (lf 11342520455)) (node (lf 33538124849165) (lf 1135043454868357240) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972615) (lf 5682227753418909384712) (lf 14966972615) (lf 14966972615)) (node (lf 1657395038999150640) (lf 107762072190996) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 7822230218758660702340) (lf 1116976279800709144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 9150449850652492824628) (lf 1482805) (lf 1482805)) (node (lf 15101239497) (lf 120955406614536) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 9445624763136495632410) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 878300895061114926) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 990890333708189708) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658223678075989245982) (lf 990868890009960460) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70926889394241) (lf 108856349261866) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1089541) (lf 3359035) (lf 9445624786226239815748) (lf 1089541)) (node (lf 15503532199) (lf 1135017066589290568) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 107764152565820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 9530114062) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 8264925058224903012382) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 5682263782215928414216) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8707854076080038838292) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 963877533244899358) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 8265096213702441074752) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 8707502790911056789516) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 8781713113267584204826) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771350710796430) (lf 864790093830291508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1112473779885522958) (lf 1564735) (lf 1564735)) (node (lf 70925010329681) (lf 1152998479011381260) (lf 70925010329681) (lf 70925010329681)) (node (lf 1157564759124410560) (lf 120952453726250) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 8781713136357328388164) (lf 11074117765)) (node (lf 97318121824421) (lf 1144030862913814612) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695949) (lf 1112510067393658948) (lf 1695949) (lf 1695949)) (node (lf 1135037413930598572) (lf 7305604288900155785236) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879440521) (lf 3375485) (lf 11879440521) (lf 11879440521)) (node (lf 1071953480082833550) (lf 9371846801737359360040) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785941) (lf 7231862342004387381256) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 84666422214682) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 900812289282998283) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 9298276029010826690656) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 8117261023746805940236) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609204256988) (lf 8707655926492527198244) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1297089473536049176) (lf 1135006071473012788) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325179) (lf 806234503185203220) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 666610815545278478) (lf 7181492323) (lf 7181492323)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 8781713137456840015942) (lf 13355786375)) (node (lf 26941055131685) (lf 1117015865977405536) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480325) (lf 999920075568562268) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983758) (lf 1071938082556952596) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14161240211) (lf 810731505138958360) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 9298023798844391161900) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134471) (lf 882780298319200264) (lf 14430134471) (lf 14430134471)) (node (lf 2040055) (lf 10335256602) (lf 2040055) (lf 2040055))) (node (node (lf 761883) (lf 837764098019508268) (lf 761883) (lf 761883)) (node (lf 9150449853405299277976) (lf 12013600776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344076) (lf 792710503452721164) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9408965512754617893054) (lf 990882084149657636) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044227608610) (lf 1135014320964337722) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922736) (lf 98416625942554) (lf 140750441922736) (lf 140750441922736)) (node (lf 130307497681061) (lf 7231862345302922264590) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408153) (lf 8707854091473201627184) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 14764703804) (lf 1597573)) (node (lf 8412490009117514285188) (lf 954873081494143048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 120958292295722) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1071934784022216718) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13490004101) (lf 3359079) (lf 130856782774366) (lf 13490004101)) (node (lf 97318390243469) (lf 1144052853146370172) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972559) (lf 7305541231908302716936) (lf 14966972559) (lf 14966972559)) (node (lf 1007715) (lf 8117459186528457113620) (lf 1007715) (lf 1007715))) (node (node (lf 2080579607) (lf 1143997877564981272) (lf 2080579607) (lf 2080579607)) (node (lf 93091568007182266614972436) (lf 8265006138411358617658) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295834777) (lf 122054918258696) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 1062934181703188506) (lf 16980599019) (lf 16980599019))) (node (node (lf 4228112399) (lf 954870335063883822) (lf 4228112399) (lf 4228112399)) (node (lf 4094124077) (lf 9395658764) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612319) (lf 1152998479011217420) (lf 140202699612319) (lf 140202699612319)) (node (lf 8657838145) (lf 130849266171946) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1062957271447371844) (lf 4630585349)) (node (lf 15503515783) (lf 1144024264971190339) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 120958292295740) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389501029) (lf 8781641049076476379150) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 3506547) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026049810447) (lf 8412580075608140677150) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 666607517010395144) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 129752305074196) (lf 1728691) (lf 1728691))) (node (node (lf 1677893641) (lf 1035914785042776094) (lf 1677893641) (lf 1677893641)) (node (lf 1466519) (lf 9150593972437638709312) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 666609716033650700) (lf 6241869851) (lf 6241869851)) (node (lf 141304224768237) (lf 90163980353572) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552427150) (lf 954862086377865268) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341807) (lf 882803942785318926) (lf 4228341807) (lf 4228341807)) (node (lf 6510321745) (lf 8781641047976964751372) (lf 6510321745) (lf 6510321745)) (node (lf 1157563659344150720) (lf 1062970465587003434) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 1062958370958999622) (lf 13221798021)) (node (lf 101716168319113) (lf 1035945571368353878) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679499) (lf 13154803780) (lf 1679499) (lf 1679499)) (node (lf 1135037413527748780) (lf 84672327663636) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96766553849992) (lf 3539325) (lf 96766553849992) (lf 96766553849992)) (node (lf 1450033) (lf 7084333445201925619756) (lf 1450033) (lf 1450033)) (node (lf 16443416773) (lf 8781388844198808289288) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 1153006175592464410) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738707987) (lf 1008898684836642856) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639529) (lf 1112466082901360648) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 8781343810401557757964) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 11006345252) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11208532131) (lf 864793392365174842) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1112496870032703508) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 9445399576558056931342) (lf 15504007331) (lf 15504007331)) (node (lf 3244301) (lf 8707746005082144538672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 14764703824) (lf 13355901063)) (node (lf 33538124898341) (lf 1144037463741677664) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906480269) (lf 16577691740) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712428351662) (lf 8117360107336654782484) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 29138736029715) (lf 878307490654584856) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686313) (lf 8412724198492798189612) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 1062924286098374664) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7305793443383040573466) (lf 2039929) (lf 2039929))) (node (node (lf 6241345549) (lf 900814488306286603) (lf 6241345549) (lf 6241345549)) (node (lf 67623924883483) (lf 806229005090111500) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135028616763703500) (lf 76971182997516) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 70927023841377) (lf 8781641061171104284708) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 95119098552483) (lf 900827140743299136) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 12013748250) (lf 565315) (lf 565315)) (node (lf 130307497435301) (lf 9445471634152094990350) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244321) (lf 8781650074967428808752) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 15972810812) (lf 1597575)) (node (lf 1368103) (lf 1008916277022687304) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 130853897093162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742763) (lf 107761669537806) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793297612932) (lf 3539303) (lf 130857722298476) (lf 7379454317793297612932)) (node (lf 96768634421388) (lf 7084360455804573614104) (lf 96768634421388) (lf 96768634421388)) (node (lf 1513262256791076936) (lf 8707493781512778776584) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 111830139851395718072385586) (lf 8781541973183208931348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838659591) (lf 878300893987373086) (lf 5838659591) (lf 5838659591)) (node (lf 1098979476296319140) (lf 9371846811632964010042) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950489) (lf 140746616209416) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 8707854079378573721626) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882882575) (lf 1026927929101942830) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575925) (lf 1062926485121556492) (lf 4362575925) (lf 4362575925)) (node (lf 9371954918371161194654) (lf 891789697402585100) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358969569) (lf 13153894442) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8781641078763290329156) (lf 2483200005)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 1466428) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639781) (lf 9445732842930482954254) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593105864873598986) (lf 3408249) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 131403519221927) (lf 6862963506918730334248) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135043605) (lf 8707529810309797806088) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131109) (lf 9445804903823055896596) (lf 8121131109) (lf 8121131109))) (node (node (lf 84122774184073) (lf 1135014319085289502) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 9372062987713613070400) (lf 1368215) (lf 1368215)) (node (lf 8255135771) (lf 8707529812508821061644) (lf 8255135771) (lf 8255135771)) (node (lf 141304224719069) (lf 1062939679261016100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 794655) (lf 1008905281906409524) (lf 794655) (lf 794655)) (node (lf 8523341871) (lf 999877188910473230) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490653) (lf 130851279847436) (lf 141302345490653) (lf 141302345490653)) (node (lf 3252619) (lf 15838576682) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 9445723866517553774662) (lf 1543577607)) (node (lf 828759099802173576) (lf 1135024763170685014) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1695883) (lf 108863664291910) (lf 1695883) (lf 1695883)) (node (lf 7449960495) (lf 8117306064141126238228) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 8264952087519248678956) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 9127149576) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 8117360110635189665818) (lf 16443547861) (lf 16443547861))) (node (node (lf 837756402512576650) (lf 1116985075893731368) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 806234502379896840) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 7305649320498383061004) (lf 8389402717) (lf 8389402717)) (node (lf 141304358887647) (lf 8117450188125295378468) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 954870335869190202) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 9932529684) (lf 4362543153) (lf 4362543153)) (node (lf 55531981545509) (lf 7231817309306648477710) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211535) (lf 8191246178216592326704) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666164743) (lf 3539287) (lf 1062971565098647632) (lf 22541666164743)) (node (lf 59927477723179) (lf 1135032459752079460) (lf 59927477723179) (lf 59927477723179)) (node (lf 7449747535) (lf 16577822828) (lf 7449747535) (lf 7449747535)) (node (lf 8657952849) (lf 891794094777925652) (lf 8657952849) (lf 8657952849))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 46732801155093) (lf 46732801155093)) (node (lf 434227) (lf 9371846805035894243374) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 9445615746041636225032) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623416) (lf 107762474844186) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 761877) (lf 1026927928967725100) (lf 761877) (lf 761877)) (node (lf 104466155454618) (lf 882803942651101196) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701911) (lf 7231916387398939181068) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808577) (lf 140748495257636) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905692565667) (lf 963877535526600768) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 1071955127940530202) (lf 1728707) (lf 1728707)) (node (lf 1062975421309026468) (lf 7231916388498450808846) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227941) (lf 8781713125362212110384) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ae377870706da14941b08367065e0cac05680ab0cd624dc4d788ef0f0a045c4e9911f123924de00880210dde1c1c1b0836d021e0d9c49b89f911ea27d44edc0ff11d924de00880210dde1c1c1b0836d021e0cbc19580ad01561e144ed8117126e24a488f8a4e93b71e141b6832b0dde245c38a876b0b3223a60e288e8912f236c44b4937822e03fc49b88ed146924de38a876b0b3223b4492466b80420044087846708ae02b405591190ade045c335890b01fe24dc507893d0f0a06e42cc8a96926f1e3c2ad893713e9242e525878f13f119ae4e7878f135d0b464af846708ae006400886d10daa1b5c16889b71376273c28485050a1a027c4d989bf0ade23bc040855b1a1d0b4601186d700221b4c10c86d50da2257c23384570042006433585090a0a143404f856f021e0b44485899991fa290450b81e90102334a485c90b03d2241c53f8a2301fe156c49bc0811971242e48588f391e6244a485c0ff1cbe32c42ad8081145d19ae01186d700221b4c10c86d50da2257c23384571476295452f81e90cd6294c2b788f38ab63dd2335c6d314aa07a436a8a3b00461b5c00882190042006428f851b021e240404f8a1b01fe020465842d586ce0db416a84ff0a2218164fe8901039a294a16ac60506da0d9c16a88fd147627e428281cd147918161b0836d06ce23bc4d789bb0a0a07344df42d5804200441b0836d021e0b544f080ff17c50b561b3832d0656257c05588f3121627f449b86050446266416a866b0f06298a485c95f13c203fc010801106c20db408783670032142404f9131002200641b68509013e14144af88f313c203fc0108361021e0cbc196832b0dde117c05680ab004a289c356861521f606e40e68a1f194a24c2479c8f3004200441b0836d021e0cbc19580ad0156276c0dc890a944f14144f08a27039a1e0c53a4a2786560ca4008801906da142404f850506c21c0c377895f00461dac27686b90ba208643cb82d093c30db41b388f5120214143cb890491e70084008836106da043c1b3832b065202b411291350c0a23cc49bc32b065202b44f083870e421c6c531877914bd242e00c80111216295c49b80ff0a12027c5138ca5810232924edc02100220d841b6810f0032276c4858a5701fe142404f88ed144d276e010801106c20db4087836706560ca40568225226a181489b88f38a0a276c47991190e360e1a4edc0ff13b544de197832b0652119c22f80ad015627841c38721035e16924edc36d06560ca4056801900221424282809f11da287c4ed8785070e1c8451a513586da0d9c00c801113fa23d428480ff013e44c64fa88ed810232f2302c6cf05fe0db43818367068a115c012801107620e2419388270f92207c18a831301fe077c0f281e9120223b448385090a0a104488c86470c09257e898895ea1ab128486a90c0a2630064008913112ae147c28d9133813e32ea898c6ef0f2e1e2c4a5896306ce32be3688706915f22c445749f187921c544d4ccaf0ed5262e05689411352262c4f88151072e098c76750f58d620d0a65dc0ab01520352657c46708be02b4055802500460064008859d21ea06ba652c0ad0156329465d819d195d0b4622b8011004a104c4828a3d14ce26fc50f840503d20b42897c1af0b3944b6505879714d944ae0988342a2530084008810aa24f060c699512582d605bc69c5123815a02a48918cae991f05a40bd8c8ea24705ac64651218f8a1fc288fc5990371447618486f10e421ae288dc307063d446648289130f1e23d27c5c01900223cd60a3809e9b0f361c7c582931add361e13c827b1b0d0de61db82630e1e0c041bc4d5b9e9e356c1408f34a22f02ac88ac0a901b1444e44b88db1009444646d8874999f1c543b442d18102333a167c2cf06720b42887c1d7047144362a481608e9f0c241c086ab06850c76183831c8e971d3c351874a958b2b141c98ac8a2170c2438d8384a2130d4c1a68ac4a20f1ab42fe510586120dfa2ffc6f30462175c30943f38bfe1a9430243ef87e60cac1f751038dbe17ea880c7a307921daa87fc36904bd43f61f383e5068543ee27884289147228c422c8bb108943e619c83eaa167014485942bb85760c9c40b88c3105510ae1fe842aa1ef2a4c53687851415206647082619162206212ec25d065a098287ac12302421674233802ca1e708d42e8861284cf029c13350f1919620323dfc0b10fae1efc4228408a1df0d6c1f650ed87ee178c204481387ee178c02184088f831f0440950eb8c5211aa874c04307ee10240f990e7908e20064458800a1cb152c35c480f919a203a863d0c7101d438e2a7846aa18b00ec86280b1814202c2870c043048610d486fc061010d437631182ab04cd436e05180bca1b30d941f850d789d2435634f8877116b234c45a484b9196212a869c8db104d434640688cb0fa5433e03380bca17f0f5438a90bea19b029c05e844904cd432e46587dca1931fcc863c8cd0fbd43160f887d70fff22ec3ff50c38ab61b1c39850c1894213a285fc6f10b2a1e6c3b550bd892a19da85dc6f3045e0d0a85cc721070542de3658639214d42d624c80c8841707ec105802ca16711c420950b18de219ac857c2350c2d42b63318227057142ae1178612a15313e4093852ca14f17242f442058b92182a0fbc1f7040a00b237cc6e70df12a861a383511541) (ReplayFast.packedGroup 6 0x255c3c38962942f1e1c48949a586b60faa4abc1b5079226948778956939f046408b892c92af25ec11189570f0e0e1a4d2c0ab05d6260e165832d07d525ee3c389a492af0d5c44d86e713da0c041db8327104e1f2445e83570dce1e1c4e786c30df920860da882112ae289c50b897b127a1c544c18a578f2628024c1c74b0e921b7417c8982927b1dec53a43878232045c52f83871279294e36d874892bf04042ae81511ca5255e4ab8a2712bd28f641d8a3b91862302513c7910369287e05680a905b2098c7c38ecd02ee35ba50bc7870f2229c24f6c78713d9255e0da882112ad27c607d88f892af1e444ab49e38042004438a87490db61b7408749bf8db21d224abc89b13c6255c1cb877b0f0e29d4538890f0e2a22cc4df482188ce115c41085709263070449849db8386248a4d9d121118d0c8e1838322904306d426a84d31041226e0568309113526a612586fd1017202c45888c4930702a40118011053e191c10c482188ce115c0568575221620843c880ad015226fc48289e301f60e4c69a816b1c992086183832106b61e444af47c390421f0c45f86fc92bf24140e38a00921f0d5c37382ff0d86079437e831311db240445f477782460b461ea81ae836b1ddc16881b5004200440dcc4d5022106d60dc877705a2272c4af80ad015606d44768a6d039206fc0e5890f1272282c09188f3878e06ba476c0190022144c287890f013e28ac07d88ec836b272c2338457015a02ac05480230022291c2b881010b7a06c449c81bd1416036417c89830426079473141b183620cec0da477783720b444e589b30eee23e407d890f0a2629b405680a90b7223ca47cc0ad015226a447c477783720b444d9877708ce117c05680ab0042004408485130a02050453689db0a2644b24edc9db0b3606c40df893893b71bc44f847778042004454781090a26052453687770f1e2a4c50589c787920fb24ddc517021126ce0dc82d1139600840088a471376044408089b311f126ee0dc82d11396291c4dd8f8b197526ee05680a90202449472b438787aa0e1a485c07d01a922ce36e8748907b1f1c41e42d1837222cc51582d1148e119c22b80ad0152008400889bb0216147453685710aba242a4ddc1b9116628ac1688a4708ce115c05489bb0ae2147448780fd138e05ac69e49c7815a02a469981811c9926ee0dc88b314560b4452380ad015226cc47988f9815a02a447c49b3815a02a42ae8a6d0a3a243c07e89a9a24a449a47cd1251ca522ce0dc82d11166243c65d84311f160d7c5238999151e119c22b88f893330c1c49bc6dd0641242e78e816b1b6523e62bb8561015a02a475688f39e3a05c46d948b3802210c400c81332265226e1e1837e90f702b40548ccb193a05dc68742d185a2144c2878019002244ca168c1b905a10e1e05680ab025e447a168ca6d0dc60c1c3c58781225a2a3c549835b0e2a0c8426a874883731bbc0dc831705a21b542888707113626fa168c1b905a2257c1c38317137e1bbc43d870711370d9c3cb89ae90f71b443c589ce8fdf21ec3c2c8b111350e1e18b89b709ca117c22b80250032004428f851b013e10a420888ef136602044dd89c70b560e1c4e145ab8dde1b4c4f0832d0e0d0e1e2028cfa862f1bbc36b83610e0d06e6377895f08ae009401180210032004418781b90e0e1b4c36a841704320c5c28f851b021e027c4cc8387120e276c511438783d21e143f788f8862f008c18780110dde06e438386d304321b54368895f11660c5c3c58a4a862f257c16886ef03721c1c35d86d30da21b54011830f00220864459838708ae009420b86a3062e1e2c53f431788ae119c2b784e50dde07a43c283170a4228bc3bb8a35079226a218bc1e906920c3c0108011021e23cc17f86ed023203fc18b8e5f103e16ac3e48a269167115c0128011082e0c3c0108a3d14ce07a43c28a1f0a42043c3f78904870f009422b8011082e0c3c0108387147a299c0f48785143e148408791190fdf03fc7314387870e009422b8011082e1e3c4858a7f03d2073488c8521145e1e162028f608b8f234c3f7438788ae119c2b780250022105c187802113f228045028a0f03d2156c7af840513ea1484087911901fe397a0dcc95f061e0b4427286ef08ce117c05680ab00420044195832f06ce1c0c1b689370a36145408781b913f2280447a80ff070e284c50b89f91402119c22b856f141e156c756438789ca119c22f87510afe166c75841b989ca00940108467096a0044187810f065e0cac19486ed0f0a04640e68a3d09421b3c07f83870d5a06e44f1871b223a29c43bc8a7483731b3c1a482ff0dda02b40558389062a374c72b881f0f9221d4860857b033a06e4498438786920bfc05683870d72278c2e38389062a39b472b881f06ee1f24459869e944f21d48604a1ba2221fb23c2c46708be02b40559119120a1e1448b8a178e2a44bc3b549e18ba218524ddc41b1a0524de00c801106da44ca480c8d3104119ae390876a8c0b374c0ce8e5685ab1f24413832685a31bbc4af802100320044168870706da0d8416a85110a0a146c0878a3b1376240450d809f13b50b5637782d10e0e0db41b382d50a12181216ac6ef05a21c1c16a836d06ce257c00c8011013e19ac27f86049013230c404466b8dde1c1c1b0836d00420044087866b137e28f448289db143d)) (q (ReplayFast.packedGroup 6 0xdea4c8c32f065606ba4c5c8db11b125ce19d83f0927b24f405849418fbe210e4668842927b1f6c41a88489273213c45d87e0924b03fc18a482f91b620ba37fc6e70dfd248e1e882ca8f9304743a2474b815a442a383cfe71fc210cc7ea4605845e18521d7c2fb07dd054638381b508d2115c010801102a2181436d85130ad61d243a586b10f9204241d748ef878a27b23e4c3630f920c7c1018650875f15ac1d74605836a05441b1893d036a05441b1870708d2117c22b80ad004a008400c80111366181418386dd0fda1f24885831f0216080c28e85070ca210a41f783ed0e8e0bbc127833d078e1ab430a898b0ef6283a302c0ad01560084008811111de16f40d889230ef624943028940924702b405581b1148e272c49c81010c0923be010801112e521d619d814c8f931b641b1830704120c7a0a8c9a90e0e06d422b8025004200444d98a0b0dce1dec50986f10e2a42fc49181510d4a1aec36d86dd0db227e44d78417140a0d3437e88bd0f9221d4477876b13220ce430a8419125227f4281850713ea23d4087840501fe3a3a494c11d094213aa477c57b0b2224a44fe4151a17e248c3e389d70e2a1bc422b80ad004a004447789f513e21dac4c88333067227842098a17140a15ac4fc8151080a3bfa4f8c5bd13e1287e476831493e302b405481511aa6060c78e48ef8a3a23ba4d4c707036a1e4c4d489f0942f1c543a449a98de226a450b49e188be009400c85d113c21ae42778428942f29c40de8938941f006422f842b015a02ac5158a8714b624e420d8f09032238a24c8c7150de211a422f899093e31e0c3c981b513662a4a4f6c22b05de0b2a4f1c6ef195d24c6278859c920b24c448249d386d202640a649cf898e1ae2383c1b50e0e0c1c1ae86dd063e0824101832108d2119c22b86510e9626de26a857093671bbc4d4c36b195d26463b588fd130f0f4c339498386720cac12f47078e0e119c22b8021002215c44b9c111075d246e0a3810e92270ce412d47078db606d4489891b0e0e252c89647078de21c1a48dc1b5123643dc4b3c6ef0e0f0dac383491b836a0d8c48d89638dde1c1a48dca6d0f022a4a489c913123606d44a5c363127b0f2417d83ea92271e4452b438782023a020dac1b50f220e1a3a2c6e70d82430437e895710e90e1e3a28387036a252c489893c929706d43a28a56926f0c1c36e835f063d24b6123832721a62012494c11d218124964e98101149d24760c68e8292371e4449e49178316353a489c3c911f30d941f643af875e23e2412c223104d1f1e1e78a5e8f871b9c3e147c58f8e209218ac2ff06291d163a287c491fb1bc438a87668f8b0e1c0da85130a0e1f1437380ad015623e42ab85bd0362181448d8929125a0d5c36088fc8c0b02b405486051a7605ac72a4605815a02ac30248fd89421bf4410c4c1117e1fc6469886e8f8b051c65d4745870e05a405680ab075e16f40d885130022115c012851d0822141c22f8019085202a40bd8d511a4a352c6a68d49033210cc49243af815a02a43f84387836a00640088821070e0ebc3a287c511fa1dcc4b189130a1e027c5178081122e448a489c46708ae292c2bb8a7491fb1d1400c801112ce2a5c35e89130a1e23f404f8a350102245e05680a9191d244e52780fd08ce115c2bb88f88f8b06d41c383af0e8a2084010801101e61f144b38a970d7a042c47ec3590dce143c27d8a3514c6020408c86fd10f726cc09e47c5836a0e1c1d7874510421dcc01080110216258c00c80110a1e135404f8a2f010221ea3a2c9130ee6245a1d7c387036a0ebc3bd8916875f2a3c0da8359075e208401080110e8a1f140798109021604f41ad84fb07da0f1c4e747c590420ebc0da83590e8a1fb43e2813d015a02ac00c801111f2448c2de809f0362140c4e747c5904202b405580a90f8a06c42de87f182f605a40bf8d4e8f8b03ec48e4745836a0d6437387f10f8a231c3a286c10df91d161c381b50e8a1dec52747ed860e0d6c49b474590420064008856b0a1e027c43d46958de627821d7c387104206d41d780f322521e4c50988f512960d6437380ad0156143c27d89f513fa020408c813d0fda1fc43e487c510ea231c37e869509d215ec2c281b112450ebe1d780ab01520064008874511ea23e407e897313f11d163bf81c7122d0ebe05680ab0b7a06c41d7877f122e07044a043af815a02ac0d888f50376248a1c3c821036a1bc41c38715075e16f4538910113061e4c47743af836a20841c383af0b2a1e4c3a2898311df06ec47a47458e8a1c541e489e307da1d241ad86db11de23e408088fc8e8b02ac054801900221d144b9c50f013e03523a2c3c913c60fb41ad89f114ea26da1d7c7150de244043b583af079e0f541e9898312e61d143c988f492e71e4c4a54745822e0d644c386d90e8a191c17e879313ae264450f8972930f1b9c3c989d71322281418082230d7e289a4c1c793124525ee16b80d892af236c45e4387870e06d43c38793141d209e1ab86e713510e1e0da8957070e1e1c4c34387879206d41c3897b01560bcc4c143878792297c0da8a1706b21b9c3c382db13da258c1c38301076e088c19388270f9220141258a8f80fa32ea53ac0fd11f129c605680ab0b2a06c252fc0ad061242e250bca17036924760dd891c944f0c9c41387c9117a1bf24abc1b5142e) (ReplayFast.packedGroup 6 0x105a860c5f10bf21ae2854c6d30ba217f26a4c0e702c1334e236805509be105a531c05d017527f624884289253017486d48db892601d406448d381ce042a468c721079e0e02466c2af219d232e02e87d32196436a461d0db000a099a45dc03122ad1efe01e87be91731bd485448b787ee456a458c49922752256376892891271bac4fe488f891e43ea132c0a704c909ae053826a840b1bac102460b8dd6182a203c3f7080d09a60538268910b029c86e440b87ee102a204c3f7081113a637684e88df71bb486046e78dce1bea37ec6e70df913ae37684ea8eb31ba43ac47578dd21d5a211c3f9084505660528158883b0fe420e442187f2108205fc0a3017d0c4e17f83128183028c06040bb814602ea20fc3f9083d21be1848cd2907f352423d886e906b125453140e3907e038a193c8c3064d205641a8814900720d440147e7906a1f9a415c8cd10550036466800c8ffb23343fe487d911e21f2439c88f10e521564478854910722c444a48539162214a3ddc8d30f75220646988d090bb234c449483191a620c242bc8db10ad1ef645d87bc909f22ec42747eb91961faa3dcc8cb0f71216e46588848d3f22e434f4859916e1a7a2a0c8830a81215e4408540889b216c226482b90b21132414c85d08991fae42b844c864f20ac19347e990520c9a071c7eb01c51eee3f480e2801b1eec00647bd8f7a00323dcc7b9001945c605680ab0361433e24380a3219d45be02584128b4702a42d149f1877e27c2302c6f30c09333e3788ccea2031bc4880510d815a4432884c357221143ce37990f282c702b40b1415f815a057a0b2c0ad02c9059e0568166885f0ff4217442787fa109a85ac0ab2169032605580c88ecf1bc43b34aa186a62a821c2c30907091dbe378876e8ed31bc43b44161815a058225ac3ff096902de05480b688230fec208476d8de21db2078c30d01e10c8618383208c2b1bcc30a50af8de642ba30bc6f30c2d18463798610a1571bcc85546138de6184a216c3fd085910a61fe84288bb710042ed440f87f6103a20bc3fb082d10561fd841488270fec20941dd8616077227cc6f509f145ae1fd916a94030fec50041b58ee206d2859c3fb216522a625b8570911322a4444516d90861f328b5c05708da13742fc8416a2d3124423550818a8e42028b3c3fd087e280254bc46d152d24c62478930a2cb113c22d8570a21f0af4887516388da45861fd84d1082d457e025846d07f613442228410a2bb014c10b40bd80ce028c1fc87cd0fbe21340428087017602f420f8119077a088c8ab515b807a0a4c2f187bea2b301ac0368342a2af28ac042892d86aa24b2889d113048d1f4641a87d0a2ab13940998524a2a70a4c1408f36a2a31b643a348b587f611b42688057082108760308a2a842b0c9c34f88b51051005610e80150429453e1ad8365021145360d18342a103151435c4a2f945e1ae26a4cd4909061214840482d864e20fc4164d258f6634943da47f3919a1fca8a5ca3b0df11a1e3439086a2931a2c8384d479dda351c0b78d8e9ddb05ac0c18eeca28f1f343eac8cd0fa94516103825ca2870ffc2355141896e14b289fc3fb00ae104a89ec3e12041293e0568a4e9e0f1c7c3b5480d9e0e203289dc761059219d289ac3c7226a06da1c1c309079a0e0a89cc18102da06146a7513786120e0a89ac32f07d144ce35c8e4d080211aa898c133061e043a44cc8c3113144be25486b8936f16f44db512d809a44a607381109e2305b40c28f10a24f007410b5125803a084a891c7290ae93c6e0b68f1aa23f05b40be8e50a23305b478c50f7830205b46a6408b8a8615d2044c08b00020222869c33b07d142fe830848b1c5142e626e84cd1c9941661ea876a9f171b9435c4f618f661eb41b383e89e0f232c4204879918621e21c0c309070129d63af8a749dbf170c2ba4e5f88d63936318862f0d7135be0c6905a94e302ac5384d5186b60fa26a5c3190685352643790590912414a437c47f08fa41922e3c5c710dd34ee099810a9a6b1d7c33a4d258da21d32669c71b070132ee2358cb988021ae2658c36507d132be26f810a994b0d8c1f54c8f8632043a3edc8350fb52a5e2688570952711f483047f991521fe2547c18102da352a543c18520b529d62e085a094e30324536c06901b9298e2a1875f0b7e168252fc16d1e0d296e05680e72219295e16b80dc949f039c2a78160949700c40584a478dea1bc42d24a358dea1bc42cd4a2f89a61c0c2934a2b8062021a513c04b013d285e03784410855284e26c8a0f81ce0154085488b861a0c2c016481d91162072505c021002611dc05b4a0180aa11b426f841093fb089410248a5911622922d1c471016d167e2d1845b0b3d27e622e84650b3919ae37883cf0cd51dae378876a86ff1c6c3a3431f86120c8418f837f00a607f4073802c93eb0dac12f49f18e161ba43ba86650ead26be0568309135d27b60e890c493c302143eec7dd11961f2a42fc85f0899276e421886293af00f44e5c0b1093e1f6c41a886a935f0f341bf495781621f5c04387cf91761f3a482c2cb046a19ba46cc95711b1228646688a082a31dc40a848c190761b9c35e88c311821bea47ac0ad01560f1c09781ae91d323a44828a0091d326bc47488f4935f07344ed48f388ce02b422f80ab0b42166c27988f29353060c76f437b8602))) (q (q (ReplayFast.packedGroup 6 0x4a9e94d849ea54b0dc4938c54902c9460e24a9182a30346043e551cb8cae194438b91caa4430a4c7ca437f83a2003201cd011088e00e4028837f24e213642ee900d1f9233d47c9847b019a384c2d1915704da0a5c7778f57032200d40e88a6322fe1f7c3fe9220a547460443052a18b6e06442409163093d4a7e3f3886aa2c721848658a6286ff111c01c8051086240448068fc919ea3a0c7c983f908f6018401980a723ba1f343e78865114e405c8b184d1253a3d5c0e8800d01be038477785490b4615dc54b816505361b641bf529d852e02da453c5b7093d200e40188a6a5371f44435528f801a44c63dd87e88073111c2188039005e015402b8d9119ea40347418f931eae018413c928f016100e6223843100724a6c26c84170bba40746c8900d19ea3e4c2fb80a107f201840188f5704f2074405887d90fa61f5c40087b90f9e07cc06f9131010927b613c89eca537364494cc17b1d054a5e3a0856ea52b07440f85293909e2192945c4970b3900e62238431202200e426c84170bba36448068cf51f264a2c05083f908f600c430f80b10fb21f4c3ea88a50fd6218c31e852f093e1ca42d385b70ade405a948d1b51c994a3629b882a80734a2c6c8900d19ea3a0c01c928d00c24a3e3eb87cf23b94a3601c80b0a51736441408f92a513432c40d525b87fa496a406c043101a43b2943c01b013d4a162a781b6a507083c08652819086101a93fc6290ce949f63f3885ea4f700dc243843514c649e64a08408a4ef069c52740c788b6031c6a4515780a2455a931c6e124c549d628e8a9683ef095c12881f701ca0d0a939c409108e212440087d103e20014043527188e201348c7526fa37a1622936d0e703e10aee1db82baa37f12148df518ba3161022935c5d10d7149a62a6854b2485499e02185e30815499630f87eaa1af019c24380ba9a7700dc2038d3b010914ce29a8533006e10d420f80850232435a69dc4b71a75435e2038409083e108425d85c921ad26de2a189b6a2af039c89691570b45498e107911aa4c3187c415525f8ebe19ba91ec4d9247949762c484e50851496e2488e5ea4b3187c133525782ca47940b0525580de0ff4221888ea4a70d343735251856e433a927c809049549362ea842ea49713c4309842ea49315d42b886db0e2e1ae2333c54309e216f421786670b350f3e39083cf0ed145b602e804123ba45b48cd5247879a05928cdc041233549162a98551248717b42f986b8a483167c86390cea47f134491ec43f08210dfe2e1837ea2ff02941fc8067032200348bf523b8462175c0ee52398b7a15ba91bc14b02860d0a65dc73b239a32ea91ac6d90bf9122624487eaa46712d435c523186be0c82917c405140d0b1e16382c9068548b626791cca457150c914c5bd0ae1489e0d581ad068548960738164a44711ac0b287230701488606f800902220c3c0f9521f85320372100c201005948762e1856e991f0524647521b859229c290cc62304cd47a603880730685478e23791e2a29b06948a6453f81ce47a46a4453d8a7a14fc90bc4c110b321cc42c51e982ca06948f452158942172426085e92427220c4385211844a444c449520f894213a426087f110ed483666985f122d6420423683fb09aa02ac24b85bd08d615bc38b90c101d247c2905c46f22ed482602a920788de13642085205803a0862901c14902820d0a900d0c7017d47661fe91d89e6b011c79a51ff8092027c12a80d8a3fb01e41a151fb8916066405d51f981ce47de02391f589aa051c08551f3879a0e028f8c4ed096947be8af80d4a3db11cc3a184e10aed47ae31490e3815a438a8f4c86f0aed479e2bb816523cb0f3443751e38bee469a8f0c5f719a5477e02e8084a3bb04dc04250cd8552074486640f783a209bc0f680f70f79476e23b829d009e02da8ecc62922d1475e14280b0a3ab473c86751d38916067405f41f9815a039c08481f90059474608486e30215473e3ef87d50161473631691cb8c561ae28e4c10902161b8c88d51c78426085c2fa8320a38b063c88651c388420a9c30386728b3f188c0e8859ea383420435c862d08d546fe311882aa37b20ac44351bb87f611bc23551b989de12d28dbc23b010d44fe237913ea36b03a425a51b3804e085a89fc5f7227d46961428243234a08728aed15d0641044e2108939219d04360898013021946c61428243235f292c8a38a2a881b11bc2f685f3081a42042bb863f08d546b62a886b8a35711cc32691438e861cec84091430d7146a61e5886ea34f18a414c8650a34b451c5255189a312292a8d1c0570bee458a8d0c4730e821932461c7d90fa61f0486588c2a33f001486d519d88de11042fb916ea33712f4203519980ae17dc20b44d789ae103a8cbc3cf0e421dba8cac5d10c25464e15490cea323113c22e8650a1a34344133518f89b2105a8c6c6290ca1135e26484d70d71462e4258840a31300f421a821d230f079c2045177809613648bb5185809a04428c1c75f0b350e0e3928382a303432c05d517f8fbe02ea8b0c05108ea45828bec1d104cd438e24a90e2a2f710448bcc6df0bf945de2228410a2eb01bc01651738bba07c2005c80f0146187c154882b0016099a8add16d0811455e08586e1041e0d7c88d513b84ce205442f459f856e099a211c6790b3e181c2728422a1f7075c01650dd80aa) (ReplayFast.packedGroup 6 0x1b1c2624ae180ee47f256fc47108212ae619f825e812b1d0c80e817d01292ad68418aa3886641a243ac543091e166a433c2fb1949208602884168fef017424087f5a54e021204ac095265e1b743a186db0db21cfc2ab8ccf02661fdc2b885430a92208466987f510ea406c77885b3032605ac6c9804d016e4cf455181cf165e2cd43fc840510ce38548084aa39616034467b8aa3202121d636e86db0db21a8c55c887507ba2c3499e92d515be0e5c58148758d461aec1cf8393074e2b845978b35162e10141c1866b164e2ad459d850b10ea2cca570d33d25aa2b9a55cc6dd0da21a8c3c88ab915c2072c5874ae1a67a4b54570839716092ae61cf8393074e2ae499e92d515d12ae658c8383037e2ae2718c4a10981342e1e388f88fef1b6c3a186dd08da1fdc68587f58fea401a685c6db0e861b749978ccf0fee11d422981330d46051c68580d507ba05b40c08c9f1b5a35542dd84391a9249dc0c78dbb039e11f43fc8867093d342e06a8d9302d64d1c77880131a9205940d2838090433a142a4816d1cb11fde74284751a15025699786dd0e861b6c39f80950fee2084667c10d1d6d208666783ef104205f4585c3e11f95208641080fd1615333e0688cce8fef1b6c36e8095265e1d0c36c87f69c2b11f424f4b0b81f62c2a69fc3fd22d11fde086856d0fee105c0288ccf1d0a342e0c08d3e999f05ec0be8d9296530b0466747f7821a169c3fb8a9f1d0a32fc0c08d3f1a1638540668ea71652375270ac10d1cfa1a2c7534d0b830234fc2d381bb0b7a3a9c759843908fa127c43090cb14c63754066934c965310e402e8481254e4c8a551c3e1037a3f2c0668e150fbb01742408a630fba4c8a54fc17d2039208654f810115451fde803817d1d2102562b687430db61b64894809520911fd60c0816d1b3644b478040958a3a1b4439f86d90e861b74997856d0aca1b6c04a85a70aae16f42839349026620848098d0b20fe00dc5948f170fea1fdc86587cf23f60214718843520ae2c9603a8b249e2f073c0c9817d03023c5c753912d1b592ca602d805d00c238c45929056904304cc4108cf7203610e423e849f10ca1f3c991805b00ba018470a900f164b124c21448758b0a047490748218d76208421c8d1a9043208443a88f9078e3524591c16d1e5120865928b2916122c8c0be84a1069a208496c534987ba4072894c51d081d025604a9349202206040b6817d22523a9c8968f16a69302549a4818102da05f49a591299a7e44a46aa534b812a026406880b7269604449a6c68b1cf94d2e013821905414d269a38d9301a21a2c7e5534782f605ac74291291de14d1621f840ea68710e424f5341801e4812998c431266121d61b2887507d94cfe2368416a67b0be41f751f382ca47cc0b0533b80a6043c99cc02704314cde24392eca66b120424f5333833a298a998c46d081d4cbe3a1873f21411db61ea876ca65b37d470f85e31c814cae23a80b695b7430402b841695b32b641c6839315b52bae14a8aea95df0a649664ae595ca3efc14a8f9295cb0a0413e901c83730c1c18681b895b32b641cf8ae495d709f41478f3e95c74cac5778ae307122baa995d32b15ca0e5456d532b871e0e8456c53298b02483a993cc6b264b10cc6324125806e456c9914121824a04840165323887200dc0425321807a02c298fc48121b52786240805d13c2436a98ecb6f0872315a8c2c307061a461264bc05d00ce325a98dc60d085d4c6675284331d351ba66b385e31b791a6e4c586e9077e4b8434d82d4a62f15fc37d5315890202fa060c067090e0302989c041080d4c4623284530c99494e3619252915b28ec456530f807a24f4203530d88ca116c985c6f30de219ba984c035260f0174043530580a604223dfc3f70f7d25064a090cea6073b8c3448f14a603456404f442589f2109429652ff831e167297ed2eb08664bee431884323354bbe2e092eea5f314c423e882aa4c3029c93052f7a4aa3d9a97ac17b1cc54bce27f8428a5e31f5c3ea884510c6101c24f84b70b4e15ca2bcc067084115ce2b984530af14bbe2789182a5db019c20f42d98062017449480bb145602141de811705b2088c45d52eb8866229a974c861093d4b9e30f826aa5cb018420f51e5803615240b2910d23ca15d2880c443013e14342144657862e084a327c64f08aa195a2c8c59122014b8e115825a8e2f1c5c38c846aa40f015421f9206a5c30efc3ab52df8866127a96ec3fb08da11aa96dc3f708721efa96cc6c30df94b5e389837aa5ab0f0c89b52d38d8e158439852d18e161d5a967c6c706a20e844924a3d8d821dfc51e52cd8c52194a965c7150ed54846051819d0a7649f405d50ed8fae1f5442290ed24221022964c543092a11aa963c73b24854b1601d8293016142f63af90bca49f493c46a52c3896a472a960c5c3252d448e2979122a57f0c1400648998d1a22b443cc89910f24af6305869d09d14aee22e876993f2166c1ea8768a573074c113826683ab00340e881d503a6201a908c0610f9a2134042808708420d5490852b78f9e34ea299c0610a6214ca923d2471a91201e12388070bd14ad603080370f9a218c04281c9093d4ace8f38160a5631194328485d8a9215c2403c85d100d4abe2328570947b1b9c51e83e2a55b16fc8c152ab809a02da8eec03323b94aa626384d32399)) (q (ReplayFast.packedGroup 6 0x38462a485769b2f48dc04f4d6d828e47d26a5c5dd231918d631a87ea9a8f123c2354d3b8866204a65cd14701112c9e23985709507040c0164a7f8aca11aa53dc47d0b52127a474c47d11d1299e3368d4a94ab01748fd4a4188d628f61ff8cb8944711d4502c0e70a92479c6a4471189421c4490b49e581ce34ea4e1c29d0ca907c600281f08ac70fec26685631cbd26be03a888e933b0fe429884830fd525f602a918e92f7122c593495b88de466249ac04b08821042483c46d247d24162409163114d23ce420884921961f4486d82df010d0e0e23a885c82bb05741c148efa4da1022476c24304de017401a8677010d23a62d8849e91ab10d497648cf80a2134456f48c18332122c2d6853122a920ee24088a69073122c05d46778f96432c3e6880f219919c633b845d0ce120de91088ed24a51de623b80b68eef039c0af466d87fa01e487d46698cd219b4235474b8e1e1cc2366c6cd0629117e89c8d46877f160457343518202157471841078dc6041c9184325844e198c10242618d7e07161ab86e681a702b40698a7f04c2442c4f281c5072e25f20e2c0d314fe23bc3b88325140a1e9c53d81c511be28ec193895b268e365a193c3570dfd071605680d314fe442c0e289e4864b034c53f8261015a442c1c689e484c3445c1928a0505ae098441b898b107628ec05680d314fe442c4f283b111de1dc49ab85c314ce0c9c541879914f60d4c37f432791de1dc49a7857b0b0645c449a432581a629fc47780ab0f521e745338a830e9627941dd81c526a223cc46e89351062160c96b81911c21098605680d314fe442c4f288ef0ee20ec41f1832506a60d4453d8261120d07160698a7f11de1dc43d4879d26a2299c541893507760c9a069c8ef0ee2034c0e28a050f4229ec35e845f077e452c46a445f81a61f1c1cd89e4877f034c47781c5140a1e8453d86bd0f46299c3e389e50e1e1dc42af8730838b0efc533935d077e299c06980ad015607143bb8934877f034c3e389e507620e3c47787710f3e117c19288c114f5098653385211446127480840d384c22814069899d077e0e3c77a43bf84c21ca447787b301a626745418261140a0ed438588ef0ee202ac2e0845f22e224d4192883713161d5c3bc86590b0a0b3c52a82d709f614145208a3d14f50c96477845f0ee202a4055883881a72a0c1308a05076a23bc3b880a90156241419280d308be0efc41cc97b07c5117e1a9835114f6147c4834325874620e44be40d391de098439487b114ce2814541870b0ee2034c1928351120e14642868a4114aa430c98b9111119d034e533890504c2281422f82d7015202ac0e680d30132241a41cc3a1268e270a22fc8ef04c21ca43d88a67150628141da877108be290441c83e3038a23a241cca8304c228141da870b11de1dc441b8839131622043bc90c30b0623a61c78935135e279222fc46708be13fc28c859b11d124164ad8261140a0b741a78a83076a23bc3b883a507c60efe41b898b13e109861df826113390efe1e282f308d2117c0558905059d0986541872908d2115c22f82a7077e19d4326866513e223841308d6d222e0bd44be889b0c7627941318fc49adb256c16f8223222e0ae444d89e504c6408a477cd6d02a229fc477878d140923be6b6815114fe06d423484570c9a1e1c477831714f53bd699989e49adb35b488b4d97a4a6270a6b6c0ad015235b46cb8ef4a6bb07344834d6d9ada27943a5889b14fe0e945024d6d9ada25f417c838d1409408e17c897c9b2f05ac6cb4f418a3204226b6cfc31ada115c234826d0ca135b60548f411ada4d746e1827d20454d76011801104da085c13a8ffd0c7629fc3a589e504c60bc44ce4f4184f209ec6e14d6d81523e047a082811ad94d6e35e86e6a6b31b2418a5357815a02a41c68d46a4431b0c1894f378dba446a477c0ab11de2674054889b13ca3cdc17a82a29e6f270c0548023002225f410d826307223cdc9108d70a6ab095410b5333815a4cca3bcc7790eb31c2c3ac5137879644da4b7c2ed12dd480624692010b3d4d4e39d9012a6a302b405581b108ce117c47a87a90f3a166a9a7c7130eb10c9e38985830eb1018e0318065064d4d361e383ec91d345c4474534b86c20c829a4c3610dae446a652c48719494d1e234845701520d7410182a522361b8436e864ca6670f2c8825155a2aa162296cc7e7111947d6023928723e922160e88884a3af00ec8eb52a78e7e4a9a96ac07500594b0627a860f06854ae62459332a56b1ae4726840125914ac60d280e724454a9e39c86b881ef029c07b431d86be0c7243ac4f110e949760318195017546068c08084a00f3e846cd827d200d449e0079126a3fb00742ff842aa38701bc21551698ba218428aac88d0fce02ea894c7c104d541fe12881d70425415e15490daa02717d42f786b8a01f0adc4f04fcb88f64ad278bc45325610ee618083b910593a9e0cb8a629c2b126403a860d08552c662438b1899ef1f5c3e787d310960184242808522aa107a667c2730161329603390cb1096470c86d4b35806e10e42034b33807a101a593c53110b6432c2d691fb0332016c92e4b199096432c03392ed0176139497f4b17a5720812586c0610841223e1fe843f111d2c2e1fe888e960b150c2df92969607150c574c47325810aee15d826a95cf047437d44c58ab6) (q (ReplayFast.packedGroup 6 0xfdc7f98fed1f123b6c298926110c54f1623e8ff2a56b11249d08fc9271a05f473d51139126089409d91129fbb0a9c3384edb914e3fb2454c7390e7e4ad2312c449115201d405586251ce73fb458bc1851f9122a69e293c3089222a49e3865927924d0c7c488650f9e4f2c431857b07ee498458b8e731fba14dc93b8eda962f187c01b88631086102459a88650f9e2184425880f25ca2c34811863902321bec3f78b16a79705fc09b90231fb94f262db8feca78f11ec7f048a9936e39ec7f085430b7a11d409b90230f9a210c4548b34a78b112467453c388923fe29e0c56f277713fc3d653b781ce06ca9dac0e923e10ee61dc887e88931a2422453639e3a05b480b533b8336162a80dc16d1e413a161fe93b4988705b476a4489814e1222224c4491885311625b933a988740740c2908e90b305fc8474449a77611244748a9f212a26dc75b462587fa4eda224c03707ee218c4308843166a102425b8a9f08923adc5118b2288931b2c25b885b0aae310c7428f95188a288c77893630892189431389b710b2406a9b1ca231de2029c9b189b720354efe4db8d18a77b01d4278842e90b316c49c184a110b238c29ddc6891a354ee60c28cdaa76f11d49dac66725914ece07c87b88f0b1e1446253b1814a4d8a9d7d37501b94eb694988e8a75721cc44e4891a14e081444b8890901b20349cc46798ea219e2982c0a5275505160a29304a75714ec8de9382a753178c47753a7874220da9d2c80f24b1202e40586e68493202c12453a3860e0c2c10c4f4d8bc63d329d0cee3273f05b47e4539d8b6e422209fc047027e0394085539b84ae09441a1537990fa1bea982c319260904a60949378a733187c13d917ca70b453452d50bb8cf63fea729c6851ff92dae341909e8f63124c03484430856183c21484f507fa394c024921b013e095c85d914d16d516662cc87b0a64b012412b938498c3009c10941ad835a2dae16488da94cf02ac52d80e70222068c0d28a6696d32da446d83c707aa1ec25b4c3d3078a1ec205ac0b5264a06ac5b48b6b086a31825b4c43908662da20d5c49303554c9605a8c6b0dea1bcc2188069085a4c929cbd077272b061480853938866368a9c8c6891b0902d605a8c69080610cc98e8c6300d202ac1fe888b008a2e62401c8030c794e3e00d80c322194df69be85c30e721cfc4e78382a71b1354511538b859206b485a53898b7a11d42a18570a70f11d4708521b829648dc8a6921aa70b0c641095383832614ec2c4538181ce4c129bfc54902c549be29885ad24dd4df623a93718b864dc29b0c0a526c14d3e2a7934ea6f7170c1c14ac1a49211aa05ac0b509262b0205ac0b515814de61e6815b03652b065608dab019647d682a84351a112b0621c84331a06032c6d140b5816a47d46d580cb03be097420183f31f62420c7f38d0904f6178c12182a1158147d621c9379019647d205ac0b526ea03749bd8f73009e40449958b30a6f710e49bccd1b26ef1a246745375819636ac8facd850d1236f2151c47523e902d605a82a301964dbc21c8d1d1a3619f4674536fa1063f9c343c67d21090a8e6df8d850cfa36f205ac43100ea10ac21480ab0546032c05a936f087213bc30683fd0d0d2cbe9b8873f21011a1e8089083165e12dc3439011166240442b8854926e705b478a4b2fa022420c59786878d0e170c59846878d0e3f9a597d011165e2cc60c29076965f40447f383db26e21c5c35c86db0e7e1b441f78b31210e1e4459753718aea15cc2699080a6df346c67486891a114ac62a492b0a36f15249124e53815601a4024888a842305ac0c18e528403084410051b3802646ca80ac3070616086a776c25306320052740c05b236e449a279c45308ca194a0d5c6f30dea01d42174141830205ec776901524ee3a02098c67f212501c603881ab09e603940a08130a6db1bcc217521983a248628e0c47323814dae239864d08ca15ba91cc44f24714da624292e4a6cf125c16286291a694d968f388e8999332dc0b48cc8a6c711f49b0c53b0fd51226298862309114d7e186830902c94d7623f8eb8a6b704a40919304a11b16c42dd908ca6af125c0d382ed019146b62a991aca6ab060480852b181564ac452d486b902a21aa9a8c0170056084a9a7c0e702cd4d1e227845d0ca94c6e370911aa62f1a8c3568600a5f71b6430049db8812276c53d48ef808623ba908c48b242107e602981f8a2ff121c8bf400b84ea002a33bc26f0ced0d463678350a4030adc90051e588ea4792975c47b25d5049621c8124a20301bc8805157a2ae20828dfc0a7237d492e247924a8ccf123c33348d5890e235241bc34d106d4bb63c3935aa2a70a548a940e3860a038a3ddc3050f7541fe024907e8af3121c2bc52d787764d3a955c491263547c62a591f0936f11d44db523d80aa48f2936c47525552b7e0288ade904311c4410523f8da6259a91cc45d0ca54886180830304d7188c13552178b4e15d2864d0c902b145768ae8014a3eb152469f4c3d830230f28f3c9db0811466615b81992401463e2988588a2e319942c551638dc217ea8aac14723fd261e4c3866ea29701249aa5147808e0ff405680e723fa00b2855c5d1215544e62218f34a1f722a459945a380a2168a866c44122dd430e2a39242a04701849914fc5a5f6229a77ac47b086e2c3272fc5432471) (ReplayFast.packedGroup 6 0x3d667ac82791f294b0e78b92c2a5b70af496d816b1ddd4b6e0c191f9202d44e60c190769d833b0413c8ece9ed33eac13c8f68a21f255c7bf50ed890200f49f99343202b06fc0e491809fdf169c24f4f7984f2337a27bc19921ad09a603880cf26aa4de4038803d116e02c43df930f0cf61f4c3ea85dd2196212c43184f704aa01249d1818104d137d612a863580de44e2134c03d01621f54431868511d21f4c42590cb0cf64c3c3df83f71f263104709901f203240849db93350c6a20ec15385a71efe14bc80b8269201913de4748df51ef24cd47bf92f684d312443af859b0cea13dc234845504d13f763038fdc9eff15e499b90d7219e089c10287ef077d3df61e486749ecf05ec0c08dca978f0afc5e3449b861a126a776d2551f5133ce0c7815e996700f49ee4c8385022fee0bd8e6c978f0b0c1a14bc382f606046594957a19e198c2bc48cb8302060c67948bb8232483a333c3071fdd01c69aa80710293060467a407185ae00f49bc867b01621f54876886300e20af434288e91176255c0a4866702f62f0a333c4992042403480c8e830ebe01d40bf86750cce405a0a4c2d70cf600f405890ed119605244abc8db030240320a4cf67007a02c43ea886311d21f5c42282d70cf643b40c08c3f2032255c17b8148919700f405887d510c623a47b387d70f9e0b5c33d90ed25b61774740817b216a232c7418bc39d6205d40d38e569197014c7769015119640648308c7b02ea0b048a68f209197069c4ab817517f6232c7844957a01a3104465c2c1244d22ee01e80b10faa218c47482d70cf643b4835909711b6069c7958175203d0dce0bd8eb8858301d4127860f221d0af605780d484d322a42ba41d38b82460a038d3791ece00f405887d510c61f5c42287d90f8219ec45b82a71196074c15e82c505823f046418c850c3e099c4748005212e05ec4ab8eb9047601c20e9c0b10fae1f3c3ec87c105ae37f45e18bc70c3e09a4133800503a6021409a88bb06e6384a7b3c03d01621f5443182d70cf643b445b8f7d1ece1a1447484911efe3de43af93f70cea119497753f994c6070c99a53f7916e0a9c16288cb1be901c60a480710685311642587d282930c640a48c44a7eb039c64753f38902218443290cb0f9e298c9f8c1bb23bd49e62a785c11261232e01e848124f2232c0584c6398d210cc63153ef8aaa11aa9f6c5e311454fae68f843520d94fa63709230a7cf01bc21653e596e22dbc1a153798c662b9248ec91d1d59460602e9180913b4de444e53e388663d9a9f0c6ef0de21ed2960c4910f6e1ecc382876115c210a4960842aa7bf0f543da53dd891a4f6e15b88c3918602c29ead1ad02cd4ede240919f81621f643e987c12196467c92c53b388fa16a44eb46358142120431a5279807a1204494863924f14a0625b9280a1db00f487650fb908643ea82cc3fd1a7e19d4964854720b1273e26989cea60b15242ba453f8a9214fa622c03d08122ccc2ee8c449973090c65c91d693eb08ac4fa453d8a6e14f290dc2a72731109626a85c30849452607293b6a28f0f0c437421d886a087210ac373042945069d980849e9b3a940b88f14991f014c6474ee589064d8273ed14d11b5394e20081d90059126e183810e816b02d424d93549c9b05ec75247b182d63c52310c6210a721faa24dce7d0872126c67480b51cfa126c3d8843122923fe4726849300d211f421484e507ee3fec30d85b102f64c1473d91471dc5393692a8ff28f63126c73e8431016a3fe48a48ee524aa3fcc23e8c25093201a4215860f085213940d5803d015e16c405887d30fae216c42293831dc6394c0c187b1243639347f68f4d0b8645042055149893639f42198fe0893739f421c86891a36452473e84310d12495484a849b093a1a2c05a803d27aa2daa9ebc6d90c054f562498069085213bc272842b035602bc70a90a10c1e31f472693d50fa6216c9c18f2924364f5c2e193d98306423a9ebcc7d0a5a060c84784d30d721d6c39c87aca7ab333c7df51498d1245229e9c4330872340a9e8c14709aa14b2981c16b1e1145265518e7c9c9b13bc27a849300ea142438287010856393430788b1068543b623d90eca0c73adc0b88f289cfb02d473e80af01b93fbe1ad83429e97142c2174e7d816a3fbc8318e7d2176124c22180690852139492a81ab015e0fdc7a587b126063e247f9861f08fa16c49824f4b916e00f47a693651e95418e3448fef24aa02d484a847d27a13fbe05a906302d605ec0c18ee31cf647e47f64ee585023e2273ec16b02f6060c7728e7d23f23fba831c68916d602d401e93d327aa3c2c83188630faa333c7d55063893223a483181a70a9e29d48a453d5a7a602d423d8f2927a212640d3854f14ea1a2c85053d382d602d279fc28504e63cfa9e8cfbf212a09cc2d889d6a79f12dc93353cd89b60c6c08753cb896e2cd29e4c20302194f1e4318a7aa4cb029c93253c5a4c235e29e1c7cf21c14eae71893ab11254ebe08383210dba15ca598c3c507d502d605a8b31275d228e20488a30c792cc69e19011166240449c69372a7873a949dac17d2021471606f91c4a6eb0fdc42585330fd54ad683b8fcd82fe3a9276dc61b090a1faa533c16d2021132e26593b48893014c53340b5a6ea02d422493ae8c4b3fc40c28fcc88934f0c22490bb08924f0c31292b5278a))))) (q (q (q (ReplayFast.packedGroup 6 0x229c110886310c2219413b880f1086212c0bc87cf24423bd4375821481c710d4079848507f2358c5c88b8d04ee14f46a780e31b62125c0d3854f269e0dc4468826b0b421f042d38869268514f613b8623014e00dc29e40e383a2188c0538037086a018424283f926ca23a42f285df10c62184421882b001a212c3108b3509464da434f84e701c50ad68088181056a35823b4c53728461da40c1928b04fa405a3b4c1df0c46029c24282d70bd218cc6d98221806e10d403083f9114e218c43088651086212c3e78b3508123bd4811808709761bac09d937504424afa2f4c623014e10d42428769114e218c430886510861f3c33d85e88ed319ec6da45e9973e2e849ba45378a6a14dca1185e90ed24a2c13e8aeb08e6135429f816b1d811da66c88535284614dc2f4876926d64eba3b4c7690cf6364a3b4c623014e00dc21a80f3090a0fe433d8d69173e2e8413b87691aaa14f61ba826b10221f044228829166a14f42044769a36e49dc1b887691b7517a62ab8623014e00dc21a80f3090a0fe406781df191e01c47e5884310562cd4204816b0d96128c260886d10e2220c2f486970b92215c9d68ef4991f364421a8c8f275d32ee24b85430b7a28d465d4c8f806e296c8db81a326d60f3418483810d561a8c127867b191d3936431886510861f3c4f24c8fa36e0c2493b80e71b764d9426a8c8f0bba4e140eb915c9977150c23984d50996397c3a18cba8a6f14d41368e4d28464a2c29b8d9104da0a949b5928b275f05b46a9536b88e6135429f453784da4a2c14c85371aaa05b46c9528b806e10d405887d51f95393621a82690cf636aa29bc0530156039c52d91b701860f341c086a309aa2814088845106320c7a299c48507f2029c0e891bf001a14dc18285329b4f218c430886510861f3c9ba486b801a07447c6453d8bca177c29e476984d621ac4744535819a14d43b48daa990703bc9fd4b8986be4eba582c1a70191205621888b48ed314d4726445d88ba16f427687688a6b033c29a8815193a10cc2428061173a34f45cc81371f8a04946d985dd0cfe19ec6e0913b1b7921de2a781a72515205629a84030832033c2238bc3007a05ec9ff8b888a6b14d40678815193a366469e843700c212148ee87cf10ca229c33d867f1b6636f46e08741053217dc32748158a6a033c5e1818302f600c47478ead1b4e13444ad87e999063ada29ac8770a6a1fa440a8b05267719ec6de4b05819e10cc2428c9d1a7a01847e291dd1b661f343e784731086219459a867f11d212dc6e08b051b714bd63a0936aa277170c3a0847326d64aa432648158fd2205467bc183014210cc02183f900c205ec7e587d5108602c48c48b3508121f2c3e785e503c6212c43287b926d223a408dc11b241d2e262198485261e02c44eb84b70b4e33da3f4c7e910ef4bd46b347e98fd221dc5c48437006a0184242913b04da4cec33d8dbd1a7a47743e78865114e19fc6d98dc109a21d042798ae8a67709e45fd513b886e01842428da70cf62e746de8d3d173247743e78865114e19fc6d98dc1218713442e1874115d24dac2a290c29b4f12141fc80a1030602c40bd867b0fa619fc4258ef50cb61fac2978ead1d763adc2688ae897171d043274b899c9a36aa43bc0cf193a20560678bc28fd336643ddc17b1d1d1d5621b90348a6b0334a114533894e1eec43b87e909d21d542d6853126750ad68088da701e612141fc8d772832029c31194270f96210415a853706ea217c40a826a856b2e2c5c48215886a010c20384b90812177c2f281d10c46029c030848507f20214043813b026a08f415a8811089a09ac29a8214856b10d420384b90c46029c030848507f2213c3de85330f7644ec15a87e8a84f35dc8088da707f212240bc8da924ee3532a12c1930b15508e9aa8daaa8430fec025888aa83f19fc8264f519ea236629f1c96d03d225fa135c1d104d53d4614a82931ea13dce18881f297cf4f8c7b94be597ce2f941a1541d886641aa97dc40108a2118c32992fb0ca1506e6ba82771b1950666bb827720214e4e9c98daaa82f03446d9541582da36429f9c6530c9e18ac30051c982464722520c73b0e86190c5204f3da7e63cf413e8f56a8271bd42935411807a210c9fe522b88e648aaa07c741213150362a184730b7e454aa05c5c30e821eca0a0c1830281502626a8ae8a2a71d042ba4f699ed20a4c1408f38a11b16dc84645b98b7241d287ac6ab21e92bae8a98aea9c1f060c0c08e0ea80f133c074810aa80b13545024ef182d60604778540380ba47727acd28502c92bae5758f58a7f7131c25a52db8a8624c2127c253049e0d0a876d0ed25b624729f9c279051e3e4a48ec17b123943b696d8e4d27f64fcc876803d0902500c058930f13ae32cc3eb84b70b4e211420485dd26d61d042dd85b120da495484c5403a5b605ec9ff5401a03e19fc81050eda5b64fcc0bd8cbd21da3a929ffce8304fa39b29fec4090bba193a9fdd2db04d205ec75b52df88f64b7a9fbc47309e615d29f9c1811c254f763fe81ec977711cc8db8a5b079a2eea9dbc5bb13ad2eee1c0886f0c5a19325dccbb917761ae29d1c4650aed443e23f8e3c996700f405887d7108a10243ea88630fa6212c865930f221e4cd22e6c6231965088611085cd100d4b6e0c092daa6f309a480e52f789164602977c16b1e3d) (ReplayFast.packedGroup 6 0xc241838375158a0e7c5614a9d97d605b460140c386120c340af935f01861184445408980f60b5c06d8b8f01121de254dc3db12e9022603d825f005e013404482d716be2d84137833306520c2418383e915b22d92044c07b04be0b5c199832906120c1c044824318020fa4601827115b1022603d8b5904be2e5421c83370652053419a82d704b202245e7817f1812353c5c1408986120c1c044813717a209bc55f8abd07262f4a044ca9b153a02240f5915a972b2f540bf8c4d1a9e05a45f84b8f80f60b5c5ac80b50d12316a12fcb59015201ec16b833506520c2c183804f171e222c06d80c304be0b5c184830d053a02d40af8b94971f01ec5ac8b8f053a118416b80db26be02d45cacbf102da30ba5c7c04f061601ec16b833506520c1c12fc25f04252e0e0b48bea96ff431c9cc4b7785ae036a5adc43723b92d665ac8c3e95af0aa456b4b5996fe01ec5ac82d716b6036c0618b7706120c340af816d17f92dfe03d83db16b20b5c199832907d22d6c19a8309060e01a41658b77179630741548af896ef1a2403d4b7582da2eb25b9d057017606445f64b5996b2306a5b6cc0105ae0cd4194825916c2090c5624b5980f60b5c199832907d230fc03d83db16da2d646054b6d80f62d6416b833506660ca419b8b6d04b22b1412193e4958b0c241838ac496db2d6c16b8335066601a41658afb05522f1257dc309060e2be657d839315f12d66028829d16b12d9e26f9184812f0e54973407b984a364c03d809682ab02a40aa4097812e2f125adc0a907f60144445492189b22b7a04bc92102d6025a5aac43321d9242e057890a9553063c0b3854f1831025e04b892186e22fda0a7c1d1007e3dca04bc097029d05560228d8e829f05bc639409786660cdc0a781af066a0ca45cc809702aa05a45f24097812e306a0aac04d0371025e06881910902025c1ba8b6514c61f7c1ba816902aa2f4c930918507ee137c61740978c3e0644184892102da2d9402e9211187605a44db8bd280f701ec6d8807b184a364c5cc817b012d0dc6199833706120c340af928526bd07560a6852681f309f42e6409781f2075404b80d483ab353c5e640f981f22f840ea843106e248245bf437186e2060c62641d5887207545aa818316d907565fb80ad1af6318a07cc90b155203e40ea818316da31349058bda96b30c2c18385f704350756240830916aa2ddc5ba8b8f16fe02b441d942110c2016c86581d495530c2407c848121da2d545bb8b75171e02b441d8d7b10c22e0c865806703ab47ec05d8b95031e4d3a07ccbbd03062dca03dcc251b260c24186829b01a201ec5b38b5901f22ecc0ea8bed1a9e305c679890483ab05a49508bd124da305a07ccd93184a0a6c068807b16ce2d645548169053603445ac8137006e11dc31980f91a9e2eb402e900f024a352c5ff40f982fe04dc01b8bbd0902017407c918123f6063c0ea4aa996b61de41998337061201340278bab17b62f3c5e982771a9e06bc5e6819115512d6e184830d0ef201345d589052542063c0af85b7006e2eb45e6883b0fee0134431813310864f2c24d4b5996b212045f98b6d1f8a31445ad4bf3a4da2d940be8b5a96cf01ec2018bf295530dd4554407b96ce0a6c03d85a302fe2f54628c04d0ef101ee06880a9066a0cdc5f983fb00a2222c03d890718e52fce068931c96cf034414d84bf176e2d9c240805d17e6298c48287e1189a1f3c93691dd17a92fce184830d031e06440cc8bf11ac6314225fc29b0b450756184830d17e6358c637413980a2241a07cc03708720fdc02e80a30fbe1f8442187cf166a10249919307097e03e409c81d49eab10e48764f4b8faa210c3e891889d9f11cc8ec4ec1830631ca6dac75f0b821eca6c9cc251b2603345fb8db182d62e626c9cc251a9e364c6394da7858a126431486729b2703340c18b989b1f0c2c18683fd22e935ee1fe830b061a011c8ba409789aa025a6b1c54f02cd025e023814709350246048809711151d2e364874a9a9f15249af4cf78cf6508a662cdb3197706146c84c8f9e9610aa641c18102d633125d0c43904d12e7e2a18b918b7a2a5a5c6ce11036517562ea861296f71b8435c4b799a7a05f46c8487189de320a3b4c5f712f9150641593c68a6b462c9724071819a01c2299c67f1a3d0526416854080e301c40678149193901c60668535284601c429981830ed221b60c090168ed3033c3b4846f08320b5c500818100711da60c187690cf6423a434c295202d1da602a8a0109be05ac33d8f290a92182693a88d28a6701c4a11843700c214d407984850ed211bc4be85f710d2359c01a8b9b1b66229c431886110ca212c42d87cf1dea4da404380850c12091409a85331af121a6237897d0be617b45cc8b9d2102502442bc67f1b8120a60558cba8ed34ceca11407180e218866cc85e98302401229ec13311a5055e09a8157226114de074811086e310c490442b58bee11bc4be40e3850202c2038c0cd01c614d415a843500e235e40c18fcb10862cd40c0816b096e3e4476784730a7d01c621a80cf06e201c40c08f9486e319ec6bd42b5a022038c0c08d7684d7485c9a14221a0ee060c6d540e3819a14d416b85370ed20ad4071818319ee4a2c10ac27d1ea9038e31180a7086a12140718d8f16f22dec6d388a681c703cc2f486330c46029c21a848501c6)) (q (ReplayFast.packedGroup 6 0x43d43518321060e0fa4355824f0e461ab4437874f11360bac119915d045a0fec2288ba38ca617ea5c9cba319ee2ea25becc39172606145be4c398306060461c4c499ee60f0c6248d492209312622d846118913dd61e183809ee70d7c1e183211eaf1a8c1c04f3f9dca3f6433d8fd09dcb1a2433e90389dbf0d7c190814d0dc2452a094c3c30e9e06dc09483e900e6033c016805302991d3e0eb874e9507080498d422d820a2a0a114c22d04510b4e11580c505a53b6e0cc8531090216dc3ef888722e202fa763c4270852174411b86b9232a154c3188d3e9893114c6244ec180ba2302731c0a321961fac05d852f25fd36c60cc92f69b2700f48e791fa9b1f137c2b8465b8cb62c32089c067090e044a6c3c62908ea152414d8a0b24ae194a6bdc48110822114865884b10ca435c99b8581093d35c68089005201a352c6c8473384061cca114c2290059359e35f86e69ac71c743b34d5d8c3e44a26adc54322a512261fb84889a9710cc1344d478156126487542d18e8215ca03bc07705a107d622a92ae83df07d400181ee9a6b2bf47f682431a1d33ce2f1903a81830304863826499b71a8c88346b38d661ab42aa4cb380864fb22ecc02b03ba1acc35685d927dd31f62ca81b298e706640c88f208e6b1cd43734c6f8e261d5a636c6610eae1a3c45788e098b7408479683751f8531360f48afc989344141c080e70aa62f9261fd0d7253e4b7a61dc629092a46ea61bc843256d24d62378934881b116c2064c3380ce303a610d3490219307e2a789308feb01843fa4c1d88ca3292456c4d31cbd0b2616490b48e6b22b4347473386ba3cda349c7330d261cd260dc3c7036d3066101934896030ea41cc8b00943f1b0c50f9252982f361c6ad4b0787160e8c1ce8b0695d740745758d5d04f635c2609c06723f6432c430843111d1303e474929f23f530361fd85ed2381302e01a824321bd3026025844100de027a603c24315f930168028c038bc62bf2061c0ad01851d2e1ca874a98030fec97d4bff87f23b92343c6890d0d2ff602993cc97ef1a245b54bf38d1242ea5f8d3d323e90a8e05682a297df0fe48df488584de2212562c5ef15892fb6073924690e315444384beb86ae4bb22b4c07b18d902f624380bc8847125421145638ad2158a5f2c0ad244510361fd840c97c311949244bdb8e3a11aa5eac75b0cdd2f4e2a781a709612f46865884b1efd2f3e0c88bca979b039c2a7818f02c12f2e240805d25464d0a5e2c0670ebe1254089c6750cde0a9c3038112977b0fe476d4bb984e6336a5dbc43319652ed601a8243010d1da623b8768958b07643068ac49767090c9844bb1806e1f3c4229187260d1fd623d84370fe92eb614e86509757261c1654b958cde261c7834b8f85024f6a5c1c28d1e7d2dd60c4903a96e724e499b4b538f262d4a59ec77b0f061dd459e42d387a20b4a5a9c78d16a52cc617783631661215642a88c681130aa4044905696db137c5114b658e823b7a5b0c4f90a4d208641085a30c8e15da5afc03322812d760b58ec696b3012c8b784110dbe174c2fe4b51851a0aa48cf4b3b8a9e02b41fe8d4695fb2bf47ba8b3b1ace3d5c0b6817d1d8e4e347314b3b83023d5a57ec1851ead22a62df854323061d7c27688a92781152e2a5854d08ca12543af92cd0ca219bc39e926a957b42e455e4afb819a02d22ebc2310bae185257cc19121ad2bb63c493a695b348e433a4ad795ae2b6459b878316a12b663c08797167d2b5e3c987910ef62cea562c62b0bb52b0e28a92f2957f4e943ef45cd8502173255ec3fb08da4b22554caa91b662ab60bd8eac955305fc0c18d3c953b0124902809e94eb11cc3a092cc8963125453a412b896204ac0784a6d809e4a7241cc05d107124a603d8c48911701d4249842a8d6f431c90c46b5890224a2358c4d502190dc606790ec866f0a643004335a3ce4d0a185c4951a69097e94f925084b302ac185830d07fa4b520a9c62908e64b22059c0cf016901ee03d81531a9e02ca0dcca6d2169054e760807a816705ac5fb408f807a4bc40584089a5120ba203dcb99011205545ac807b011e303c60980b301962eca059c43308f60b5c19a83330172019c16580b30fc2432c42788610af223a434186070d16306460f86710ebe3082059c309061a47ec05d8aa916e5024623d92fc811f054c03d82d7066a0ccc5ac80890166032c16581550d6a1ac435483290d6e0fa412c808f05522ec45dc8bb5053a10cc13883db0371023e0aa80a9011e301c601843307b6264c0488afc811f055402280a906160c1c14e8213011e027463189951115096616b833506660b2c6028c2f176e0a7413883db15ad054e03d868918f902ce04480cb00f60b5c19a833305962d6404480b3008607440aa825905520b5c199832907d20cdc184830706e206bc0a983db15f1054e1848c3317de06448bf8153155909665da837116e906e60548aed12ea0242059c2d7066a0ccc0658bb705960aa416b833306520fa461783db15f50226054807b05ae036c04480b3018606e45ae816d16c906e603d825f05ae036c04480a90166030c54e8329066a0964199824307d22af40dc8bef07b62b1255ec2d706660ca41f48c0d07b62db20dcc07b04be0b5c06d8089015202cc0618a9d04860ca419a825906660fa455e816902de2f4c0dc8c36957b) (q (ReplayFast.packedGroup 6 0x15da905c4430c1a470a875c4b721d513362668ac1a1022b02213c6f50de6109a902c86304da50428fac32f065606da8f6c1010629473e31f864508d530ee9348c3aa37f0d6c1b18218943f0d3450f51a58a3e027a8cfc7370e7a28f28c5c51b13ed461e21c9185806e49ca8bfc04d0ef2036a386c47b086e229a34fc6c50e1a172c34f5175890202ec94f883a8ef30a6c3bc5171a4c23e4a8adc54f02c1454e22283fb16b2438a898c2b704f6490260ec4951082307489851418c36120414082b71186000c0008fc524b129fe21b91a48d6f0adc98f8a7f0d6d23ce02e8481006e10e44794c3781ce013461b50c9833a4ae429d90c8a26310cc4208845163221942d392dea253420490e5107895e404a5d8c46523da48b253fc43900ba2ec43f0931e80f301e4307842a91c7351c2a38545248645822b1c68311223bd226ec4dd0ac521f62af87598756040434c456d8ada29fa350c36712c50c4e36483a106250f062c283c10d421d6443e88e2a1ef1b5c9a54121824201ca50dc1190279235e08c84a101fe13ac50d813c8d331b1c18a88230f8a21cc46b84c10d321cc287acd6311fa194a19bc3370c9943ae2ee893ca1bf0a6c8c8427f84fe35760e885e30c3e204c65990e9108e0e546ae50dd856e00ec13c88c2a173145428787b6a16b2cf45a98b409f8b431c98f4c6980f631a27cac80f22f93e461548b7f23250ef61de811705a93d6602e81249e6f0fec2008600927b00f449e840a9df30ffc1fd84510aea138a778c727147935669f983f29a8b0f1417983f09a671b0437c4cf387921daa60bc3c90f420fc256cc62915b1105e0248416850f05fc7384275982e0a1c13a485990b23ada624cf9102f63a3256ac0dd01660362569c0b51fad2b46569855f15a12b4e569855d15a909d613a8d5888cf119c230802c975301149954b83a726366246ccb83182d105e1288b8e86bf04ac07884ad0a450236237841680e70d7c039808d06720fa23bec66525c104a63be81288fdb02d406d47778a9215ba094c6f911b24b5a046cba9078e01cc094835f011a0fbc3d487ed0eee058c190845308ca1524370864d189206146794af388ee19323f6c073011a0fbc083c5c31b1502365d483c715e6199c0398129020e0fbc3f68777011a117c2b981f522ca1d0433a8b1d1a6605b4778867d03023512778c1811aad34ce7e4867d1de605ac6ca4b1d963a4072116c22d07cb061480e422da03a05b478f408d820e02342b983e4811b02a40948ba9078e1fb43bb807315e6199c083835f1e6e476c1f2926d03ea2c8423a916524c607f411690dd0cea023406d8afb1a663b94778868302da3b62778c16d1e053b960b68ef89a673f24772901c87cb04a45d483c707ca1fb603983ef0cce1fb41af83210dae1eb2679c17d1d463abc3448e7698933f2480e868920213016808818b02f23942568cad10ac22b525d4c35f00e60fa2579c07306be093e1e283e882bb0ff41fd8446820b040c0828371206a410c6199028820b36ac6dc8c331b45040e0678d2d06e2387a039c105180a01cc5d48aa880e730141278af3020a04a4083835f060e040c3bb91b702ca30e422d846108a62df4067914d0a1605740398a83085e43742234c05849e0414094835f013603340a6810318721dda127c10506be3d5c04d8d8b049e05325d4c51d17112e3e0eb8216964311442308570963b3bc45d44af582de3772579c107020a119c22b80ad015214742b8845e820b041405480ad1ead2bae0ba818d1e392b961ba8b1c863b123430d8b8e842308447418d910312405a18dc45527450416094831b063a3d64082472da1ee4042350c58515cd093e17c926c820b093c370810706360c74082841502061b743508129060e0be43278afd1b161ddc0b28d0b078e30e423090fd1a6603340ae888b02b62bac5798ae527b22bd4602872d19e52bce3748d9895d72bcc5908aea8637093c370831b18913e460c48e8e989331241af814d1eff03445544c4986be274c17c814d23663124068910d1ead093e127835f064204a47ac4f73993a10e46d54f59a36e0be49368f568bff4f9c21484910bfd3d5e69c8edfa82a354a69cc16b03023bba3aac6ef0de21eb2127c24f0ea9310613e82951f411d561af81290642342c1f2c7771b15093e1af911b060e0f946208755049d310669c875598ee0614620415b97e2056c3aa90289a730d7c88d830721fa075c1f283210206041409482f9042e34cc69c80cd1136362e6aa8eef02de405a699c0cf01a234ca6b9ceff207605e48024d55830a05b478e4d3981aa117c039816508c22a0a699c89b08bd30e61e38c388ccf1bc41e4866698930d7c19086a1060e342c87e81d71dbd30e644d81ae975305b46aa49179b1609fc6b942118422245c69981791a71245e0b989168423061c1084b21875a0e5c590489b9eb2057a0aec23102b904a61af83c302523d5c88d46ab8ac2157c51f4239a1da387a0aec2370459056e5f88cfa82530f0c44d835f060e23e41f48c4902ba21bc46883810d5643d40ad801f22b201cc11c81288e9f36cc4858d0e8cdb156c84842398b821eb4286859b089e29b406a42338cf642420adc23311360d7c1e1838121ea0fa4624910502b61a8c19081050cda0c1c355824f0e461ab4468874f045a08e422c86750c2108ce1af83c30702) (ReplayFast.packedGroup 6 0x29ba596c46107f600a45969257200605dc7744b2d88c20fec014818d02ea495c77d4b1f84e600f415491d4946711845194957a196212c4ab4b15845e185a54dc6dd0431044e089899383024082089cdc10226421a1cac9b1072a2762171d22f13f5044e00b81131ffa1de40898ffd08a229b42288017016e09b40898ffd05da0be454d88d11326116423186752042034406683fb07fa0b8c0e381cb037a2c548178cff1eca389423d803523012c5658f8b1520e230fc7234b1f9eda30fc6fb4b159aba19ec7e3499388b2118c33a902107f6264c50a82e30cca41447c18fc71aba429254dd02108c20fec0148a9b04da05940b682e31e623c147658d5d1dad2a6e2288017016d25d654d8975072226c254dc38b071225b21d4ca4112e20ea44f74a4187220e544c4411382260b8e81083fd02da06140be8b1505c610cc787938d20bd0b8e1fd8f05271a4102089c3fb209a1a0c58f868905ae01ec231846108a21004012845907fa044c83882e320420fbc54d828307b62cb47d691ab148207442ee8a11075643a2089c68902264284171c2d707f60ff481083ef07b627dc2238afd013a0a744a682e312e9044e0898b2da04206148494a9b85ae40841f782831535044e34190a30086077c0898b2d1801044e3418b1f0d120b5c03d846308a2116405a8e47194a019c0898841181e101c84d84b70ec6397c9978a3c965b010c3418b1f00f6118c200802508b246ac2ee8409108a21942288459004a1184520921725bd2c7e2318459163d09361ab824c963f4c2c6444b1587f60ff474a84331d412bfe34190a2841b1b642fd41fd83fa08340164ad982320d6443d86e692e70cbc4b94acf95fa0a4c1488d90957711545ac4aa788da13449a24a37815a15247674a338052058250dc1691aa5274e18691f288f3364423c889582fa34f2439c02924ad202e90e8dc08817464c3ef8843081511e65ce85f71b322e642fa85dd10e6327401b88951b5610249b288451b722194265880b239a404c6d9854d1076229c3868d2d08f211fc6d180ab1b7e0ff42788d3f0ec6473c3248ad90b360b142e08d8513071a2c6e0489590e617dc7b98d988caf48fc32b487d806e10e44ed4873998a47e476f482380de207e22191fe9017135423984cb26a6397a244c4891af10c3618680ef20251f16196832120fd014e11a86950cdd00be0178053009e2aa23b0c17f1a791d3664e818919791c66007801309de12d422d84288d8f404c31fc9cf23e100be017874c83ab159492b402f83aa005c008863f0c8a00bc235856d18d2159c2f786d90d8e420437ec6ef0a4500be39d87410bde1264634802f0dfa273a017c49909261cec3a0802e8a6b40841448ffc805f17dc024815b08b611e4029804f005e004c2ee86fd202612d427287191b46327429a8d988e33056c3dd8409108a219423c93551fde459237ecc6b190e19fc64241d580a6012400b8011002617bc2fb863f0c8a1b6463486fd0e9a1c64235856d03a91d36027804901a9075636390810ace0d0419881d4847308e470347198926111a37ec73b0bde1b6437785152026420428484b48d8f1bd438c91068d3f30ec23784128d33180414c85fa8c270ce43b086128d2701bc11b861486271e2c18945c7878a0bcc65843bf8e361d32126c80b04990d461ac887b05df1b0437e41bf8942286c2e384c2823b0bbc35087ab168e04740e48aa6823b147c5a3811d162a01cc09181bf1575047628f8b4706a22b3c08e87a7169a1dc41a4851910fa2d0a08ec11d07730d9c1f6411d86a22b3c1a4851f168e0f141e383c315fe2aec58f82230a32143408e8b43168a0efc37683b886a30d9c04c82fb13060fa21a3c7a70d410c4e2ad869285ff1e3417383e285df1b5c58a86d516861b445a687010e060c4c17f8b2d05de0e5458f83c307d90bfe36b8b1506262a9c1a586d5168603fc17f86d316921b445a681c107424b3c40f88230f8a4444439869f0a0a2d1c2ad878f0d310c4e36a8b430dae2c541898abb0da22d3428f8b470ab614345a286bb023a040499443138e020c4c6858b2c86271b545a1835102461b445a686d7162a1b4c5a4834707420c4c36681e901e6274c56743518a1a2d1428f8b470dae2c54411887306a10bbe1778aff0dae2c5417f86d316922d343638aa701fe0d2c18a881f10461f148888873112a1a7c2828b470ab61e2c34c469f954e1b1c25b8a33146e2d1429286ed0942046437d84eb1c62169c34f84830a6246f42c54895a2221b5c58a834b05fe1a9491681c316962d1c2828b450dda22541de8419043e185208ec117023a2a9c2868b4485df0c5c1e283670d421b4c9348acf05de0fc2934cb49078a2c5411d81e915fa005417583f0a4b3040475647598ac21d6217ac36305ea0faa924c36305ea0fa21d9c3b307c50226033808895c32b8421751e9a3d20322923c34b26b1490608080fd11e148b6375822707791e163c2860a846b19bc11a8674a26711bc2fb8650a18f175c30a84010059197e2988481014616dc76d92f90cbe197405f92d90b152d4626784e122650a363a08473053244ec32984f30bea47342638ae884cf0a341548b510c3e000c0008267218e415a911c04325292366300934684eb236413a8dbca44319fc78752198c5211cc24c930b147a42046a34bb197620c6a908c5470e2e)))) (q (q (ReplayFast.packedGroup 6 0x1b142fd8a7c989b1b2435e89cc982f2a446b38a808b332a641ff83fd025e13e42e0859895db2a045038a7d15da271254cc3a5010228423bac0810eea2a625f0c46308a210041fd86990da6081c5d1497f97c225fc4c44be18c7618e454049a18cc62a321d8c66113410e3e1d0838f13590bfe1a783b1071e0bfa5e2c3b1071e0f8a34cc40107f61a6222ec54508b92d6623292ba96a710d47e54b4d87923132492c5a720811b3e36791ec86970d2c49249c388ee270a2ffc06f0bfd2c061d18b00965f1e0c5a94a69807a10221ccc49124150bbe1ac82ee86f30e641bc4a658b7a4b6a51fc04d11a50b4e17882d2868f1b441a34079892201e2040c729010102f601880bc93d7124482c49c7a7c24b0207bc7ff01ed25a62438bc4929b114c597490b8b864f022a5c4530a951abe05c890a88bb1abc22e482188aa2f823c7c46d104116aea0e9084875b353c9be411d88020ff430240818b5602041f78113023a1dd41d6808108c6114417c8e470ca618ec3c74919813e056a46bc63b15691e3e468901d073227aa2d5c78702250eb63c38a9483d703ec923411d875a146c08e41e583ca25744a481eb128504761d6851101021dd417583fd0f1e29a408e89f314a2275491f85ab0a0a147c4b48a8d14ca24641a48c868f1f02041b38c171d9602041d68367182e0bec3c7808106ce0eb4288846108a2007c22c8d4501aa03242ca8b4c8f1f005c00f91a48dab1e3c51f43ad81020d9c0898775138e0eb2040c3a5022602043c58a0281031b541d28c891362462c1d2850513fe14444fd82eb080a281c91f8b59129a147c1a488f70102235a644c3170da92d362bb85c4875b1e2c53b439b875a0e6c4b8477582262d343ba493b927606ec4884c4d88c6118419e83c31de11dd63bd877515212d360898b4d0a2231345348c8913a20bac1fe85050a36147c5308a31122a10141a58a81247e16ac4b28c87151529a62888a6899131dd40894c878102106c46b4c4d8eea29325a6c7750f0229ca534c0170052147c08590f6874b044c1d2875116991e5e526840515011b565a38112874b0e945a28112874b0e9454c811308020ffc1fe86d5247e1b4c2d58965223a2a2c3cb834f05ce08944f786eb0a0a147c18083b114c2245408c82d5100a092c28d8b2c8dab0e9454082eb0daa29cc28d8a31080a144452646d5874a1b545188521039a24524b3c21918991b5618b8a8105d600ac00b8405149a1b544b382191a1527ce51c8a85080a29423cac3fb07fa056a3c4c99f080a265a1d2c3a5002e00a43ca8789062e3d023c4c7890f2b044c1eb80170052044408583170f2a0fec1fe81470a3a32223c4c1130f123c3c3ca478f880a29a21d2c78f074a3a0a3c7c78f062e044c3c483d705d61e5484d90e9149203f44f992310dc229f4202851d190d43a61fd83ff0dc6138a84dc1130f2a118422885771e1f144c0e389108f1f044c3c7909b1e1e41c428f90a59382040451f509b8f120f5c3ca89cd01f604044f98513149141c692089b901f623fa787c5111e1d41067be8781142940be36886a98d52268a803c1c712291e5e3c6879714e53fbe5a581129abb35742714fad88c200a40b28df702c1310605b8c409f1b10041fd91629edb10041fd8f6c9efb1e5c3c18a7696871e5c5a14f7387f640ea301c6e10c053d9620083fb1ec93db636985fa9ecb1b4c3014f5187f64122798c40107f617ea787c4610daa3be254dc02b002e1b6454d4f0591a20ea277dc46308b23b5e1e28f7c92ff18dc4bf4ecb88a2005c17c80b69c8f1e1c4c24e31878a0b2a6fbc5950cd5357600b80290212144c0884c419ea24122175c2eb02260fec82486852069245e8038917050231047c64d0b92ca2a0462689d099ff05ac77f41e5a7c607940f389c496b3284408983fd168e16ac3c58a091406106c28289fe969323444d64b2d969228c23cacb2d15221e545394b2d8f121e3c53749f392221e2447b42eb82260bac1fd8fd50d1640d24d3c32d21f1268e3788715147906fe07f81be92c70fec1fe809d088d1a66369860085d7118c228865705d6194414d8397004a116420091ab07f6401481d818d1b31195e1fd8c5685d7118c22881130d32194c600839707fe404c67f82ea872f0fec62c42eb82261a6460082eb0056005c32b42eb88c6114408982eb0d32194c38d83fd080218441fd8b591346258c4f983972009268e544877b1519258e1fd87038cc2412a34cc40107f61a6432386d305f22d1a19bc9a30f0e269a175c11308c60fec22c83fd26160cdc62b82eb0e06014c67f89c7168d1c0e1fd8c5708b2118c98584510802009432891ab0e061932175c3fb066e315c22c84632616044c2288401004a0ff419686150ce619bc1758cff22861944381c29b165a3662175c46308a2194c1758b46866f1164231930b08a210041fd83fd062e1aa44b1832d06d61c0c30a8a3d1a1619bc38a83369a17114420083fb07fe4d4430091ca92c7118c22889e312c61b4c32646a986521aa44b14cff88c61144200802508b2450c38a89be9913056c643c9f7145a1e245184b99973229bc3c38a7298d70fec1fe9031086e40925ccc78b0f222a425acc98d0ef626125a5cb4b0f061e4c54a4b4d8f061e3454c4b4b942a1dec5064b49810224525a3cb4514221e1c5064b458f261e345484b438f26) (ReplayFast.packedGroup 6 0x1b9c17f894905ee451404c81c711e10bfe464883d05fe2d221bcc9d106d71b8420083fb069e0da61078600869f1b84231845108020fec5d142e59e8217ea15cc90f12c9098e36f8ef884c3277c20289e6849f1b644d141cb924e321c50e41c18382288412781cb13ed093e0e0826104c6093c1e4879d21b231a44d186db0da214b2127c263049e0ca419983e8849f098451c81c114421e0408987a7145a118c22c82b9049e265433a866505be0b6c4a88979162a1ccc51489b5044e494c45e88971316182c34b877c849f098c1278261038228843c0811304c6005c00f82e48573098451c81c114421e040898263002e007c15c824f05cb391c8cf80b50b8e0d3a166c40107fa196433090af1451093e1b1824e8573098451c81c114421e04089845904c6118c4ca86750cca30b47f4919f17e63ffa131c2610382288416b82f305f60be4634899512a225e4111914713ba098c1db82cd14721e04332871325c2206415c42cd8f3a268c08986d10f2228b2130ca31010209843d08a2d059a0bcc17d837912a220cc51d8bea859b09841728369132a28c404083fd07920ffc1f4832f065a13e43af82cc86d30b94518808104c20f242318459054e0fa41b1836912a228a433982df07390da620083ff07fa0cbc19684f90ebe185a172ca31010209843d08a2d03820f2420083fd05ca28a4858836b06d225445f588bd105e32c41bcc99505f225e41bc918a86d728c404087a10a550b96518808104c21e840e083c905ca14ac1b4c2fb19610b96518808104c21e840e08a21143a2544172858106d2249a172ca31010209843d089510382116423082e50b3a0da629582251462020413087a1145a1af43b886f9117e220445e8897024601cc1b486970c16198c2e3899486d326d4518808104c21e8451686bd0ee20704510855f07561cc2172ca2108a2118483e85b70aea4222130c1c108c21164130859b143a4164172434f813e036a172ca29147228842bf846308b219bc330909684c3098482c8a2884c328e451880811442118c230845108b2181c13084ff121619bc50c86610cd9098651887ad01010706130834f145a070451c877b022607ac1a98359069a27dc47d89b50f52144c0398a311432049c0918a1d0782249a0f5ca2d14721dec08981eb13ee0bec3d4836314621af437388bd131627c4127899483d728b451c877b022610041ff83d70f5e1bfc45e88bf119220bc480883d03d60b944ee83090e360e7c4da86dd0d720cf443742e587120e2c4da873312f107ae1da877b07c60b84172899512f21ccc8d489b513ba1b0c18a871302d20dea0e0c261069e28b41b587710f361e8c51889f70d7a0d4c37388bf1192240441e83b303820d741b489b511f60e840f543b385ae0bdc1788979132a0e8c1d941c184c20d3c516836b0f4627dc231840108b20ff40e080990c0a43fc514822b0ce62654170839d8cc63fea0e0c34f145a09841b587a313ee0d4c3cd87710382286451886bd08c6114420083fb0dce22f4462889711060e7451286df220618041038652873b0ff42008605145218dc19290a7132a077c97141c191f627dc25b81c10a521664493436b82261e4c4a589f6869f0d3c51c879f010240bc518434f84c20dac1a78a310f4a278a1a7c46304c21d44228872917c2289432686370d9d09862d383fd12a20984516839d146202043b887ab0f3e27dc51c834f05ce1c2c1da90591de228a4330822518da4b4483592df11be23844318809115e210c1238d3b0d190e761308a2d0f4a044c8178a390f060d1c4fb426192a200ac00b839d144a4694518826102261e4c3bd89f714720f248778967136909863b8879b04c228e482c88bd112628a28d2ca2508c61144394808117d618dc32688c9107a1b3c3d189f705fe462e46889dc8d9f28e482c8ef11452198484f439d873a044c040877b146228e4301c6d918d2268a1cec9510ee20e744fb87a90f4628c451c86bd17d61c2c45e88bf131622044f88995078a0bcc51886030e5e18cc79886df25a62862301ca3107d20d6c1d589b4873b1dc44a8835708020ffc1738c690d9e28c436c879b14720ed437f88c9107a0f8c723919f0d721ce436c839d136a180c1df897907162772723c46308b21bcc9858c850cc228a21cec6d907120e744ee89790c8e0efa367c3d706ae1bdc20083ff0e522fac72387af117e2324480883d05fe2774390911d15b21b7c4da8a1907421b3a8b2ca49145a101453e4f7d860e1b7435c4971873a25c2637c6ef28252a165428c6f13cd2d0e5a18a030f222832492c9251efa280a8b1c0170052042c108514f802e00a48a751078212138a87cc331067a0fa2874c46100521c6c39c816508bd426e3c0877b14dd341e36d89a2886b10d46834a778ef61e4453b505988020ff47788610934319944d05041a6de2fde5fb8fcb97e63fe2449c8970cc2224a301c20f0c053d0623184510c9a498c3294e0b816a382a79bc63712c93c3e31b8a789de3118c00b8025003e116401483fd046a431c3374b7b92da20dc4c2460388020fec3014ad988020ffc1838b7a872b23dc4d88a0d13fe2b644fd438f91a20e3c1ca4e478dde1bc43d74aed83be25fc101863715d9322610486e11e6d2c5620083fd16292ae61978ab895b303fc56c4c8787fe0ff409784f88d8b10041fd86bb0d7a)) (q (ReplayFast.packedGroup 6 0x82603982038eea2a641e483b883df07041fd83fd02b607bc10180b300e61b5c1b0801f2236455487b420380e61bbc183840107fe1b5c35c836108c61144101911b21ee0cec10483170e6e195219dc01f1e69080e039801f21ee306479a41ef80e607bc8ed934883df005c22880b704da01cc87b830f0382007c01483fd0676027c085823b040612dc55a8be7180607bc8739266867701cc0a390f686673c4480842b9939a29243ac8a9084c325844b2894912a644243ac420d86662d32039c20d075e01cc3b8826105720704231845108020fec015801707fe0ff41f887af0f5a194c1a785fb07e6440c109839d06c60fa419d83c7078617041d484f913aa26f44dc891f078227421f8c07304c2070420083fb07fa1b642fd83f118c6467a106c3af00e6118c2288c69041a194c8cf83f183820ff4993420d85720984039820d075e0e2e7c6838a841b10041fd82fb041a1eba1c5c3fb0056005c1c543af84c210041fd83af0db2191c2fd43e392a627ec16e899685cb118401482e502c10ebe15c80730f5e0be413081c1002e007c3ca83e3013e32c41998b4d0dbe0eba1f1c3632492081c48943af805211843d782f9002e007c04f8cb1078e0f0c0b38451243a362a1cec6e103be114423186530ee20ff45bd8ab5073a20dc31d89d0873b0e7454840738572044c5a583af0572044c5a582610eea1b640e0840107f6005c00f83fd0c0217ec323935121de0cec0398918874b079457e438fa13629dc54a433796861ed408942ff918e0464890813c84c3098417f86db07fa0704631840107fe4c9c35c82b9066e0e3c2b5873914ee044a1c7c3fd0382098417f932706521b6c631840107fe1ae438d8bf108c211441fd8017003e00a42718f35028e04240b28733016e2bac9c9433787fa07045f882b9003e0cdc11d8f35263205f4194433788020ff44b0860515122a541fe8ef10cc216aa194d0110866403217fc2b90eea1ebc17f826108c6114432683370a260ca219bc46308a20e3a194c017003e02d406d809f06c60fa477d904085ff0ae43d6877485c305946c54261857227cc8b281c108c611643bd82e106520b8c1a983b505fe196433a83371ace22f44c587570e2646a41304337876a1dec5218d33117a262c8d48a8485ff0ae482c81c113e60ff417f85ab080a0e92194c2b913e607041fe8329080a0cdc82c85ab074b1984522433785723bc2194d16505c20ae44f9877b02261ea422c846305fe19d42e3852c85ff0ae40e083fd20b216ac3308a7885c30ae44f9916503821dec089846308a211641fe87af0c9a0b843378ab512fe0be482042e1a0b20ae60e082b905fe0cdc8b283e30f2e02043c387a305c60ca41a983a508020ff485883f105c21e22194c3fd08c611443268ab512fe0fec22c83290d1212f438382ed0ce50ca61fe846308a219341d28ab50c6e1b144bf8b4506a61604464883d118a22bc1eb86f108020ffc22c855f0cb219cc3ad873505da0b9c4ae8aed0456096c194835d1f15157e1fe846308a2193455a90850c6e19f45e2855f04c2267c3909137232e16545194581982e1b14373455f8d221a3c3318f0f151512f6a0e867b15450fc6634846308a21934378840107fe0ff430286150c22087c32c875b0d721aec39a84391546209c79b895c866f0cdc1f1c2b905fe118c228864d03820ff455a897f1732044c3db83c924920bfc1f18b9902261edc1e481c1002e007c1fe8bf11962027a1f1c2ff1732044c3db84510572118c1c7c64d03820ff417c838e866f0bfc15c83e30226020454c8a9115020f2435f84bd07e2351416b82fb066e25942898b2d104912f654c80810056005c1b1835b237e342a1f1c7a303820ae417f846308a219341fe851307420ecc31b8ab48767401c50843a1940e071c484438f92fe2ad217fc6f107f60ffc38a83a305fe0e3c36d83b2871f0bfc3cd8113071e0ae43c9916485ff0e3c15c81c107420bfc68386d5093a40441c488d104c10e86378871507460ae40e083fd138a10144dc8c631a0d0e3e1c783a0876715ac6ae43a388020ffc7be43a1857245946348d06871f1c5415c81c118d2341c17183c90f3a044c3c886d50b2223e429442ff83820ff463142b98c060ae2172c0c512450ae60e082e505fe0ae45a38a99071e2a4450883a3071223444f7438f85722d1c54c830f071e28341d083fd07f6005c1ff8029202210cc21c8cf10b86402c1d98a490a261b7c88343b3802e00a41fe84b7097a246c73f438f95320c3c1c783a387fa40442198a1f0b8605fc805439d8c7626121c5c21307e50ae61e487a301022a441a6838b13de4cf4433898914820ae21c5c7a3010210041ff8721223a19ac6fb85910dbe15ec49f8a610f9229321bcc7a301020f2417c90d912e63eb448a81bb18fa24fa17fc2e503822e6408987b705fe29cc24e83c920223c14187801700520be4658810904c614b217fcb9905ca0bfc537834d24a622fc48083ab0d920c3c18a80f304c6429217fc1c1093a0bfa131c46104c50bfe17283ab20210b960e0846308a20ff41bc808105fe0f243d182e513820e2c32988d712d90e2e17c8cb106d7072447842e585fe0d6c370840107f60b9217fc2ff06d626c21b4c6e108020fec1b442ff86d627341b5837905fe118c228865312da18ec1d1901c85ff02043b883530d7a) (q (ReplayFast.packedGroup 6 0x9454c88d10f5d02060c881ef016e009454c808108c2114490e840107f60ffc1fe87b70f5e14742818963088e01f4127826102ba17ea130c20f03be02dc0128a990ee21aec1ca8aa1049b02dc0128a990ee20984173824d0571093e23184510ca60e2a116c067118106460f7851b0a4202dc0128a990e023cc4040846108a24874231840107fe1ecc329815da23a0a7401484610321020605b8025153242e40f7402582ba0b840f78517016e10041fd8017005200941318109229e3d04881402588c20b8405b84510aea05740f78517065e020419887ad08c61934012901d08c210041ff8029075608b40b2911d0dc60dac4e04025816e25fc17c832f02ba0b840f7851708a2118c32684610aea020419887ad07921dc40158017004a007c01483fd1aa231340848aa915f6093c92483e91b1644d410c832d068a0b943af8c03218e267c53e895d14f20b7c3318bf30e69093e23080b708a215d4014824e866314540ae432f82ba02dc1978a910a2a07ba197c0b70dee01cc0ae8517122a0b840e48a7285c30574288850f00e505760ae82e1016e00ac00b832f05f60be4468838b12fe085c80e8fbf15fa09dc1cd8988865f05741e480b708c211441f78cb10f460b742b78aa9016e057417083c907d20d6c230845107de1e8c2b780170052007c01283fd065a431c65882dd065e118c22c8afb11a20b2c61c867306621aac1a3436787f64d441f983a486971aac526855d14e50d1e7f690910cfa423a198c46100520584228856f149a27bc539893f12be2742170c15d016e118c228865308c2114401483790ade2344170415d816e0fec1fe877502ba1eac039851d088e170c2e0821b06620b74554433188c200a40659135049f05846c5421b87f60ff422380d1069505760f783fb07fa0574106c09b088d057605b877502ba1eb20f2c32f21a5057605b87750e0210c405b815d013a093c0f28367041a0fa20f2c0b708c61144015801705f2034406786531eda086c4bf81e521da35a2127c24f21ed0b7600b80290215093e1b3802b002e00a424d810f0dae3d049a48f31169a0fa417d82f922b9084600b8461005208440888d8b02ca46a41f182dd0aba49620e6c1cd1219084650182e712b1044e184871b05dd041e666816f1a2102de083824f03de10c4231846108b200a4108811306620cdc63480b71d960bcc33a925721d2117c58e873f04d22e4c51e40b7820e093c1988337022643e40f782110fda0274228801715aa02dc634838705422a6c1c68a3c866331a4089846100520cc41774113820e093c0f7846108a2005c0148113071e249499e85150a4202dc2b8810b15510cc638d873905c10846083824f04220cc4089834712490cc6377832198d2467a108c107049e0cdc1c781130e8231a48cf90f91d962df2083c4610052041c0f786dd0a1e147400b810b06420cc41d1871b02ca08441c6c7391b150d2e21883fb07fa111c2e081048423041c0f7850f0a3a005c014821102162662108c113020e07bc28d824f06b62d2a0c8c16522c5041e0f7851d020e0e1c0f783fb002e00a41fe81090a1e41c41a5819102261ce4108838d01a2111a1c6ce4b1f9205e473b419183de0644127839c869707bc01480170212143c83881070e360e1c0c8824f071a0d2c39c8c051d450e360f78029002e04242879071020e0e1c345868902261cdc39c8e59203a05e4757434b8a36044c1c683e1141a26c44ec88f70d820d341c987c306950e7628d8b4a820f07bc00b8029020e1474084850f20e201ec5ec41078322093c17781071fdd0e365288a490efe27ea083c107070f118443942ef8dde1b4451e419188c200a40c8914702c906463d4933d03221ea499e83ef05f64d4460041918b4e07bc218845107f6005c1fe80b715aa0bec9a882ef03ca0644067844683232b541fe90ed1ac2357c6938d43032230fa19dc97513b225c44d642ef88020fec9eb42dd9362252416e898e85c70e7c1c689ac849f00a43788715074607bc1fd83fd088e026c00b843112c60b8c6348d07021e28f454d824f0e522bf40f2826d070e02cc19d8c0310260bbc5218909138a210430380ff10963a6c2bc8dd2870f1bc438a83a3147a00a400b8d07021e1d0c8388ead069f0614741433b8052005c08790711d6d0bbe57e80431806228c5218a7d12ba242453c861b0b9e0bbc112878485c71b443cc86a88413118422c875d0b35080e101843308723402101c43520a507be03986ef0382118420083ff00520ff410186d103de1e6463186b9233e1c6c39c8165156a3bc42d5867b066507be634807304060d1c0148461040601cc37786d108020ffc35c871b02ca268c104811303de070400b801f124a147c288810920e20b8c7b2833b247e027a19dc45107fa1fb4536872d086610e465a42e383820b8c3c189f2841331a4089807304061b440f786ef0382118c23084510802005c1ff802508b200a41fe86b91346450c38d8165068e249428f851102120ccc83884331c9e3a5c0bc8e7e840701cc10181ef00e61bbc0e084510802005c01483fd0e02318c9b8833b02222aa403984510412118c8ed86990c9908260f780730dde0704228840107f6005c01483fd0412318c38093710bf60cec0888797069e26e41d58328869f10142b089c507560e1a19dc3fb002e0ffc0148519220d) (ReplayFast.packedGroup 6 0x28cc01283fb02ba072c29483fd0202056c0a38e8f02860bac09480990b820f540db817b01962e0a04cc02507f631640ae81cb0a52093c0a3814b013207bc05b8129004a0bac2e1810107f600ac00b919f1332059410c8e8f20b23bc48028afd062207020b2c02508c20fec01486d9077e05946b9424f8f2a04020f7c15d004a0bac3d78101004a0fec1fe90591de207bc81a81eb05e61a0c383415d816e04a4080802505d6118c23083fb002e007c01483fd0dde1c04382851f0a0a1e7c3d28a3d02b641647788727013e07bc0f5822b05a60f2c895412987f6114401282eb039611840ae80b702524874104c34b2075057637a86fc8253072c01282eb07f60ffc1fe919f02ba0bbc1d185230a5a22e4094875f03de40d433d90488253118422c83370b420d94094415d804a0bac8cf87151de205720f7c02507f6412a0f5c9a1076226aa0aec3fb004a40d417f904882530f1c1f482fb05f20d9a080c1cb07fe0ff450c815d020207ac51686c10412288405b8a3d0a4607bc45c89a30e3615ec51c812913b908260e58a1903d628b4360810102ba009417587710df202dc45e8a3d13161c2410489a30e3628e44ee877d0776265416687568413072c50c81eb145a1b0401282eb0ee21be446288830b861704472846308a20fec1fa83fd146208243268a250c6e179c8159037208a40f42e5847b0a621502104c101004a0bac2e1802508c6114420083fb207617ec3008653053a060c23c41eb820210041fd8017003e08240f7851f03d62f842fd8601049e027c126c29d243d082605b802502020fec4d18a391de241643818a2883df28840e58a19004a0bac2308451146248742ad832e83d7009417587a51462118c22883fb03d5040601282eb0e0228b435d802505d61dc437c88bf0fe2231444186bb02ba072c50c8025002e00a408080f309861a742508a1d03de28c42628a210a0e043c3708a250c6e179a0f7c6a3002e00a41d18110820305740e58a19004a0fec0f781011d1d07be45f87f1145a1aec0e58a19004a0bac1fd83ff07fa28c40f78e891d16130c262847b0942288424f8a1d0b82218428384f9109623ec08a92e506a1040635183a3020107be0e58a1903de040608089b483df28c4012846308a20fec37081eb8c9a289431b904883970094175877108c611441fd824d03961aec36d87010dbe1b8c26d8a31145a193451289b5069a1b9c31b88c5117e3a4444188810bd6179c18886970e5d072e126802505d60fec0e585c10a2623ec0f781eb208507be01282eb0f46071c4fb41eb849a072c28988fb0a2228b41ac84fb143a009417581ef016e28f43848771002e007c51c81eb0b0a027c4a88927064e22f44c5877d132a0b34062875701b60ed417989f6839707bc12680b7147a00941fd8a210662341c38d8a3913ba0b9410490330afe160c0e54209804a0bac3b8857b04124b5c27f850111be28b447d8a3b06d50b9612681ef016e28f4198871b13ba341c51c802505d6288417287710b524b5c46f8a3b068e082427f8501145a23ec1b5c3590dfd0d1e01283fb20850cc61268a2103de02dc51e82e5004a0fec19883470b52410a1a3c1ef049a02dc51e833107f60b9451080250b5a40ca198c02505d608243ae93ba85cb009417583fb05ca170c81d42e585ca0cbe0128f7285cb009417584d50e72118477c424d804a0ff41fd902903de009423083fb07fa0934289815b028e24a417082e50d463be2172c1ef004a0fec12683fd02b624a40a38401139e0ae616e8e8e849b0fec1fe815b049a07bc00b801f013e0b8c01282eb08c611441fd83fd05721b6c38086df0f6e193417d90490d121c1a15cc3fb004a315c51e82e5209200941fd82b905ff19ec82542e5804a0bac231845108020fec39b86530c9a081c30042e3804a0fec81a42e1804a0bac1fd83ff0db6138c39c8a3c849b009417583fb0b8609343ca82e11d1605fc81842e188a2118c1fd83ff09c61b6c36f864d004a412400b801f013e0fec1ff84e30dbe1b6c012897f05ee0b843448e7085c30fec01282dd82fe40ea126c02507f624a40f784db147a093415cc02505d61d6c778424d87f6009417585c1049a40cc07984fb0a221dc400f879500fa3cd458a82b914ba240c1ac86ff10aa10f215cc02505d61dc420d84e715120ae4486424d87f60ff4126815a85730d6443d86fe84c3066432f424d804a0fec49481ef09b628f407984fb0a22100400f83fd1e6a181421b802505d61dc42318459049a29744818a5906b21bfc4639121027a045c4978bd5004a0fec169899b0cc6412a126c437004a0bac3b8841b151224341ac82ff0dfd07be0128396838300941fd83fd139226f44ea841b0cc240b20aec02508c60fec22c86f30de24c2c5148a390cc2317205bc0250cad020617889f480e711ec96f929308410096228846300e602dc326802515320fec1fe8081038205742e0851d088e02cc0c883a10c6e0eca0c8d0691c824254619908282bb057404081c1016e009454c87b70a42118422890b9243a064487b9070832302dc1a58eac82bb009405b8a990f6e02040e0852121720b72040c43103dd01ce2ee80b7004a2a643b8840107f60ff404086990c0201cc35d86df0dc21edc28e850312c6111c2e0807d072a2a840ae807308620b8c12690112032010c9b2415d816e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5845f681b723ea048c09691d1063e0422063c0170a92039c92b8bed14b611d40268be50aea031c2c991f5239206da089c473140904062a48b2681e7005c1e781530cd502de53880d88133005c11882370059020600b8f0717b61daa015c437181500a60d991e8804b05ac4d4401f980e3fca00bc029004a0bac1fd801701321e643d38a1520b23bc43818a08802f00941fd8c5701320f5c00b802505d600a4377919f0052009417587991de241641fd9049209607ac176867d1fa9005e014802505d61e647789059016e007c1fd802b002e03cc10b809d010207ac82540f38052009408983fb26920cec80240b780521b4408986ef004a0bac79887370202191c1d1833a8137301c7ea4099803e00a428d822c8053007c01282eb0ee2118c22883fb07fa026401480f3016e026c37981150a3a19343d791690a061d6c2238a3d15b201f428786bb072a2a8408e815d122227340df8a4882bb026c379845108c60264079864d004a0bac01487af07fa007c8b4875b15b2045428e877107f6143c223807d0a0602dc51e86bb072a2a8437388c5115e22f408e86ed01361bcc2288463013203cc326802505d600a43d783fd003e45a43ad8ad9022a14743b883fb0a1e111c03e8503016e28f435d839515421d7c32c8695043e18cc821902918aa1a3427383d905a9047600f811501e600a401282eb0f5e140c1fd83fd0136114423180990c9a02dc37991690eb628f435d844700fa1a5410f811d12aa29740f78826822b03cc01480250f6e0baa04dc029022a007c1fd83fd141205745358447013607320aec115005228240ae801e81e700a404c8115020203cc50481bd060e0c244e4838913d106f608a80f3037a29ac04c802505d61cf423083fb08b2467c4d186f5146a2a3452c857f18a506f608a80f3151200a4504835311ce026401282eb0e82007c21883fb07fa169c28e850f0f3624344948a45151a467c37a8c4703ca072c6278a59090a197408c8745133a4ba2079c099004a06f4175402981320094175802901e606f6379832081e7009417580290f3a026407982f303d602dc0f2919e81e700941758029013243e419040298052114404c802505d61e8c378846108020fec1fe8c5701e618443ad8a3d051615bc10440f3813206f408a8a8b13920eac08a8a89004a0bac3b88099005206f44e49253117e2204480834d15161af43d18a6b08a2118c326863306260c5452280f304c500a600f83fb07fa083482c81c10052045448680fb139107060de80988053026401481bd86b63d02014c029003e0094175850f0f5900a601283fb002e00a40878e8e82cb06047e4415d8a3a071c486409981320094175840107f60ff4115838b02ca057462c836712fe184482c875b0745057608a809902ba260204cc3fb07fa007c04c8446827b3bd46228a4a813305940de82e3027a00a400b801f0136042401283fb038241c42878c5718b2366404c8b74838300941fd8e8e837b0b8c00f802505d606f417c821b038106f60b2802507f606f20e0c307004a0bac10887b6827b00941fd812981a206f208ac02507f607048248115049e04f400f802505d61dc420083fb07fa0b344c289890252322435e86e11286111c300822506ae071403e81df04910b36127845108c604541b4864c822b093c183802505d60fec08a81c102c9093e127801f002e00a44dd81108517118c22886db0dbe1932127c02507f63a3c0e083fb004a41241fd802518ae0bac62c919f08a210049b882dc8383070400f80250c660fec200910300523e3400b83fd088e026c08790711d1d07be4aa82e713fd07060f781c1045b0fec012900508c211442ba8185207508ae4b1801e84231b744d1833683df18cc01283fb03de19f433d86610cc63f54015801704220bb417b899f1356072c4a287150746259c4c74211827a26344b586f10e2a0bc41d1836683df18cc303802505d6118c1fd845903ca02dc0e0904b1de21d6c339875f1a0e268c3ce83a30e7e07bc17882ed06cd07be0f7801f07fe0ff404e822b157243fc5b041ef804a0fec1088fd483cb009423183fb08b24c2c62e41cb804a0fec62541c1803e009417583fb206a086c0dec6891fa904f600f802b002e09b409e812912c6085c1368451002e00941fd8c4082cb00947a8415d84da007c01283fb00560ff4824900505160a447ea8afd2296111a094c02505d6118c22883fb0252195209ec01f12c604f4136838a827b09b401282eb08c611441fd86530253315c08acc59233d040601282eb07f630bc618919e81331184228857505c22c8200fc02505d604a42e083fb2086009417581290b860fec81d8101004a0bac09485c10b86026427281cb0a0e057409e88c510a61164643801f022a03240b281bd08760fec1168e1e837b00941fd83fd18d610dc8138ec11c31059601283fb206240cc21e8ec11c35045608083fd07f6045403e815a827b009417587711a661bfc1ac88fe822b009417581290132141c1ff83fd0b8213e40b282f1190e045447581e5037a23da08ac1cb004a0bac094809907fe0ff42e084f9022a0574643877106b21bfc4639121027a03f40dd892a82cb0ff409481010132141c1fd8017003e24620aec02505d604a42e0815d0132321c283893a813300940ae81cb0a5204041fd83fd02b6051c74781691dfe) (ReplayFast.packedGroup 6 0x432c42581cd0f9e433c92e8ea71dea4b9498386eb044e0914416889f10fe13a434e84a5177a182a1d4c1371b610e96313882a873b10cc03080370fea3bd4043911308110de693d81c31eb1081686b920f0fc2213c46a41e7840a0e740f380d1074a0de2127c8612196093a1d2c0cf1a5a16dc2018433012230fc082816f1a7a063c5278d528743004c94341e7873a08140f38c9d086e0184386886110963bd430383a11b7e18a46d38d2d181e329424a8db887431c3443090cb00e234b4127d2511af1079e23b829b03ce46342ee8afd073e093c2d18cfa849f11dc14d918d0bba2bf41cf85a3049d0e7e21992eb0086479a127c47705364b340668629015210dc030870d10ca1f3c8ee839f006a093c8bf8dcc83cf2bf40f380cd0742347465583a380ce33d41458cde87430a6c06685b7006a1fd409b85a303d345fc74741e78b6e01ec201843301224bac021844710c6218443288430f9e102420384b7019a079c8bf8cbc83cf17744258477053611ec1fc80610fea021c972813303ce07a40f084e512ee2b743dc85290dae037c37792c2873f45fc72e439d840a505c1028db3053611dc1cf918d0bba03341ce85a320750e762198d0f1c6a0e7493d8f5903864b7a1cfc0cd15fa42446878e3500c2405c1458fb4873b343c03088650f9e47748bf8eac872f00dc030843308f6218c43088651086212c3e78b3508124b9481191dd0bca22ea1c4c9570f950d661ed913c840b081457e83891b0a36cc6cc82ef08de0d6464e4389872e0e221cdd0cb09ed0e5e23b839522ee0e5c1a7c17f069d0e5e80b817d1d590e5681d838f830a40121c4cafd071e11dc1ca85b7072e0e6c6748e7b006a0e221cdc2ef02fe32f21cbc4d922ae362a1cacafd1a1e34d47f690171f6a00d4015828303a21f343fe929503da1774188897d1d590e3e7ea903b05de33ea1c6c49526164394189438b8d163a521c4c1370fe90de66cc846f06b345dc55443578196390a177c70d253600aa102c43306ae0d6457e8043040a36cc04892eb1a7a218c02381471086101c25b88d308bd081657e80430c52196421982ef01224bac43188611086102420385dd096e2bcc065837900ce303c1028ca5092a3fca177c4331fda032c71a8067181e422417783878d16424a1bcc37906d606146e54379830a2bd21acc35701ba18a4201835915fa111c1bc809125d632f473d93c310c90de657e825d08660fe46878d351fda3ab403090e1129e1f2c34582cd01b6212c84988e909323bd4844860724bd0d661ac8e7315fa18a41bc92eb10ca1f3c8708385830a33d21bccafd0866343c69a901721c20a0c3e69187108617742038af3096e35541b5ca3f126e44b21abc35706b3010c57e435786b22bf41ab843325d6218c4218409080e0dac1bc8d8506b22bf41ab843325d6218c4218409080e0dac1bc880f110a35e21bcc09106f239ec9758863101e02444428e6c86f310cc97588631086101c25b8147147e362a1b5cdbf1ff608140658368840b4bac430884b219610cc0338c0f22ea433c2bc8205266d0da60c28e1686cf1a0c7f64365886601843fa8ef5010e04ec2e4822511221a0c403435986ae2bf41ac92eb10c6203c6748365110a4ee21b2c18519f10d6697588650f9e438458b40a5814a4a3208dc11b0f710d5e7f68683212108c6118830a83fb063c1538422802f005c0fe4353802e473a1a8c01724210d3600b8ac08697005c2b64121802e0482114c01704510d1e00b8a828677005c6a34337802e47aa0a9c01702a5080600b82008663005c958432f802e4702193c0170e2d0c8600b92c8863f005c5f241f7802e07da18ac01721c507e600b81f88417005c1054313802e11aa016c01700590c26222913e811f11ec047941110c64b7c2d393f6860f3c5c92b430584ee167a181c29f0ca10bfe219837085c7187c13b82e280130aa400440ef88ea03bc95942f1a6e2253439c8159939e15c2004c3750a7606748e987df0fe6203c0048158855b10cc60e8d3a840b2b9c15687ef04090bbe314896885db10cc02188ef08120b7c4a0400980120992175c01708e2238a173c72507090b9600b916b08da12640558413082217c426e84cc85c7200c0a742e180c2150c41a85bf2306063c27280bb12724b9216ec4751b1d0b564268f4b10a10b4e2de8b18859b00d4431886110ca210c3e78409080e021c0f08b5e85774084145c27703dd098e13b814e849f005c030843710c22194652824f0f9e116c24a86690e2a021c11d82fd0f3a33ca127c0612196212c98f8fdd1de909263af8052847f489c8f442378a8622a424a8a34812b02543a3423188ca12c2117c543255908b693684df2506334a115c5c30389087e50084df19a610343c7421b83a209ec30f82bb2731084611f8562841b10244ab88408053005c237918d259a02ac16284991b4e351c61d87170d2a490c19f832d067215440144209a53629ea04bc61f03a222843fe880f0c7a025c0f941ef856e3f142cf41eb8a5a0574295411780ba1204430886521961f3c86d80bb260e477c15982b1022e24b20f2c8d10f69073618183050f71072e1178694838f0adc98a41c58e824fdc047c26d011d07068bd916e837f2ac455b8405156506f6056855324b5057636f912e824749b405485490229047605a8e04822b005c073804d244a)) (q (ReplayFast.packedGroup 6 0x3fe2102c20d0bca10cc0338c0f072e4b7c4ab87cb108247748118b35026a070c10243a38d0610cc0338c0f1ef63d3c4db8e650712034466a43898866019c15dc38923b9089e094832505762bf411383a301a212fc67d43a388461144466843d0fbd089e57e807b044e034423183c701a20e8a106c043086608321e3c1950b76348a113cafd044e1a0c0338f8905163f22113cafd032a16ec2d3843300ce303c23a90a31ab6425a0cac43300ce303c0218c3f25be01cc0ca886310c2210c865884b080e102486793370bbe089c37d87ef0c150aee192806708f60fe403d843715fa0aec1a98463078e0a6c9368035097e10dc26d84dd8cfe3a5226dc137201e19fc7d243c7853649b425f83c6899b3ae40b48f2a878f00d40518e931f4605a48ee813703a23c0c3e69181238a00321a9c07d05df02e406d42bb886e019c2ab8c0f072e4b7c2d385bb06f2177426282ef078e0aec7de42ef886e11d44db83ff06a6437c17744c58e821d5489d44c39a36457c8244325864a39040668bf6897b010c219806123ba04dc3e687f5108616c459a8e3b096e4e22258cafb1c811216802845982da3bfa1acc3591ffa0f747e4441b88ea02a42a1849706250ece3218bb0864b01ec57e83250766118c20d848508b1128668b915f2085116603d846308b1126e0658cfa890b01ec23d843700c2121403d84630e8211d43418fd51852458426885ed0be644a2242c4631ff62ed43e788650802127a231c5c30e8211d414d84f30ca61d54954856e8837010c231841b090a10cc2e1874108ea4b7c4318843080e12dc90e83830a5e2fbc6218f9288c7010c231846b090b16c43418ff288d701f421984030b8611ec96f87f510c62184099884310962cd497284b709ca111c29244638aae0f0c200c5b1212d0ece20083b308c301c433f8e4488b3108c341845199d2457c7ea443d901e221421dcf9f086b457c66f44239a3a457c825441b86ae3472200c41b080219fc20dcffb081b1a2c85143c7878616ec2d8909c878700d4030843708f61fd403992df026e218c4308865072e210c42587cf26ca2cd497280870bca4eaa192c47500f60c941ff83c7053610343a08b030786193a206c0d108ea0ffc1a9849719550f1e23a854316ca11d41ff807b078e0d4c24b84059956457c70f43ff8e8622b21e3c07b078e0ffc2dd84018d063ff21ffc043086616f423a92df10c6203c4218407096e397c1c1874306a6125c1ff88851bf90ffe7e483fd82da376a1e3c433078e218c96f85bb21450f1e0218843080e12dc91543538b7a150c23a80a9146a0c4c22e91cc864b11d4192829b06a61d04581864f09a60f0e2688d5886a726dc2bd8353076601c425f8e1e876703347214353886e155c23d8397093e16ec810835300e205f46eb4353819a3922192c07d00f60c941a98fd5073f1a0c82543538a8611d4054916109a2397c1a9849701b50c9603084370b7a150c4db857b08ea02a42ab839725be16ec177874116061d5425b84c709a644ec59a91cd0bba212418981250fa2125c09b802b1b910bbe01a8ffd20421a0c1218bb505063f1c75f87cd03a20c449ee41e780c210dc23d803725be01cc3fa886310c204dc421884b166a102420f86cb242904a617783b303ce04a419283fd15fa0f0c1cf8c9d1af2111430f83f115760f1c34282a71b720c2c6e0439f873e36621fec1e702520bbc19283fd1b7e44c46bc43fd864a079c094867b1ad50fc65bf90ce87b3051c50942ef83ce04a419283b315fa34b41778c9d019e4e42177cd2d173616dc1fc843700c21c34177803510c621844328d850fea203c42587cf00e204ec09a8ef5010e08941f18d788767079c0948db2864b079c6de812987660f64192812907e22bf41fe868908e20ffc0c2861f078e10048a99018880344c40688ffa87ff03447c443fd82de1a240688ee287e30c941d9868901960f860688e0682530c941ec83b315fa0f84094439f8bc60e7a1e0cdef019e3d0a192c3d907660fc41928afd07820fee0688ff8878305bc238806708f61a0c84f8f2907824254607843112420fd60bf8eb687830c547df861920ae09bc1548f950fbd0c961f883d907820c9482443bf82de45d40c783be864b019c2db8433073e010c9758c3f00e6303c4318861032a210c865884b080e433c99b889d06490f0603385b71ec610cc0488c3f181e05bc0c783c087e30ecc0658e4087b30ecc1ec8afd211e0fc40688fec87e33e447da4115822a168a0cbc67b00ce11ec2198d3b181e2104865884b21ae433c92e8579266e065c11390ad10f2205a1ecc3b3019638d21d9cafd07660f641e1838487b32bf41ec8d1b19561a240668ce887c3300c1cf43d98b6e0fe421b80610e1a0bbc01a886310c221943fa884b0f9e04ec09a8ef5010e08f41ec867b0dd6203c1f083e3814e073410d43e19f1203346fe43d99c8203347fc43b395fa11ec8478d0f086e01841ec8e35075e303c33d849f0d0a422484885a7212625a42329183076612c21ecd08f079f1a240668fec878f028c23d83f90a6249f427b43c38e1a10dc43287cf120a00d49f843c19cca3b245278f7a877f3a447808a4f20890ee637586ed08390ed65f4821b1cdd0c7e0738bed063d0ece272818f25ca24e486b43b1892a4c3451a43af886e019c6078035014611ec1fc886110ca) (ReplayFast.packedGroup 6 0x210c4258d3b0746349c0338c0f187e4cdc6b2818f09ca150c24a85bd0b390e8e96f88650f9e21844258863108602cc05a8c9105ae0e720cac07b1b7a2bf423981950b4e16ec2d88dc11b721d7c41a822f046e23d4a054195808611cc5cb8b9b086619642ab847b07f24b7c0ca83c310c621846968c9d1086216c19d844d0812101c29785491b7217942ef8d53032605a49d893830e22162a0e1c5b108660e8c8ef81c3026a435c9078b72889b02ac0a980b2878f02ac0a941f5823a07d4106c67b1b7d07d6094811d041a07d405c91ef1b3108360fa811d025236f403d8afd1b7e08342ee8b9d076b44ec42b43b1886e0bb66cc915f193907d608e81f48523033c6c2421f8d0636fa0facd2d032f36fc03881498d06361208ec129010e052207ac0a9043d023624a8543146a11d405483210c622d440fa408788ea01ec0468633010e04740338afd01ea065c2a4829100a2134499f8a970aee0a8666d82a08523410c607815b0d120344383419780ce11ec63990d70fc2432c3e78861032e233c2188c0f093e128401a81c923bd065e63990d70fbe019c23d83f920863bfc607853b086e065a0acccef02da331a08ec08d010e18cc23a80a900f62bf407a811d02b2101424c849b00a2457c268933f197a05a466585490aee0c4c317923482b30474319868902b2014446784d1267e336c2ee868900fa18cc23a8039052215241c185770543170c8a84291852200d421b901b0b6223a43fa8863026e025c73641599c3e03347ea411d88ea1354511811d22be05644674197a4c210ea0acc68900720564066816d1bc905660b68ee2823b1354511926d0c660a840668e0d02da377a07ac4750152150c19084950b7a28d4317863102b1021e32c847508f60fe4219808701462bf40ca86891a76169c0cb884504f6187c22691231965021e21986330cb201ec07a8afd0086178c3448d3b26ca211443292df0b4e0ec408e808701a2345a102c27f2031021e34484330086178c9b28d3b10921f44420884b108e1f0423d806125ca3bd4811808716b61bb408c822502762f7410d8e6a829f0c8424a8a35099903d6219863309aa26dc5118afb01ea010c2f193651c7103d623d83f91be63764474853b10c649846f5408d840a0ed4176808d153e3ada046c06701520fe403d815315fa023425084f70fbe1f8c3fe87f9029e03d40688d8707170f1c65e414f8e8229d42e187552276430c13685dd1d1e40140a7843a81eb114407a915f039f1a2c68f40f5833216c4051838b007e0d640e7817d01ea21aa1c5c38b1ce10236054815300f610dc01a808d1b6204dc7478c13119d02368218c7b00a2134404685ed0be642043c742ed80ce196423a80a900f610cc60782ed096206542d383b12129136e150932a876311d40548321076213363178631139e4e22258c0670866303c7bd8543092a16f458c886125be16ec11b8f8085db019c2198c0f0cb202a403d815309622bf40ca85bb1a2e31ec84c80d114ea44ec7f9826d0bba3eec0e882ec8987273c57444b182a6019c2198c0f0cb20e8c75843b5840a02e432c83b50962130c26a8a23009a1de406d84bda2be1212258c9b700ce10cc6079095136e013426a80b90ef2036c0a3813f280e308427c85270b4e065457e43b581721354511926d00fa036c14d83f0840b08141da84c300f610140658b7105d633ea1dac205076a12c425e80cd1c8112f60668dd31b0e05a46f244b1840a0ed42588ff91d6e412426881690d163ca49bd90a0896301f403d80db0c5211d424c833b0a924c2c17584639dfe05a474743b588c60ed426a8a23080a032c1594463809a03343bc8e40876b01f426a8a2300f6036c1da83f19e5205b480e43b5944611d419d8485261a0baa102cafd00f608141da8463096211d406883f088c7118c253c0b51c81118e23a83f10196374c0be8e1287e332f4655833b0a920f1e0b48cca876b19642ab83c30b7616c401583c715f60ed21e3c0a902a603342318e3e8057155c32c83c30b6216ec2d38061086602a41e3815307e21f348ee802b1cf10fc60218843166a102425b85dd07064bd480c816d1e4d0f1e05a83b5897a3752102c4d5136e288c10282b301960ebe6f2816d1c250ace665816d19e9081632c85570786169c2dd85b10ae6503c84a4149840a04a40a482b30cf62bf42118067086e0ebc60793350b4e0ed42689097070626dc26643b5a08e26dc15dceb902fa4022159c67b1c8603343448ffa8293081409482bb0cf610cc0338c0f0146155c23d83f919022bf402185e30d1234ec4238841108a065c40087c12196212c0e8827b0c3e0fc494a8af924ba15e499b87b903e64b9c659844d05660ac437584a706921c3c0a443a38082019c21991dd026e1f343e581250fee210c5e89312857719ec15d432585ae1fb215dc4330c662bf402185e30d1234ec9b288471002382c15d832501a218cc15d85e31982338c67c827b029d0c9669d88490fa2210442588470f821a24021843300c23bd48ee9023010e1bac09d8135047a0ed215dc9b715f638f2102c129064a089c102909f15fa0aec68d915f07f623343ef880f110a3e8215dc067086e0e8c15d8eb6874749b413681ef1f7d0816192909f07460f1c0688204887b0a2c7df42058aae08142198067181e34644db8a9f197d0f1e84f83978d06))) (q (q (ReplayFast.packedGroup 6 0x7d61708419015e07d21a8d15f01b50b8617080cb073a476c08e86891c810b86124820f073a11d48ed82e10a9202a406d8499016a0c4c3178351073a476c3448a9e86a30924107808d17ae3a4434283ad1d290b86124915f0492083c1708249041e152423a80a901b612641898631010e1a246a7854908ea13440778c7f15b5021e1248419010d089e0578419044d04761df811c85c31524268878e823b047434490bb04921a241078d4f08ea02a417086851ffa16fc11b42e180ce303c3448ff2841f0234054824908ea0ff410782e100f60fc406680d11b8a2ebc6538033026e1fd433d86850b62379c6f488a91bc50b8610783fd05c219ec79542e180ce083c1248c0f09c60ff423a808d015211ec1708033026e2d6c8c087f70f96063c2d3884b266e139479089f906410b8623d8e5505c21a1472d420f87fa0fc4107839d09c60ff412484e7006604dc1a88f291e56468c1c4900f1da10d4612483fd01720d4479444e7811a476c72c44e387e20ff40688cca87e30fc41fe8ee283d307a46fd44cd8c3e3e221fec24907fa12ee23a8419015e12ea1fec3f1273d0fee5698e0887e31a241ce91db023b40740be811c86ff0b5c1ed83ef15990d4605481531bca30cc79042dd807e0dfa116ce35019e343a107c0cd1bc9056644b91112579047675b808d84924e34124808d086210cc21b8419015e04749368a0109aa05640a393c91ad90236124938d049211d4057841909760fc4124808d041e26dc770420f87e24e7a046c24907e202341a8820f073a11ec1fc88e910c64e7c76c8ecd140208b4930851d0a5e0b721a8c24908ea02bc20c84bb011a083c03d83f1077e09246158fd71402334c1ce916b045a17c4840851d05b9083e03e84cc811b083c06880cb07e23f241fe8249041e03441f883fb1f9201ec0338c0f02da3b8433d86851dce02347fe420f87f601ec1f8824924da11d402680a9099a138c26f8cd309ce03345b1867b19da12641a8839d041e14dc86044e7849211d405784190976036a271c419049211d405784bb19c913361df824908ea02bc20c87ed097729b406943fb87e20efc1248475097613348bb83fa899b33f40688fd689770fc41df824915f612ec0688e0900ce303c4db8ff489770efc1248afb195a019c60793be811b16fc04643f184924e341f844b19c4638941178e1c87f740740b68ccc87e31a241df83f0879f106406943bfa3b60e76057841902390df63458d2286f330746bd8ce6849f18a48f18ca5092a3bf2124c0af012310640484205892a09220f4c2051be5070e65480b519c9064624a837c820f153418940a5892e2c12048c0a501a6041c0488cba814b034c0838db3012307a406881e9052e0b5c0e1824f014a19640ef83790b46019c0b7847b07f2056c453917510c62184432818f1086498442587cf0a5e024477f8cfb1a920642048c5b701220e7465e8d4919950de60e180a500ce05bc66f8ed5086e1c344828c0f10ca063c7dd87cf0a9e2d6c6a48e6c83d3070c1278689162d02960e180a501a20a5c2d182d70b6e19640ef847b02b6229c431886110ca210c42587cf019a387c1ce8caa814b070c12780a5086e0de49bb40a5814a06140658e12814b11ec45388650f9e218c1fc81e9014e187c05292f90d12381c6748ee31fe601845ad92771cf50de606586891c0d070e12783cf038611c453683be8387019c0ef8c7118ea40ec2198c0f21120efc16b8fb50386034468741c38866196423d8037022e127c60e8379166a17845e887cb03850f3e12783cf1c690efe3448fec83a7153c0e9437d8a9a18c4189424f849e476c1f2424fa3b6423a083c24f020d0ab61be86b8849f12c411941e9830a3e4a0cbce3503270614709419196b63a3a083c19701a611ec08381911b7a36cc6df8d2d227e10c412788a68323034c0cb81071b6636fc6cc8d2d049e4baa083c10708e2476c84f868314da3fe2083c10723b641242198190820f064c0f491db213e041c34183fa820f16dc6568cfd187e02440c78107149e32fa0f4c1932122343c0688366832715ec0ef807d086e018415685b70e1a064c43287cf16b607a41df8e20855b0ab40ef807b1c6a423c63b903b071211dc14e81931d5a0de409885dd09960e5e327873d23950ab60ef90910b6e064c825419781a6065c1568397096319ec24dc185203d11460c29018889b49847d14397819a11348ed8396889b476c84f43a3806e4d921b2cd3d1af2188c05292771aa50d060c29008867b11dc238903c85db40fc3418fd2855b4244038836683274b7c43287cf10c2212c4318843086600dc0f38b35081212ec1b2412986820cf40d78a4681a704a408e81f501a611ec15682ed086e01843448d85032634b460786851b720b846e0419395fa034c1768035086e3664268847b07f212641628b9f1b7216c447487f510c204cc09b884b10b634f477a805511a6181c6a981930a764d842c586190cf1025e13d8096855b034c03d8afd055a36f46cc8d2d09a20bb421b8035074636e46d88133026e34f402a88d31ead0e8e23981531606397c0a88dc0855b36f45ce8d9908e60cec2a285470a92490c6a98cd3032b05a469e40d3880601ec0ca86330746169c2dd85b11b8236e457e86e907e60ab434480d31a5a361411b82c508aa0c2a1d1c6330866196496f886310c2) (ReplayFast.packedGroup 6 0x2d46cc42d1822e35e20f1c0132671041e316810681330264863411b9942033c69840d3906a08bc0c784e516e6435a046c5c305a101c676c8e7119ca47e47e940298832034c57e808d005210cc876803d014211ec1fc818300e20b84030928b05aa2d4c1e1817b083e1f5442185b1166629a48c485e503c6046c3e542e1811a00a4219837105c20234014843321da01c40c18d4b06e21f5c3ea884510c629a496f88e90bba16ec1808d0d1a22344c9b38d14860301c468d8d1d012a347a170cf79264100a60148afc84eb00c40308437014211ec3e987d70faa212c3e78863161a4b940428a2b11d2127c08c813b044a16ec1238899100a09d488884a509d10566123815910090a7e42581cd161a1bac05e402980520a7c13c82e0853f060c01d80b10fa6432c0148157053e433c15384f702d6019c05c8c69005631dc3a78f1d2112012c22280ad0602423c34f8fb503de4242180c445211218cc3428abb21260c2c119429f811a00ec0c181fd81621f5443187d3109611ec1168e35086e2c3403889cb11d2181c84885bb21120b14338875f2125055e0c1903a805300a43578157007605ac8af84d1199602b42a481fd1a362ba468f829f04f210ea14fc0b10fa619fc865842309ee054c25041fda2be4b143e990cb09ee435c34284a1031e347c33d88350845055e0b58eff0d5e33ec8fc87ba805302340ab829f00f610640fe830104da0a3c13c8dfd00e2407c24c8629261600a2180c061086e1344319807b00760b5c23d80b1235e272c3e987d7047a169c2dd85b110961f3c58692e5010a04cc09a8c6f1132430c23041fda2be11b403d840516e201c40fe842282af023414f803b22be13440ab8d1b02f63adc02a8b9f212a16c40b587f50a7a3ca20abc08d053e00ec050847b07f20a4c96287d90fa61f5c3ea88a50f82212c3e788630606074430f939925ce1fac18083b70a5e0ddc21b806102f604f48d792e5010a1ee43758225048a12940ab43778d0a13448af846d1a3e48743948b9f0c7a12842ee933111d10c0e96287d510c6023414f843b086e23a45cf8fba853f106423d8e1f019e01c40ad904b053e4124239833b0a9233fa14fc03b05264b144e587d90b7616c43e0904d053e410a08ec055195d0236015811d011a361213ac3f90711023657e8275023a02340c18fed086611ec04787411f923ff414793b684eb023421988b7023a100c01583fb04ea2eda08ec419023a034a113c02b1b7908763a8927e842302d4697411fa6421f5c3e787d3109610cc98787bf0d961a24108821c823b0234341822715fa11ec219868923ae0a143ec87d30faa275c9878bb70f7e1f0442588630d16177c2f284a7187a16dc47490911c6a31d484990890c5212643af811d17a619bc1538f1d1f6a181c0e88265084210741bb811f21a9089e57e868308f60234219868900560a144eb8bb70f7e169c34585dd094e11cc0e290a30c520c0a046c02b044e3614113808d1ff60e6c11381f487370e741cd846d044e30942688c291fe6397c0bd867b1cf63fe466984cb258d0e7657e803b02d616c41ce839b044e13446748ee302f61fd473d8133141d0efe2be87ea873b457c1cdc2271fa90e263f5884b0cb5089e1e78afd23ae1f643e08389110a089c7cf4389811a412c113c3cf15fa475c3ec87c114fe089c442843523ae1f643e0888505c3060c7da4227879e2bf453f808d044e108c848422794fe3474344909f08de45dc0c48eb8841f00ac6df40e581ca0b1a04ac62923410236046847b08320f3c04a8afd1faa387c8eb80ab0fa6216c107903b044e410c0a9868920910a7e0558153209216f462b823708aa3e7c90d830a844f12642d886890d164124826862908e6468419d80530a5e15243a894251dfd083e0c183ce812b0f3c0468afd012a11b48af820f184a30a47038ce9044e3fe419d85470a8a490c669824982f639ea113c061086e309c01d865908f60fe496282930fb21f4c3eb813d235e1f0442587cf044a0914972808502320f8c7c4420fa2be11b453f840516e22dbc3448d1b03fb0cec2a485470a8a332c9218cd302d232f204ac09503eb060c7f6417782d63b8a04ac02b0d12025422293d901df482455440958d1201ec57e8a7f005611ec6558d0f1a36025421892090e9902560558629093246ec5b88afd23ae1f5443182850076272c53d85b51a2e347c14f854a811b2bf404683cf012a3f5453f91d70fa6432c8c9843a812b023405c802b22be035a046c3cf011a3fb457e91d70fa6432c8c98fb4811b0f3c04680951faa05dc771818907b239ea04ac3cf011a03bc57e91d70fa6432c8c98f9f08f62bf48eb87d32196464c34586892196019c86d82a71f7602547e1811d8c520c2a04ac44521422aec2e0875f012903be1e78afd23ae0e6c3e9409580ce432c42590db03fa435a046c02b0172035a015c249097600aa043c4d1152e170c04a857680571064015808d010e1c1a046c6890056106405780d3010e10cc8ed9048810f00ac21888cf049100ae04391db0c6600ac113408797ee00ae01580cb023a07d4703402b83ea0474124820f0a9211d4046808701de18cc8ed833b1bda32a40158dfe81df021c0fa87ed1fa9021e124820f03ea036c0438549015211d424c83130c6211d46a7854909a203bc6148ada83eb07d48ed82e117ed)) (q (ReplayFast.packedGroup 6 0x89408c8247100a225c888860b0d3a18741df84e88057023c049802b017b02440188061086e028401481df08f60fe43e987d70faa432c42581cd0f9e433c1dc8a2b05be02f207ec0fd202a127a07ec091149600c40308437014200a40ef847b07f2218443290cb109607343e783b905b1024e03590490122023c21b847b00561f54431849f0fa6212c97284e500d6042c01481df04ea23a42dd86830962412c0558153208501ce31689ce805701ac04780910056292c48b806b02160244039806b020501ce239818102d65014774406b8122023c0188061086e028401481df08f60fe4039868900d62edc31c8a691082210c14f406b812201cc6a5806a80e7023c5a98091076a023c21b8091108629a42ee8b330d961f54990826d006201840858557014200a40ef847b07f211cc78b865121f618642d3882b0fea01cc25180fd216e484c260408f81260074048811f0172023c5aa814102ca1a0c33d8cea82cb34843448cec8283024408f80b9011e2d54219801d176e0504675863906f229a20a0c091003a2c7c3448ce0811f024408f80b9086643b408584330122023c3a0811f003a2edc29a868b19d1047e0488433003a047c0a082691a3505060c68210823f10cc085801d0122023c3a0811f028214cc68e41418866024404787430e7601ec239801d0052469c2f792191955047e048810b023e05942198091011e1d0400e868306f9047e08584330122023c3a08473003a106408f8ca91f923ff4055833b02a615242b2844719b2339c661910b0b5e2b9208fc4330122023c3a0801d039d042e180810b0866024408f838921da10cc0488269035223a40a041a98052077c43287cf03ce0724811411f871206a2085c301021602441c48165012200a40ef82d5023d063634481c28217024400e843308f6343c0c6810b17723f22108c0b5195906a600e8d0e82230e1c7f6410ba61e15744eb409399f600760148091005600740d48049030606047ab9017015a039c66984df14020514085811101260d1a0d4c1a9003b0844048801d005610640c08d708423084411342399faa02d470342118d1200720d4c091025b060c0bd915f1d59040e3dd809080d710cc31980b50d1208e200ec2e500d6007401482550092111426c81470742042a00ec06b003a02448af828880db1324208406b812200741d882e4803b02440148211003a478403584330bd101ae10882e5003a00a48f0809103020dc4802401d8052097c218913f08660b9414c8255042204b403d802b07f2040c81d8c59028e3cd41d0801d00da01ac8938bfd02de098499283430bde3bfc82181a927aa132c156425f80520c24172812d076e00ac081903b1f3e097c41d42e586ce089e7e4818101210846172802904220bfc11391a31d1d0ede1b88090842302440bd821086cf1a0c09642ff80520c241b3809105fe0624113903a85ff0d9c04882ff1d1d0d9e048821103120d9c0964211825a1a0c73d412d80f60244108812d076b060480e43b1819e2d54824412d80520c24096904b044f0bfc048412d805200ac113812d073b0244127c1812531089e048824f073a024417f8226873b024417f8c48849f033c7074103819e040c2198e1e844f00a414c824f044e40ea127c255009210642188c591e6a0074036806b224e4c941098695178e0bf43338670844f05bc03380290c5220ec607917510c2063c1278ca508b63522108c21122be0844113908f0713060c04842899d6e06248474227861200a2108c227042202440bd8e8f23f21212113c2110122089c1448ff9163e3efa144c0910866023c3a08bb70a6a1a2c7e4827d1f11089e1088227012205942198091011e1d0420684330122023c3a0802900560b94144812d9eae18a4239831502590b960bd8090851310cc048847b1d063aec14493b684230844172830182ae0242172c09103062edc7f682d584e63ed2169c2731f8108460488211046f060c8484227894e4122108c09102ae024423d8433030638d47f68fb504e61a2c4eb90930b6242245e980d39e3a05d480b4091812219ec069420f8c7e1ae2048c02b1b7a00ac069809100f600a45ce84790769034e107809100560844201823701a6019c6dc83b1181d034e1088091005220540158227046e02440698302846f00ac014807b01220e241088dbd08da015c6968b9d09320b9421882371b7223a443088650f9e4e440678d79193a187c03091dd17fe34f41988d52846f01ec048802b173a0e74108c02b08322e0c11b802b0422019c6078db8842300ac6cc82d5042208dc3428091005610640818dc11b7232742d88300842308dc1c480910aae00a40ef802b1a5e08446cd8dbb019e16c40f38c9e846f00ac20c8b830712125411b809101a60b4c015830285a702442a1802b1b36370c2dd92df05a6218211bc22700560b546968091005602ac162868500f637042df830b08aa08da16ac02b1a5a0e2401582d4844f0e2411343a589be420494892dc873b11b42a180ab157a48a21c4c091005200ac2398389017211e41cdd1a701b10e260488473005634b424c838906623d5a1c4c09100560654239833b0a92354a096c62908e602b42a48a5b01ce0c4c19d8bed036e04b49ad80170402495c9a34377814e14e41d243038d0a3702180c03708d50b8605581531b7108461088d9a85ab) (q (ReplayFast.packedGroup 6 0x110c31a814700f2096c1ae86b081430a54012913881230d7412d40718052009482a403b80524152012cafd0182032c060819703ba0a54012816b0076033c92a8069088627f4272817723ae1f4c42d87d90f8220043ed828509ea13bc03c8499238606ac03d86290cb23c8423e85b10d163cb476a88b103a248dc1a181b3068a1c140dc82a722fa112c31380a10b12161c72b819b0eae18d421288dd04763c744808185252a1b340f64025852a03040ee819700d201f492a844313fa01e427284f5004a475c3e9885b00e2128422f407180d21264055862908fa16c49c18eff08de012c8dd915f012100960608197052a033c03e8183004a05ec0b5915f00e102469048090852b065c76f425f8aae117a0eec165032e00a49814197818207740cb40a183a20a1405083f70cb2217c12f85890b0e189c153819b0eae099446e8831030e0dea0eec03f00d2110c1cc807903ba011c5544197832e030212fc1c30371065e01f82748183097c0cb8295146e0ab405480d102a6404415a8df11ee203047a342b5832e0ab414a825f146e3c54054815320220344717907d1fce0a0c0048fb0852b065c83b8197272906fe0ee8046832f097c0df8197146e0eba0cbc197037f0ad412f8629055a11dc0548d3f0a5e034414a8a3702a606c457e8c7305b206fc80d9018837f010c240807b092201bc31481bf0862470c4fe84270c1a139416a8887111a1ff43f393150176001416d82df22e646aa0dfc8e926ca218c2ee8843012a101c1ac83ef096e06fa16cca37274106fe22181be852b362c12f8629055a11dc0548d3f0a5e034403783371ce60a5484481990b620b6499a843113fa139416a888d0fce4c541548fb485b30ab423b833704be0a548448629015234fc297806f10c2216c1774295855a11dc19b845104be124403782d9107610c48e1818502fe0a5474142d985b22182177c2d509ca0b9622189fc85b3097c248844312f50ad612f82b5146e12f215ac2ad00f6097c15a839485ab12040cc85b10b110ad63148477015234fc0228491056a0b542488441084e1a7a16ac62908ee02a469f8045092201bc22089fd00f2248427a8090856b4334220842724890ab612f8103146e3d5a14fc5c3138d040e081886d1b65040e0c18cba808f011c0814295808e48ec0814289851e272a13ec5bb0b62419a12fc02920aa00a412f8fe1201a036423b818520b605b478485490d162d948364275805209c66d1818320b5097e01480d1201a06046d1417382e6357c7a9827d1e71091e2ee826282e705cca0d42258d2a19c20b9c279051e3e3a0b2c0291b45050623e84811c4d03b631484950a960c4a035d15901da00b2033c64b064e22ca01fc4730a920cea014c029007e0a6c23b80cd01a202a400e8629028249b41908d872022019c6e781731bc1019e00e841900ce05943f087cf199201ac8ee8431119e056a0e7d07507523a8a035c16d1ca100fe00e8dab003a4d52014c02923b6073c03540298282073c00e8473007e08942a4833b01b611cc2a4833b1a520cdc09193b50051090623983230dc61d0c2bb4225803a08769b990108423056c2238aca807f00fc0ac40c1811e084201fc0b908e6087419b80db003a457c8fc9011011e2bf483e801d0182010c01f8e8a8183019c051801d07f2066486b87df044a0744154800d0182089e06f92a4844b05f4734421d85de11cc0e7801d0c52087419080a91b55087600e821d14ce3c4a10ec01d039e08741368ba91b55087600e915f20223b940cc90d70fc2019c051801d07f20844021821d23ee037c3de81d102da3b4a10ec01d223d084676180091e7507f6239864d21d615ba0e7c0af01b2050400e8473039d079e239833b0a8e02542f785f52431073e19d85490f61072612083df05d1020e12190570cee020c3f040f783220e32041c0f70105070e24c818f018a08742c540298052373a0d4c46f12fa18a424a930b00a61d8c2659242831b01343bc416580ce00748fd8af91e25056600e8fe6828300749cb40c9916212640558673061603248a48098827b4c5c08c411f94a6256a08cc6b30aaa1a9c300410b81d2039c2aa4103815a039c01640f1975619ca071c0611e0d02f60569245062502462ec802d096603c2047c27105063cea042cc071b0901ae00e8daa80c30ce434a8986805705fc73a4029819634da00ec09100d611ec21b80bd073a00ac048806b011e31a40188437005211ec0718061003a19ec4e58c851c8616c4906909680c300a4048806b011e1a240188061086e077c23d8659003a292c8d7813d13961f4c3eb82250b62212c3e792e5010a0d5408c8158803b00ac1ce80e308320074500846d0122023c34480fd852a00e2071c0e307120244035803103fa023c1c488690121038e047868921760e740158091011e1a24634802901c645ac2368a0109be334c2f88c291c0e445c24c83a502d6140c42e8ee281c7023c34483891fd902f605e803101f9023e04883b5011e02441c4802b005205ec75691a31d6d024e2d38e62811f00ac15a802880d700a4015801d012201ac02b816b1196332c500854909be1822035c01d17860242015c08f00d6024401580930062038c7cf40938122023c01586890062018421b80a10052077c23d83f90fa61f5c3ea884b0f9e218c9728b0d1456021433d849f06aa) (ReplayFast.packedGroup 6 0x29d48a1860d172903b63928380804f009c57e40e19e1203160b48e9a814304dc7564027804e028401480251a050286008807b0142026c05480c5004e009401480e100a203fc632869f086203b207fc029004e031471440ed9fc223b47d4409b88ee18a405484950626064414d930b0135028606280250142036a070c15b1fc23ea44768e28814300a4013905b002211dc14d918d259a1b640148027018a40340128c51064617742d1803502b6111c05082771bf23e647d38c11182a01c2050cadd06223a249b28e9880e3028403840c5804e00a4062900d02da3c22062c0c50052009c543801108ee126403d80290c52402c61a80bd02fe25f473f40c59b1600a401380251a06009c00884770676154c01480cd004a18a412e815b088e40347f0824307b60dfc56688b11aa23dd45638393159502ee31488b11ec1009e0128027070a343a04dc0ed0135009e0138d8a813719444df84f2810b06ac03a8491010a46b470a92ab0a1613f451f40858aa6153c085804d23a2119c91d8c8e804f009c05d8081804a036a013c0bb002202a423b91d90c5201ec01385dd010a153c04086d90dc21b7c329912d04da007c15c4081802201d401280bb015211dc8ec84910c524c2c03d802704ba1774042854f235a174470a92ab130e19cc33784fd0a16140c27a80810a1228fc163832306de1e74329826d003e026c568900302fa3a32013c01100f602ec04284910c524c2c054847723b2153c5798027018a46b439e86db06d60ae40708111087203fc0c5919b11e6384a07fcdd302ee3ac2013c62900222bcc054847723b202ec03d80270e7a1b6c1b5834f022103867f68fc9031639ea062c4910c1a176c0ed80f0804f124498585530e9246b4458860d0bb621bc3398027018a057a00fc0350872461c9b2801e8177004403d80a9092218a498584770536476427983270ca21b643a480ed019a1de42d18a0b001e046436c8491261646b42e892ab130e21bc44d812f02bd00662aa84ab027a10fc56f401195fa00440149055002236ac00c8011202228dc00881751e29021621f80ba8033004400c8084817711bc2488629261602b405e91bb0c9a104c207800f0db610ac30691ac810b40d483b817f240e3a9200cc0111b56009400c80111a1100660128011010a0374808828f18d2065c51b93210fa6432c8768e2f1e2a10c495c907d02a600645854085802236ac89c801195fa009401480111a0600940088c9d031228dc00880251905004600880bb02c9004624880bb031201ec04284310872109c6cc8aa7120e13442f985ed00221c641974085821a021407f8189017611f451b80351aa634b46cc8d911af206741ba9181219204cc06f80e1023a34f2086c189017602140d584730676151c2a2807b021a3662042c0ff017602140f08d2c810b02ec0c4807b032e02146c28173050636420b9d1870bba02544c140ff81fe02ec0c4802501ae28dc03d8db91aa636446bc8153034209dc1ba933312dd03fe05d82e1031102ee05d8189004a00a407f843102b628040b8c17b1d3503fe05d802901fe00d423e817303b903fe07f80bb031211cc03d80290c52418418a802920523c240d481711d3503fe05d8189004a00a40cd80d7015603fc0a9801e833741841e38f548177062405d81ba821b490c55340ff8156054c21c80351fe6475c1428cb923621f649878133000a200425b81ed061e03fc0868eb0817701ec0cb80bb146e3d540cd84311e7a292c3ec87d31002432c0e192b91dfe3bbc76a8a01154e091c72b41c39c3e379450081711ba5066e2488a371eaa18a4985865908fa0b5c01a863300f63cf452589cb0fa61f5c2d790cb0f9e1a34455819b0d6a4ae498391df10722fd45fc8245047a0ef20cdce1f2186391205dc07b032e066c7aa80ba8343054c01084910c524c2c239927f0ce61d8c30683ff041d02ee79e8a4b0fa6432c0d0848100ba02ec0c78a64834301ec0d0419b9eaa070c8214197892218a498584730156369c162833b0c1a236c2a2832f228646ac4f586d30ca60be42e187b683132bf4012819b1a1e065c0c4819b04ea073481d92071559078602e8c0e83bb16c44e541cd887211f42d889d7051e405a0cbc189033609d40e6849100f642240ee84310872109c0cb41dd80ba46c40ee84910c524c2c03d8197832e40ea0eec0b91eaa3fb20e6c02504ea06240cd80dd0922073481d846f1c6a4224162833b11b6165c93f41cd9eaa0b1446d819f211106865e481a08387481c75881872031068670f81971c71066e0c181899b6609d4248807b0c52066c05581ab0312068421884391c2a36648dd92091a7a286c23780bd0aa6135a0d0c1a10a6216a423e82750336009453d886110b6037416281c311b5068613a819b034206ee01280dc83430b1446d8db9033f069c22f419b84ea06240cd8d99033e34b40d08439006a37042da890503761fda0d0cdb909e216dc5e781d31aa5067e0c4819b1b3211f42d4934310c234b41fb80350146017405081cd173601c20cdc27508de48f43b04197911e10fc00780190d3d06260128c9c82ef08245d940c183123a6a050c19d0b522f2a038c43907ee00d402e80a30b5229ec5e5886310ca0b340cf81a110861f3c59a8409260e12e4122823d03c24a3a012c0c101960a5406080a1007e01c401280cf1e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x5e0128009005218a401d803f04da0a7404080b70c9a0254227846f002e3b5c924809d20aa368c830902920b610c49d940c1a682078c10c809903ae03c204ec009053235446588a9c802f0204060809d007618a405b864d004a030485c80090102025401f80e900d2113c98584572622012414c829d005203943d787b70eb6140c097801703160c64064412f83c61b9409740e58c521934227930b08ae4c4428487010e0a146c05d875b025e078c87b80c981ca0322060c009010200ec05b8095007e03a431488b100d20a74326844f2616115c06081f71551030604080e9007602dc0048095007e01a414e80250052368c82d8f35018104be7299232816f00240408049007e00ec01286290bde17d40ff864901d202ac24c806903ce0cec016930b016e014a088c33907920f1411240e9801200fc14c813c816f1c7c8d684b30aa90206004824d007f00ec0128009005218a453a864f259a48e422b847702ee4c2c030875b202600fc040806b016e0fa41ad812f028a062a05bc0090076193c96684570c5248e4985802500c205dc3ad9013010201ac23b84f314ea00a405b90b901d21edc28191b5031503a603581a50a1204bc25a406b8092095c0fd806b273502de0048081009200fc01d862924724c2c3278025259a05dc3ad901300c211dc27980d900d2027c07487b70a26141c0a580b681d30364004901306da146428680b7896a050c18682c7036602da040c0250076193c2ee8629001244cc53a8029022100fe004803b0c5248e4985864f004a4b340bb875b2026018422b803f0092095404083e705e6456433980990bae03a48e340818012009401d864f259a05dc468862924724c2c01f875b2026018423b84570bba44cc53a802902e602040c580e9063206820d2d0f706c203a40d0d159040100fe004803b0c5248e4985864f004a4b340bb875b00c211dc27991330052057c01f802707ce05941628da723d21a5419f89d3036500fe01281cb1b4e035201dc00923b6068401d8029004a00fc547900c83471a2c82a41a18012476c0cb419d8de21c7c35c84af095614a20cdce310ce1065e0128274807700ec06c418b9b46030482d4189a64e311a0bbc629089e014a0afc431227e056a088d0551a06416c830887d205100ee0128009005218a48f1829915de48e4327847708e617742fa806100a619ac2e2803b02be044417986730bde185419683ec82230444836415f82be05ce8088d8d20164064800803d0652276a0b2cda321da40a20afc3170d420202012cc69004904f614e80d8804b04f488b80248283110c14f40258c5200242488ac5004a0504239806f0186450c69f85470a8a404c326414198d204f4012847300122b1424886290282057c88b914282bf0024012813d0c52057c4e180dc82bf00240a08473158a17d48408ecf0676445209ec02508e600242488629234e4c2c09e4141892218a4985413d801217d42398ac5092218a45778c690e76450c8409013139e00848dc403b807642342d985b88273124403780c3088601e46cb410d821a421a012c00923b60092097c01318c104760089010823304ac0164025804a2aa2088c111169e1e4c59c41118f1a1e2c3c38b36821b413421c8d1e81c3069416440c38dea4db201dd08d210d009601d806f004a18a4248810d01860382086c009092218a4985803b00de04341288257013a27f427a8c690685043631a803a802f19343278457002d042e03a810b111503d611a82cb0ce9038616480d881870f541e886748077009406e402785fa0b1406a4011802233d2012c009018617d401d8491004a009c314930b0532035463487c5246e208a061c03b004a002414c864f0186449c00a86dd2462207c06a402780120a6401380c384aa0352040c08115c62c0458883911635026e6e08d1f1eaa4132042cb3d216a2cbc3c38b3e81070c1c327403b801237d401d40278586009a040c3d7160e2b8a01dc02501a9009e93f83c905f9009622f800909220b1493f88db07aa0b0414c8629261631a48a681a304a60bf41f388f90cce4e04554401188724012004c011001200ea00ccb6701e9004600c80110c520a8c004821c803f09bc9114019804a00246848009066600640408011015211dc8ec8009256a0134061808480332bf40088c69015211dc248829b259a0c9c8c691d9013600640088c690136002406684770536463496686d9092218a498580a923b214bc2a891ad0c1a19cc3378751003e0174153829b18a231a423b80a920fa122c86d87e31112009c2188ec709ca06642c74027806a3f340e7401f9c5e002657e801f004a00a468180290022009c00f80e10152054c0868083201a41847848e291fc20a0c0048fa8810700a400f80110152009c0a9810d028200940708549006a09748068e291fc2017412180c71f523a6c1208311128e020a086c01108ee0cec013803f05ce0094014801f01c2097403d8c65201a3ea47848fe105d60dd4121821081c3361c14d926d01c1007e57e8011004e009400f862905460aca085c4fd085d03fe0b48efe803f00440138139003e0044054847723b218a401382a305ce009403d80ff04ba4e8412183ef06b22b243458c5a803f004401386290546121453a826d012a177403d80ff0152054c00f40ff815211dc8ec849102a618a414d92cd2616) (ReplayFast.packedGroup 6 0x2ac21f8057082610442fc80f4820b46b408a40f780de12b425485ff005903d60d582590177124c03a8b2511162b0c27d85010ba202ec0f540f381e64e5c84384d10b860e0c10e40f3844211b484384d10b8621747ab402f901e0744017822725cd03c66d78e330916099c7d940e39fe6038c84a40ed887e03a68598adf111617448bc40e580de1404095820b1811038e344907c81af2a9c879888a81931384267834c818309b45d440bb864e13ec3d6871d033a0c4a05bc0610ee20024a00867f00120074835920702fa3ae2053cfeb02fe39e2030c06120fa0184004867f212d01860048061014e030405b90110192476c06380bb0d0205f473a40c9a022002488c868102da3b72060c0a700c21dc4004901107ba02dc14d80c10ea603342398009053643d49369011019215245368a0b048244348fa934d15e20e9c58940c9a23e4042060d26d017705f475440b780c2508a053d39700c31a2c03040999ac61d9c38f8312810300247fd406181320204004867f014e018433f80b7019a02e4004811b007617746ca816d1aae2eec0be8d40816f00242d7867f016e034414d8d1d07ee11cc23e9343007621842ee90cb0ca2295430c93b11416020c6f340b7801219fc6df40a79b3a3f6414d926d057502663b885c5010216bc004867f013202ac0538ff11b1211dc7e483ef06b21cac59c88fd15ae1b443a48327092600747f140a78cfe03346df40998cfe0264312867f016e029c0688db7030a365205bc47d0b5e4d0c43090cb14aa0da471b40a799f20614689409d81a236fa04cc341207d02568fc8f66810319fc0048181203d01ae21c89d680c301847f386812109019e0ac8fe080c31a2c33f8ffa80a703b488280ad062500fe0d58e7c807710e41d1402f814e0b72014c5c30989009e37a815c804b11cc5b2402388e60ffa010c4750679005e3e380f2802b06ac2244009805200943148009002a005c0308022802f00248ed8629004a005410280290076005c00485f70bba0082011c03b002e1d0413840218e8205cc6b78da2802b00248ed8029004a00ec00b8009002a11bc4ad80210156126419d83270ace047a010c009002a468c014802500120054013803b002e478c08f86ad0e2a269c30a819a802b00a4012803b002e009c0048015004611cc0138009010200bc0a98021092a00a4012803b002e1cec00486290bde4c2c363402fa34e0fba011c0090052009401d8017004e008c00ac3ef093202ac3148299058a3b5c877867505f64b2c04a80148047009c01480250076005c0048081005e0264029806b00a6125402486291dae00fc4d2806700460862029c4950c52014c3b189be813300bc06b40958c5217bc2fa864501ed00be0408495004e0094004862905323b5c017804904aa0bcc87786730bae084a035c363012a2cc417a83c900d619c204ac62923223b5c1f5408181b2009c0048629053200bc12a80812322005476b90ee8103002412a80490532009c01480250076005c08892cb21de084c2eb82f30ce1009e00491db004e00a4012803b002e065c0a9815120d901ae30286a50d5a1d22033c62900ce0302017c02501020022013c00923b600a4012803b002e009c4d9802f001218a40cb8473234e02540558499069641b40358ad6812b00bc004819708e60e6a040c15f00520592035d2cb07aa0f4c0dc4027804e00a4012808080c311dc5d6403f809218a48c886512366449c22b8417013203c2013c02f0052009401d8017001218a414c91a705fa46448d9912708ae11dc16192cb0cde009c0248098805f002401480250076005c31486450bde17d401780f7092a014c3b1930b2026008431f8748805f002401280290076005c0178645007e476c06c403f8c52126419d80e300a500be01480250076005c00486470bee18a401f80d104aa0bf416182bf2596014c22d802f08620412017d2cb0c8e095406780d1005e17dc01d80610e760e040828189246e4c041d091f502ce3d5a030c255019e1714082906d03122b5c91b8317224a47fa01fc0090bee1774012802902be41546819061074640a201dc07b18bd005e01280090c52005c24a803f00761d7c76b805300c203d42e080ba8077002401d8aef07de00fa01dc03f001200ec03083ee807700fc1f7800908ae005c01281770eca1bc401d8763202601ac01f86490bde11bc23b8049092a00a431480cf05e619cc2eb8693042604848ff843102c9018614c864e8077002401f803b15de0fba01dc03b004a002401f80170052025431484951dae4c2c012846f088e11dc00485f500a61a843b19013099613b406e8495058a369c34a833f065a05348f485950a5500ee012846f08ee00ec004403f802e36d40148025001218a401f89c30c9a11cc138403f807e005c24a8025001218a4985805300c21d8c80980c9002e00242f785f5004a00a431480b70c92027407b40b78012005c0128029259a11cc24a86292616014c3b19013099617bc2fa80b703150326103806b08ae4b3205bc629015211dc07b409d836a41b201fc009007e009401480958c9e0a64040d06d03463f8201fc0090bea17bc00b803f015618a407b84770c9203740128da70396009a01fc025001218a401f844723c617dc4e180d6807f002401f829d0532035a01fd2cd08ee002489f80250077057c014816501ad)) (q (ReplayFast.packedGroup 6 0x7401f906f18ce3c3400c80c4807f01740288471007d021e2688471097e15242bb808714da1ab491a403f94da1de401f410f803a043c33d8e2c821f0074467843109a20174607867b20ca26dc2de8e9f070605a47864021801e02f463480d7021e0084094904b00ae04f42a4814d02fa40120a6ce91004a137209ec05708c504a606b903a821f035c81d8e1f090219ec0dd8a630fbe1a1482885c3021e03f409182ba821f3c0c07081b1208e16c429d8933089903f62a4887108ea123c27885bd1676479451a924d1041038623a80a9091e13c42a1812914ca0654189899107aa2b840d7833f0ba9035e028890701ae05f480b40d780a2241c238923d1d59015e026877914da4074827815d1c4100fe21e8afc801f003c01f85e880ab16f42659203145d00fe06b80d5001e007400480bd18d200fc02a905d02d63c2c0e7817b1d39015663480bd01ae003c06a803f025e2e7c09e801d1526007402a85b120c10156500843108da00c407e89ca807f0534004843f1c2a00fc23684d1154e22d42a492350aed00fe00481ab087e385403c807501c20b1401f8aad00aa136490180e700ae105408786e10bf90536004814d25de459c831414d858a236c21f8b2509ea26bc0d9832b093201d4215800901a613445539167116a0534854852d0b861a1475d81691e59076e607904283a708c482f400f817a035c0078d98839f137c236853e80af13649fa400f822a36cc23680090922459c483843f154e134400780570856183491a8dbd01d21524342880a839b34b40f08db8839711cc24980ab0a86041c189862b0b7a13c44e78b0316b1035e06b86208377063c0cc8a65208d06562de887481af02f406a80d7025e045400e819520d6468c0dd813d82f604f20ddc47f006231a44148a010862007457e90610b620a248064195803a41ac00e8cf720d1035e06a80ab017a31a424981ab032a26bc0dd846d120e10fc55384d101ae015c4458b250ba2236c8ca84f5246a0ce45c641bb920e10fc55384d10e3217cc60640d7887e035a0cac195211e10fc077419599ee42420c5c2450435057e09b900e81831bd406040b7816e3702074c1951aa5006e33f801a817b062c06180bd03163f5205ec18b18d2057c05581ab00ea124c05e8009087e2c9427a84ef03760374238805121662b7c07490c10bf22b0c27d81bd06be070e01681ff0b4506ee21f892101b902f605e849300ea02ac21f80dd00a2248407840bd9f9603740288471092606ac634843f00da02f485941b98d0a006a0dbc01d1a0506d60048d1a835343042fc81bc834b188c86e41a3884e02f20d0c17f1d6506762d4939c817b11bc2f980bc80a70e043918052833705bc794406d887e01b20cbc1691e1102f68e680bc8317057c0c180cd197505ce00e8172831311f42d4918e82bf0e3c0af80d482a3354c6e081511b7105de0048f2882e7002483441679c5a0024715415f830a11c400e817f02be00e44908e7e82bf48f4741415d9ec601741458fa082b30a6c505915b1f39055602e82b7263d054e13d81ee82a313c40e940eb88fa03aa0a5cdfd0556390a0a2c00920d5050e00e9024827b007474d412f803a416a08cc48108fa34aa088c2a9055e3ee2084c01d20d50416341906a81eb49547f040f1885247f408c40eb8902443a071c01d20510246054810480cf01bc02280a90c6a051c0738229021207e4048401b8016006c7fc402b803a01444838fe0803700ac078806700163ff400d801d1fc211c421f80f501d100ae03383510056002c7f6402b801600ac061806701e2002c0bf8471247a39ea015c06701e2002c0718fe51c0203ac7ed8471247a00aa075c3f90221019e0058fd501c6002c7f385b1027a002c07880eb00ce3fb47fe812f1cf605f47e4413fa196071c7c3412f8886170c0a3863524da4f4460c86b081d7038c00580eb1fce42ec2d4812f1faa04f611c8199179633a2097c11f09ca3f5411c83f708fa028c0cc84cd24dd047e03782e481d703ac00580e31fa23f6c1fb80b51c0204460cc84830a62435c3ef92611f0903ce7038ffb1f12167c57e40f18016361406e800b01b203c48af81f481e302d47ea40eb8016030e00e8fe081831bcc216401b9fce002e079800b00364122044d00102fa3a2200dc68901e640d4005c089094e002c00d808901c6346c21c81e08017002c00d8089214215a456a812108ea030c5b5409f803a38a2044c6890037420c3f680b50016038c00d808920223c6c808812302fa3aaa044c0e3016a002c078801b803602d471740419a922fb409f81b68037044456a80b50036055423a80c30d0d006e808937308ea03042e1854902460e0c2ba873924ae03ac00d851500824dfc60d93df036d01067ba81e48037152492b90110b86122c00d823b20aa3ec41ed80888037006c25b8049013e2e240f185dd1d4a41547d88041081504460888ad4818701bc2e183990922030c1784111808a136a005c00b211e0f94005c68901e640d483b80b501c638bc245853103323ec400582a90fbe02fa079c11f022203cc090c01d20d1047e08f8051120e047c088843f1242216208fc12122be04446de81110242346c0188fbf04e6333c3ec8801120e2a9c02b85dd023e4a5457e4121822236f408893d8823f301c68d411b803a3ea208ac01d1b45044634480f281eb) (q (ReplayFast.packedGroup 6 0x100c026813700ba020e996803a80bb2efc5e08e3b1bf637cc33d805e809b37546e8804d1b8d00fe0f48e3a802701dc038802b001e10e402e8083053649b46078013011600fa009c05d0872303c14d8037026e05a43fb8f590b7617745c580131e4d00fe0048e611d6a00fc735408380ba01dc038802b001e10e4607909501060a5c05e4083a4da020c045c04f2655020e02e8439181e00dc0458137280605a43fb87cd0b4e210c20384b707063c8c0418ec48117017421c8c0f1d66020c730401388ea1524995801302c2495c0c785750b4e2f2a03bc08b18d200ac038854308ea02a404985bd003a026c51a80a101ae01dc04f40a1803238b204dc495091e38b2049c6590032027a045cc69001e00ac038801d0126002414d926d013616f400c8e9f02d2022c786409b853649b40048475080616f400c808b01361d0405087550519022e2a184751416495c04540a180461d046ac8b8a8137007404d81692441026e00e8e4f1d4216ec5e74093801e00ac038809318d2150c23a80a90b7a053c04d40778b7a150c4988e8500ee065204dc01d08ea0064837808314da3daa049c01d18d200dc21c86590cf600644db8e9d02be3eaa038c00f087243b4038800f08720732038c00f087243b469680710056003c049801d0872100c0b28481006e10e42018dbd14ca063c53187df1086101c33f84b71606026a049cdbd011300246df4071801e2e840388d2c80bf10e42f1881304f620340928847230e088c02f87c1031501c600e867b001e2e840158439080636fc0b2819514ca1d7c0c7809b0b762f2a01ccfb700123ee2015c02b019a00e2026c5e3007500e602681930071013601c8071001200ac007808907ea01740048439009a024c0b7883b181e3934791409381c205bc0bb4089801e00e40158089017a077c01b843902fe20ec5ef8be3022e39b2044c037087202f40ef808901c229b42298d49031e06745e5408982de20ec5fc8bf5022e3b5201cc0710056003c71a843900ba039c0448481003a002401b843901264174757813702d21fdc8c08f1f0b4e00e2049c49500ba120401b843907ee03c47568fb50142500c30f87f709e2024c3e540f18902007474b813713c2460434282a7031e074a073c05d087202249b180e1890200dc21c8a4f031e1f7453181330fbe4a0451f40bd95fa020e24084390bc6204c7ac8841108a432c43293f880e301c401580831c8602f40bf8dd2817b063433d8e40810701c4015800f010602f402e843902fe05bc41d8c0f1e4a218c4328c371d6902f602e800f087202f40bf883b181e2184865815522fe39aa05ec67b00ba10e40b7883b181e3c8c431886510861f3c0d0804d13c9020e007802b00e202f404180e122fe05fc75c40e1887205fc0b789051d7a2f347974083801e00ac03880bd006e007421c80e7009e0a5c070817f1076218c43088651086432c3e7840902aa4c1c2ee823b1d022e3c10b80831ccd03868ed843901c1039e007802b00e202f457e8439007e039c8b68e6c81cf10e48bf80e18336293c0c78904817b10e433d817f02de241475c8bcd1e5501c671a8071001e10e402e8089981e4222038c00f005631a4119908f1c6a007482d9091015211dc247810700e20a6c01b8439026231dc7da900f0142132c809839681070764925407195fa42447da803f80ba1ada015c00f005601c40c18ba1007d01c6007802b00e200240418db31b7a10e41fb8db908fa14c453d93c510c5020e00e8da3058a03c2038c00f00e200ac0048db31b7a15ec00e800f0872100c0b2816f0d0a0542038cdb3006e10e46968b9b172e36e453d807105a100ae044802b001e02f40c1908f003a416c070810f053203fc2ee845f123a039c041410f88723ed408788630faa4c8413c8214821f23a484440ff80764222070c493277a038487980f1833e236a070c4f1092601d406981a70a9e4d5c46d92790b4a2ca432740c584f207448689320817b02240078db31b7e11fc21c80c50b6e02f49a140c588fe0fdc0bf88a706ca218a05ec861091236e2044c00f087243b46df800f0872022487681148113003c21c90ed1a5a003c21c81cd001e36cc21c84030cfe026c0b789050b82354c01cc18f183d00ae0078ba10419003e015800f1fa900ae01c800f0055021e0d180f08073003c06e402b805602f40078fec803303f4070400f801e33ec00781b7001e02f400c8051120e343a00cc00f017a343c64e91671785003e05e800f0032021c01c80c5003a022206bc47501520c840c885bd0c5e273c1c140c5828611d4536801d018e40040b68ef6807303142388009025e233c268803922c2035c2a483830aee29b415040d7803a035c0b68e4e81af00740cb40c5803a03140668e28818b11c400e805d025e28045b684310072303c4db8a5e810f0064004800f017a035c82480bd001e006406b903b019a021c7478c5901fe0a8c31783ad0d0a4132043c47514da387c063805d136e076c22c811c805f09ec0174057957e436a01fc009211d00860288471092210fc03690b3084e06a200cc00f019a003c05e8021003200fc00e8e18807f050c23a801d205a00fc81580571d12056c09b8033003a12040b4900f1b62460477b818f02b100fe00e902d00ba050c23a8a6d1eba054c7cc401988e204bc4678039003a043c7149161010e) (ReplayFast.packedGroup 6 0x2c067800f01d600fc02c80552121016600580cf1c690156005919d009b3ed40d28afc807f008c00c908e8047060c010c00b01a200646de800b088203ba00cc00f0c6606e4119867b0306027400540118a02289a007d2550017002c0088689001d002e00e800b20d2002400e800b003241aa005c00b007d00560a582af05523f02005c023002a014402a8075015601ec008800f009a0164005843f004224848598b250256070a005c47100a201d424981ab015601ec16b800b0ee2026421f806d2166222c56f90c1232a2b0c19389a70109016602a802301da005202ac02300f6002400a8051009f10fc59284ef240e11bc03a84930156021c209404d935e008a01fc01116ee003a011c011209200440078009073d004e16b868b0015004600983250021007e8ed80c680270064004801280331a0c008401594ae0042009cd1d002a004c34180090211005602a8015007e0064027829d26550066009803f00461a2c21c800900323d6c7cb9021048609bca0691852032177423e805880330134004801902fa4d7200cc013007e008c34584390012007c7c18243050646142ee8018803f004c01f8023006e10e400480590bba10244238801180e2bf400f8fc080b31d0423991a108ca01ac25b8b35108a2194135404d802600fc01180150d16124c239800900b201340399020809b00fc03d81ab00ba106c011800900be0132039c16d1e65005600a8023011101565bb8012807f008c01f8009212100fe01180090935008e3418012803301ec0d580090d1644ec57f4015815e295c0094011807e0054009800f0806007402a801108ea29b400c8cf119a23374063803b196a34142f18022803300fc008801500aa004c0078c6900320a8c317847514da06d407e8c0315fa100c0218d1716e24d941d686850219006601f8011002a0154009800f080631a400c8cf9007619ec80e4019819a11d45368403018e00ec00c807300ee19ec66b407788ea178c33d8cc119c6008e01182e310021ca442393cf1c2101ce6908ce119aa32b468c807184ee466201dc47514da152414d8a0b02c2495c93883cd0702014c35186ad11b1008e2f182628023008c00480150026003c201801103023272011c01d0026340c009802319f201cc01f80550a9219fc0129020804731a40098015007e0154011803b0302328433d8c9e807701c40c08b571942324c6458c9b0332071c3ef880f060a19fc01d407188e602b42a481ab09260c4c315862d0302328433f84c31945008e02a803f002631a40388cf9004601ce67b901c80e3065446891b7030205f4646402388e62cec315848f015a065443880230de20cba02cc549063d015600982b2802300449bc8c94807f004c6878013070900ee651828d1921005667480138026003c3f68013002a036a014c26d01e5005600a800f002600fc20180611ff9005602c8013007e0154007801d18d200547ef803b0bba00a200ac7410152002400a8c690356124c03a806b096e2cd442288652686169c56184d3098e2da43d6832f0d5a1dba035c741006e10e418d85732342169c2ee8334809b1d040548473006e10e40d5849300ba46842ee8409108a21949a185a70ae603242e8810a807f004c06d805500b2106c316862b0026150c2398009003a31a401f8c230b7a01344e7929680bb0ecc93640598026037201fc055001231a401f405580263fb40098b16802b11fc23e8ff68027004c0668014809b150c20d8497009900ae3a08b8b0b86194c27987550ade174c0394015802600ac0078037087231a400a800908e6015400e805d107e016413e934310c6210c20384b7022a05ac0bd81811cfe28147754059801220fc00e80591b422e1c01d85dd2275017602a849300ba01ac0388473001205ac1b9818106623bca038c67f132501ae004805908fe017e23e909680bb015405b8055035644ec2ee803b1b7101663a08439038a169c9a1920500d5015623980090156150c24b8313281a01362de802308ba28d48e6403f8356072a00ac00f003a0134007802b002600fc00a83b51b7900566348ba116f22e8401b843907ee015401d88e91806218c43088431af2101c30f84b7276200546a94055974236e201fc00f003a00fc026d069003a2e846d1403f802600ac01f805500ba013202ac03f002649dc58e404d9b7a00fe009800f174233dc01f8dbf058a236c0d380e8807f004c67b800f174231a401f81ab092e00ac9de8dbf058a0b040d6860d009900fe00e8013001e00fc02c80551d3a05ec6d24059807e004c01580591b7a01762de84f110ee418a02cc00f0056004c01f80750806016424b80b901562e8467b805d058a236c9de81a7247600b4095822f060500fe00e8013001e00fc8348055803a02e401b843907ee2e8467b8d5f170a2e0402a8d74807f00ac009800f18d200fa02ec03708720fdc6be8ba71ad62e9402ac27b03a2204c02f93a9108e210409a813b00fe08f43e083e2807f49dc58e80750356125c21c8ba119ee00fc162938b277a1834307804d847e0654278876300a900fe6be8d9504fe35aa009c02b001e01c403b8013007e0a6c9368037087238e447488631086101c25b8dd302d201340808a0b03aa4ff2026c17d1bb900fe009807700e2003c21c8403009a0a5c041803e809b003c015807100ee004c23a8a6d24da)))) (q (q (ReplayFast.packedGroup 6 0x9bc05f87df0fca1f8c4078377103a22248be826508960b542c584e5077610b43ab923b11be00b406f800d0392018a00ac0b90046008400d803f000e00140308009043e428c84b804b0e82170c0cc82cf002a01540d88aae807f001401080230101009e0028009020a3f8a010c0270306008c0028009212200a42408027000e001400d8061004611cc03d8009001600fc03784430182428c3a0913b0b8600ac0b5864104da0084795403f803a001400490730b5608aa00dc023003500a601180050012001c8254027801600140688089004701240c180230d06009c014801d001600fc1fb804904c23f7c6c180a700ce3f240bc8ee08093008c341802700523d247f581991f0e480413b8fc8807f1a0c0138029003a0014004800700160bb401f8d7f02de3b640338286804f009c02f83f70092120457e81a5009a09847dd404d804e00a4240804c80bf009c0c1802700be001c0148481034a3e6a02fc0270052001c0c18f5e8093009c00e800b09022bf40d28eec804f002c068800f07ee009c0148db904c236ca014c02909022bf40d281811f2500a6011868300523f2457e8ff300e23e22014c023000a002c06880b700160344011802904da2bf46dc91991af1003e007800a8047002c92a80230d0600740059255022a0344024405b800a002480f4059800a00242db85b12115013e05c805c8097001400484008037002c92a801a809303d40054023803a1204011403d9eae47e41274029800a01ec239802a804315240fe401b803a004e0a2800480230224002400f81a2012a002c00500164954009800e800b0014090400f801e004400580051d6e00660b58f2923f24f62008c17b001f00147fc800b01a236f4002c6890036006400580b3000a02bc007806f0022110c8ff81471ecd0046005800f00de006c00c807b01660014003807d002210c406082390cf6390c08f807909ea1a140c18e45009e08b2008c01b0032001413488b70051003e00e8019001602cc71480058d12006c05c80af01b2001400580110036003c12a803d0c6a002c037826908621244215860d015e02e48ff89fd024e01e463480c104aa012434281392202141c010817b1d75013e87e804e807b002c0028255002218d400d837322822fea010d0fd0c261ed2007c00b000a0954008801b0c6a001c3dd40058022006c00c8481007a002c00e807d18062bf433d8293258a1f643e988012196216c92e86850042003c7dd8d93033216c40028065262a43140f9834904962014888869b0b1a162c25284ea80434b143ec87c1100222943e98293127a00f41fb861f018a0ac4932863d0ab20082027c11f09de0e6495381408033006c00385e88023030c027800b00360954008801904d20164218801d001641846c9805b1e6a05c202cc01b0502046a008c04f18d2002c12a801b003a120405c80af003200f41348431264e3ea42e6861f0502230c83582a70d0a41b42e0875f217a0c2c23484550c5e18c445486930c2a349417c91ff1e6a0042027c01b003a001c0278f451f9e1c1c45b404f8016006c00e800700fa3da402c868520523ea48308afd007a300c9908d930c3e060c3ec8065114a20043e0804e80b3006c00e800707e63da405c80af0d0a40a40b2906d180612742e0805e80ab11d49824029800e002c1e080b31bd9006e0148055003606e202ac6891b0a002c02a8255022a18d45bc4055998a0154374800707e6016418185c30b622b3c02fc2a515ed01660148db880ab1a24025800700363f52025c0071b3100a6005802724aa1a240614027801e00a200cc00701c500460eb914b27d241fa003c0110012002c00c800722be4f6200cc007001600440048019019636f200cc01d0032001c025800b00f6004400486591a5e009c0b34019800e012c008865900aa059a003c0110012001c0dc800b24aa01640c1801880b3002c08a80cb003a38a4025c0b90016016402a8007002201ec06c80278922285c306806f088203044fe804b004d016602c817300210166008805f0016124450b860d017201540378441018227f403d804b00d6009e054847121662b7c2fc80f7004e06f402c406b8172001c06c405f8d1200740038fe080bb02bc06c40599242039202ac0110016124450b860d0882001c004804b038211c406c404f8c7a00860e889ed25ce07cc1a4924f0e95001e00381830016001c8af886c80330074005915f20b5001e0058011001203446de801100160344067802924aa047c08c84e5003234b46dc8199118214c40c48007278a221a00cc00b01a236cc8af800a8023002c8af8011025e0064010402380462bf200cc0110032007401fc6831fc100a600e800b01a2368a011c1a51f51008600881088033006400dc0d100150066008818302290046005804b00f60064027801121221a0c00c800b088211bc8b780210bba467400780111e92380c7f58199027e1fec9048e771f0e098c7e4401180f6002c0258019009e002c220846f22de17cc2f68021001e01bc06080d9002201ec0b7817f030a3bcc0488e868023002c220846f22de17cc2f6807b00de030402589350042036405480f70d72003c008919d0d0619fc7fe8ff31c0e1cdc76d9239101e00a200cc021001e006400d80131ffd006e0078021003500462208adf216601bc50b842921560042010c0210046) (ReplayFast.packedGroup 5 0x1e41cc806f00fe18d492a802904aa0bdc1f98c03037e02e40d88c7315560a4c5ae4065809600a403f804f017243b469c815b23f20192042d1f91a7101a605c82bc80cb060c02e40378172121c85f4029809600a4005807f136e0202014c009001601a41a9807f00e600dc0108b23005201da01bc0b9024600842458a550fbe0194042805c805329543ef803724da0a5c01485e3012e310a042c53107ee06148b8406980d20202041c18500e502060398077830a0172034c0b900fe13540348039807201ae0b6807280d3048c03b806c805f05a4035802f00d101fe033805782fa01ca001c18100e5000624682b7063a0a04001800100ad005657e807f002901ee03d8afc807712fc01d407f891a069203ec3db05060ba203dc885002900a60b6802880ef15240204005800a023a03ac005210901ce002901080e300146d6406d800a3262035c0051a9901a60028d7680cf00147524065800a420a031c0051fc9017e002907880bb001483b405b800a36a202cc005206d013600290308097001481a4049800a3aa2023c005196d01160028d3680870014755403f800a40e201ec00520f500e60028f14805b0014728402b800a3c62014c0051d85009e0028fe6804700146844021800a41f200ec005210d006e0028fae802b00147d84013800a367a008c0051edd003e0028d60801b00146c0400b800a36aa003ce2f000b0014004800f002236fc11b800f000a00240088dbf0016003472180cf1ff6007483580ab000e412c642807b08e6004c99087d324aa110c42d9097164a11f42d884e50d164e0c8518f2b0e82170c89d87770dbe02ea009c00f000a00240088dbf001a390c00580cf05a63fea008c00f000a0024005800d06ad003e341800f000a0024005801100d2033c00e8fe10886124c8fe816b1dc6011c1244011801a002c03e8e07002208b40c1800e80230034005800f02d602546f2400f8d06002c00780cb00160a44007c683001a002c1f08d2d001b0014009800b001a02e40378011015e110c8ff8147001e00241b94013803a003c0094011800a00348ed8011001f02e4007805d000a00348ed8149001f003c006800b04aa007405c801521da006c31a832901f23ea200dc01b1efe002a00dc00f0016034401e4015801e0054002800d053201ec00384730056507a00ac00702ad003e00783f70016034400a81151b6649541308db8802b001400682990016034403d84730056215a006c0b900420174011805b030a001c002801b00c200a41fb80210012008c640801d0902028c319800b007e009c0378443002a36dc02c8f7718f2422c05480450086066401c811103a2)) (q (ReplayFast.packedGroup 4 0x13540038022801f008c00080cb03022252006c885055643c440d800e800f001c0008029003a000406780210006003200ec073005a0004003801d007e02cc01781750056044c0c38048803b00c4340801c8063001c00080cf006202cc79f805880630234016402f8042002a016c021020500a600480b3009500860658000800f0004065915f020500060008006803311dc02940018002002c040807f002b13545118038801f090c03e400180d2003c03a80150032060c039801b000203e4184804c8033021412740018036000402f4013848600d43e787ff03e22ed2007c0210026060c007801900ba153c5c840138106004c010cd8b001e2e7c00c401380ba002400c80b90052002a007c00f015e02e406a800f015e00648af801304be034a009c019002645dc22984d901720102009c021001e004c004817b008e00c452a87df0faa1fa40584013801e04b400c400f810202e4007800b024600e2007c019001e10fc467800a801f00648af80090172003c467802908620e2c639803714c61f843e7806b280600b2007d15f008a004c64b806d00b601c401983f914aa0ea43ef8431116a00bc007402989a2457c028916126560e0c9c386d90b86036c3a3829719b5006601480b9057a012c03f8029009e002400c404f8052013c31980650886) (q (ReplayFast.packedGroup 3 0x455c6c58003002a002a000c04b000200140044001800202d400380098006002a002c039000e0014000800900e6032c8ed8023010600f40088063001a006a003c0cd0001001601d801f00e6001400780070e8201840be8042800f0004039800f003e476c2a48241019600140259387000e0152007c001271e152424b81a7014a058c1e58018800f144c2a48009004a143c28884fb06b20fbc5928007002e1db49bf4007800e2c245888b13161e1dcc9f5400787562cac5a08aa527d6080c07d875300910016039800700020334013847700fe25f42ee8769241210c40048073000a2bf4009881100f601d2003c077001e) (ReplayFast.packedGroup 0 0xae019c000800909b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33388 : (runProg 6 (evenMask 217) (s33388,get4 s33388 0) p33388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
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
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h52 h56 h72 h80 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7688 u94 94),(R u1 Z3 1)⟩,⟨Z918,Z4526,Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6350 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2591 u116 116),(R Z7110 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z161,Z3733,(R Z7810 u104 104),Z161⟩,⟨Z1105,Z4688,Z1105,Z1105⟩,⟨(R u37 Z1962 37),(R (R Z6693 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2868 56),(R Z7242 u94 94),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u14 Z478 14),Z4090,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5587,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2253 108),Z6851,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),Z7359,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4352,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6065,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2389,(R Z6974 u104 104),Z2389,Z2389⟩,⟨(R u56 Z3272 56),Z7565,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R (R (R Z7729 u52 52) u94 94) u116 116),(R u65 Z28 65)⟩,⟨(R u27 Z938 27),Z4564,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1788,(R Z6446 u85 85),Z1788,Z1788⟩,⟨(R u37 Z2714 37),Z7134,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R (R Z7850 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4988,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u57 Z2067 57),Z6729,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),Z7264,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4207,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1356 u94 94),Z5696,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2269 108),Z6881,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),(R (R Z7388 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,Z4404,Z744,Z744⟩,⟨Z1513,Z6091,Z1513,Z1513⟩,⟨Z2432,Z7004,Z2432,Z2432⟩,⟨Z3297,(R Z7594 u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7758,(R u1 Z44 1)⟩,⟨Z1000,Z4598,Z1000,Z1000⟩,⟨Z1848,(R (R (R Z6520 u52 52) u94 94) u116 116),Z1848,Z1848⟩,⟨Z2786,(R (R Z7167 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨Z326,Z3860,Z326,Z326⟩,⟨Z1182,Z5321,Z1182,Z1182⟩,⟨(R Z2140 u44 44),Z6762,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),(R Z7309 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4250,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1392 91),Z5752,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2299,Z6915,Z2299,Z2299⟩,⟨Z3198,(R Z7500 u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z783 16),Z4444,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1572 27),Z6151,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2467 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3326,(R (R (R Z7628 u52 52) u85 85) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R (R Z7787 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R Z1041 u116 116),Z4644,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1898 101),(R Z6572 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2811 56),Z7210,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 Z1210 56),Z5440,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2162,(R Z6815 u85 85),Z2162,Z2162⟩,⟨(R u121 Z2981 121),Z7338,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4304,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1424 91),(R Z5978 u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u14 Z2348 14),(R Z6951 u104 104),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3246,(R (R Z7527 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z887,Z4482,Z887,Z887⟩,⟨(R u16 Z1626 16),(R (R Z6218 u52 52) u116 116),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2558,(R Z7060 u104 104),Z2558,Z2558⟩,⟨Z3385,(R (R Z7656 u52 52) u116 116),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R Z7695 u94 94),(R u1 Z15 1)⟩,⟨Z924,Z4536,Z924,Z924⟩,⟨(R Z1735 u38 38),Z6378,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2613,Z7115,Z2613,Z2613⟩⟩,⟨⟨(R Z166 u8 8),Z3754,(R (R Z7833 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z1109,Z4700,Z1109,Z1109⟩,⟨(R u37 Z1972 37),Z6712,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2875 56),Z7248,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4100,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5598,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2257 108),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3105,(R (R Z7366 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u14 Z689 14),Z4364,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1501,(R Z6069 u104 104),Z1501,Z1501⟩,⟨Z2404,Z6980,Z2404,Z2404⟩,⟨Z3277,(R (R (R Z7574 u52 52) u85 85) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R (R Z7737 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4572,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,(R (R Z6480 u52 52) u116 116),Z1813,Z1813⟩,⟨(R u101 Z2729 101),(R (R Z7141 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3823,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1151,Z5210,Z1151,Z1151⟩,⟨(R u121 Z2093 121),Z6736,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R Z7270 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4218,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),Z5714,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2273 108),(R Z6893 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,(R (R Z7392 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z766,Z4418,Z766,Z766⟩,⟨Z1518,Z6096,Z1518,Z1518⟩,⟨Z2437,(R Z7011 u104 104),Z2437,Z2437⟩,⟨Z3306,(R (R (R Z7601 u52 52) u85 85) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R (R Z7763 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R Z1013 u52 52),Z4612,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1880 37),(R Z6538 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2798,Z7172,Z2798,Z2798⟩⟩,⟨⟨Z352,Z3864,Z352,Z352⟩,⟨Z1194,Z5352,Z1194,Z1194⟩,⟨(R u108 Z2145 108),(R Z6771 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2953 57),Z7317,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4264,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1396 27),Z5778,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),Z6922,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3207 u94 94),Z7506,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4452,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u91 Z1586 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2490 57),Z7041,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3341,(R (R (R Z7639 u52 52) u94 94) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R (R Z7791 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z1066,Z4652,Z1066,Z1066⟩,⟨(R u101 Z1903 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2847,(R (R Z7219 u85 85) u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1222 u8 8),Z5451,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2193 u44 44),(R (R Z6825 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7343 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z4312,(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u91 Z1428 91),Z5996,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2366,Z6956,Z2366,Z2366⟩,⟨Z3259,Z7536,Z3259,Z3259⟩⟩,⟨⟨Z898,Z4496,Z898,Z898⟩,⟨(R (R Z1653 u80 80) u94 94),Z6225,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2563 u52 52),Z7067,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3403,(R Z7665 u104 104),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116),(R u65 Z20 65)⟩,⟨Z929,Z4548,Z929,Z929⟩,⟨Z1760,(R Z6413 u85 85),Z1760,Z1760⟩,⟨(R Z2641 u116 116),(R Z7123 u94 94),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u72 Z174 72),Z3775,(R (R Z7838 u52 52) u116 116),(R u72 Z174 72)⟩,⟨Z1113,Z4724,Z1113,Z1113⟩,⟨(R u101 Z1996 101),Z6717,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 (R Z2885 u52 52) 56),Z7254,(R u56 (R Z2885 u52 52) 56),(R u56 (R Z2885 u52 52) 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4112,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1324,Z5606,Z1324,Z1324⟩,⟨(R u108 Z2261 108),Z6871,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3116 57),(R Z7371 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4378,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1505,Z6079,Z1505,Z1505⟩,⟨Z2414,(R (R (R Z6988 u52 52) u94 94) u116 116),Z2414,Z2414⟩,⟨(R u56 Z3281 56),(R (R Z7582 u85 85) u94 94),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z7742 u104 104),(R u1 Z36 1)⟩,⟨(R u91 Z977 91),Z4584,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1818,(R Z6496 u94 94),Z1818,Z1818⟩,⟨(R u101 Z2740 101),(R Z7149 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1160,Z5258,Z1160,Z1160⟩,⟨(R u121 Z2106 121),Z6750,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),(R (R Z7283 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,Z4226,Z560,Z560⟩,⟨(R u91 Z1382 91),Z5722,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z6899,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3181,Z7396,Z3181,Z3181⟩⟩,⟨⟨(R Z772 u80 80),Z4428,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1554 27),Z6114,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2444 16),Z7022,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3313,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,Z7768,(R u65 Z68 65)⟩,⟨Z1018,Z4620,Z1018,Z1018⟩,⟨(R u101 Z1890 101),Z6550,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2802 u120 120),(R Z7180 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u72 Z391 72),Z3874,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1198 u85 85),Z5383,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2154 108),Z6797,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2973 121),(R Z7322 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z621 14),Z4276,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1400 27),Z5851,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6927,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,(R Z7512 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z836 1),Z4464,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1596 91),(R Z6182 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z7048,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3359,(R Z7644 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,Z7795,(R u65 Z125 65)⟩,⟨Z1097,Z4666,Z1097,Z1097⟩,⟨(R u101 Z1938 101),(R (R Z6657 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2854 u120 120),Z7228,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z455,Z4072,Z455,Z455⟩,⟨(R u72 Z1233 72),Z5463,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2201 108),(R Z6830 u94 94),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7350 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4324,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1447,(R (R Z6016 u52 52) u116 116),Z1447,Z1447⟩,⟨(R Z2377 u78 78),(R (R Z6960 u85 85) u94 94),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3264,(R Z7541 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z906,Z4510,Z906,Z906⟩,⟨(R Z1657 u80 80),Z6254,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2577,(R Z7087 u104 104),Z2577,Z2577⟩,⟨Z3437,Z7676,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R (R Z7723 u52 52) u94 94) u116 116),(R u65 Z24 65)⟩,⟨Z933,Z4556,Z933,Z933⟩,⟨Z1765,(R Z6430 u85 85),Z1765,Z1765⟩,⟨Z2700,Z7128,Z2700,Z2700⟩⟩,⟨⟨(R u72 Z184 72),Z3787,(R (R Z7845 u52 52) u116 116),(R u72 Z184 72)⟩,⟨Z1134,Z4732,Z1134,Z1134⟩,⟨(R u101 Z2000 101),(R Z6723 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2924 57),Z7260,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4120,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1347,Z5660,Z1347,Z1347⟩,⟨(R u108 Z2265 108),Z6875,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R Z7375 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4390,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1509,(R (R Z6086 u52 52) u116 116),Z1509,Z1509⟩,⟨Z2427,(R (R Z6997 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3291,(R Z7588 u85 85),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7746 u104 104),(R u1 Z40 1)⟩,⟨Z985,Z4588,Z985,Z985⟩,⟨Z1831,(R Z6512 u94 94),Z1831,Z1831⟩,⟨(R u56 Z2766 56),(R (R Z7163 u52 52) u116 116),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z300,Z3841,Z300,Z300⟩,⟨Z1170,Z5265,Z1170,Z1170⟩,⟨Z2122,Z6758,Z2122,Z2122⟩,⟨(R u121 Z2945 121),(R (R Z7288 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z579,Z4242,Z579,Z579⟩,⟨(R u91 Z1387 91),Z5736,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),Z6911,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3187,(R Z7492 u85 85),Z3187,Z3187⟩⟩,⟨⟨Z776,Z4436,Z776,Z776⟩,⟨(R u27 Z1565 27),Z6134,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2451 16),(R (R Z7027 u52 52) u116 116),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3317,(R Z7621 u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3663,(R Z7774 u104 104),Z87⟩,⟨Z1036,Z4632,Z1036,Z1036⟩,⟨(R u101 Z1894 101),(R (R Z6556 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z7185,Z2806,Z2806⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3880,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1202,Z5431,Z1202,Z1202⟩,⟨(R u108 Z2158 108),(R Z6806 u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2977 121),Z7333,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z644,Z4288,Z644,Z644⟩,⟨(R u27 Z1404 27),Z5958,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,(R Z6946 u85 85),Z2335,Z2335⟩,⟨Z3234,(R Z7519 u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1614 16),(R Z6202 u104 104),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2532 121),Z7054,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3378,Z7650,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R Z7805 u104 104),(R u65 Z130 65)⟩,⟨Z1101,Z4676,Z1101,Z1101⟩,⟨Z1958,Z6667,Z1958,Z1958⟩,⟨Z2858,Z7233,Z2858,Z2858⟩⟩,⟨⟨Z463,Z4082,Z463,Z463⟩,⟨(R u72 Z1241 72),Z5510,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2222,(R Z6837 u94 94),Z2222,Z2222⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7354 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u14 Z681 14),Z4332,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1469,(R Z6057 u94 94),Z1469,Z1469⟩,⟨(R Z2381 u78 78),(R (R (R Z6967 u52 52) u85 85) u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3268,(R (R Z7557 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z911,Z4518,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6279 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2587,(R Z7098 u85 85),Z2587,Z2587⟩,⟨Z3472,(R (R Z7682 u52 52) u116 116),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z7691 u94 94),(R u1 Z6 1)⟩,⟨Z920,Z4528,Z920,Z920⟩,⟨Z1712,(R Z6358 u94 94),Z1712,Z1712⟩,⟨Z2592,Z7112,Z2592,Z2592⟩⟩,⟨⟨(R Z162 u8 8),Z3741,(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z162 u8 8)⟩,⟨Z1106,Z4690,Z1106,Z1106⟩,⟨(R u37 Z1969 37),(R (R Z6694 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2869 56),(R (R (R Z7244 u52 52) u94 94) u116 116),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5591,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2254 108),(R (R Z6852 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),Z7360,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4358,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R Z1496 u94 94),Z6066,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2392,Z6977,Z2392,Z2392⟩,⟨(R u56 Z3273 56),Z7566,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,(R Z7731 u94 94),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4566,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,Z6460,Z1791,Z1791⟩,⟨(R u37 Z2716 37),Z7135,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R (R Z7851 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5003,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u57 Z2070 57),Z6730,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2931 121),(R Z7266 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4210,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1358 u94 94),Z5708,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2270 108),Z6883,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3149 121),Z7389,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z761,Z4412,Z761,Z761⟩,⟨Z1515,Z6092,Z1515,Z1515⟩,⟨Z2433,(R (R Z7005 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3300,(R Z7595 u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7759 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1001,Z4600,Z1001,Z1001⟩,⟨(R u108 Z1853 108),(R Z6521 u94 94),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2788,(R (R Z7168 u52 52) u116 116),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z331 72),Z3861,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1183,Z5340,Z1183,Z1183⟩,⟨(R Z2141 u44 44),Z6767,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2950 57),(R Z7312 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4256,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1393 91),Z5760,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z6918,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3201,Z7502,Z3201,Z3201⟩⟩,⟨⟨(R u16 Z784 16),Z4446,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1580 91),(R (R Z6153 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2473 108),Z7035,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3331,(R (R (R Z7629 u52 52) u85 85) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,Z7788,(R u1 Z99 1)⟩,⟨Z1044,Z4646,Z1044,Z1044⟩,⟨(R u101 Z1899 101),(R (R Z6586 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2813 56),(R (R Z7211 u52 52) u116 116),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z429,Z3885,Z429,Z429⟩,⟨(R u56 Z1214 56),Z5441,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2168,(R Z6816 u85 85),Z2168,Z2168⟩,⟨(R u121 Z2982 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z668 u78 78),Z4306,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1425 91),Z5984,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,Z6953,Z2356,Z2356⟩,⟨Z3251,Z7528,Z3251,Z3251⟩⟩,⟨⟨Z890,Z4486,Z890,Z890⟩,⟨Z1628,(R (R Z6219 u52 52) u116 116),Z1628,Z1628⟩,⟨Z2560,Z7063,Z2560,Z2560⟩,⟨Z3386,Z7658,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R Z7699 u94 94),(R u1 Z17 1)⟩,⟨Z925,Z4542,Z925,Z925⟩,⟨(R Z1737 u38 38),(R (R Z6386 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2616 u52 52),Z7116,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3756,Z7835,(R Z167 u8 8)⟩,⟨Z1110,Z4704,Z1110,Z1110⟩,⟨(R u37 Z1973 37),Z6713,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2879 56),(R Z7249 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4102,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5599,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),(R Z6860 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3106 57),Z7367,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u14 Z690 14),Z4366,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1502,(R Z6071 u104 104),Z1502,Z1502⟩,⟨Z2406,(R Z6982 u94 94),Z2406,Z2406⟩,⟨(R u56 Z3278 56),(R Z7575 u85 85),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,Z7738,(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4578,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z6484,Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z7142,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3826,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1152,Z5216,Z1152,Z1152⟩,⟨(R u121 Z2096 121),(R (R Z6744 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R Z7271 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4220,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5715,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2274 108),Z6896,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3174,(R (R Z7393 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨Z768,Z4420,Z768,Z768⟩,⟨(R u14 Z1519 14),Z6102,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2438,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2438,Z2438⟩,⟨Z3309,(R Z7602 u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z7764 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R Z1014 u52 52),Z4614,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1885 37),(R Z6540 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2799,Z7176,Z2799,Z2799⟩⟩,⟨⟨(R u72 Z380 72),Z3866,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1195 u85 85),Z5353,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2954 57),Z7319,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4270,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),Z5782,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),Z6923,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3208 u94 94),Z7507,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4458,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u91 Z1590 91),Z6158,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2493 57),(R Z7042 u94 94),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3351,(R Z7640 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R (R Z7792 u52 52) u116 116),(R u65 Z116 65)⟩,⟨Z1067,Z4656,Z1067,Z1067⟩,⟨(R u101 Z1904 101),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2850,(R Z7222 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),Z4056,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1229,Z5452,Z1229,Z1229⟩,⟨(R Z2194 u44 44),Z6826,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7344 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4316,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R u91 Z1429 91),(R Z6000 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z6957,Z2367,Z2367⟩,⟨Z3260,Z7537,Z3260,Z3260⟩⟩,⟨⟨Z901,Z4504,Z901,Z901⟩,⟨(R Z1654 u94 94),Z6238,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2567 u52 52),(R Z7082 u85 85),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3410,Z7673,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R (R Z7709 u94 94) u104 104),(R u65 Z21 65)⟩,⟨Z930,Z4550,Z930,Z930⟩,⟨Z1761,(R Z6414 u85 85),Z1761,Z1761⟩,⟨(R Z2642 u116 116),(R (R (R Z7124 u52 52) u94 94) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z176,Z3776,(R (R Z7839 u52 52) u116 116),Z176⟩,⟨Z1114,Z4726,Z1114,Z1114⟩,⟨(R u101 Z1997 101),(R Z6718 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2915 57),Z7255,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z511 u78 78),Z4114,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1329,Z5607,Z1329,Z1329⟩,⟨(R u108 Z2262 108),Z6872,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R Z7372 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4380,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u14 Z1506 14),Z6080,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2417,(R Z6989 u94 94),Z2417,Z2417⟩,⟨(R u56 Z3282 56),(R (R (R (R Z7584 u52 52) u85 85) u94 94) u116 116),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R Z7743 u104 104),(R u1 Z37 1)⟩,⟨(R u91 Z979 91),Z4585,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,(R Z6498 u94 94),Z1819,Z1819⟩,⟨Z2753,(R Z7151 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z285 72),Z3833,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1162,Z5259,Z1162,Z1162⟩,⟨(R u121 Z2109 121),(R Z6753 u94 94),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),Z7284,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,Z4227,Z565,Z565⟩,⟨(R u91 Z1383 91),Z5725,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2281 37),Z6901,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3182,Z7397,Z3182,Z3182⟩⟩,⟨⟨(R Z773 u80 80),Z4430,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1558 27),(R Z6118 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u16 Z2445 16),(R (R Z7023 u52 52) u116 116),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R Z3314 u120 120),(R (R Z7611 u85 85) u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R Z7771 u104 104),(R u65 Z69 65)⟩,⟨Z1026,Z4622,Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z6552,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2803 u120 120),Z7182,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3875,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1199,Z5388,Z1199,Z1199⟩,⟨(R u108 Z2155 108),(R (R Z6802 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2974 121),(R (R Z7324 u85 85) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z624 14),Z4280,(R u14 Z624 14),(R u14 Z624 14)⟩,⟨(R u27 Z1401 27),Z5872,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),(R (R Z6928 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R Z7513 u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z842 1),Z4466,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1597 91),(R Z6190 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3372,Z7646,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,Z7796,(R u65 Z126 65)⟩,⟨Z1098,Z4668,Z1098,Z1098⟩,⟨(R u101 Z1939 101),(R (R Z6658 u52 52) u116 116),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2855 u120 120),Z7229,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,⟨(R u72 Z1235 72),Z5467,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2203 108),(R Z6833 u94 94),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7351 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4326,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1449,Z6030,Z1449,Z1449⟩,⟨(R Z2378 u78 78),(R Z6961 u85 85),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3265,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3265,Z3265⟩⟩,⟨⟨Z908,Z4512,Z908,Z908⟩,⟨(R (R Z1658 u80 80) u94 94),Z6270,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2584,Z7090,Z2584,Z2584⟩,⟨Z3443,(R (R Z7678 u52 52) u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R Z7724 u94 94),(R u65 Z25 65)⟩,⟨Z934,Z4558,Z934,Z934⟩,⟨Z1773,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R Z7129 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z185 72),Z3789,Z7847,(R u72 Z185 72)⟩,⟨Z1137,Z4937,Z1137,Z1137⟩,⟨(R u56 Z2017 56),Z6726,(R u56 Z2017 56),(R u56 Z2017 56)⟩,⟨(R u57 Z2925 57),(R (R Z7261 u52 52) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4190,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1353,Z5661,Z1353,Z1353⟩,⟨(R u108 Z2266 108),(R (R Z6878 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R Z7376 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4392,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u14 Z1510 14),(R (R Z6087 u52 52) u116 116),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2429,Z6998,Z2429,Z2429⟩,⟨Z3293,(R Z7591 u85 85),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R Z7755 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z989,Z4590,Z989,Z989⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6514 u94 94),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u56 Z2768 56),Z7164,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3854,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1173,Z5276,Z1173,Z1173⟩,⟨Z2134,Z6759,Z2134,Z2134⟩,⟨Z2946,(R (R Z7289 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),Z4244,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1388 91),Z5737,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z6912,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3192,(R (R Z7493 u85 85) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4438,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u27 Z1566 27),Z6136,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2455 16),Z7028,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3319,(R (R (R Z7623 u52 52) u85 85) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R (R Z7783 u52 52) u116 116),Z88⟩,⟨(R Z1037 u116 116),Z4638,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1895 101),Z6558,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2807 56),Z7187,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3881,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u56 Z1205 56),Z5432,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2159 108),(R (R Z6807 u85 85) u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2978 121),Z7334,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z656,Z4290,Z656,Z656⟩,⟨(R u91 Z1421 91),Z5962,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,Z6947,Z2341,Z2341⟩,⟨Z3239,(R Z7520 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u65 Z872 65),Z4474,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u16 Z1620 16),Z6210,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2537,Z7056,Z2537,Z2537⟩,⟨Z3380,(R Z7652 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3721,(R Z7806 u104 104),Z139⟩,⟨Z1102,Z4682,Z1102,Z1102⟩,⟨(R u37 Z1959 37),(R (R Z6676 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2862 56),(R (R Z7234 u52 52) u116 116),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u14 Z471 14),Z4084,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u72 Z1244 72),Z5521,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2250 108),(R (R Z6844 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R Z3074 u52 52),Z7356,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4342,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1470,(R Z6059 u94 94),Z1470,Z1470⟩,⟨Z2382,(R Z6968 u85 85),Z2382,Z2382⟩,⟨(R u56 Z3269 56),Z7558,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z913,Z4520,Z913,Z913⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6280 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2588 u116 116),(R Z7102 u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3488,(R (R Z7683 u52 52) u116 116),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R (R (R Z7693 u52 52) u94 94) u116 116),(R u1 Z10 1)⟩,⟨Z921,Z4530,Z921,Z921⟩,⟨Z1726,Z6362,Z1726,Z1726⟩,⟨(R Z2593 u116 116),Z7113,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3750,(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z163 u8 8)⟩,⟨Z1107,Z4692,Z1107,Z1107⟩,⟨(R u37 Z1970 37),(R (R Z6696 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2873 56),(R Z7245 u94 94),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5595,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2255 108),Z6853,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3097 108),Z7361,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z4360,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6067,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2401,(R (R Z6978 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3274,(R (R Z7570 u85 85) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,Z7735,(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4568,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R (R Z6478 u52 52) u116 116),Z1799,Z1799⟩,⟨(R u37 Z2719 37),Z7136,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,Z7852,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5010,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u57 Z2076 57),Z6731,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2932 121),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4214,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1365 27),Z5709,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2271 108),Z6885,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),Z7390,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z764,Z4414,Z764,Z764⟩,⟨(R u14 Z1516 14),Z6093,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2434,Z7006,Z2434,Z2434⟩,⟨Z3302,(R Z7596 u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7760,(R u65 Z62 65)⟩,⟨Z1003,Z4604,Z1003,Z1003⟩,⟨(R u108 Z1859 108),(R Z6523 u94 94),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2796,(R (R Z7169 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z334 72),Z3862,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1184,Z5341,Z1184,Z1184⟩,⟨(R Z2143 u44 44),(R Z6768 u94 94),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2951 57),Z7315,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,Z4260,Z605,Z605⟩,⟨Z1394,Z5767,Z1394,Z1394⟩,⟨(R u101 Z2307 101),Z6920,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3205,Z7503,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z787 16),Z4448,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1584 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7037,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3337,(R Z7630 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,Z7789,(R u1 Z100 1)⟩,⟨Z1063,Z4648,Z1063,Z1063⟩,⟨(R u101 Z1901 101),(R (R Z6588 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2815 56),Z7212,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3934,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1216 56),Z5443,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2170,Z6819,Z2170,Z2170⟩,⟨Z2998,Z7340,Z2998,Z2998⟩⟩,⟨⟨(R Z669 u78 78),Z4308,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1426 91),(R Z5986 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,Z6954,Z2358,Z2358⟩,⟨Z3257,Z7530,Z3257,Z3257⟩⟩,⟨⟨Z894,Z4490,Z894,Z894⟩,⟨Z1641,Z6222,Z1641,Z1641⟩,⟨Z2561,(R (R Z7064 u52 52) u116 116),Z2561,Z2561⟩,⟨Z3388,(R Z7661 u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R (R Z7701 u52 52) u94 94) u116 116),(R u1 Z18 1)⟩,⟨Z926,Z4544,Z926,Z926⟩,⟨Z1752,(R (R Z6406 u85 85) u94 94),Z1752,Z1752⟩,⟨Z2632,(R Z7118 u94 94),Z2632,Z2632⟩⟩,⟨⟨(R u72 Z172 72),Z3757,Z7836,(R u72 Z172 72)⟩,⟨Z1111,Z4708,Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z6714,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R Z2881 u52 52) 56),Z7251,(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4104,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5601,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),Z6869,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3110 57),Z7368,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u14 Z691 14),Z4368,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u14 Z1503 14),Z6077,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2407,(R Z6983 u94 94),Z2407,Z2407⟩,⟨(R u56 Z3279 56),(R (R Z7578 u85 85) u94 94),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7739,(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4580,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,Z6488,Z1815,Z1815⟩,⟨(R u101 Z2734 101),Z7143,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3828,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1154,Z5223,Z1154,Z1154⟩,⟨(R u121 Z2100 121),Z6745,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),(R (R Z7279 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4222,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),Z5716,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2275 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3178,(R (R Z7394 u52 52) u116 116),Z3178,Z3178⟩⟩,⟨⟨Z770,Z4424,Z770,Z770⟩,⟨(R u14 Z1520 14),Z6106,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u16 Z2439 16),(R Z7013 u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3311 u120 120),(R Z7604 u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R Z7765 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R Z1015 u52 52),Z4616,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6546,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2800 u120 120),(R Z7177 u94 94),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u72 Z382 72),Z3868,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1196 u85 85),Z5363,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2148,Z6776,Z2148,Z2148⟩,⟨(R u57 Z2955 57),(R Z7320 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4272,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1398 27),Z5788,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z6924 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3209 u94 94),(R (R Z7508 u52 52) u116 116),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 Z796 16),Z4460,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1591 91),Z6170,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2497 57),Z7043,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3352,(R Z7641 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R (R Z7793 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z1095,Z4662,Z1095,Z1095⟩,⟨(R u101 Z1936 101),(R Z6618 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2852,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z447 65),Z4062,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u72 Z1230 72),Z5454,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2197 108),Z6827,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7347 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4320,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R u91 Z1430 91),Z6006,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,Z6958,Z2369,Z2369⟩,⟨Z3262,Z7538,Z3262,Z3262⟩⟩,⟨⟨Z904,Z4506,Z904,Z904⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6242 u85 85),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2573,Z7083,Z2573,Z2573⟩,⟨Z3432,(R (R Z7674 u52 52) u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R Z7718 u94 94),(R u65 Z22 65)⟩,⟨Z931,Z4552,Z931,Z931⟩,⟨Z1762,(R Z6415 u85 85),Z1762,Z1762⟩,⟨(R Z2644 u116 116),(R Z7125 u94 94),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u72 Z178 72),Z3780,(R (R Z7843 u52 52) u116 116),(R u72 Z178 72)⟩,⟨Z1115,Z4728,Z1115,Z1115⟩,⟨(R u101 Z1998 101),(R Z6720 u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2917 57),Z7256,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,⟨Z1330,Z5616,Z1330,Z1330⟩,⟨(R u108 Z2263 108),Z6873,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4384,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1507,Z6082,Z1507,Z1507⟩,⟨Z2418,(R Z6990 u94 94),Z2418,Z2418⟩,⟨Z3283,(R (R Z7585 u85 85) u94 94),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R (R Z7744 u52 52) u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R u91 Z980 91),Z4586,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,(R Z6500 u94 94),Z1822,Z1822⟩,⟨(R u56 Z2754 56),(R (R Z7159 u52 52) u116 116),(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨(R u72 Z289 72),Z3835,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1163,Z5261,Z1163,Z1163⟩,⟨Z2112,Z6755,Z2112,Z2112⟩,⟨(R u121 Z2943 121),Z7285,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4230,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1384 91),Z5732,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2284 37),(R Z6906 u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3184,(R Z7489 u85 85),Z3184,Z3184⟩⟩,⟨⟨(R Z774 u80 80),Z4432,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1560 27),(R Z6126 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,Z7024,Z2449,Z2449⟩,⟨(R Z3315 u120 120),(R (R (R Z7619 u52 52) u85 85) u116 116),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u65 Z70 65)⟩,⟨Z1027,Z4626,Z1027,Z1027⟩,⟨(R u101 Z1892 101),(R (R Z6553 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,Z7183,Z2804,Z2804⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3876,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R Z1200 u85 85),Z5401,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2156 108),Z6803,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7328 u52 52) u85 85) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u14 Z628 14),Z4284,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u27 Z1402 27),Z5954,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z6929,Z2325,Z2325⟩,⟨Z3231,(R Z7516 u94 94),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z849 1),Z4468,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1598 91),Z6194,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2525 121),Z7050,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3373,(R (R Z7648 u52 52) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R Z7803 u104 104),(R u65 Z127 65)⟩,⟨Z1099,Z4670,Z1099,Z1099⟩,⟨(R u101 Z1940 101),(R (R Z6659 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2856 u120 120),(R Z7230 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u14 Z460 14),Z4078,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1238,Z5471,Z1238,Z1238⟩,⟨(R u108 Z2205 108),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7352 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z679 14),Z4328,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1455,Z6034,Z1455,Z1455⟩,⟨(R Z2379 u78 78),(R Z6962 u85 85),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u56 Z3266 56),(R (R Z7553 u52 52) u116 116),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z909,Z4514,Z909,Z909⟩,⟨Z1659,(R (R Z6277 u52 52) u116 116),Z1659,Z1659⟩,⟨Z2585,(R (R Z7091 u52 52) u116 116),Z2585,Z2585⟩,⟨Z3469,Z7679,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R (R (R Z7727 u52 52) u94 94) u116 116),(R u65 Z26 65)⟩,⟨Z935,Z4560,Z935,Z935⟩,⟨Z1786,(R Z6438 u85 85),Z1786,Z1786⟩,⟨(R u37 Z2706 37),Z7132,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z186 72),Z3791,Z7848,(R u72 Z186 72)⟩,⟨Z1140,Z4939,Z1140,Z1140⟩,⟨(R u56 Z2028 56),(R (R Z6727 u52 52) u116 116),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2926 57),Z7262,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4202,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1354 u94 94),Z5665,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2267 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),(R (R Z7384 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z739,Z4398,Z739,Z739⟩,⟨Z1511,(R (R Z6088 u52 52) u116 116),Z1511,Z1511⟩,⟨Z2430,Z6999,Z2430,Z2430⟩,⟨Z3294,(R Z7592 u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7756,(R u1 Z42 1)⟩,⟨Z992,Z4594,Z992,Z992⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z6517 u52 52) u94 94) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2778 u38 38),Z7165,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1180,Z5314,Z1180,Z1180⟩,⟨Z2135,(R (R Z6760 u52 52) u116 116),Z2135,Z2135⟩,⟨(R u57 Z2947 57),Z7290,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4246,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1389 91),Z5750,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2294 37),(R (R Z6913 u52 52) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3195,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4440,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u27 Z1570 27),Z6146,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2462 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3321,(R Z7626 u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,Z7784,(R u1 Z89 1)⟩,⟨(R Z1038 u116 116),Z4640,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1896 101),Z6564,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2808 56),Z7205,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3882,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1206,Z5433,Z1206,Z1206⟩,⟨Z2160,(R Z6809 u85 85),Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R Z7335 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z660,Z4292,Z660,Z660⟩,⟨(R u91 Z1422 91),Z5966,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u14 Z2342 14),(R Z6948 u94 94),(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3240,Z7522,Z3240,Z3240⟩⟩,⟨⟨(R Z878 u85 85),Z4476,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u16 Z1622 16),Z6213,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2541,(R Z7057 u94 94),Z2541,Z2541⟩,⟨Z3382,Z7654,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R (R (R Z7808 u52 52) u104 104) u116 116),Z141⟩,⟨Z1103,Z4684,Z1103,Z1103⟩,⟨(R u37 Z1960 37),(R (R Z6690 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2863 56),Z7235,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u14 Z472 14),Z4086,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1249 u120 120),Z5532,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2251 108),Z6845,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7357,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4346,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1489,(R Z6060 u94 94),Z1489,Z1489⟩,⟨Z2383,(R Z6969 u85 85),Z2383,Z2383⟩,⟨Z3270,(R (R Z7562 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨Z914,Z4522,Z914,Z914⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6282,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2589 u116 116),(R (R (R Z7103 u52 52) u85 85) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3489,(R (R Z7684 u52 52) u116 116),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3509,(R Z7694 u94 94),(R u1 Z11 1)⟩,⟨Z922,Z4532,Z922,Z922⟩,⟨(R Z1734 u38 38),Z6366,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,(R (R Z7114 u52 52) u116 116),Z2594,Z2594⟩⟩,⟨⟨(R Z164 u8 8),Z3752,(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z164 u8 8)⟩,⟨Z1108,Z4698,Z1108,Z1108⟩,⟨(R u37 Z1971 37),(R (R Z6700 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2874 56),(R Z7246 u94 94),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5596,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),(R Z6858 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3100 u116 116),Z7365,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u14 Z688 14),Z4362,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1499 u85 85),Z6068,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z6979,Z2403,Z2403⟩,⟨(R u56 Z3275 56),(R Z7572 u85 85),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7736,(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4570,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,(R (R Z6479 u52 52) u116 116),Z1812,Z1812⟩,⟨(R u37 Z2720 37),Z7140,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3817,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1148,Z5020,Z1148,Z1148⟩,⟨(R u57 Z2080 57),Z6732,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2933 121),(R Z7269 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4216,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),Z5710,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2272 108),Z6887,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,Z7391,Z3155,Z3155⟩⟩,⟨⟨Z765,Z4416,Z765,Z765⟩,⟨(R u14 Z1517 14),Z6095,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2435,(R Z7010 u104 104),Z2435,Z2435⟩,⟨Z3303,(R Z7600 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7761,(R u65 Z63 65)⟩,⟨(R Z1011 u52 52),Z4610,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6536,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2797,Z7171,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z335 72),Z3863,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1193,Z5342,Z1193,Z1193⟩,⟨(R u108 Z2144 108),Z6769,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2952 57),(R (R Z7316 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4263,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1395 27),Z5773,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z6921 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3206 u94 94),(R Z7504 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4450,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u91 Z1585 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2488,Z7039,Z2488,Z2488⟩,⟨Z3339,(R Z7632 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3692,Z7790,(R u1 Z101 1)⟩,⟨Z1065,Z4650,Z1065,Z1065⟩,⟨(R u101 Z1902 101),Z6596,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2843,(R Z7218 u85 85),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1219 56),Z5447,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2188,Z6824,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7341,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z670,Z4310,Z670,Z670⟩,⟨(R u91 Z1427 91),Z5990,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,(R (R Z6955 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3258,(R (R Z7535 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z896,Z4492,Z896,Z896⟩,⟨Z1650,Z6224,Z1650,Z1650⟩,⟨(R Z2562 u52 52),Z7066,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3390,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7702 u94 94),(R u65 Z19 65)⟩,⟨Z927,Z4546,Z927,Z927⟩,⟨Z1759,(R Z6410 u85 85),Z1759,Z1759⟩,⟨Z2639,(R Z7122 u94 94),Z2639,Z2639⟩⟩,⟨⟨(R u72 Z173 72),Z3763,(R (R Z7837 u52 52) u116 116),(R u72 Z173 72)⟩,⟨Z1112,Z4722,Z1112,Z1112⟩,⟨(R u101 Z1995 101),Z6715,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 (R Z2884 u52 52) 56),(R (R Z7253 u52 52) u116 116),(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨Z509,Z4110,Z509,Z509⟩,⟨Z1307,Z5605,Z1307,Z1307⟩,⟨(R u108 Z2260 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),Z7369,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4372,Z724,Z724⟩,⟨Z1504,Z6078,Z1504,Z1504⟩,⟨Z2408,(R Z6986 u94 94),Z2408,Z2408⟩,⟨Z3280,(R (R Z7579 u85 85) u94 94),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7740,Z35⟩,⟨(R u91 Z971 91),Z4582,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,(R Z6494 u94 94),Z1817,Z1817⟩,⟨(R u101 Z2738 101),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1158,Z5228,Z1158,Z1158⟩,⟨(R u121 Z2102 121),Z6748,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),Z7280,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4224,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5718,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z6898,Z2276,Z2276⟩,⟨Z3180,Z7395,Z3180,Z3180⟩⟩,⟨⟨(R Z771 u80 80),Z4426,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z6108,Z1553,Z1553⟩,⟨Z2443,(R Z7015 u104 104),Z2443,Z2443⟩,⟨(R Z3312 u120 120),(R (R Z7606 u85 85) u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7766,(R u65 Z67 65)⟩,⟨Z1016,Z4618,Z1016,Z1016⟩,⟨(R u101 Z1889 101),Z6548,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2801 u120 120),Z7179,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u72 Z385 72),Z3873,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1197 u85 85),Z5381,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2150,Z6796,Z2150,Z2150⟩,⟨(R u57 Z2956 57),(R (R Z7321 u85 85) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,Z4273,Z618,Z618⟩,⟨(R u27 Z1399 27),Z5850,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z6926,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3210 u94 94),Z7509,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4462,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1592 91),Z6178,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),(R Z7045 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3353,Z7643,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7794,(R u65 Z118 65)⟩,⟨Z1096,Z4664,Z1096,Z1096⟩,⟨(R u101 Z1937 101),Z6654,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2853 u120 120),(R Z7225 u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4070,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1232,Z5462,Z1232,Z1232⟩,⟨(R u108 Z2198 108),(R Z6829 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z675 14) 16),Z4322,(R u16 (R u14 Z675 14) 16),(R u16 (R u14 Z675 14) 16)⟩,⟨Z1446,(R (R Z6014 u52 52) u116 116),Z1446,Z1446⟩,⟨Z2376,(R Z6959 u85 85),Z2376,Z2376⟩,⟨Z3263,(R Z7540 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z905,Z4508,Z905,Z905⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6250 u94 94),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2574,Z7085,Z2574,Z2574⟩,⟨Z3433,Z7675,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R (R (R Z7719 u52 52) u94 94) u116 116),(R u65 Z23 65)⟩,⟨Z932,Z4554,Z932,Z932⟩,⟨Z1763,(R Z6426 u85 85),Z1763,Z1763⟩,⟨Z2646,(R Z7126 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z180 72),Z3784,(R (R Z7844 u52 52) u116 116),(R u72 Z180 72)⟩,⟨Z1133,Z4730,Z1133,Z1133⟩,⟨(R u101 Z1999 101),Z6722,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2923 57),Z7259,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4118,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1331,Z5656,Z1331,Z1331⟩,⟨(R u108 Z2264 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R Z7374 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4388,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u14 Z1508 14),(R (R Z6085 u52 52) u116 116),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2424,(R Z6991 u94 94),Z2424,Z2424⟩,⟨(R u56 Z3284 56),(R (R Z7586 u85 85) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R Z7745 u104 104),(R u1 Z39 1)⟩,⟨(R u91 Z982 91),Z4587,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1825,(R Z6510 u94 94),Z1825,Z1825⟩,⟨(R u56 Z2764 56),Z7161,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3840,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1164,Z5262,Z1164,Z1164⟩,⟨Z2117,(R Z6756 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R (R Z7287 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4234,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1385 91),Z5735,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R Z6909 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3186,(R (R Z7490 u85 85) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z775 u80 80),Z4434,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1564 27),Z6130,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2450 16),Z7025,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3316 u120 120),(R Z7620 u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R Z7773 u104 104),(R u65 Z71 65)⟩,⟨Z1029,Z4630,Z1029,Z1029⟩,⟨(R u101 Z1893 101),(R (R Z6554 u52 52) u116 116),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2805 u120 120),(R (R Z7184 u52 52) u116 116),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3879,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1201,Z5420,Z1201,Z1201⟩,⟨(R u108 Z2157 108),Z6804,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2976 121),(R Z7331 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z637,Z4286,Z637,Z637⟩,⟨(R u27 Z1403 27),Z5956,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6930,Z2329,Z2329⟩,⟨Z3233,(R (R (R Z7518 u52 52) u94 94) u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z859 65),Z4470,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z6196,Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z7052,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u65 Z129 65)⟩,⟨Z1100,Z4672,Z1100,Z1100⟩,⟨(R u101 Z1941 101),(R (R Z6660 u52 52) u116 116),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2857 u120 120),Z7232,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z462,Z4080,Z462,Z462⟩,⟨(R u72 Z1239 72),Z5488,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2207,(R Z6836 u94 94),Z2207,Z2207⟩,⟨Z3052,Z7353,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z680 14),Z4329,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨Z1467,Z6038,Z1467,Z1467⟩,⟨(R Z2380 u78 78),(R (R Z6963 u85 85) u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3267,Z7555,Z3267,Z3267⟩⟩,⟨⟨Z910,Z4516,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6278 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2586,Z7094,Z2586,Z2586⟩,⟨Z3471,Z7680,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R (R Z7728 u52 52) u94 94) u116 116),(R u65 Z27 65)⟩,⟨Z936,Z4562,Z936,Z936⟩,⟨Z1787,(R Z6442 u85 85),Z1787,Z1787⟩,⟨(R u37 Z2710 37),(R (R Z7133 u52 52) u116 116),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z191,Z3792,(R (R Z7849 u52 52) u116 116),Z191⟩,⟨(R (R Z1142 u85 85) u94 94),Z4980,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6728,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2929 57),Z7263,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z532 27),Z4204,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R Z1355 u94 94),Z5671,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2268 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),Z7385,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z742,Z4400,Z742,Z742⟩,⟨(R u14 Z1512 14),Z6089,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2431,(R Z7001 u104 104),Z2431,Z2431⟩,⟨Z3296,(R (R (R Z7593 u52 52) u85 85) u116 116),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7757,(R u1 Z43 1)⟩,⟨Z995,Z4596,Z995,Z995⟩,⟨(R u108 Z1846 108),(R (R (R Z6518 u52 52) u94 94) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2784,Z7166,Z2784,Z2784⟩⟩,⟨⟨(R Z324 u8 8),Z3859,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1181,Z5315,Z1181,Z1181⟩,⟨Z2137,Z6761,Z2137,Z2137⟩,⟨(R u57 Z2948 57),Z7292,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z593,Z4248,Z593,Z593⟩,⟨(R u91 Z1390 91),Z5751,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2296 37),Z6914,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3196,(R Z7498 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4442,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u27 Z1571 27),Z6149,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2464,(R (R Z7032 u52 52) u116 116),Z2464,Z2464⟩,⟨Z3322,(R (R (R Z7627 u52 52) u85 85) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,Z7786,(R u1 Z90 1)⟩,⟨(R Z1040 u116 116),Z4642,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1897 101),(R Z6570 u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2810 56),Z7209,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨(R u56 Z1208 56),Z5436,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2161,(R (R (R Z6814 u52 52) u85 85) u116 116),Z2161,Z2161⟩,⟨(R u121 Z2980 121),Z7337,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4302,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1423 91),Z5974,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u14 Z2345 14),Z6950,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3245,Z7525,Z3245,Z3245⟩⟩,⟨⟨Z883,Z4480,Z883,Z883⟩,⟨(R u16 Z1623 16),(R (R Z6217 u52 52) u116 116),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2551,Z7058,Z2551,Z2551⟩,⟨Z3384,Z7655,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z149,Z3724,(R Z7809 u104 104),Z149⟩,⟨Z1104,Z4686,Z1104,Z1104⟩,⟨(R u37 Z1961 37),(R (R Z6692 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2867 56),(R Z7239 u94 94),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z475,Z4088,Z475,Z475⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5550,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),Z6847,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7358 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4348,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6062,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2388,Z6972,Z2388,Z2388⟩,⟨Z3271,(R (R Z7563 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨Z916,Z4524,Z916,Z916⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6286,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2590 u116 116),Z7108,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3491,Z7685,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33388 ok33388)
