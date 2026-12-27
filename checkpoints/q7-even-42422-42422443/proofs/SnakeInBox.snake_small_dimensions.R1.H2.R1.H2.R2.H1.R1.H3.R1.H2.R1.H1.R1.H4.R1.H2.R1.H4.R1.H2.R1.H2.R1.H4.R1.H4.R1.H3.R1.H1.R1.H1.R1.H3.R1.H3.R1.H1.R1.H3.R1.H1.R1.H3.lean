import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s24318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026930676404617240) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 792708304429236232) (lf 59927477723149) (lf 59927477723149)) (node (lf 12839366271999406669852) (lf 129753110380576) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889590849)) (node (node (lf 1155085) (lf 1116985074618597416) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 8117450172732132589576) (lf 1564857) (lf 1564857)) (node (lf 130307497435301) (lf 792718203121172506) (lf 130307497435301) (lf 130307497435301)) (lf 3391803)) (node (node (lf 121506572230797) (lf 1035951067114553440) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 8117360102938608271372) (lf 106115557138589) (lf 106115557138589)) (node (lf 62129856929839) (lf 8707745998485074772004) (lf 62129856929839) (lf 62129856929839)) (lf 3342703)) (node (node (lf 125905424130181) (lf 15570108467) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504384708614) (lf 846766893925957646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121032761) (lf 1062977062656868446) (lf 8121032761) (lf 8121032761)) (lf 136350985551916))) (node (node (node (lf 1335431) (lf 1143997876692451352) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 9127378952) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825498701855) (lf 11811930160) (lf 69825498701855) (lf 69825498701855)) (lf 1157564758855778496)) (node (node (lf 14161240211) (lf 9372062976718496792620) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 1062924286098653192) (lf 8120639513) (lf 8120639513)) (node (lf 135255501365414) (lf 1062934181703303194) (lf 135255501365414) (lf 135255501365414)) (lf 3260743)) (node (node (lf 52229017165839) (lf 12013600776) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325087) (lf 76972122750988) (lf 12819325087) (lf 12819325087)) (node (lf 70926084202545) (lf 8117450194722365145136) (lf 70926084202545) (lf 70926084202545)) (lf 3539325)) (node (node (lf 15503515783) (lf 792723697793630244) (lf 15503515783) (lf 15503515783)) (node (lf 117661972979858) (lf 103358791122958) (lf 117661972979858) (lf 117661972979858)) (lf 68727732019261) (lf 15034024032))) (node (node (node (lf 882795696314450053) (lf 9297996768450533867548) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 35737416605737) (lf 6051252706886319079432) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321697) (lf 127556503011396) (lf 6510321697) (lf 6510321697)) (lf 3293453)) (node (node (lf 101715631349897) (lf 9298276011418640646208) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685107355) (lf 1152998479010840588) (lf 12685107355) (lf 12685107355)) (node (lf 13282196226605860028456) (lf 846764695573987360) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3244381)) (node (node (lf 10625756950164884652056) (lf 974862) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557171377) (lf 12616957966) (lf 106115557171377) (lf 106115557171377)) (node (lf 2056419) (lf 990895278289109052) (lf 2056419) (lf 2056419)) (lf 92369177608216)) (node (node (lf 101716705222821) (lf 1044942873676283972) (lf 101716705222821) (lf 101716705222821)) (node (lf 103367511432038389123694614) (lf 140746078863374) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224522429) (lf 136353804124246))) (node (node (node (lf 9740061028098481635332) (lf 1035914783230836766) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417827) (lf 738665113061720072) (lf 417827) (lf 417827)) (node (lf 57731139018789) (lf 15838576734) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 102265185853586) (lf 8265105231896812109908) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738221977629) (lf 693631314737446924) (lf 35738221977629) (lf 35738221977629)) (node (lf 68727060930661) (lf 8560280130087163756576) (lf 68727060930661) (lf 68727060930661)) (lf 3457383)) (node (node (lf 11208532131) (lf 10738393120) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1044919782924828686) (lf 1613893) (lf 1613893)) (node (lf 16980549845) (lf 1153029265337073732) (lf 16980549845) (lf 16980549845)) (lf 117658348077086)) (node (node (lf 12550791331) (lf 1153049056546578536) (lf 12550791331) (lf 12550791331)) (node (lf 1549291054145634328) (lf 107762474844186) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153061709118619838) (lf 139654889193596)))) (node (node (node (node (lf 90119) (lf 7896161310237346398232) (lf 90119) (lf 90119)) (node (lf 15906250925) (lf 990866690986328072) (lf 15906250925) (lf 15906250925)) (node (lf 12839492374438441811996) (lf 107763145932836) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926621089857)) (node (node (lf 9887652997285959254020) (lf 8486367059599694495788) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466535) (lf 9445615746041636225032) (lf 1466535) (lf 1466535)) (node (lf 8707908163813707907236) (lf 882790194058133530) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309885)) (node (node (lf 121508719763613) (lf 1144037459111051360) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 9445525676248111906828) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61030076833839) (lf 90167336026148) (lf 61030076833839) (lf 61030076833839)) (lf 3506547)) (node (node (lf 8412490009117514285188) (lf 15838576691) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012041) (lf 90166262005774) (lf 15638012041) (lf 15638012041)) (lf 9445854497302812360888) (lf 13423247412))) (node (node (node (lf 872488965) (lf 756690506821730332) (lf 872488965) (lf 872488965)) (node (lf 130304812884109) (lf 129751499767816) (lf 130304812884109) (lf 130304812884109)) (node (lf 12913153249393756520478) (lf 140749300564016) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3252619)) (node (node (lf 10671562903) (lf 7084387492795500675124) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 9445777875628221857800) (lf 16711622837) (lf 16711622837)) (node (lf 66527500755045) (lf 738678304516898848) (lf 66527500755045) (lf 66527500755045)) (lf 3195211)) (node (node (lf 88521357615255) (lf 738665113665699848) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325151) (lf 990868890144440332) (lf 17114325151) (lf 17114325151)) (node (lf 70926084153393) (lf 990888681219342384) (lf 70926084153393) (lf 70926084153393)) (lf 3539327)) (node (node (lf 31339370061861) (lf 882803944261713956) (lf 31339370061861) (lf 31339370061861)) (node (lf 7852433477) (lf 1062952873400696846) (lf 7852433477) (lf 7852433477)) (lf 68727329366077) (lf 16644636792))) (node (node (node (lf 1543626759) (lf 9150620974244193681436) (lf 1543626759) (lf 1543626759)) (node (lf 11216124835161333678124) (lf 720650711867850760) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 141302345474209) (lf 14764703814) (lf 141302345474209) (lf 141302345474209)) (lf 3244303)) (node (node (lf 101165338640520) (lf 1008923977697722454) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227824150620029082) (lf 96766418878476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835670185) (lf 8117450185926272122912) (lf 136904835670185) (lf 136904835670185)) (lf 3162463)) (node (node (lf 106113677910169) (lf 16576462862) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 770062) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859763) (lf 990895279497248828) (lf 1859763) (lf 1859763)) (lf 123155503644696)) (node (node (lf 128105521160357) (lf 127550328717363) (lf 128105521160357) (lf 128105521160357)) (node (lf 16510541974) (lf 1153042459476590606) (lf 16510541974) (lf 16510541974)) (lf 139104127525053) (lf 136354475212896))) (node (node (node (lf 110511187370119) (lf 7896161319033439420456) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466531) (lf 8117360100739585015816) (lf 1466531) (lf 1466531)) (node (lf 130307766132963) (lf 15570157672) (lf 130307766132963) (lf 130307766132963)) (lf 3522863)) (node (node (lf 51129505521691) (lf 9298122900026426048596) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 720652910891106316) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314408036) (lf 7231916400593078714404) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342697)) (node (node (lf 1351717) (lf 12013928496) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 738678302235164686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443416757) (lf 1044956066809086022) (lf 16443416757) (lf 16443416757)) (lf 138549069316126)) (node (node (lf 12483657890) (lf 6051162634893771505672) (lf 12483657890) (lf 12483657890)) (node (lf 8255152219) (lf 127553684439066) (lf 8255152219) (lf 8255152219)) (lf 70927023841401) (lf 9297861658262689251352)))) (node (node (node (node (lf 286731) (lf 9150539907251877609496) (lf 286731) (lf 286731)) (node (lf 12684992653) (lf 74774172778504) (lf 12684992653) (lf 12684992653)) (node (lf 139103053717661) (lf 127554355527716) (lf 139103053717661) (lf 139103053717661)) (lf 116061638510494949099438144)) (node (node (lf 11543879812) (lf 8265096202707324796972) (lf 11543879812) (lf 11543879812)) (node (lf 2023615) (lf 1062924286098456584) (lf 2023615) (lf 2023615)) (node (lf 1892455) (lf 8707745992987516633114) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 990895282853224602) (lf 1117018059967430756) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 8560136003903971360780) (lf 4228243487) (lf 4228243487)) (node (lf 13503521126143666995246) (lf 990882085357715492) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424633)) (node (node (lf 3154452519) (lf 1466478) (lf 3154452519) (lf 3154452519)) (node (lf 1486246157188874250) (lf 1153011673150554126) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 8523849851) (lf 138550948364346))) (node (node (node (lf 4630618117) (lf 7084324429206577840156) (lf 4630618117) (lf 4630618117)) (node (lf 61027123585039) (lf 6493947543058389352456) (lf 61027123585039) (lf 61027123585039)) (node (lf 1843297) (lf 12617236540) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 14429642899) (lf 1144024269400817728) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 738667307118739468) (lf 12416524441) (lf 12416524441)) (node (lf 66527500754985) (lf 738678307201253408) (lf 66527500754985) (lf 66527500754985)) (lf 3342667)) (node (node (lf 104464343359642) (lf 135799082041356) (lf 104464343359642) (lf 104464343359642)) (node (lf 70922862567473) (lf 1152998479011495948) (lf 70922862567473) (lf 70922862567473)) (node (lf 2023669) (lf 8707854091473201627184) (lf 2023669) (lf 2023669)) (lf 1638467)) (node (node (lf 57727112224777) (lf 1153011673151234084) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960574963908) (lf 1044942872669356046) (lf 120960574963908) (lf 120960574963908)) (lf 141304224768237) (lf 125358553464916))) (node (node (node (lf 4765048839) (lf 8264898036627138740254) (lf 4765048839) (lf 4765048839)) (node (lf 864788446912544936) (lf 9445453616455050592264) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7181492323) (lf 901190) (lf 7181492323) (lf 7181492323)) (lf 3162395)) (node (node (lf 50029859676187) (lf 1144031966519083094) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738222026781) (lf 120955675049996) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117020816129196200) (lf 882793495277371424) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293535)) (node (node (lf 123708011454621) (lf 140749501890574) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 17180917774) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8389599349) (lf 1153029265336877124) (lf 8389599349) (lf 8389599349)) (lf 13423050780)) (node (node (lf 128104984289417) (lf 1044956067815817308) (lf 128104984289417) (lf 128104984289417)) (node (lf 8120967255) (lf 1062977062656868366) (lf 8120967255) (lf 8120967255)) (lf 9445872513899808129212) (lf 136354743648356))) (node (node (node (lf 756688309476966532) (lf 9150548923247225389096) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 134702859460773) (lf 7231970428395444469768) (lf 134702859460773) (lf 134702859460773)) (node (lf 125909316706469) (lf 17180917870) (lf 125909316706469) (lf 125909316706469)) (lf 3309873)) (node (node (lf 33537319477261) (lf 1026937270790029396) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187765) (lf 738667309400621068) (lf 106115557187765) (lf 106115557187765)) (node (lf 13429788193594314358828) (lf 8707655926492527198244) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3260781)) (node (node (lf 88255274414891845003001860) (lf 13153894451) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358554284229) (lf 87965628104718) (lf 125358554284229) (lf 125358554284229)) (node (lf 974935) (lf 127550328913990) (lf 974935) (lf 974935)) (lf 126455112319016)) (node (node (lf 26941055082509) (lf 630578719320277000) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810525) (lf 90170691190816) (lf 1810525) (lf 1810525)) (lf 70927023808625) (lf 9371702677753190219800)))) (node (node (node (node (lf 1106053) (lf 9150548914451132366872) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 90169080578056) (lf 97318390243469) (lf 97318390243469)) (node (lf 138553297895580) (lf 103365904662576) (lf 138553297895580) (lf 138553297895580)) (lf 141304224751809)) (node (node (lf 1215997189164187654) (lf 9298167914032467279916) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8120639541) (lf 8707854069482969071624) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563847118798886) (lf 1062934181703106586) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661)) (node (node (lf 18144022454287) (lf 1144050653250650224) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575599) (lf 8560172032700990390284) (lf 12953575599) (lf 12953575599)) (node (lf 70926084202605) (lf 1044925280886259748) (lf 70926084202605) (lf 70926084202605)) (lf 3375485)) (node (node (lf 11745419427) (lf 135800021565466) (lf 11745419427) (lf 11745419427)) (node (lf 102157552558725185994768402) (lf 96763331870734) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971) (lf 138551351017536))) (node (node (node (lf 13221568645) (lf 6862999529118679597084) (lf 13221568645) (lf 13221568645)) (node (lf 104465417232550) (lf 693629115714191368) (lf 104465417232550) (lf 104465417232550)) (node (lf 8657838175) (lf 140750105870396) (lf 8657838175) (lf 8657838175)) (lf 3178765)) (node (node (lf 1253401) (lf 9298167925027583557696) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 990868890009583628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642281) (lf 792721501656055840) (lf 66528037642281) (lf 66528037642281)) (lf 3277145)) (node (node (lf 18144022470681) (lf 1062947927746248716) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421857) (lf 10334978062) (lf 106115691421857) (lf 106115691421857)) (node (lf 2007219) (lf 882808885755805756) (lf 2007219) (lf 2007219)) (lf 1135043453861691459)) (node (node (lf 92919941079177) (lf 107758448312371) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376054867) (lf 6308806670) (lf 6376054867) (lf 6376054867)) (lf 139105067049149) (lf 139652204838996))) (node (node (node (lf 1122313) (lf 8265105202209998159902) (lf 1122313) (lf 1122313)) (node (lf 105564995961000) (lf 738665110377365512) (lf 105564995961000) (lf 105564995961000)) (node (lf 1876069) (lf 129757136912476) (lf 1876069) (lf 1876069)) (lf 3211553)) (node (node (lf 837756402579759250) (lf 136352864600176) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 9396142092) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255299691) (lf 1044923081460072480) (lf 8255299691) (lf 8255299691)) (lf 3457381)) (node (node (lf 1008911880453079196) (lf 12013748250) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602263833815416992) (lf 882790193923571726) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712114405) (lf 990899677543759940) (lf 16712114405) (lf 16712114405)) (lf 136349911810076)) (node (node (lf 8560118005452542083208) (lf 127555362209896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6510256153) (lf 87971265249306) (lf 6510256153) (lf 6510256153)) (lf 70927023726687) (lf 16912449648))) (node (node (node (lf 900812294652502148) (lf 1026913081534218280) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1098979476296319140) (lf 8560136001704948105224) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134705812644005) (lf 7231862351899992031258) (lf 134705812644005) (lf 134705812644005)) (lf 3424567)) (node (node (lf 88521223397517) (lf 9150593984532266614870) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100906021045) (lf 8707601870102859120652) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913375404) (lf 8707709969688055742500) (lf 16913375404) (lf 16913375404)) (lf 3211631)) (node (node (lf 125906229436579) (lf 2023494) (lf 125906229436579) (lf 125906229436579)) (node (lf 125358554259588) (lf 1062937480237678606) (lf 125358554259588) (lf 125358554259588)) (node (lf 2023639) (lf 1062970465587019868) (lf 2023639) (lf 2023639)) (lf 117659287601196)) (node (node (lf 59926672416781) (lf 9445363544462503018504) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332555767837) (lf 10737991712) (lf 53332555767837) (lf 53332555767837)) (lf 70927023743041) (lf 864774698855563288))))) (node (node (node (node (node (lf 90117) (lf 1035937875659374616) (lf 90117) (lf 90117)) (node (lf 11879686309) (lf 846751500762988552) (lf 11879686309) (lf 11879686309)) (node (lf 105181121531399715726983196) (lf 10738319392) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 70926889525345)) (node (node (lf 1206980094170578948) (lf 6862999537914772619308) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515687) (lf 882780300064096264) (lf 1515687) (lf 1515687)) (node (lf 134705543946405) (lf 8560081968405024210970) (lf 134705543946405) (lf 134705543946405)) (lf 3522875)) (node (node (lf 121508719730843) (lf 9150621011627589025888) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 792710506539778060) (lf 139101174472885) (lf 139101174472885)) (node (lf 69826572574823) (lf 990882084149575716) (lf 69826572574823) (lf 69826572574823)) (lf 3482023)) (node (node (lf 125906229436549) (lf 15570722920) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012101) (lf 882795691481792526) (lf 15638012101) (lf 15638012101)) (node (lf 113643749955258445950943288) (lf 127550731649118) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 138550008840236))) (node (node (node (lf 1335443) (lf 9298275989428408090648) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 120955406614536) (lf 103915460010125) (lf 103915460010125)) (node (lf 69825364451359) (lf 127555160834096) (lf 69825364451359) (lf 69825364451359)) (lf 1157563659344150720)) (node (node (lf 945853788618670227) (lf 1008916279371497518) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526453) (lf 1152996279988240392) (lf 12953526453) (lf 12953526453)) (node (lf 135255434215590) (lf 1153006175592890394) (lf 135255434215590) (lf 135255434215590)) (lf 3293511)) (node (node (lf 52228882915343) (lf 9127780360) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 1044912086343794700) (lf 17114325179) (lf 17114325179)) (node (lf 70926084186217) (lf 882802290296651824) (lf 70926084186217) (lf 70926084186217)) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 792723702357032996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 990895278289027086) (lf 1744981) (lf 1744981)) (lf 70926889492573) (lf 15302459492))) (node (node (node (lf 1105927) (lf 9298023790048298139676) (lf 1105927) (lf 1105927)) (node (lf 62125695672361) (lf 6493974564656153624584) (lf 62125695672361) (lf 62125695672361)) (node (lf 8657838113) (lf 129755526299716) (lf 8657838113) (lf 8657838113)) (lf 3326221)) (node (node (lf 828750302635278472) (lf 1035944475950366804) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845873339) (lf 84671790792716) (lf 16845873339) (lf 16845873339)) (node (lf 128108608659657) (lf 8560136014899087638560) (lf 128108608659657) (lf 128108608659657)) (lf 3277149)) (node (node (lf 10625756967207516225564) (lf 2023438) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557105825) (lf 13153894414) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056403) (lf 1044938474622861372) (lf 2056403) (lf 2056403)) (lf 94568200896536)) (node (node (lf 97318121808009) (lf 120952453644339) (lf 97318121808009) (lf 97318121808009)) (node (lf 16510542034) (lf 120952588042254) (lf 16510542034) (lf 16510542034)) (lf 139104664527069) (lf 139652339056726))) (node (node (node (lf 1188972293469052934) (lf 7822257249148155150376) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 417811) (lf 9445471630853560107016) (lf 417811) (lf 417811)) (node (lf 64328745918533) (lf 901214) (lf 64328745918533) (lf 64328745918533)) (lf 3326245)) (node (node (lf 1286173) (lf 8412679184486756958292) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 8707556834106585333772) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129722662957) (lf 1044923081460269088) (lf 62129722662957) (lf 62129722662957)) (lf 3178857)) (node (node (lf 1351843) (lf 11006271524) (lf 1351843) (lf 1351843)) (node (lf 1459221260487139394) (lf 1062934181702746126) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16980549813) (lf 8707908145663846449220) (lf 16980549813) (lf 16980549813)) (lf 123155906297886)) (node (node (lf 102266259734690) (lf 1153057309863182440) (lf 102266259734690) (lf 102266259734690)) (node (lf 1549304248285167640) (lf 10335338522) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 140754603131070) (lf 6346382606463792283672)))) (node (node (node (node (lf 155655) (lf 8265096191712208519192) (lf 155655) (lf 155655)) (node (lf 12684992677) (lf 74773099036680) (lf 12684992677) (lf 12684992677)) (node (lf 139103322218709) (lf 11006427172) (lf 139103322218709) (lf 139103322218709)) (lf 70926620958785)) (node (node (lf 95118293049477) (lf 864785693971841068) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466519) (lf 990866690986786824) (lf 1466519) (lf 1466519)) (node (lf 9003056068993060733092) (lf 8117450182627737239578) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3350935)) (node (node (lf 121508719730829) (lf 9298276029010826690656) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 7231970430594467725324) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69826438324271) (lf 1153011673150832676) (lf 69826438324271) (lf 69826438324271)) (lf 3539315)) (node (node (lf 8412526037914533249156) (lf 15839158380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839309448) (lf 1044925280483049486) (lf 127556839309448) (lf 127556839309448)) (lf 1153058410315284664) (lf 116560715481146))) (node (node (node (lf 2483101701) (lf 9150341751067296202780) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9127706632) (lf 1433647) (lf 1433647)) (node (lf 12913288357932669026334) (lf 107764756545596) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3318163)) (node (node (lf 10268893319) (lf 9150539925943575281722) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 9445795890026731372552) (lf 12953526441) (lf 12953526441)) (node (lf 57731273498665) (lf 738678306127511584) (lf 57731273498665) (lf 57731273498665)) (lf 3244363)) (node (node (lf 105014166282395) (lf 1112479277041090568) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 8707854071681992327180) (lf 1581121) (lf 1581121)) (node (lf 811091) (lf 96763332050992) (lf 811091) (lf 811091)) (lf 3211649)) (node (node (lf 26940786647049) (lf 90166262128676) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330785989) (lf 103361475477518) (lf 121510330785989) (lf 121510330785989)) (lf 68727329235005) (lf 16913072252))) (node (node (node (lf 2617368583) (lf 1116978477548830748) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333661736) (lf 8117288043145546956808) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 17248821409) (lf 770118) (lf 17248821409) (lf 17248821409)) (lf 3260687)) (node (node (lf 828750302635278472) (lf 1035945575461994582) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 103363488743436) (lf 1548349) (lf 1548349)) (node (lf 1117020816129425608) (lf 882793494203629600) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211615)) (node (node (lf 123705863954585) (lf 120958292295694) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695665) (lf 15570108430) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728691) (lf 990899676335620164) (lf 1728691) (lf 1728691)) (lf 125354526933016)) (node (node (lf 128104447385737) (lf 127551335628870) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510272597) (lf 127550328913934) (lf 6510272597) (lf 6510272597)) (lf 9445872513900345131228) (lf 138553498501216))) (node (node (node (lf 92919001325701) (lf 8265096200508301541416) (lf 92919001325701) (lf 92919001325701)) (node (lf 1466515) (lf 792708307516522504) (lf 1466515) (lf 1466515)) (node (lf 128108474425541) (lf 140753058660456) (lf 128108474425541) (lf 128108474425541)) (lf 3178801)) (node (node (lf 33537051025421) (lf 8412724220483030745172) (lf 33537051025421) (lf 33537051025421)) (node (lf 95507501207548606221221916) (lf 8560009903114404757516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13429734148749317144620) (lf 792723699068698660) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178861)) (node (node (lf 29140078370853) (lf 11812134960) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 792721498568917006) (lf 125908377215173) (lf 125908377215173)) (node (lf 991351) (lf 1062970465587003462) (lf 991351) (lf 991351)) (lf 139648580960286)) (node (node (lf 12483674274) (lf 6493884492663606050824) (lf 12483674274) (lf 12483674274)) (node (lf 6241869851) (lf 129752707727386) (lf 6241869851) (lf 6241869851)) (lf 70927023841393) (lf 9371648634557661675544)))) (node (node (node (node (lf 548883) (lf 9298113859841822457880) (lf 548883) (lf 548883)) (node (lf 15906349229) (lf 1152996279987585032) (lf 15906349229) (lf 15906349229)) (node (lf 138553499295956) (lf 129753378816036) (lf 138553499295956) (lf 138553499295956)) (lf 141304359002361)) (node (node (lf 11544002701) (lf 9298113870836938735660) (lf 11544002701) (lf 11544002701)) (node (lf 1368215) (lf 1152996279988043784) (lf 1368215) (lf 1368215)) (node (lf 61029942616135) (lf 990876586591436826) (lf 61029942616135) (lf 61029942616135)) (lf 3227973)) (node (node (lf 990895282651873420) (lf 1117019159479058534) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 882782497476739084) (lf 8523341871) (lf 8523341871)) (node (lf 13503584177088541573166) (lf 9445723847825856102436) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3449251)) (node (node (lf 6912548903) (lf 974958) (lf 6912548903) (lf 6912548903)) (node (lf 1843401) (lf 882802288551657486) (lf 1843401) (lf 1843401)) (lf 8389615675) (lf 123158187999296))) (node (node (node (lf 4630814725) (lf 7822194192156302082076) (lf 4630814725) (lf 4630814725)) (node (lf 11142112670088899641358) (lf 7231817306008113594376) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6510338141) (lf 127555966140476) (lf 6510338141) (lf 6510338141)) (lf 3227913)) (node (node (lf 10671546503) (lf 9371909865326282195008) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 792710503452491788) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642341) (lf 7231916398394055458848) (lf 66528037642341) (lf 66528037642341)) (lf 3162451)) (node (node (lf 104464343359638) (lf 1044912086343639052) (lf 104464343359638) (lf 104464343359638)) (node (lf 70922862567457) (lf 8707908114877520871436) (lf 70922862567457) (lf 70922862567457)) (node (lf 2056437) (lf 1044931877553291312) (lf 2056437) (lf 2056437)) (lf 123152819290179)) (node (node (lf 57727649128457) (lf 1044931877552939056) (lf 57727649128457) (lf 57727649128457)) (node (lf 134155184283858) (lf 1062957271447273486) (lf 134155184283858) (lf 134155184283858)) (lf 141304224768221) (lf 126458065109076))) (node (node (node (lf 10134560903) (lf 7084324430306089467934) (lf 10134560903) (lf 10134560903)) (node (lf 864788446912544936) (lf 6493992579054663139336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15504023779) (lf 17180917830) (lf 15504023779) (lf 15504023779)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 1117015866312949856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311931) (lf 9396011020) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117020815994978472) (lf 9445615759235775758368) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3318163)) (node (node (lf 123708011454617) (lf 140746079264782) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545776) (lf 738675003700232206) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121131109) (lf 990899676470018116) (lf 8121131109) (lf 8121131109)) (lf 116558702215196)) (node (node (lf 128105521160329) (lf 1112516666074136668) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510272537) (lf 1153049056546455566) (lf 6510272537) (lf 6510272537)) (lf 9335178535360133824700) (lf 15435956326))) (node (node (node (lf 900803497552822404) (lf 1008898683024703528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846777897163571364) (lf 846751501434454024) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 130307766132933) (lf 6051252716781923729434) (lf 130307766132933) (lf 130307766132933)) (lf 3326257)) (node (node (lf 51129505521677) (lf 1035944470044786772) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187741) (lf 8117306059743079727116) (lf 106115557187741) (lf 106115557187741)) (node (lf 139104127590573) (lf 7231970443788607258660) (lf 139104127590573) (lf 139104127590573)) (lf 3309933)) (node (node (lf 88255274414894044026257412) (lf 13154803780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 116561655931012) (lf 990879885126008846) (lf 116561655931012) (lf 116561655931012)) (node (lf 2040055) (lf 129749620604998) (lf 2040055) (lf 2040055)) (lf 11275206696)) (node (node (lf 59926672416805) (lf 630578720930889736) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725987057755) (lf 96767761055776) (lf 68725987057755) (lf 68725987057755)) (lf 70927023808609) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204357) (lf 9298122867041077215256) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 96766150443016) (lf 130304007577765) (lf 130304007577765)) (node (lf 1135030266232471708) (lf 107763951239216) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224555201)) (node (node (lf 1215997190170861578) (lf 9371954890327439704108) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 4362543145) (lf 990866692194926600) (lf 4362543145) (lf 4362543145)) (node (lf 108203214755541699262988326) (lf 8560280126788628873242) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162439)) (node (node (lf 52229017165851) (lf 1144052852273938544) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575583) (lf 8707745985290935238668) (lf 12953575583) (lf 12953575583)) (node (lf 62129856946225) (lf 1062939679395774500) (lf 62129856946225) (lf 62129856946225)) (lf 3391869)) (node (node (lf 15503515811) (lf 882793492458659872) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 1044931877552914446) (lf 14430150867) (lf 14430150867)) (lf 17114816699) (lf 139650862661696))) (node (node (node (lf 11074117765) (lf 7084360458003596869660) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 8559982879317617229832) (lf 1450033) (lf 1450033)) (node (lf 6510338081) (lf 13153910852) (lf 6510338081) (lf 6510338081)) (lf 3195149)) (node (node (lf 2214797321) (lf 9371954901322555981888) (lf 2214797321) (lf 2214797321)) (node (lf 11585104751532957909018) (lf 76972122292236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282196226605860044900) (lf 8560081971703559094304) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490139)) (node (node (lf 35736342749213) (lf 1112518859728715788) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 10737680398) (lf 106115691323553) (lf 106115691323553)) (node (lf 2023651) (lf 8117450201319434911804) (lf 2023651) (lf 2023651)) (lf 1144050653250650179)) (node (node (lf 97318121824393) (lf 107760126246980) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839151175) (lf 127550328717326) (lf 5839151175) (lf 5839151175)) (lf 141304224719069) (lf 123159664394326))) (node (node (node (lf 9740061028098481635332) (lf 9371909846634584522782) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105564995944616) (lf 8117306057544056471560) (lf 105564995944616) (lf 105564995944616)) (node (lf 59930162520133) (lf 14764851292) (lf 59930162520133) (lf 59930162520133)) (lf 3277089)) (node (node (lf 86871888846994) (lf 138551887888496) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064438813) (lf 140746884644876) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941613) (lf 1062937480237989920) (lf 1941613) (lf 1941613)) (lf 3359079)) (node (node (lf 1008911880453079192) (lf 10335739930) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 84667093172238) (lf 565315) (lf 565315)) (node (lf 16712114389) (lf 9445723865418042146884) (lf 16712114389) (lf 16712114389)) (lf 138548935098396)) (node (node (lf 8560118009301034123400) (lf 135805256188008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8120868889) (lf 90170288537626) (lf 8120868889) (lf 8120868889)) (lf 115457138711704186634616894) (lf 17046683760))) (node (node (node (lf 106507) (lf 9150611973642008690728) (lf 106507) (lf 106507)) (node (lf 1098981675319574692) (lf 8707709954294892953608) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 128108474179749) (lf 738675005982015514) (lf 128108474179749) (lf 128108474179749)) (lf 3473719)) (node (node (lf 103914654638235) (lf 9371954913417183887446) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399599773) (lf 9445471633052583362572) (lf 103916399599773) (lf 103916399599773)) (node (lf 138554371768492) (lf 882795691616272420) (lf 138554371768492) (lf 138554371768492)) (lf 3244399)) (node (node (lf 99517413531813) (lf 14764703795) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387742274) (lf 87968312459278) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2039929) (lf 1153042459476607068) (lf 2039929) (lf 2039929)) (lf 123156845821996)) (node (node (lf 33538124849165) (lf 9126920200) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725987057693) (lf 120957017227296) (lf 68725987057693) (lf 68725987057693)) (lf 70927023611969) (lf 9298023787849274884120))))) (node (node (node (node (node (lf 155653) (lf 109961364242456) (lf 155653) (lf 155653)) (node (lf 12685025453) (lf 882780298318823432) (lf 12685025453) (lf 12685025453)) (node (lf 12839492374438441861148) (lf 96768029491236) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889525313)) (node (node (lf 1206988890263601156) (lf 7084360466799689891884) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515671) (lf 8560172030501967134728) (lf 1515671) (lf 1515671)) (node (lf 9003074085041039229124) (lf 8707655920994969059354) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195197)) (node (node (lf 103914654638221) (lf 1117015860944175200) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971885) (lf 8560081960708442816524) (lf 139100905971885) (lf 139100905971885)) (node (lf 62129856897071) (lf 1044925280483328036) (lf 62129856897071) (lf 62129856897071)) (lf 3391859)) (node (node (lf 6641602578041397330052) (lf 15570231400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 90164651393038) (lf 13490495625) (lf 13490495625)) (node (lf 141303956185273) (lf 1153049056546455646) (lf 141303956185273) (lf 141303956185273)) (lf 139649520484396))) (node (node (node (lf 89070240841860) (lf 9372062965723380514840) (lf 89070240841860) (lf 89070240841860)) (node (lf 130304812884133) (lf 9127575560) (lf 130304812884133) (lf 130304812884133)) (node (lf 69825364418591) (lf 129754184122416) (lf 69825364418591) (lf 69825364418591)) (lf 3162371)) (node (node (lf 2080579607) (lf 963865985285799982) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 8707908112678497615880) (lf 12416622761) (lf 12416622761)) (node (lf 1908841) (lf 6936714450018637217824) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 52228882882575) (lf 738665109102297096) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 1062926485121712140) (lf 12819226783) (lf 12819226783)) (node (lf 62129722695729) (lf 8560172052492199690288) (lf 62129722695729) (lf 62129722695729)) (lf 3408255)) (node (node (lf 1384489) (lf 846766893926080548) (lf 1384489) (lf 1384489)) (node (lf 5704933445) (lf 103360401735694) (lf 5704933445) (lf 5704933445)) (lf 70926889492541) (lf 15436677222))) (node (node (node (lf 1006706695) (lf 954873082634993692) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446953) (lf 6936696422425988169736) (lf 62126769446953) (lf 62126769446953)) (node (lf 17248821469) (lf 13154238532) (lf 17248821469) (lf 17248821469)) (lf 3162383)) (node (node (lf 87971199107208) (lf 116561655234644) (lf 87971199107208) (lf 87971199107208)) (node (lf 12819325083) (lf 87970325725196) (lf 12819325083) (lf 12819325083)) (node (lf 128108608659625) (lf 846764698258341920) (lf 128108608659625) (lf 128108608659625)) (lf 3293533)) (node (node (lf 10625756967207516209176) (lf 135802302988302) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197728433) (lf 573454) (lf 141300197728433) (lf 141300197728433)) (node (lf 2056371) (lf 1062952873400778812) (lf 2056371) (lf 2056371)) (lf 13423018008)) (node (node (lf 128104984289445) (lf 120958292295750) (lf 128104984289445) (lf 128104984289445)) (node (lf 135254360342678) (lf 1044956066809085966) (lf 135254360342678) (lf 135254360342678)) (lf 139104664527037) (lf 126458870415456))) (node (node (node (lf 1188972293469052932) (lf 1008916278968844328) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1482931) (lf 7231916385199915925512) (lf 1482931) (lf 1482931)) (node (lf 59930162274341) (lf 17180917854) (lf 59930162274341) (lf 59930162274341)) (lf 3375401)) (node (node (lf 18143888236557) (lf 963886876006727764) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221912093) (lf 6493974566855176880140) (lf 35738221912093) (lf 35738221912093)) (node (lf 68727060930605) (lf 1062937480238186528) (lf 68727060930605) (lf 68727060930605)) (lf 3211625)) (node (node (lf 1368227) (lf 11006828580) (lf 1368227) (lf 1368227)) (node (lf 1459212463387459588) (lf 84669777526798) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443547861) (lf 9445777908613570691140) (lf 16443547861) (lf 16443547861)) (lf 10604118046)) (node (node (lf 11678351522) (lf 630578715562180616) (lf 11678351522) (lf 11678351522)) (node (lf 1549304248956272664) (lf 120956614574106) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 140204511772862) (lf 8486204919017992585240)))) (node (node (node (node (lf 286727) (lf 8412670144302153367576) (lf 286727) (lf 286727)) (node (lf 11611185293) (lf 1044909887320080392) (lf 11611185293) (lf 11611185293)) (node (lf 123709890928797) (lf 120957285662756) (lf 123709890928797) (lf 123709890928797)) (lf 116061638510497148659695712)) (node (node (lf 94568470126724) (lf 9371810775139363586092) (lf 94568470126724) (lf 94568470126724)) (node (lf 1564839) (lf 74773099495432) (lf 1564839) (lf 1564839)) (node (lf 9003074083391570215076) (lf 882790195668746266) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 846764701413228684) (lf 1035953266137808996) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808193998979228) (lf 846753700457709580) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826438291503) (lf 990882084283973668) (lf 69826438291503) (lf 69826438291503)) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 16577822828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876611) (lf 1062939679260966926) (lf 876611) (lf 876611)) (lf 1121531563521933496) (lf 123157785346106))) (node (node (node (lf 4630585349) (lf 6641602571436743295004) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 140746616209416) (lf 61026184060943) (lf 61026184060943)) (node (lf 12913288357932668993566) (lf 12617039932) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3326211)) (node (node (lf 14429659287) (lf 954873085050912832) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 9395355660) (lf 12953526425) (lf 12953526425)) (node (lf 66528037642343) (lf 8560027928508030550048) (lf 66528037642343) (lf 66528037642343)) (lf 3260747)) (node (node (lf 855771900802187414) (lf 12013633548) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 70922862583857) (lf 1044912086343991308) (lf 70922862583857) (lf 70922862583857)) (node (lf 811059) (lf 1044931877553094704) (lf 811059) (lf 811059)) (lf 3309953)) (node (node (lf 57727649128485) (lf 90167940202532) (lf 57727649128485) (lf 57727649128485)) (node (lf 134705007206597) (lf 107756837699598) (lf 134705007206597) (lf 134705007206597)) (lf 68726792364093) (lf 17047289982))) (node (node (node (lf 4764852231) (lf 6346436652957855711262) (lf 4764852231) (lf 4764852231)) (node (lf 106114751783081) (lf 720650713478463496) (lf 106114751783081) (lf 106114751783081)) (node (lf 140752589652128) (lf 15570108486) (lf 140752589652128) (lf 140752589652128)) (lf 3293455)) (node (node (lf 101165808427144) (lf 117661166862422) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026805) (lf 107761535320076) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117020816129425576) (lf 8560172043696106668064) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244383)) (node (node (lf 106113677893785) (lf 135804450734094) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 15838576654) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224480056518695862450) (lf 107758448328772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126454038577176)) (node (node (lf 101716705222793) (lf 120958292312156) (lf 101716705222793) (lf 101716705222793)) (node (lf 8120885333) (lf 7382745102) (lf 8120885333) (lf 8120885333)) (lf 9445872513900345131196) (lf 139653010145376))) (node (node (node (lf 110511187370117) (lf 9150539916047970631720) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 8560081958509419560968) (lf 1482805) (lf 1482805)) (node (lf 130307497681093) (lf 15838593132) (lf 130307497681093) (lf 130307497681093)) (lf 3211569)) (node (node (lf 51129237069837) (lf 1008922872280514644) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899919687724) (lf 6493992581253686394892) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13429788193594314407980) (lf 8117360116132747804708) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195245)) (node (node (lf 55528357437477) (lf 12616958003) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 846764694902669326) (lf 125907571875973) (lf 125907571875973)) (node (lf 1040503) (lf 120953661784134) (lf 1040503) (lf 1040503)) (lf 94569274638376)) (node (node (lf 1417261) (lf 6936606350433440595976) (lf 1417261) (lf 1417261)) (node (lf 6376087579) (lf 10335666202) (lf 6376087579) (lf 6376087579)) (lf 70927023841377) (lf 8486258962213521129496)))) (node (node (node (node (lf 548899) (lf 9371900836136794882072) (lf 548899) (lf 548899)) (node (lf 15906218125) (lf 84671522357256) (lf 15906218125) (lf 15906218125)) (node (lf 123160135106716) (lf 11006754852) (lf 123160135106716) (lf 123160135106716)) (lf 141304359002305)) (node (node (lf 94568470126724) (lf 1008900882047959084) (lf 94568470126724) (lf 94568470126724)) (node (lf 2023575) (lf 990866691121184776) (lf 2023575) (lf 2023575)) (node (lf 61029942616103) (lf 84668704145434) (lf 61029942616103) (lf 61029942616103)) (lf 3260741)) (node (node (lf 990895282853224588) (lf 1144040757645934694) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341855) (lf 8117450174931155845132) (lf 8523341855) (lf 8523341855)) (node (lf 13503584177088541540398) (lf 1062939679261442084) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3187075)) (node (node (lf 11745435815) (lf 17180917811) (lf 11745435815) (lf 11745435815)) (node (lf 1835208) (lf 96761721257998) (lf 1835208) (lf 1835208)) (lf 8523833435) (lf 12885819456))) (node (node (node (lf 9463472261) (lf 8264916049926136627228) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 693629114103578632) (lf 11879702695) (lf 11879702695)) (node (lf 70925010329693) (lf 129754989428796) (lf 70925010329693) (lf 70925010329693)) (lf 3293449)) (node (node (lf 14429708439) (lf 1008911877164236864) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 882782497342078988) (lf 16711622809) (lf 16711622809)) (node (lf 62129454227497) (lf 792721500045443104) (lf 62129454227497) (lf 62129454227497)) (lf 3424599)) (node (node (lf 104464276209814) (lf 1044933529236733964) (lf 104464276209814) (lf 104464276209814)) (node (lf 70922862469153) (lf 9445777877827245113356) (lf 70922862469153) (lf 70922862469153)) (node (lf 2007267) (lf 1062946276331208752) (lf 2007267) (lf 2007267)) (lf 136347495825475)) (node (node (lf 89464347826477860678582308) (lf 1044931878560006192) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 134154714497220) (lf 1153029265336860686) (lf 134154714497220) (lf 134154714497220)) (lf 139105067180253) (lf 14227996756))) (node (node (node (lf 11208302727) (lf 774706004842872862) (lf 11208302727) (lf 11208302727)) (node (lf 97318457409704) (lf 6936714436824497684488) (lf 97318457409704) (lf 97318457409704)) (node (lf 15369789603) (lf 14764720220) (lf 15369789603) (lf 15369789603)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 126457259884646) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064504365) (lf 127552744914956) (lf 33539064504365) (lf 33539064504365)) (node (lf 7449976939) (lf 990879885126320160) (lf 7449976939) (lf 7449976939)) (lf 3342687)) (node (node (lf 864779649745649816) (lf 140754065293326) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933595545760) (lf 792718200033984526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389566549) (lf 8560280149878373056580) (lf 8389566549) (lf 8389566549)) (lf 117658213859356)) (node (node (lf 6789194545579406164104) (lf 140749501890654) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8120885273) (lf 129749754937358) (lf 8120885273) (lf 8120885273)) (lf 9445872510601273245884) (lf 136354877866086))) (node (node (node (lf 900812293645844612) (lf 9150593959243499175976) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759972) (lf 8117414143935113560072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130307766132901) (lf 6493992588950267789338) (lf 130307766132901) (lf 130307766132901)) (lf 3359031)) (node (node (lf 51131384602653) (lf 9298276022413756923988) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472891) (lf 738667311011233804) (lf 139101174472891) (lf 139101174472891)) (node (lf 16913375460) (lf 846766894597242916) (lf 16913375460) (lf 16913375460)) (lf 3342701)) (node (node (lf 99517145063587) (lf 13154312260) (lf 99517145063587) (lf 99517145063587)) (node (lf 125357748953220) (lf 87967238717454) (lf 125357748953220) (lf 125357748953220)) (node (lf 2089207) (lf 1062977062656868422) (lf 2089207) (lf 2089207)) (lf 136350717116456)) (node (node (lf 33538393350157) (lf 8559919828922833928200) (lf 33538393350157) (lf 33538393350157)) (node (lf 68725718605853) (lf 103364830920736) (lf 68725718605853) (lf 68725718605853)) (lf 70927023808577) (lf 774702706307989528)))) (node (node (node (node (lf 1335429) (lf 9371909843336049639448) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 103363220307976) (lf 103915728511117) (lf 103915728511117)) (node (lf 69825498701911) (lf 11811733552) (lf 69825498701911) (lf 69825498701911)) (lf 141303956119745)) (node (node (lf 9961448981879698046982) (lf 1116987273641852972) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3825541145) (lf 9445723832432693313544) (lf 3825541145) (lf 3825541145)) (node (lf 135255501365474) (lf 990876587799576602) (lf 135255501365474) (lf 135255501365474)) (lf 3211591)) (node (node (lf 18144022421519) (lf 9372081032898448162936) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114341567) (lf 9445615748240659480588) (lf 17114341567) (lf 17114341567)) (node (lf 70926084202601) (lf 1153011673151160356) (lf 70926084202601) (lf 70926084202601)) (lf 3416479)) (node (node (lf 11745419399) (lf 882793495881351200) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 1062946276330831886) (lf 14295916691) (lf 14295916691)) (lf 139654890217658) (lf 14228717652))) (node (node (node (lf 13221601413) (lf 9297969746852769595420) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 8707556831907562078216) (lf 26941189365801) (lf 26941189365801)) (node (lf 70925010329633) (lf 120959433146436) (lf 70925010329633) (lf 70925010329633)) (lf 3244301)) (node (node (lf 3825475609) (lf 1116998268758130752) (lf 3825475609) (lf 3825475609)) (node (lf 12819341499) (lf 1044912086343335948) (lf 12819341499) (lf 12819341499)) (node (lf 13282160193960349040680) (lf 8707655924293503942688) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178845)) (node (node (lf 53328528793629) (lf 417806) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744817) (lf 11006148622) (lf 141300197744817) (lf 141300197744817)) (node (lf 2023635) (lf 8560172059089269456956) (lf 2023635) (lf 2023635)) (lf 85772107743256)) (node (node (lf 128104984289447) (lf 1044942872669356083) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376054855) (lf 129749620408334) (lf 6376054855) (lf 6376054855)) (lf 141304224653533) (lf 126458199326806))) (node (node (node (lf 1188963496369373188) (lf 8412724190796216795166) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 434227) (lf 738665111987978248) (lf 434227) (lf 434227)) (node (lf 59930430971973) (lf 140752253354076) (lf 59930430971973) (lf 59930430971973)) (lf 3195173)) (node (node (lf 102265185861787) (lf 139651399532656) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570860061) (lf 7231817308207136849932) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930565189677) (lf 1153009474127577120) (lf 59930565189677) (lf 59930565189677)) (lf 3408231)) (node (node (lf 1008911880453062808) (lf 10737836064) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 581699) (lf 990876586591076366) (lf 581699) (lf 581699)) (node (lf 16712114357) (lf 1044942872669569092) (lf 16712114357) (lf 16712114357)) (lf 139648446742556)) (node (node (lf 8560118009301034107016) (lf 1153049056546455603) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8120967193) (lf 96767358402586) (lf 8120967193) (lf 8120967193)) (lf 140754603163894) (lf 138555109113976))) (node (node (node (lf 122891) (lf 1035920280788975656) (lf 122891) (lf 122891)) (node (lf 93696104730989123072213014) (lf 846751504118808584) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134706081079493) (lf 738675007592628250) (lf 134706081079493) (lf 134706081079493)) (lf 3522871)) (node (node (lf 121506840682651) (lf 1144031961552912470) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021021) (lf 7231916387398939181068) (lf 139100906021021) (lf 139100906021021)) (node (lf 138554371768492) (lf 8117450188125295378468) (lf 138554371768492) (lf 138554371768492)) (lf 3285391)) (node (node (lf 125905692598437) (lf 14765416540) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468220762288046086) (lf 1153009474127265806) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 8121131113) (lf 8707908158857985982556) (lf 8121131113) (lf 8121131113)) (lf 125355869110316)) (node (node (lf 59927477723173) (lf 693629111150690312) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725718556701) (lf 10738188320) (lf 68725718556701) (lf 68725718556701)) (lf 70926889590897) (lf 963880281621315608))))) (node (node (node (node (node (lf 548869) (lf 1117002668952191000) (lf 548869) (lf 548869)) (node (lf 11879686285) (lf 74771488423944) (lf 11879686285) (lf 11879686285)) (node (lf 12839492372788973043740) (lf 103365099356196) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926621089889)) (node (node (lf 1206988891270258698) (lf 7084387488397454164012) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564851) (lf 8707745983091911983112) (lf 1564851) (lf 1564851)) (node (lf 9003074085041039229092) (lf 846761399723458586) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277117)) (node (node (lf 121506840682637) (lf 1135030259722092640) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 8707655913298387664908) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69826438324327) (lf 1062939679261245476) (lf 69826438324327) (lf 69826438324327)) (lf 3473779)) (node (node (lf 8412526040113757855906) (lf 16577790056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595131529) (lf 990882084149297166) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153058410315284712) (lf 140746079191134) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 11677859886))) (node (node (node (lf 1089541) (lf 8486258964412544385052) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 127552476479496) (lf 130303739076749) (lf 130303739076749)) (node (lf 12913288357932669026390) (lf 11812061232) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3227907)) (node (node (lf 10268893331) (lf 1008901981559586862) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 1044909887723470856) (lf 12416622745) (lf 12416622745)) (node (lf 62129454243941) (lf 7231862355198526914592) (lf 62129454243941) (lf 62129454243941)) (lf 3162443)) (node (node (lf 52231030431759) (lf 806234502379896840) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325167) (lf 1152998479011299340) (lf 17114325167) (lf 17114325167)) (node (lf 70926084186161) (lf 8707746005082144538672) (lf 70926084186161) (lf 70926084186161)) (lf 3441023)) (node (node (lf 26940786663461) (lf 846766897885577252) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241820741) (lf 1044938474622779406) (lf 6241820741) (lf 6241820741)) (lf 70926889361469) (lf 1638512))) (node (node (node (lf 4764803079) (lf 1035913683719208988) (lf 4764803079) (lf 4764803079)) (node (lf 11216124826914795126824) (lf 7231844327605877866504) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101304993) (lf 140750642741316) (lf 15101304993) (lf 15101304993)) (lf 3211535)) (node (node (lf 101165808427158) (lf 1144030867007455316) (lf 101165808427158) (lf 101165808427158)) (node (lf 16845856923) (lf 90169349013516) (lf 16845856923) (lf 16845856923)) (node (lf 136904835899561) (lf 882793492593016864) (lf 136904835899561) (lf 136904835899561)) (lf 3342685)) (node (node (lf 123705863954589) (lf 12013060110) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197728417) (lf 14764703758) (lf 141300197728417) (lf 141300197728417)) (node (lf 1859795) (lf 8560280145480326545468) (lf 1859795) (lf 1859795)) (lf 116558433779736)) (node (node (lf 101716168319113) (lf 120954265763910) (lf 101716168319113) (lf 101716168319113)) (node (lf 135254360342678) (lf 120953661784078) (lf 135254360342678) (lf 135254360342678)) (lf 139104664395965) (lf 15033303136))) (node (node (node (lf 92919001325703) (lf 109962437984296) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532083) (lf 792708305905909768) (lf 1532083) (lf 1532083)) (node (lf 107598678076773038304280612) (lf 129757942218856) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457321)) (node (node (lf 33537319477275) (lf 9150548947436481200212) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311901) (lf 6936696424625011425292) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792429613) (lf 8707908125872637149216) (lf 68726792429613) (lf 68726792429613)) (lf 3309929)) (node (node (lf 1859747) (lf 11811577904) (lf 1859747) (lf 1859747)) (node (lf 1459221259480481796) (lf 1153006175592333326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443547829) (lf 120952588042310) (lf 16443547829) (lf 16443547829)) (lf 136350046027806)) (node (node (lf 12483674284) (lf 76974940848136) (lf 12483674284) (lf 12483674284)) (node (lf 6376104027) (lf 10335535130) (lf 6376104027) (lf 6376104027)) (lf 2105473) (lf 702645112269930520)))) (node (node (node (node (lf 548871) (lf 954846691403137048) (lf 548871) (lf 548871)) (node (lf 15906218149) (lf 1062924286097997832) (lf 15906218149) (lf 15906218149)) (node (lf 139103322218653) (lf 11006623780) (lf 139103322218653) (lf 139103322218653)) (lf 116061638510497148122693696)) (node (node (lf 10470137988) (lf 109962706419756) (lf 10470137988) (lf 10470137988)) (node (lf 1564823) (lf 1044909887320539144) (lf 1564823) (lf 1564823)) (node (lf 9003074085041038983332) (lf 8560172040397571784730) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178821)) (node (node (lf 990879889489084556) (lf 9150621013826612281444) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341791) (lf 8117414146134136815628) (lf 4228341791) (lf 4228341791)) (node (lf 13503584177088541573222) (lf 8707854084876131860516) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3408249)) (node (node (lf 8412526040113757855876) (lf 901171) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 90167335747598) (lf 876635) (lf 876635)) (lf 1153058410315186360) (lf 136351925076026))) (node (node (node (lf 2483134469) (lf 6862963500321660567580) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 6051225685288554807304) (lf 61026049777679) (lf 61026049777679)) (node (lf 12913288357382577635358) (lf 120958896275516) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3178761)) (node (node (lf 10671546515) (lf 109964048597056) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 693631310173945868) (lf 16711688377) (lf 16711688377)) (node (lf 62129454243881) (lf 8707601881097975398432) (lf 62129454243881) (lf 62129454243881)) (lf 3293515)) (node (node (lf 87971601793174) (lf 98415686696972) (lf 87971601793174) (lf 87971601793174)) (node (lf 35738221944865) (lf 1062926485121908748) (lf 35738221944865) (lf 35738221944865)) (node (lf 111830139851395718072385586) (lf 1062946276331012144) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10201096216)) (node (node (lf 31338833158153) (lf 1153011673150677028) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653364932) (lf 107758448312334) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852675792889672658288700) (lf 123159530176596))) (node (node (node (lf 4764917767) (lf 7822176178857304195102) (lf 4764917767) (lf 4764917767)) (node (lf 106114751766697) (lf 8560009900915381501960) (lf 106114751766697) (lf 106114751766697)) (node (lf 6913040483) (lf 15838576710) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 32437673631771) (lf 1117010368754810966) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026797) (lf 9395814412) (lf 35738222026797) (lf 35738222026797)) (node (lf 1049465172316979368) (lf 8707745996286051516448) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277151)) (node (node (lf 123705863938201) (lf 140746078707726) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 901134) (lf 141300197630113) (lf 141300197630113)) (node (lf 2007157) (lf 1044942872669372484) (lf 2007157) (lf 2007157)) (lf 10201464856)) (node (node (lf 128105521225897) (lf 1044956066809086003) (lf 128105521225897) (lf 128105521225897)) (node (lf 5839167513) (lf 140746079059982) (lf 5839167513) (lf 5839167513)) (lf 9445872513900345000124) (lf 15301738596))) (node (node (node (lf 110512261243017) (lf 8265105207707556298792) (lf 110512261243017) (lf 110512261243017)) (node (lf 103916265447589) (lf 8707655911099364409352) (lf 103916265447589) (lf 103916265447589)) (node (lf 130307497681061) (lf 140753327095916) (lf 130307497681061) (lf 130307497681061)) (lf 3244337)) (node (node (lf 51131384569883) (lf 9150593983432754987092) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899516968988) (lf 7231862344203410636812) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13429788191944845590572) (lf 792723700679311396) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244397)) (node (node (lf 88255274378863047984037892) (lf 12617441340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 882793492458504206) (lf 125908377182341) (lf 125908377182341)) (node (lf 974951) (lf 1153042459476590662) (lf 974951) (lf 974951)) (lf 13423149096)) (node (node (lf 33538393350181) (lf 7231754255613330292744) (lf 33538393350181) (lf 33538393350181)) (node (lf 104576584825608357357961242) (lf 140747824168986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 70927023841345) (lf 756688307798474776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265105198911463276568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511141) (lf 87970057289736) (lf 103915728511141) (lf 103915728511141)) (node (lf 138553499295900) (lf 140748495257636) (lf 138553499295900) (lf 138553499295900)) (lf 141304224751841)) (node (node (lf 1215988393071165446) (lf 9150593961442522431532) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9076653869361316282518) (lf 8560280116893024223240) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 61029808365639) (lf 1044919782925189146) (lf 61029808365639) (lf 61029808365639)) (lf 3293509)) (node (node (lf 1302559) (lf 1135043453861691504) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 882782499087351820) (lf 12953575611) (lf 12953575611)) (node (lf 62129856946281) (lf 1153011673151029284) (lf 62129856946281) (lf 62129856946281)) (lf 3219847)) (node (node (lf 15503532199) (lf 17181335680) (lf 15503532199) (lf 15503532199)) (node (lf 6107603027) (lf 990888681219162126) (lf 6107603027) (lf 6107603027)) (lf 17114833147) (lf 136352327729216))) (node (node (node (lf 11074084997) (lf 9297933718055750565916) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8117261021547782684680) (lf 12819243183) (lf 12819243183)) (node (lf 53332690051105) (lf 12617367612) (lf 53332690051105) (lf 53332690051105)) (lf 3326217)) (node (node (lf 14429642887) (lf 9150593972437638709312) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 76970511679500) (lf 1531963) (lf 1531963)) (node (lf 66527500738601) (lf 8117360113933724549152) (lf 66527500738601) (lf 66527500738601)) (lf 3227993)) (node (node (lf 1318945) (lf 1044912087350706188) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 9445795892225754628108) (lf 106115691421873) (lf 106115691421873)) (node (lf 2007251) (lf 8707908134668730171440) (lf 2007251) (lf 2007251)) (lf 138546787516483)) (node (node (lf 97318121824421) (lf 107756837699635) (lf 97318121824421) (lf 97318121824421)) (node (lf 134155184283844) (lf 120952453644302) (lf 134155184283844) (lf 134155184283844)) (lf 139105067180221) (lf 138552693194836))) (node (node (node (lf 91269532549255) (lf 9150539910550412492830) (lf 91269532549255) (lf 91269532549255)) (node (lf 105564995961004) (lf 7231862342004387381256) (lf 105564995961004) (lf 105564995961004)) (node (lf 15504007331) (lf 127558113624156) (lf 15504007331) (lf 15504007331)) (lf 3178785)) (node (node (lf 102815008792731) (lf 1117019164847833190) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 129751768203276) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449960547) (lf 87967239028768) (lf 7449960547) (lf 7449960547)) (lf 3514795)) (node (node (lf 1008894837821505688) (lf 10335182874) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602264933595480224) (lf 846761396367736846) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16980582645) (lf 8707854102468317904964) (lf 16980582645) (lf 16980582645)) (lf 123155772080156)) (node (node (lf 8560081976655523119240) (lf 140754065293406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8120967253) (lf 140746079191054) (lf 8120967253) (lf 8120967253)) (lf 2089087) (lf 16643981424))) (node (node (node (lf 900812294652502150) (lf 8486529186987256873000) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1098981675520925874) (lf 846751503045066760) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134705812644037) (lf 6936714446720102334490) (lf 134705812644037) (lf 134705812644037)) (lf 3408183)) (node (node (lf 51131384569869) (lf 1008923971792142422) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665309) (lf 8560027917512914272268) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906668716) (lf 8560136017098110894116) (lf 15906668716) (lf 15906668716)) (lf 3162479)) (node (node (lf 125905424130211) (lf 573491) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276696404100) (lf 1044923081459761166) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2023655) (lf 1044956066809102428) (lf 2023655) (lf 2023655)) (lf 116559775957036)) (node (node (lf 59927477755949) (lf 8707493781512778776584) (lf 59927477755949) (lf 59927477755949)) (node (lf 68725987057749) (lf 107762877497376) (lf 68725987057749) (lf 68725987057749)) (lf 70927023743073) (lf 8412580072309605793816)))) (node (node (node (node (lf 1204359) (lf 9150593950447406153752) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 107761266884616) (lf 130304812916909) (lf 130304812916909)) (node (lf 53332690001951) (lf 120958090969136) (lf 53332690001951) (lf 53332690001951)) (lf 1157564759124213952)) (node (node (lf 10403111059) (lf 1144008871808729132) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 1044909887320735752) (lf 8120639529) (lf 8120639529)) (node (lf 1108013067185963174) (lf 1044919782925385754) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3227975)) (node (node (lf 34636831121423) (lf 9127223304) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325103) (lf 990868890010042380) (lf 12819325103) (lf 12819325103)) (node (lf 62129856913457) (lf 882802288686039088) (lf 62129856913457) (lf 62129856913457)) (lf 3441021)) (node (node (lf 15503581351) (lf 1153019921635999776) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 882808885621522446) (lf 14430134419) (lf 14430134419)) (lf 2072701) (lf 14362935382))) (node (node (node (lf 13221798021) (lf 7084387479601361141788) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 9445426594857286320136) (lf 62125695688749) (lf 62125695688749)) (node (lf 8657838173) (lf 13154107460) (lf 8657838173) (lf 8657838173)) (lf 3260685)) (node (node (lf 88520954929289) (lf 1135012667536048192) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559963) (lf 1062926485121253388) (lf 105016045559963) (lf 105016045559963)) (node (lf 13282196226605860044840) (lf 7231970441589584003104) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3195229)) (node (node (lf 10625612834976808796184) (lf 1466382) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744801) (lf 11811553294) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023603) (lf 9445615774628938547260) (lf 2023603) (lf 2023603)) (lf 86871619387416)) (node (node (lf 128104447402121) (lf 1044942877702815812) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839052823) (lf 7382548494) (lf 5839052823) (lf 5839052823)) (lf 141304224653501) (lf 14362214486))) (node (node (node (lf 1188972292462395396) (lf 1008893185466564638) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 483379) (lf 8707601867903835865096) (lf 483379) (lf 483379)) (node (lf 59930430971941) (lf 15570108510) (lf 59930430971941) (lf 59930430971941)) (lf 3227941)) (node (node (lf 102265051635858) (lf 1144050658216755320) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738221977645) (lf 693631313126834188) (lf 35738221977645) (lf 35738221977645)) (node (lf 68726792478765) (lf 990879885260718112) (lf 68726792478765) (lf 68726792478765)) (lf 3424615)) (node (node (lf 1335331) (lf 12013797408) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 84668703784974) (lf 680003) (lf 680003)) (node (lf 16980549861) (lf 1062957271447486532) (lf 16980549861) (lf 16980549861)) (lf 13423067166)) (node (node (lf 12550791341) (lf 1153049059969204328) (lf 12550791341) (lf 12550791341)) (node (lf 1549304248956272724) (lf 103364428267546) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 1153061709118619838) (lf 139654620758136))) (node (node (node (lf 221195) (lf 9150620980841263448104) (lf 221195) (lf 221195)) (node (lf 1515699) (lf 882780298453483528) (lf 1515699) (lf 1515699)) (node (lf 134706081079461) (lf 792718201510559770) (lf 134706081079461) (lf 134706081079461)) (lf 3359035)) (node (node (lf 103914386186381) (lf 9372062999808240975958) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 792710504929165324) (lf 106115557138605) (lf 106115557138605)) (node (lf 69826572574827) (lf 882795693226885156) (lf 69826572574827) (lf 69826572574827)) (lf 3309935)) (node (node (lf 125906229469349) (lf 1466462) (lf 125906229469349) (lf 125906229469349)) (node (lf 1468229558381068294) (lf 792723697592205326) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 8658034793) (lf 9445777921807710224476) (lf 8658034793) (lf 8658034793)) (lf 11543642156)) (node (node (lf 59926403915789) (lf 738665108095483912) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492374438441861204) (lf 127554087092256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889590881) (lf 1008916277895102488))))))
set_option maxRecDepth 524288 in
private def p24318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe41ba4df38ae637ca1e2c39f0789177e2ba85de9b9715dc6e548258ae620926e4c5731b91163e2b9858e902315cc4084dcd8aee37320eec57703b917762ba85dc8bcb15d42f2458d8ae616322c4c5730b11161e2b985868bc715d42f140a384d6028a2c5c5730b1509de1328276896b15dc25a44a38aee128a24ec5770939127e2bb849e894315dc25040ad8af202b21e1c57907850f262bc83c88a7f14fc71047fb841e1752263c4c70ff53a561d184148d9f1bf43674e9384061752748c6910c613a3e10181889ca706142b38bde8c77021431d87171ca50eb601f83ad09060de2746c5d912313a2e2bf87d69d130ef41c8837d0d521c5c34e46ff8da61bfa743c46b08ee1532742c5d90a2518a601881ff08ca18a2741c59903d13a0603e86310c8e017404b80b9022e055a73dc0531cf539fe0838e7d840e024a73dc055052d39e626a85128ccb386c02e829d0cc939de24984ba8db71b6c0da4e7586ce21a42754e73820e39c601a808e9cdf0f3c02e46378d1618da03cc1d100ef01dc00c80789cdb16b42024e6b808e386a734c0bb088205126ccc0471c95063e13e852f1b3219da0c3c18f003a061a733c0310c5139961a684ee83a7074c14b467d84fa1a3433e46538e2e194a731c2ab06a1398626984d108a6128a72fc1b300c539763188e5b8e2e18ea72cc3351871395e01f83749a7f34ec2d18d3e8d871b0c37e86949cab16b42764dc39b860922729c63100b90b26133832105911e4e3cd87930be61e5a728c26705910f1e2bc83c6827f196c09f4e4f865e0922726c63b0e2e18c4725c0bb00b939260b181e88dbf1c4c36f46738d1619ca723c15902ae0ab41a947058e0a14ba722c03108ba18a2721c441080118ce05d806280cb1c34319806380ca00040314e418172056a6f3c3a71bcd38fe12586330e1a19ba35ac7130d69196634886588ca3194438a86569c7b0cbc0a14e3b867e0a5c2c286229c730e9c21f83fe9c6f00dc06081c700f138ae01d8e2a9c6b058c0f14e3382c60612718c0f9011d1a1638b86849c5f10d42024e2d8036037a436c20d10d9389e01d81631c4d1a1e37e86868c871a2c3214e2b841a025232dc6fd0cb51afe38b86be9c531b7c38987269c4f08340c24e25820e023a711c029010938861448549093d387e37383669c3b04240ae4e1b8052017a70cc2c101b9195637e86549c2f058c0f54e15835a371a709c20b1c23058c0c44e0f9c0a0212706c21704a1382e2d6820101ee13b443f80869c1313b41a6c6f30d890cfe19f834d052d381e13582690049381643f84ec8ce31b4c3384e0380ea01cc15880c68933064c24c4e0190fe13aa379c6d30de50f1605883c49bab15d41918dd48bc315d42f04dff84ca0a9c13b4dfd82120eca6fdc05d0c8b191438a862e9bf30a1414081348d631ac41c84df78e1a18ca6fac6470ddb1c5c3764da38ae6368a6f9c2b51b450ae612f80cf057137c612f82b89bdf0fb409180d29bdb378c0424deb8c8e1a4638b86909bd31a6c3754de786b63796018808306ca378e321868b0d3104b6149812c8e471a7c38686488cff1c8c33f4dd381da2f8233ac5731ba519960da827d0cea19926f0c5750b2e17726efc26506060a8c2b182769bbb048c5ec46678e06199a388c7130e21376e2af85ce84f7099413d4bdf84ca0a8c13b413181ca2f7a097c12f051e04c26eccbdf01da30ba370c7030dc1375e2b9855d055216226eac59b0bc1374e2ab85889ba303cc5ec4dcf8ace09e248bc575064e178a40ec0ed01ca2fea13ac26504e909e613282788db71b6c39186648bbf165c2ef45d582c60792139c26504e517462ea85330ba11fee2b9855910211fe62a08486856715cc15947f78ff21fdc27087fa891f15cc40e44578aee066c22b849e891314cc2a183b286b3122429a848e819b0e9c5a340c5819a0a14062435786b20a041ab42b38566156c2c648bd85020a340ec4875917a245c2f7891890e3041c1a5c03d011d0cf61a5833d052d1b9e34b84bd0c5718ac373486f844e21b601d809090d736f46df88698dde1a4e38686928b1f0abc2c7481f807a0dd21dbc573076d206601e8090876f0acc2c743b1876214dc1db4219843202420eec1970941075e0eb828303b92046159858c9017202c40888190796207a412c2b50b1d207615a858c902f205c4388875079621b240bc81710de0f34435481787a20f5c434480b9012205c1e6880a90130f441eb8808902b209440e83cd102937360cf8dcb88a6127a6e4c5590b0d371e01781f1010a37161238dc38c761c5c3364dc18a4a36f26dfc35b08ba00b41b34629810a18f4314869306cd36f622e84ea9b7718fc6dcc6fd0d8536de1ad846506cd36d61ad846500660d9a6d9c02b0362017a6d8c21509ed36be34b86618da619826d6c2bf025603626d5c04d1b5308b404c408580f602126d3c03303563696023805e9b47155c2c54da1842a024204cc07d0131367e01981ad08c205ba6cec2070121366e0e880749b331c74382469b8e2a1a6a6cbc51b09d519d639186749b2b070c03a4d93809a02626c8c1cb00e9363e31c8d8d8e2a19126c5c0bf052d362638a86509103194c38b864690ff1bcc36986408cbf1c3432f44b5833e128a253c4a7122612d443f44a7894e12ac44040ad815a0f120e7c1cf037a0a5a24cc44f0931) (q (ReplayFast.packedGroup 6 0x1fec13a40d781ae0b22717c3e71c5d36de03e812307da3ec404b44998c7a396c3498db709320d9a735ce6b0e193f7e01781ff01093ee61ae8fb89fbb124c7edc4bd1fb318ac3514fd78bb224227eac3290bc93f4e07181ed01113f4633c86eb09d9086601d82188933011c318869d00ba017c1bf829d09313f3e07e84149f9b00a47e5c0f301053f260838f3c9f8f3af43174fc587223f0e6dc83fe899b15cc2664fc18c4e18f27c0ceb107ce3e027dfc34f04b53ef608c80969f77198c37a4fb99bde13547cd4fb7805221fe275887f01093ed61f586a6827704ec1244fb3848e026c73acd8d0cd536be6d783668a4b0d6c22e85251ce93a6e0168e9a9f63193c3584deb9bd60d9a7d7c00d00bd3eb62cc8e509f5700ac7564fa99b5e05ba7d3c02d074e390c36183649f4b069412a4fa39dba0d9a7d0c6f30cf53e7e019846506d13e7602680969f371a7c3544f998c9e3d627b0c0bb1ec13ce61c38f389f2f08b404d4f95806a36727c9c101011d3e4635786bc802f005c34c83669f1f0e8c1b24f8d822e1c5a7c5cd97069a3b8a7c4c22101213e1e0f98d969f0b36e47714f8388da11f42a64f819b720e427bfc6470dda365a7becee31eb23dee32786c69ef30f2c1be4f7782321c5a7b0c0451ec13dd61de88cc9c870e9c7214f7388ca365a7b8c3bd08513dbe05a83c89b2f13546cb41d3837e074a7b6c0e507da046c21486cb0d9a194c34f80d300160df27b5cf2701113da61e781409dc710dc7714ead9b32011c756472d8c62396c3964f6782f2009236dc11b07da034a24cc1930db61262328c3eb0232034c32881409c9b01147264f6587d6046432a80d29ec700840c54f61824210ec7ac8f5f82823d7632d864a9eb718bc6c68f598242025a7abc0c50e893d56026811901ca3d4e04b8d8f01053d4626a850509d53a3e0b18e8e9e9f377c0c24f4d81761c4a7a5c03108ba3d2679380829e8f07940f48195063e08e27a2c43507fd3d0e113803b01293d0610a80949e7f191402f4f3d8442024a79dc1f101093c2e2ae8f0a9e7311cc7104f259e4a364a79bc55d04ed3cae1de8f2a9e6b0ef4799c49311953cc611a81e49e5f0e9c37b4f2d8892105a795c49306f53c8e01881f11e453ca60428f279bc60d9a792c6471cb60212746c57f1d193c8e6f68eda84f7159c13d4ed98d223b62790c16709153c7e0c2818908fe09da78ec5bd09f13c6e2cf83fe9e331a7c3604f178c56130278ac671048d3c4e16380de9e23082427b4f0f9d4e3c36322805a9e170aa42c54f0980460622783ced301313c167698d929e071c8c6c94f0183e206ac7118e5d1c353bfe10481e49dfb07b40424efb805206c476d8e911c353be672e80829b4f07c46d38e5d1c4539ae32386491cb61a446fb8e6b1c453bde09180969deb08247614ef383da13da778c3bd0f3d3bbe2de84f49ddb0a942b482769dd7088440c4ee98bca187a773c04500bd3b9631c80888dc300fc24083788db3188c310859b8b2e1792191c3230b361792233c4670db21aaa13ec6e104f93b8e1f384009b1703046c54eb187ce3ac2770c64301053b7e76e83649daf118476b4edd8d361a3a76dc46106cd39ae0188e6b02da0d9a76cc45906cd3b5e1b384930d1e1a6c1bf4ed588ea13da769c22b0ff53b4618f8e509d9f10a4766c6cf0d413b2e25f816d09753b2634e8e5b01053b1e2b085ce9d8b1a6c3174ec388e613da760c4eb0dde1a4c1b34ebf815e02cc0124ebd9b1a025a32ac6550c96025a75dc65d02dd3ae62d1852709e13ade22f84bc9d6b0dcc759c565090d3ac621984009d5f00ac0d5805e9d5b0ef4317869b06f93aae73d80709d53081c40c4ea7808a36a2752c34f02b53a8e11b82969d430e9c1b44e9f83a2096274ec0311d370e9c1b240d587d6035274cc38f080911c623884830a993a5e05f81ba9c8b1bfc2884e1f9b120fac06980130cf137be249837e9bcf0dfc6f2c51110131bfc351472d8052020a38ec03106c91c6e1928235052d1c5e02280968e2b07e47114713808a0172386c04501311c2e0268709877a0df2383c1230d16002c04b41cd89aa08b428941bb8376073414b4705809a0df2381c0450c72363404c46dd8dba1b242d746658052199237ec35b1c3d1bde03d8de48daf01ec6f3468d86b63912314c35b0c511a2e03f8dee893315bc24c458387ba202224dc56f09350d961ad836486d30d6c1b4436386b60d8a1b3c35b06cd0aee12f82ba878315c41e0456b8ad6160a2edc56d0bb50e061ae838081ab01fc06a437b86ba0dea1bfc35d06fd034e03f80d2813701f404d409d80fa027204bc07d012d0df61ae837c810701ec041408780f6021a044c07b01111a0e34686828cd31a3433446778e2619da00bc68b002d198e34586628c9f1a2c32746a78e2e1a9a32ec7170cb90fbe36b83ee8db31c0c36c46d38e3a1c12364c71d0e351a0638e86808d771b4c39646898da61a2235cc6fd0d71189e38686268d6f1c3435b469f8e1a1a7a1ccc715073119e638a86788c4b1c5431246b38e2a1bda357c7150d9114be385852e8d5b1c2429746ab8e0e14ba1f7c6bb07dd0e66359839887231ab41c846a98d560e42353c6a9072119ee35783908cf31a9c1c8427d8cf609f233bc67904f918b633b827c802f18b400b46278c4e005a312c625002d364e03e8d929c43) (ReplayFast.packedGroup 6 0x43b44b681fb21d625ec018825f04c2097479d86410cc21a240b9845909ea167c2de82ed06622652876d0eb12f63c1e2e4821309f1263e875897b00620d6c03e826304c2011431286391c4607b44c7896303fe07ec4c4908f12d9263e1ad803100fa098c13080450c4a18e471186270c923f04875897b1e0e2624100896d131e135404b86a9022e034470c89569e0f011478350eb9d3a0d6c018807d04c6098434790e98c4a01344bb50e7839601da872c3e70851438e26a84e30a2143861608feb01b1437e2d184d51f8943660ff90d89b2b00dc6ca50dd8ace12127e0c26304c200c47e08fe8a14300dc850509b871201e40e8909b0729436e095833b02b14366130825d005e05ca74ac71d1d2a3fa286bc03d012943561c28e20a1a7185c6f94f7383e63dca6d6c0fb1b593a5e86980731d2e01d2869c05500a6362c0dd8076a1a30bd417e8154857b081415e823703c5079e15e81e6a19f04543a84f7188763dc2843c04d210e36aa6e3c22d1b8d43362c585350ab2128c26750cb856a162a864c4930df9431e01c83871b35431610a8090a18708ac38650c1874e3ac285fd007217b1a3c34c8d8d0c6e0642740c0451d0142ee0228f58a1730f9c2024f5b808a3d6c7254227844e13ea85bc55b0b0d11ee1c1847a9f4b08ac7d2447b88f6395a85ac4930f4942ce1ae90a6a16303143a050af808e1c22856c38308e60dd2855c0470c721a6c3844fa99f520d9a1c0c3bd009a0d7426a807d07ce10cc35883910d4e193c367869d084e0e042868098a15301f40268fb887370e6c1e150a787ce19e2852c4d50a2e13aa2d7c5930b5d15ae2b48dfe8aa7154c25b829f853e15aa851c6610c8202126d1c55b1fc90abe30c82af1b4542860e18188a13f155c2c3509d8ac6173284dc15304b5176e2c885da8e5b00a4022872d00bd05fe152856702fe09e284cc55d213119de024804b0ced4266154858ca12f08ac12c50958ad22f7a849c5bf09f1424610f84f8a11f172427c508d8d261aa2845c55b091d42260cf8238a10f1c8c6f750858f52420e41283b700ed1b5632786d4a103026c73a82488c1f0cc42d3860ea0ff0f9c7b8507d81e6021a83dc03704de071c0c25055806a415214dc24705360922416c211105941e60f78e4ea0ef042c8345075805e3cea79fcf3f1d4d38660818e18839309bc0e48184a07707bc81d50738176016a838cea7045a41be73a8246a0db08440495069807641a2835c32f1cd141a6111809484e70a9c1395061a0c20262833c04d1bdd41962ae8dfea0c7011405c81171f8f3f1c02e4c9182323242830c64d0dfe144a6f2cde506fd417e01b8e8ea0bb114c24e505b9d8a018282cc1e30046037a048c035012136960238da51d8a37ba70ec3431c39415e0808e708caf04640a186571b1a026a094c09f0252036a82ac1050119414e0dc8161030941466dd8086a09f070c12d504d88fe11bc2a6504b8b5a13547025049854e0322823c193089e126a822c0e315ed410e16081e6a083083c724503f89aa1364233503d8452024a81dc32f04953e66385804d1f321a9281cc3eb01d2034a81bc0f5086e0f9c7365035806a0844048503381e20222818c3871c4140be022819102da386a77dc0451df540b60b182c103d10dfe023837ea0570314402502983f20212813c3651d2b038c74a502586ca1b0c1ff502381761d12750c6931d413b862028ee10d8d408605083a0a03f15841d946c18d8240763498362a0370d040e0825aa007400c043501981d61c1a80bc03d06f13d8e0728fe897670ab41aa47558eb21d4c1e68754803300647b1463b808a18ea454c75907ae1d5a038cf6300e1221e0fd8088814f041c04940a3814e028a2e3c5c90b8e1212442c40b0ac2172a441c3290bc520c64188b83171611745c64831906211842328bd090632ecc22f8bb0905b042c04a42e988e20b8601f837885b70b9417482db11510b5e17082d1105a0b3441842d185c20b4416b8884905f01147e3805e85c320bc44182e1110d40168028afe8c7700a431d5015815204d2055c0ab014e0092809c031010937ee0228dfb01314046232845f16311c1e6c48d8d0e0d403e22e83669e93116457b4b33808a01344f84af780623d22058c0b10049234e2b48278919f2bdc2328b32900f011404e47ff8ab616321eec3dd11921ffc1e8880691930f541e988d287bb23243fe83dd119d4036026809ca0131dbc80487a6908f12c4423500b8cfe1c62804c4b9095e235a803c0311bda0d924d4c04d008a299a47cc0eb010d23be02b8e0691cf117422f89a891c3092473a8d9291032204345480b9016160c1ecc3d907a60f3c47743d991ce0f6447c458387b6160c1ea88e0a00b0ef45814ebd808a3af431c50039b761002800c04d06fd3ffe6dc84089ffb00d47c44ffb8bb210aa7fcc10b043a024a702ce0501113fde1a182569feb1b0c2034f6d877a3db27f9c3a71fe30d943618400832300a4022870d012e386c02e8311014a08f40c886649fdf190432680850002025a7f6c0df1fd7008c0f4437d808e0df27f4c03101051aae16080de8ccf199c3554fe78bc6177414085330b153f9626488109fc70a4c24f4199804a381c0cc829686ef131c15983769fc3188430f8557102121fe017845f10fd399e1ad8e6685930c5c72842758ac616647288281063e))) (q (ReplayFast.packedGroup 6 0x38c8be815d02b20304034806f00da381c38d82589c7738ec8b9844b069e00c48a6806f04b208ac0428d058c7218f46c686931b6a364c68251798ae615d4310514d869e00c40ae8ea501c6045c04486390c7a36343498db51f3a34125c5d17f0b0a0d3c26d836122f207b40ff904f04b62e2c5c28831034a45345c751838a7612128b3d07b22d538ee1a791668ccb19940f6825b04ae06941158e3aa30338748be9048814b011431c863d1b1a37dc04b8099014a01728bed17d02b90c4618882529c7701143968e1b01c618bc0ac8d8d1c7519960188e23008a18e431e8d8d1bee017402f80b9034a19928bfc58506c245ea8bec0a902b1130626a8517098213a42bd859f0c4545ee1c59172a2f31a345a585858b0a45de1c49172a2eb175c30f43f580f61a5c34786990de619e432184ef07ea02222c2c94d0b0a18a450c517388960e528b8c389072945be324869f0e1545b60188de2a2d7362c7554de3874e03dc6f15169842e096a782c0f71e09459e101904ea2cb201c2af84d2a2c70e9c5c35133808a00c426a913320c145861d39006a2671c342718dea900f134c2688453091919960ad82590623045c1158806814b0294188822f0cc925361a7894c8b3744cc3474585869e112c2cd8585204e44e672d86911d29409e02286310c8e386c38681a5212d16162cd844b072a0d3c2c281ed03fe080412d81c5099244e45c045858b36112c02c834f006245644a5869d0b0a038c044863d0d2636d45a28047129a16ce3848b888b0b16cc1a7815902ba3f5405486210b0a03224a5c0311cb61a4481380888b37112c1ca834f129607b412b825b09920c9e3108623064e166a8aec0e302b1252e225834f006202144a586390c7a01146c68df71c3601740d280b904b2056c1158e3b822e02724a5c34f129636d474d8b87129b07148ae494b968a112c1a780310d32190c04480e302ba02e431b868f0d3642bc0238061034a09648af8b8908ca2f34225834f00621a64321808901c60564192815d015213548ad9137129625342cf82351c75457e1a7915d8406096a8adc0310d32190c044868f00f60d6c26a913107ea44da8acc0310826105c1d180e31bc5455e1d38bfaa2ab15b42b7850ea2a7040c20b4e6f86fa011c7374f6987963da28a8c0e5028142e621b90b8a29f0d1c30f4dbd89aa145c6de500f8062403a8a6c0310a2e4322293c1b31b490bb629382ec8943067c2504dc59b8a40a28a5c109083540fe26b903ea2930a8c14b51478d2236d28a2c4591ccd364601b8d909feb3fd46da5143874e3fd474d5141869a13c289fcdb51431074e0e98d8b00ed44f62d680ef080944ee2b582770ac6106a89cc5c10c4544de1b3913590d213ba899c69b215d1b6e32986daa263135433c512f89aa1a9a7d7c02d1b6a11940f981ab0d323cec31b8faea25b03a47d3c3eb1f4d3f460fb85ad1fa144ae3ca87db22530c742f14fff9ffe1a52893c6911d35449674d8d02a24708445f551219d36316288fc4d509d9447683b8a1ca2370694708c03b041a384288cc4d50a364452722c3e71ee11bf6249845d0a3613541b38ec10dfa1a5c11e8e44a07300146c49038995b119422e8caca22f027c0125115806611940f98ec0838f071c0dc8296a2270ef4214511181520a5a727c1f71c9d443e34d8deea21b417446a510b89aa3b0272ac1f71ca910061f584009fa3135428d8fd0a2130404715440181d21002883c09f052d440e0b19102a20b00cc2328f731f7605ba881c2c10416078a880c6f309dd10a608d83ed085143fe87f824a9c1340dc2d68e0884230844716c2c101fe38b404a50ff8dda19b286cc07f21b143f61608308a1f711940f984eaa1f31bb47b950f781e2050a6e8c3330285207640e8dd117c93d9e0c18f66a1eb061c6ef825a9e13006c784413181e204c26a4c0f121e532761a1830c990f321c07580f71939321e64380ed1a9143ce5fd80f717e9378e0448de306c928e61f583e7147143c61d3897ca1df087c82550ed843e423a874c0f31dc543661f68678a05b0704816430b84ca099c18550a384d6099c06f4017802e24f2829c49306fd412e2e484fc9da307a476881e4a08f063413a84faa067008c06c502d84de061a2a0c5330a82122a266c5770999097612a8257055607620b8c26104ba05c26d7c1e920823c820b8cdaf02e12456249851d0bb224527d4c0f315ed3d9605480c69e7700cc7d44f058402412a70fc0e91ec91946074865085b701fc70f42d185b60b4243fc1ff10fd3b5e0198ed69db700b472541cd8a360732705c07b1c15366e1c48d9a9dab00a481948f9840223e22c1c0b90b0526560198eda931f00ac76d439984363b521afc35f0731079e10981e6931300dc82944ab8956411a4bdc20b205909d617c827492ef00f41b948d3854e234a1e2c57907891e6e3ef879b0c021f82344c34304b5198613b81868c4f03f420b42ed866a092200bc01712ed05ce18c8238802f00c41ad807d04c6098402686270c92005c0b98f0512c5005e4c7891f02e6258c01b803106b601f4131826113120bb40f681f912ce070c0b1818908b225dc026801685db00c41ad807d04c6098404290e90c71097e28d851082e700c40b9898908ca07fc85190d882e700c4876896d03f6097c4b38209214607ec018826104ba05cc22c84f684bf) (q (ReplayFast.packedGroup 6 0x273e23291368b8f0d0c70645238b46447a260c5671bfd0e461c88db9080d0c2e115910285f30be40f440bf86161a34291830b017e13042e38c6a924f070c82f45c7806231a461985190b4a3c145088c568a470c2c3468523042e0d0c05f84db06c2058c15e8a6114b627442e380e3144e1cb40d2871a8b8f0d8426d80bf0a46085c0b180310616298415e834314b627445138e230c7218f46c68df706210c2e29180bf09820c2c2e38927040230e426d84df186e00c422e83670d2e1bcc4d285a3185d171e1008c3289bf058c22389a7082a15842e6859912950c2e185892706c2136c05f852303da058c15e84c109be0c2c1a18a5b13a200c422e83670d3218dc3478d8d0d2e1bcc18885c7139d274601b81c3214206141328271230627424e7c45d03da01ec1ad8a2b068613544d286790b3e0c2416089cf0b460fac51f49cf946e436454a45c78a460d0c52d8163057a02fc1b0844714c645f42cf89cf006e070c850907b030a171c132853b052d273e22e803106ce1a5c37989a514550c2e1a184df03da148c0b480bf098200c40b182bd139e0d9c3488a5b0616278c4ef89dd13c227440e78aa893a300dc0e191668617148c05f84df139e411429181ed068602fc26f8a5b0062273c1b386990c6e1a3c6c686970de6058c15e831113a20c2c4d78c688617167c2d1830b193a2a5c4e9826f006e070c8b549d1888e298c70e859f135e276c4ec8d8b154d273e0b181ed02d208ec22c902d214227440718109139d27460b4823b17162e944e7cc690062273c87580310106396c5138985039d273e54b89d1139e2eae0528082974b315c076897b17d12e2e1a1844722fa032470e44df84022d0426084df16a1298e1a1844702b20c248a983211715137e530803108ba0d9c34786970de607b4291835b14c6137c2d189270b3e058c15e834306120b045c58b5d21b22f0a5c5c44722fa04d40ac4a63934a2d3a530c0bf1695296e0db823504a128462238baa9363167c4d349af89aa146427449a7888e105a4d2c4d50a2e13a2291c0bf0982148c495ce670bdf11942f7492781c63d2a291c92703fe136c1b08359182e148c3e785191a310c4602287131c3602e40d2831102a9249e0ff85ef88ba30422d9c0451f8d148e29187ce839f18c432381908183058c0f182f9083102fe26085b3017e07b40ff909b018213341a1825704b608ac0d281cf0bde011470d86310c5e1a446c68d93224917be018807b06b6296c71c836514c21a3c26a90a714b9073e1a18447021219948be81591256249c19281ce899b08040ff8c06818307b484d820109b6071438d825b04aa30e419d822b018217442668c37006214643ec870d09ce37aa266ca7d14ea126628c85a30fb1030622385e301821c340cfd1390c8d030653b8de314f902fe2d984a5098208ec0188dd5093202fc3148a63136226bc5c58d1c817f00c40e8838921360e5403b8447017e03040a98e9f033e1a643218089099a081461c44cd81ee317224cc23b099a12642f783430c5200c44d2851909aa269c52d8e390b460d9443484ec934f388c72d9026934b458468845ef894a136c01885d1142238ec5d2846514aa269c4d28b8a893308ec24c44cd806207441c4909b072a01dc223814b029e02fc06081531d3e08ac0cf86970d321bcc37f8643011213341028c8703be0372266c51909aa39e445785ef09d9067e018836706ca116487884cd099e067c7514e39874e296a702ce23143137562d984c1038a37545e38a2d1c4618e46c6870d0456080c12a4dd5978e37525d2c519174937560e2871b047612646ea82030efd375628c8a10978f080c84d4499894a111c1ca838922b2167c24c8bab8062146426a84ed1c0a1bbc07186931f1e105224cca2b1c4612646284ba58b4a1f625c7c3e714ed28462528a11143a388c24c863d0d263a6c6a04a11894a28447118499200e284e1d38c48942345b45114a098a323c124a5c20303d1126601884988b671304504894b03da07fc100909b17222e041a18257171e08ac28c84d517123a1437d869f0b65252e50484c100622e9422383950712252c34e8a130b66119471d8a11177e42bc5e645b393fe2e1402385b294272f045e790af14252e960188ba51756168c59e84651b6a44dc34a838f1b7238e25d5c031174a2e445eb916308ca456a5d2cb87179239745e34a098982071438d8a0903da080461c909b1406058c5d585191e52111c0f48dd5174a10e47eb4f2989aa01ec1ad8ba31d361a3c8538ba4941313047948a09088e0e541c49159141637845088a131bc710e42ec8519121128260e2871b1e52453450180311bc6282284ecf13213945360e88031019a0d9434c864301121c6c8a6516386ca36d48b14f29838a1c6c26084db006245fc044863d0d263ca288fc519223d45fe1b080e3229a111c8b4c415082e15842e68543076945365a0910b81ee2d1a794c03106ca0334223894b168a2d2434e90ae9d4b2e848578ba49cbb119471dc519221534267118e5d0e253416115825097170294711471b868645a22c2c4591e5113068bf8585069e00c4225917317161c6c0f681ff209e096c12b81a500de08ac0ae8ea501c6045c682845d06ce1a5c34786f30c563634260900d1a1134160188d0501051c6e1a7844b22f245cc0188e3b08ba0d9c34c86430112) (ReplayFast.packedGroup 6 0x28a45d98cf718e533e605d8c0099ef028c6008045014600c4652ce4b0c5e36347ac8c609767028c6398ca51452388c31c863d200e1a6c6fb8bb3189d32960518a2903da028c0188ca518b2448436b868f0d32038c6438d8d0c6e0d0c1884ca5814600c42238c4f1286318474a8a5b0e15321e61a80f718b131ce0518b4c872f04241cb4bdf9d063b42157cdf3055e05725d9c0311cdd2eae10484f89753111c5d2c38b072925262d38e2e91f70ef421c85d911f5251e4a389490a992e2e042863d0d2628fa1edc7a907b61d12553c395090a11148668e6094f703c44f145c5858213e42e28dae94ef03cc36b4a6383da298c12a822b00623c4422c83670d1e363434d8a7b154e1c343858a76954f1c345394a7b9d4a280a531c1ed04aa08ac0518ba914f633e47358d44947f0d9c508c4591e21278e7a48f10930f03cc79741e7846e079a4abc6371c95250e34786991b1a18dc346cee7075f3e9438641918a7a0eba060c3ed02463fea051c9570d1a255c0608191014600c44a18987186603c4044863d0d260d9c22c8926930f250c4ab8191014600c44c380f1011218f43498db51821264e0908f9c930f18a467b49438322250a4abc1ed0182028c266892b838600dc493866782c606142b3833d97be096a0c8c0a3018202fc0e88191006e0e246cd8077090a0154029833d03da15dc8a284d28aef0ad4063433d81a2095412d8319067a2eca2accf0b0b1615640c5432181be036c1908132868b03c45a0419181820e241a280c103a2136c1b08190868b1334051c3450182028c8a28926868b0d14051892a868b030405184db06c20e240e88191872a01dc0c88344890b15dc2b984d0868b399c4ab87a684e30d1412d40d184ca09a40c240a383da030426d836101a2129405180d1006211741b3868f0d3607fc0f680bf04e2199c7a5427184e22da219bc237066e0942138cca9009a1c2465540d183da030405f84db06c203444c380a3838600dc4938163057a41ec0c2826504e2121429d85471d5639ec012897b0145261e0e180370712366c80d807700a6031a068c1ff1822030426d83610712074403b839501a206468699164827314643d340d18f4e13943d540c181a2064409c80c112de3d2a068c1910272030406881c91e950346018819108ba0d9c3478d8d027203440608f4b01ca27ec50a8e192206045c115809a92df03c450e46ab82061aaa0c8c1910182289a4adcd930a0a40020c8c19112b525b6222861e92b7034410181c512b6399a0c8c1390182064451341c981e6288a0c8c0d10182064406881c503da2bdc22c84e313c506460f6820101c603940e4819114e63e6453b419192f6285209cc0bf0182285a068c191027203440608031011218f4349913e81a3030405f80f10c52295410280d08323030451f41398182298a068c6671481030606081391b7e1a3c34c86371e961a340f682011d26034209ccdbf0d1e1a6431b8f4b0d1a07b410080d11b1a00c4115819101ca04e45a0897b167106461158dbf0d1e36343868aa681a318a46c680bf06b625b40c88b69194a0114821807b18e632c46c684d5012e034433c496d8c5202fc018822b12da2cf409cc0450e2604e404e496d84561c345b44943817e2ffa060c0c11285256e22c877f21ea13843c1495789c21eaa4a1c0311286021431e8df7017636646848b44928700c4042863d1bee18e434d9007017e39bc5fc46f781e6303226ec431072910661329148836b37dc76d41918cce301a060c0c1142104c631b8712818304c411d80c1169606d463440c18262058c0c8820101c603940798b4b17d2315c4c18c691866261c88182c101820af411a80df0382441a098c20103da08ec018807b06b604c40418af70dee18e431e84dd1b1a37dc20c8045036a3f044c9902e883318e41ad80cd168210640e481031671106686c8b48826307140c8820103da18a411d84db0062038c07280f30392250c61b896f12da04c461781cf014a1a441b383651d2a11641d18445030e3c2484e8418928707b40c881c501ca038c4ab894317d9255e0e280bf018225ec40e40c183da064407280e30c5202fc11d80311286256c4ab80a50181250e0189103058208ac06f870d1e123b6432340c183da18a4018895b12ae073c348836706ca11641d18e95030e0304222822b17ce2fbc2ec91328393058c5a08943167224fc15e81c89423064410081ed0c5208ec0188b3d180e258c4b2866717563052333c0e301ca2f6c1cbc2c11fd906d626a80450c5200c403d835b1f82020c57b84e303690a7605d85b2832302fc5ff80bf04022a9c0c88bf4836b190437f91550149064650881c5017e300c508816303da18a405f8031036a08ac12981e305e2061c22c83670d1e1a646c6863712ba25840c841b589aa011431480bf047600c403d835b22661c346fd856d0c8e193432486910d4e1bfc6fb836706ca0e5c2ca8e1b08c6116c871829d0326257433381b4954f02fc59d41c9a2060b0411a80df0036027c0e4829694c707fc50c4a6181c6037252dc69b0c7128fe05f86291481030607180c12206207251bc34504a5284631480bf17e1278e87a84e70fb117ee2eb87930bea17ec3e449e18db23f8440885330bc9277e26a845d0a2e3b024eec34f04ad276e8ae808893b3167c8ac49d38b4a447a4e8c59b1d35)))) (q (q (ReplayFast.packedGroup 6 0x8b470a509d8a8e14d41d9506f8afe124c46b4e5f8c8a397a14ec029053904fe09f864aa0db168c2d68c38a0c7038c7384e498416392243ac5eb10ea22c23c1c77f0f0613843be505f8afe236282dc0f7110d4166102825aa08b03b45f14809a0ce202481ec51709261354288502f87d610cc09182d4a05b40445774dd39ba630f2684c01b003e01d2010c021003a01d248ec1f103f2343a48dc3c907b923066848acc917f16146214875923622fc43a479b8bd61e6a45fc91b123917ae2f58875123622fa2f5c5f10bf217ac460491d8c0a247248dc6090bea246a45fc5f10bd222fa48dc6011235409e0a78394a0370a2c2a583c69ff72c4c0268ab4919f233c7bec45d08c22be27b8d06f013106d60da86488d2718f43498e9c910710f42ec876311061f32363d0e901e63df436380010c863f2a766c7091d9a3dc27edc32f210128fe3488a3e9e5b16f47964fd781f239c27e3c459202d3f066c68da8814b18e46c68ea701493b3e082906c9cab135428d8e549d33146c72749579d3600b402289570d3120fe07f906885bf04647ce42d79d3213ba16ac3bd1d9e1c120c8c53103210b4624090d4859f0b5c16882d510720b3c41d42d585be0b5441f4fbb8bf61f32152c293050603220e3c03703120a940e38e7b222d3cee0d58f3a9f4703b40414f8f808a046470f80050b653d3e0808e7c9e97156c2c54f498b92452a6cfc00d1b3d3cbe082903c9e5300b4490406b84ce099410e806a8ee312b425c877093170a24143827f0516262a035c343060d019e035806700493c1623984f484d3084c134826703d139d673a8e4e9db3099c13580e09d4b08740884c9384d2099c10481e881a3080c0e180d09087040485142d990860b6441f4229845202525c7c0e5192529d65c78a74994b329457a4d9581ea365274ac5171c153a1610089d299ef081467b4e839f460df26dec9df1b7a000488786ea83bb077482e84570311322e0728c8a94c7298c3514e4b8056392a73cc2a722750dc623983709cd70ef485785d91ca71a8436784269c9702ec6ea4e0d8056383271dcde111b938e60238fb89c5b148c6b04e0d836236926ffc35d07ce37ce7cd90ae9bd736fc76e9052935f168c4d74de9840a410a6f1c4930a2e06c422f8fdb06fd376610e8e2c9bab011c0d8905b1bdd13ae6f78de909d536562d6840899ef040c67b44bf8c5612fa4c6cfbb09d51ba62ec8439085b0ef42164663897a198c3744887805e221a3b7c40f09f11d361ea874c8d9b0b6c35e45438a861732329c20103fe33ca214c02f1811034e1de811b08520fb407386cb0d9a194c34f876f01a51bee37c86fb0d221a7c1b380011bdd262e4c6898b052d35262ec88fc81a300dc0684d4588c2432268dc2fb022a036a684c3a715a132962ec8afa990f265456a4449869e11240ae4c739bb203ac07b8be4976703945f546f78dee020a5c5c21f04e129ee2de861e94c71bfc28749878b92454a17dc0e101b60bcc17d825a92872fe40728be28d1b08140f2416d82d605b46398bb30062021431e869306ce11644ca86390d36028c493868c8fc303cc62c47a3838600dc0b18e53124d1a3668390671a3519960268ed68b0b0e9c62c4311980203c461a416d98e605b40b580a300620c44627804d18da37bc4938ed90d39137e26081848623028c6098c4f009a3b5c636416d862231cc0b680a3145201140188ca5180105b60518a29006205b4041863d1bee18e46c6803103da1a3225ac1a50d1105b60518a29014605b464380e3006212d41a784de82db07b41a1858501c6028c018816d224116160718343006212d6223815d20c60562188c16b01462d345148efb182505b634786991b1a18dc188416b82d616140b69007074e315a0b6c4b50b0a05b40b5835b18ae19944c38bfe8ccb1e8c5138c5703da00c43328343074e095c1b2822b0d1e36346c98c4c8f47315c0f6803112863a6a332c665186516162c2816d02d600c45c587a306c207b4788845915ee2ffc07880e5186617145f4475d881e17643ae47a380620c346198b8b0ccb07b40fd8c11038600dc82781631e9e13e22c2c16b02da12d42c28bff21da29ec6194585888e289c62f8c690cca0cec1a4834f0bc631ac2ec87db0f9a180c30387e10cea1f7a25ac16b16950c360848343043e172418690ef02fe1a220b6c16b0146319a0b5c03102d605b40e88389072a01dc23481ed0b0a12d2268c2930506031a25ac4f521a6134a234c25509ee13e423490d3096a13423c4c0fd02511dbe0058708833306640ce829682db05ac0188b8b0f4605ac0f6816d0ede288c788845915ee038c0e480ed142e1e2450a416d82da00c453184591a120d9a68ed0f31a9234660798c2e9a1300c40f6894294c73c440b547a382d600c45c5816b0f4643b43b747a3806205ac788845906ce1a6431b869108ea05b400b8ee721da1e8c0fd8965039d1e8e7888475034a298a0b6c16b00622e2c0b68f1108b22bdc88580e303da2d1c5a080f301da2cec59c87898d120d0c160817f060d1dbe50e81fb073228620b6d0ed168207ec1cc8b3c82d7028c5d981d118e605ac1c48031010a18e431e869b0d260d9c22c84cf09224004627416b83a207b412a825b06320e2403b82ad090a028c3b7898b1cf63654609816d02d61e8c6e7878899ef0b0482c4bb38146) (q (ReplayFast.packedGroup 6 0xa9c41a8dcf030605fc2b3814d04ca023418783fb015b015403a408d829a0c0441a882b06860c0c04680ad0522307a046c265054e053441a833900da373c0bc8183011a20ac06c817f102d03662bc8e7b078a0092056c14d05fe20ac04682b9029a01b4046882b106a0d1c1538dcf02f2060c0bf833902920c041788303015a033e13280751a12015473d80d90aea033a056c0690f6a1f1c1e583d70f8200941cf80ac8573090c15c43fb86d60ec21fcc7710ee90fde25887d686a700c46f68368863733545c78b1e853f0a7c58a42c984e62b320dcc81d05922b42036c06d209105ee58485a3160d01b60a682ff00da234c2b481b9054e09940bd80c7061f0ce46c582dd8a7a0eca0bdc03702f50b2656280e9158509ce61e80f317ed01b6415808d029a0bfc15c814d06020c0c148808d00da053418187a10f5609cc27383530fa109ce0dc827318b102362ae814d054e0232036c14d054e01b42ae808d861e162a036c06d029a0bfc1808303054e023441382c8811b01b416e81b904e6053417f830307ee1e0c698406da0920b74415831b037209cc0a682ff060201bc036808d07ee34c458081ff1c2633b21fbc2a7029a0d0c063435387ae1ec218dc14d06020c0c14842dd854e0b7406442c990660c6c164889886370ff41fd889085bb053441a83390292054c18d82ff06020bc4181806f00da0b74784816101b215d4067841885bb053417f883520aa054c0dc827306020c0c15c8291123a0b7218dc14d054e0c3e1a380c685bb2cac0f98af285930fe444942b98ef61e041eb8776837320ac0a683010606105a0bdc1b902c1033e2b98579083a26644eb80cf02f50a7e6458cc885230b241fb4273829a0c0c17f84fc834731740768ada819f068c13980cf0eae17fc3ad42738f2217fc3c641a38ec617fc3b4417b8eb21e3c067876682eb10fc2198b30829b068c148814d032a05d4139414d9bbe0a9c79b817b029a068c3c782a710520a44146835102a6068c1eb878c829b05ec153882905220a341a88153029a0d4c2f38149053e0ff42aa82dd0b260c6c38f87190e2219fc13b856705720c3c1eb88510aa62172187c829054e0a44146835102921d9a15cc30f05710a7e153882905220a341a881530f96107c0bdc56b0f6e0a9c4148291051a0d440a9856b0f5e0534153882905220a341a985e706a205240d1856b07f605ec42b88ab061e033c16e85931be21a0c39082770a9e0c6a0bdc14d07f60a9c4148291051a0d4c2f383510292068c2b5855102f60a7c25b84b904ee159c478433f88420c542ed429f8bce0fec2a8829f0e1e1b243c5831b85ba16ba0bdc84f10c60c3c06782dd0b26402c2d7414da0ca20a414882a7051a0d440a681530ad61d5c0bd875285230c6c414856b05220d5c0a9814d0ea63c2c454417b87ae1d620bac17502f6078a148c2650fa60a4419f8834884b008c0f5431b854e209c07187d30636068c06e80e31cf209cc43684a88593038c29a82c8883f0f5c3ee441d884a107c3b5841d0ec1107e20f84210f851f4e15387d3083120ae153882690530a9c06482a704ee159c4938272904f054c063416182c206223e9c53104ed12a663984a915951eee4678b18884b1f343dd84250ec51dce3b98d3f18691dce2d385a51aad12be2578773104e12b441447738972211a257c82b109612bc42445758aea0c7420c44b189621f4a3b8c7710ee520de25787d4906b0a9c063410d81c20432254cc73158603bc56841a3834609ca253c4a9094e244443b890e8a6b0ff41fd87ae83470a9c18b81a306a2058c10190a087ef0b243ab83f70ea50b263ad87b707f21f2a0d1c2a704ee14c4132831702a605240a682c90406391c0ef817b083214d40b180c91cf6068c8bb849c85930c5c15382770a6614c4164856702c609940e380c8906720d441b83f71065428615382770186159c8504f19a1823c6438450f59fbe30d2793c02921e938be2d18e2e9d9b04842d94caf9b1e3d62656c02d1e4e388a650c5871b92155c27a4c9f877a394c3854b6382423e5a4e7cf6f078a0382238c19504710ba623882e90a9a15a40c6490d8e163b746da487d994204845b146db88760fb408d91131d9a1b2c00586da90f732bc66647f98a661fe216bc6bf0dda0b5a411c361195a32bc67346c1874e1b04204481b8066273a1e6c82310260f3440d48799fc2096243bc4af10f512ce0908119193d12a6259887710f212a443e4877896e12c448644b3897212b42598876837b0e4c26984cb037a128a657d133195e1184667513388ba117c65341d5851a0a040ea51318dde365a893c1b10e593b260148ec9200144960148eaca243017489c8630a23f0e7406f498f9dce18c4348898ea017402c6f844bf897e1a8a887c1ab03663042885cd3d08ca30422f5c5d70bd50cde1028336a1c30d7486c4583842643821ecc58307b101ae082806a885300c4214494b82c6252a883c6471cb641d281cc1891dda0632721c11908820e9c1f58e431fe240e435e4dd58056375287ace4d1f9943be6c78fcca1d701f46c68679001e3d6270fc35d22610b6e076811905b618e47e58001000a387a361c3670d8610127d0c4d51f42365a813ce71070a00e48138072a1d307cc0b74ea180663dcc2328ea10ddd438e01e90aca1a73a9c8938646a19b083404850c98a3e) (ReplayFast.packedGroup 6 0x32b205ac0b5090211d42af83b1022615cc2c68ca1050a09fc2d8904d00360f241d04113830211d482e9008816b06042ef8183022640242378475052a06042ef81830226402405a803708de11d424f82a507b9044e0c180b50bbe16f42e48113090211d42798459188200dc01d816915aa005c89c8c6b051a0f6c2578bbb1396073a257c0271d06011c4649120851b0a34257889b0be2225a1edc9f514f205ac0fa8a6c852b3f8c1e440b58b9200742798bdf0816103c2ef85bd003611d406d80b5029637241ed879c816b13cc20785d501be0c7c06d840b052a04cc05a83a0852b103c2da84f32146037c06d904d0baa0c7c14a81328bbf11d42408597806e0e2a257c5f70c0e2282146c89d113e17cc44a41838b7a11d4650411383060604237848108ea13cc22c85970076006c2ef8de11faa179419185bf0b7a1854070828d022612a416784af1a7a2c442de85bf0b2e00ec00d8fd5064603842548af68bbf184c33a82810bbd0a36146849e884b109406f4131a15e04c435246b192ee207c1d184592282101a341c51b03f2036411680011b8909e615882788417058c105907a8cff43cc56245eb8cfe34642f58b0e8cff43cc573461980a6445a261d01d0d510d46261905c855742747594067856202ac03380c8849f0aac12783508bff120427b45eb81ea2b2a2e6c21d012116be01781fb0109164e0908fb28b1738047ef457980720dca2bac3a7204909e60ca8278861f0c3c1b44569806240a22b3c2252095157648289070c0222d22adcdc9216e0de20a6c3a30299003e6c684d50cf2003c6d4455582b245f46fc80c88aa74174465454f835a35122a4c49314c6414a2a2c0bf186914fe249905d122514e677e84f88a6b0f9c2d18f4483ab075473144fd835600ac1fe44eb81fe087486b44e789f213dc2cf84590d85138e1f38fc489bf008426f807685ff135417f44e183f2365c37586f51b1a190c6d48001205113261f38ee0896f082478e44b183e606ac1e5441997be13e20edc1950832076a144c1f905123002246c2c31c910a260f68ef303ea07c4144848d0baa11d42408cbf12f6332c5ec8ccd198e2dbc0978cd11b9a048c28f849310c112366538b6908e63044658908719510a260f68ef303ea0a2423a848d12f6330c6608b6d210e3312246cbf508b22bdc847881c883f41043fd8f4308ea0c7c11384fa883b41040b18481007e411a20dc22d0bb2145220cc281047110462d68e9b074e3ffa1fec0451e7d0f361f38eb90b4610d47e186f08797146c83840c78156031a1e3c8191d4a0d2a1b7c4d50a2e13aa1a9c1ff1c450ce62bf830f9e2e1a5a17fc51710fd0b9e0228db285530e0c1ba428b806203b41f58ff0851307c45f8428787e220720a4c1491ec909e6192911084cf156c86540b78aba0aa413c40b1816e02c2034c0ab00d1089e17e8fac83b3378427c41d39e8612043708411044d06fe1d18fc6837b006c06d40758bce14742ec8e3a80e701cc02a805303a501ce0398075037e362a0bfc4391cd501ae0a3897312d2324c035898a829b11641a9408b844213da035c08d051225a40a6821904fe01ac0ec81470a9214e426d848d061e260a035c08d124225a40a682890516023402b81470a9214e426d8219091a3ca413f854b01920ed4035808b21e205fc10e82ff101a203c27187f282ff0bfc133408b8516152c1e384db0a8a14e4143827f1ff2022c222858b0bc217341aa82ff079a20543fb85eb133e27544a88c3905ce3d82045c28b0a960f1c29c827f072a202c70384150992162c209808b0c32096a035c287051601ac0bf8843020e111c09a815682ff0a2c2a583c709b6151429c828721e2174c1338365037a1a3c34d817f0672112c1a78ee8867314e413f858b20da0f5447a42ff8176257a133c4db0a8a14e487885d3101a203c2708812829b25a4051892c81a31354358408d84ce26444b481470a9214e4068814d0916324c7ca833905fe02341b6c5170f9d0ce60b58934829b03444b48c93029903460688968829b051c29c896904fe0a2c1c481d1100e0e5403b814d0896031a133c14712e506f647188e909c223920a3c969028e054601c90d5070a0dcc0a88545050e17941ca85490a7209fc2a5828b0b1a0ecc22384450816031c03b81c3090e43b41aa83fc82a314e4144827f0a96074455383b2828f24844b4833913060e0c1e585490a8a14e4144827f0516099c135836d22e60e542c5844700ae06f4703847306de172c0a880df028e03820a8c53904fe162c2a282870bc2406c4be815101da25620a8c75502a20ff643a899686db25a41e5895f05160a1c099893f12fe3d8476c80e512b10ce6252853f0a7209fc252858d06720a2c1b64339894a0a2413f833887f71f543a687bc867300fc0ec833920110db614488ee86730e141c1828904fe00fc1b681d906710f2e754892c873f14647074339894a0c3e2a48539051209fc2c6849f094d0236473808d18210c0e11583018e06388a17fc16d12710ae6064815a852300a4293417f939a42bc4e2408d91ce02320bcc69b20cd053629c827f0b1503661168f70819f01347e0408d88ca26fa036c105069501a6824882b00da053418082f106060a9c41a814906720d1c6e7817f0306023406c8069019d036620d818302fe159c03a836b076a0e747b3408d80da))) (q (q (ReplayFast.packedGroup 6 0xcc3c3c3a71dbe1c2a36ac647000e1a9a2cdc59b1b6903461ad80d116c514c60688daa89a7134c00742dd8a620b72269c1cd08463e5a265c283047113160d6845f21d10afe07b82be88df00e44bb909d0ed10afe82884c481bb04ac15f80dc8843225442a8421113d0a6e7ee8f2a815b372c0cb80ac84fb132c23784d283271b54872404983f2146c26a822d09c21a0c6d481cd1b563e5c14d8511032612ac024831504f917fe42b8f79080d062e84c82b30315034632780d08a67086c2ff42d38bce24248948de10a660b4a20dc3eb17cd0cb63ed89170f0d06a60fa87aa834f08b429085d9002e38540f890751b8e1c0c32086390352069c33886ff1b1a092420d85131f2e0cb42b784510936049413e47ad8b32376a3d5cdc320251e66484912911691e5e618852918f9181e75e8e228b4f169c30344798b5e36ec23c460b8246030436a809c8a0301ec6c686790a021c3206ec0fb01b917d645788d90bea23722fbc20f09f116260528e2288e3065423845338bc6177414085330b1117ce3058c488be317c42fb87d70be61f6a2f8c7cd0f9217c43e347959122224a3c9c20f1055061e6e48186849b3cbc4144173849a05ca174c03f05d1003e03e800e8837148420d40d180fa03423b5c82310f5053e0a78076826b3afc09a460ba08a2b3a303c0f71dc112b63d387a9095a1e92302c0eb17c5180e57f88691a5117a62f487aa8c032c8c0b58d4e8bfb17f45d78ccb023232322fec76b16de046c5ac455d8aba17f430286090fb917f63cb85fd0f31061e6eb83b7030d17ee3c985fb1f76182c3ef41a383462fba2fbc6070bee1f7a2aec7d90fae18043ca42d38aba0b4c485860911710b4e30286030bfa22da166c2cd107220f4169883a8bd31ea42f487ac8c8b01147738645013122a607a8a1691430034757489d8c7a37dc773438d824203c41c6489b822e390244cc00b1ea5225e19790f68b2706b42c94893980a07d4603489183f607c460c488781ee221c6dd8eb0910737e40ad46c388c21b0a414c215105203e4049475787da1d5a383c43707ce139a1c6c43d1ba100161c68707000a3b9241bc2151e820074420476b82423772177c04d05dd053627a814d08251a4e05883c8883b1a4c83a42efa2de3bda06ac12301a909b613682ee838f00e4240841d041e058c82082c5038d14a607d828c897314a43b543f787ee12e441b488193fe07bc501487f840207e460c4877877a2a0a13cc15902ba09e412b487581e230ca251c1c30b8d066e0cd84a290d303dc60c486381ee30aa430c9e7215e2b4a0e3c1c70319217607e8df890af0fac89e478b84061e2a2c0c20f09ed15f63f984fb063e170c11c8471050619820c7c5810afa063a428c2132085213e8438ac89097087c7fb484983fe310a423ca1910873ce4609447981ee25220e7c163041a00d40e581891c4e11e413b81cf050208e40f242d9805a0b62420d08f083120d678a863490673e2400e8221083120ae0b184188f3b0e9c3ce438d809a0e32414c21504ca1062413c45d104d1dce3b98d5a904f0e9c1b14815965a2cbc79c89f2902703d4835480f942a20fc50e48079f322b4a3fbcf9915e91fce109904a8f47040c14643338f4630a41998c188fab3e6459642d783fa16b407a82d68fa73e5461247d1834a28da3e7c3a308b239946ca47cb87ce3ec44c947c39f3229723e0ca15042228722b8c56f0ae20dea3decdab045a39d23dbc4f30c5d1e8e1978e588f2301fc7da4271842e09c23c7c205146d1e360178bf08f17184c12847838d220cfa3c0c46103f61b0a3bdc45f06dd0e364408ef6802b00541c6898d02dd19560fb85ad0d6104b6192812d0471035632a80d48eef06b475b454f8066153a131c0ff04c51dd60b58cca8ee305ac664476b8662092a312c4f30d1d131607b8e6c84c70fac5ec426184c2098c3124197832e13146e547699d6a38823b3c12301da3d4a3b1ce911b691d8660f83a718351d6e0908882834302fc604419b83360684012475986ba0f9c7444757824610e416a42aba1aa0aac2bc47559b7a33a23a6c6391fbd1c8616080fb206607aa38fc1e50baa3c8238cc5171a7908a607f82288e2335c46c18d811a662f2c59681f90e1f08b4381c0311e491b867cf886921f50fce1f986a68d9334bc69a80d319091b0e0188f6a832b0c7c8204173832a05ca33fcb0b0b5a2c5220fc20d083d17b610f9092867f00c41b342ad8bda0cfa0a4c2ad02911076107841c8af30e142bc4265803a36820e3c265038d029601480a48b8b084c2e24675890a398230ac0e91c85184e10187a28bd70d74897435583e644120b8c03302e10bc6151831705e20d522efcc2b17c203ac56643059ba62b3217cc30505f116d608b8f528b2f04847a94573a16e161c2ab84128a871c8c16f44f39b1a1a6c4ad44af8e461c3224fc0291bf511be0cb84a287b70bf427c43a183660ff2171c4d50bde3b02082c105011d0b660d8898e83773e6458f415182a206ea166c2d9059a0b8c42042958a6e150a146c2c104263fb2142c47515a909fe7ae8e3c81a710ec069426b843613e2050c26b014241320e7c28304ee262205ac4750902165c05a4183a0a62c820c0c3e7086a4092089c67f0bd603c407a8ad0816b00dc01d8027090211d40b48459016a289c56a8c41002e26145a58367217a) (ReplayFast.packedGroup 6 0x36d440d868f0b3e1a6c3138adf0e162b822e7cc31161a2434585454189aa2b341ad8db50d1e43645694339871208ce2238394811708cc5fd823301162b4462b833918921e2c60f433984323aa41c59173067208842e7854109ed0c4e28e8e8a811708cc62b8313012208cc3a28f95189207b4119808b0f17421c5a3408b846634840458dbd1a611d1637d849318911bee86a838520ba1e92189cad1046708cc5ff86fb158a2cec394823b04323aa43a28951125a0c4a3a2cca7198e3834523472997f2421c5f946fb97fe2b1401a8da11ce219a47ca86fb012207b43948bf9210e36f45bc4729927e32d237dccb3198e421c5b746698af2156e20682ac8467230c11943d187a22b52119cad504660f46556884f159d0ab62bc838507361e843cf83d307a21d1484587a8846708cc1568ad486a31174084895a855b2b3c22388f310f108ce556823315a909c621c87a08467156c1a88037038608ec2238233043625444a48fbf162e07742498b1d08721f12119cad706a2156c1388acf08ba145c26a8351006e08ec223804d092637bc1198dbd0df61a74352866903da143c376864f0e5207742748f9d055a1f12138c1c316262c6c28b892110122c7411582710f150d4656a823b088e156c484895112920d441ca49098ab624247be8ad70a2e2b1c019895f1b6a0b8c084868f03fa1a6c8338b0c92130d6458d902d06d9156e86a8039070a41748b987a50ab6124c3d4857f164d091e06c8247001a242433649698a3a3a324adc95b1b7d257e6da895b8d2e1bcc4d889a4861f06b4230830e867330f410c8c59181a288c62e851708ba36fc0d8833892b339c42bc8385126b10341ca48c390e224d2373c461035a1b9c1b4408b92a22b4460f886f06c20ec47fe838b011641742a085cf19c2455c24988c28b9f022c11084f90abe3cbc8b985ce92a30d844a8895b12b224d465a495b959e25464a8836112b224d45f949599ffa08841c5876f81261dbc1ca495195922b1456a844711e723cc1ca4949959e252465a88711a3d25267758fc9198d154e2bc838521aa0e6c2a94351962e12dc788820906a22c72479cad3096e3c441048adb06a30d440ec891487af124c73b88f307ae2402189cc1d06c20c4c5fc493f927e308c1b08219062630446738b77121a338a49fc92d17e60d8449ac4471ce62e92496c3611ff208641898c011b7a37ac0f68091148207f452243139ce60e2c496423395ae124c26a8dbd0a2e07b437d903d0a1e08ac4ee8233194a128c3c542338df640f428b849309aa143c1898ed7009a014411946fb88ba1bea237c38508dd24b60838871088e3fe48b99168917b22f44f0487995ae124c22384d50a2e24b44f28abb0a9237942ec85d7045621e4560492d8a2e135424984471012419c11586a30dfe143c2eb88791d2624b42ec8ad2925b27e46f18afa92433e5425dcab51632419c249857f0d4618ac25d8459124e40b2238c2f708e2061248ec1651dfd09e61a78fbf22f209e2488cb2d104e2ca2487cd3b121738bc61c49098cba1312483cc3304222fa247cc3a707c123d64138b2289bf00dc0e189270406137a450d077039d13060e18037124e080c2608e32905330f462d8b470cca31223f9c11922a11f7e63a80d319dd1e2e0e1878a8da704647d945af985a16bc605445788ae3cc46e5466183fe3032269cd8d09a516ae501822d14f9165611d81d7105115b6450816e848307b412090d701c639a2289c5ab0da513ee10787f309f6170c33044cb89963c7a233c7951c4506f608081bd1f2506a619781a884873d8c08c87de847f08fc1218644889f145481f86a70a2614442ca844f08cd14562b6856f0a2923be08483432301234e084821f0b92327470e88d31e91025e7ae809691d3026c0a1822b0656095a473c4b713f115162a289ec836f05ac4fa418383062cb20b0c1b702c1239677a8a2891c7080452a48d982323d7c7bb48c98056302243cc34f10f122a674790dd1c6521a686c86ea8ac7046463e40af9c321aac11b80ae872f08141cb40af815e04ca0edc0bb17e5062601f87fb0902083c0b181db03110c1e4548a1c81f703ec1a1820505822324183856310d2172a467c59f1755109674382c70849232e1158e92919303ec87e42bf84020afa45bc3e721d522ae1099092913f084c42882c103d2008c0b28239064a038244acf731bea3e5a37ac2151b6213e422c859f1ffe0da221bc51b1caa08b437a86731c9d0e3e2d684651f3e3fd434b838f220109fe07a843704fd1ef628d87bc84ff048413f8b62809301245db48939bea39521fac3f51f3d21ee0fa81f9186921a67f58f12809335ac81486391b1a190437f8671138601246b5482583f216dc04247df9b1e3e5a2dbc6410fbe18e2198c33103510ede2db84f880e3209478583b71b9201c22ffc195211112768868e208093271c0248d6c879f033c347439186b60e9c1c843b98b5a0d741f587910cf21a7435e85fe838f25e40e38c0a86f31d3c3df83d5079e1f5c6d187b4831f3dc4123800d1d7619b2093d05d093a42741bc4125884e049c09283b9031d218e2948c2a90af218c61e48559dba419a41ec6a50c9e403241dc02d1eb520e60008f189053443c433482381e234e23efc6710dfe363402447cd975a34e464490190c7223e2370c4d50dc11f2602a86748f57)) (q (ReplayFast.packedGroup 6 0x80c0b188a91c66096c12a853b054601a418c8eaa80c3022c09680611562279455b8fab157504a61c183e480c3018420b80bb158e00ac7668128882f27ac4f8840b833227ca1f2c39508e6091420584f486e30dc427e8b07160a378c57f437198222bc48438aec80c30184556424587060dc2030c24500c10db67668ad2848b091414b802b058702ec09b8ecd1e9a2c843178d8d0d3613cc6c9837f0a1a031425b820903b22082122cb3313d227c40a189f31dea27bc3848033147e1a720a1c9f1166627d46f786a10d9e27cc09086e911cd018609b81431562279455f80bb157610ec55d89e500562adc1de8de3008e42bc55e869d0d421a9434886b90c6e36d41f28061156a15ec0d283830cea031414983c90ff9050e0a18297048a0b0c05d802b0e263b343188b17228e2cba161c9f713e227bc48689f2848b2ccc09b8383018a279c05d8183805601744028ecd0c5e13cc590414396660a5c0a180bb00560174766862f0d36060a0a1cb3313e2050c4f983bd048a048421d844510be3dbc47b42978fee2bc2123c7631db509164fa89f713f237bc22f857f0f51050e4fa851713ed04b6045836d155a091c161849d07123ce4235812d0a420a5c22285bd1dde104c20b84590746038c216812116c610ec325865b02860cac1228623098e2192216cb210c4a1532096c46b045a04b42168b21164e0cd42cec5d9225510b61168d930c9a1924338869f20f21c2c7838c30825b04dc22285bd1e3a3bbc20981ed08b20e8c2168b21024210ec42f9081114e04b41978987161910b66c988e10c8e192c19586910d9e187c2eb854d024210ec216454d962e00cc1b4449d96063e6457f42c395920b0c235849d164a0664597449d83e615345908b1308ca12722a6c51b03e61354116804d1b261ef447090610c8e0cac19a85d70dda43ec5858b1d0b8225b2235caf103322bd2161cac9048e01642bc90d508ee116423583ab07362b1c161851b15ad0b0e25282c3164a20541de87be858707cc161849d9efe2d8a161c4d5045a2c844978931009a1ef42a69061186216e416185d70b39091e3e28ab315622af40d6851f156e124c24e8ab508c2091a24ec3850939091e14d8aba81b306b428f81f3048e000406c47d1823222523e2c7c5159d091e0d6822d0a3e07cc12347c595aa421c7cc8b0286db0db455647a98d4618ac73b44bb89762c721b6c08b026e0db41c481d100ee134415ac675056a2a9a1b6c36d159d17961c9807486db022c1b682091e222eac2e1879f0e3e08ac6c986490d3e419c3ea436d8116179456a84930df60d643d48ad708be0db23d4caef0f522be22f2c04d040a17943e28ac71dae2b523e2c7c516322c6c808849320ce145c40486a3097608ac3158b1d0fa212f22f2c205026e0e1401c857921aa1da4056839b0ff2059c15e868d03d2179411582c10e0a04bc090843b077a216c42c8f330bb2111459a47c595de0e1401c857921aa02b41cd86ac8f5301345638ed7126e24cc1f78b108f3f0e142bc840b07291c165968809165d1ab66088f3515e916a60228ea7017600ac0d58f0c87df07f423284d506b601f4026890d1b6a206c34b868f0b5216843798d8d0d3619e438290010776125c7a886ad013a04641f7478b9d4e02ec72f406580ca19222a0ce771fb2419a1b7c04d06dd022e0208bfb011601042a0878b168e21b43cf8c0d183e1e9627e8a228f4313f4540479f9fae45dc6248c1f18aa2f9462e822d009a10e4305478b808215045a3824d1d52316410c8c0d189231544868c3c8edf39c41c481d10e8b053c1ca454195a2010604580410a811b8628d86e08a8315042cd8b3a8b9f0134305459b97e62fe40cc8bfc8a832b1459d859b072a10342a082210edd10364bb840d06950abe01a81d1055e366a2cdc3830a8215561108f890126007408088408a832fe410c8c0117e22fdc4868bfc86930e0c0e890c7055f01dc06fc05500a615dc33a404181160ce402080a7042a21c40838e2b055e037c1a48541167a2d3426a851b222a2d0a2a0cb9d17262dfc5ca859b17310d264ff8a01141e446450240df814e07b4083808f004e38ac2238541045a037c0228ea709fa19246fb805d0172055c0ae81170656420428d8c1281bf15041168107014e07b4047801b10e238ac50c8555037a037c7b781df145208b428d8349114a21dc53f45558b9e0d245508a3d0aaa2a422e7ca7f150628cc2aac70b024620f22a0c2af020e38ac4388c05014e07b460d8c25069313544d8881a855f21c422381071ff23d3c8b48107069e155422440418082022a14bcb31164e06668b78daa80830ce40208aad13ce2b3c56488610e463a9a094cb0309fa2bd2020c44706720e541c1819900820e6409482af155e279455b8abb157e01fc1f6835d052d0abe4f38ad3158601f456683ed06b62b3c56b829789aa37ca094c39901fa25348b440418672111c0cc823b00d62ab422383950706010409489e683330d0c0848e1d02b245f406483971bf104a6223839507061504563802b159a173c0948acf0e161a743488ac31f9e0e8c50883688253111c4988ae101fa04a486d86271f9e3cb42f185c3055e2cc41da85fb073a0d2414b81991239173e5698acf07da048c1de870b02fe1a84367842f0bae2b6c1a78a7a8a832b5c22384d5158e15042e781fd159a) (ReplayFast.packedGroup 6 0x3f3c0d085610216076e1da854709163c420e9cc1101ce30241ad807d17b6302c607870b02460fb41de86a10d3e05cc35486cf0a1610ba085c16d1a01039e223838507290346045806100ca034405e80e71e9e092408580bb053606d62058c1a82173d3c1248a1b0422287c50e832f03de042c0908a24821708b444a90811452148414c40e781a204dc06281db01ce09240e9810b036a285450f8119112a20dc51442499432301404e8c0881cf04dc06281db0492039c0e9c0bb03a60a6e015804503563c3a0e9cbdd03a6306a073c0e7143906d653281d31461039e50d8a15045a07bc19780e7036a195c2218299842a3c745164249827a0924602809d19e6027409f8c7884932954529813f145d076e7fc8137025e081c419809301c6076c12480bb1ec21cfc3a18c31023207f443e4249942a287451080d31449076e09e8a191ec2158c39f41b5865e08b408c813f210202ec28d8a28827b02ec50c40bd870602f2068c065026e04741c48e710122415c157810b042a04dc097813d036a03440ed887d0ebd076e08c875e81a3076c618812101a222541f68c7683b7146c11687bd1c9e302c87c866c836b04dc09785fd1886146c3b2413d9832306c09e86c91842243460e413d8fbe33aa08ec387017b10341ca4099865e08b426a851b03ee1ef412490810cda19ac33781210232047c08e86ed0d0a363435986b709e202640e691550a2216942d085db00961c9439386810dbe1ad415d849b0a5614b41e08677017a0f8c1f08299027a0baa032c1b500c906ee28f84d503ee21aa0dac1b5169606d410c9077219a06ec7a181010f2506ee59f851f20ee04dc10581bb169a07dc5a041bb841a03143fa41b581b2433410c81bb03b644240da809d144d06d65368c83005a02ec0da41dba0ee2a146928d3d017604fc8848c8e827f0cbc08c80e7027d06ee86680d9221208640dd81db013a092e8438a2083b7074c518883b1901074e09b8119143600b40ed85b28377306c3c58a1e827f04fc7cb40d9a19a03640dd822d04963a9c3268671053641dc6a181d31d3235d214dd07703a6319c3de8c32849741dc53c8a8f03a61ef455241bb8432308a06cd0cd01b2147c1169077210e1e2c0e99109152228d453981f702323f6a06cc2192212307483386a517ba193c16f4065837601945a580d903ae2cf459f851f035a04dc06287ef041702ec4fd40d981b200d41058c1117362ec488c8da117a1082e01a80d9012207b41058b3f168a092c6d088308497124c0d6851f097a1b94371865d0d3637bc6cf8b4284172e0c5c28dbd1b422e3206cc13701b2075c1058c11173628340d580bb2161082e06c803d04160a6c28f81ad049602ec70680630c6a20b4338903b1741092e28f803d140e20b45018881065e092c335869b1e56282a14dca011c962e52105c0d913fe2dfc05d910f170a018c762905281b32d2c06c820b0a3e06b486a8459168a0a6c5a4420b9ce2415c0718b55172a1b6c5cc40d99ce2415c0718b53170a1b6c5c44065837603642bd855504160fbc843806514410fbe1f78a1b081720ec61043ef94ca383468f420b8416294c674883b19dd082e50c80658176443c0328ea681b300d46d081bb0aaa39c40489057021607b406c8c110416319c1f78d4f0fa2325a1f7d1190f7a34f2105cd25136a26cc69b8d2d07de306206cc20b0b1e08b406c851f035a421c205458f84161f4c1718c1a8417163c8438d07041633ea2c7ccf10eaa33aa2aac9590aaa15ee608857b0b52289a2aac54d0aaa421c27e8a208aab15342aa8c1c8af729b46968fab1a6515567068f9914d515366028543a10e302a29fc54320cd102e3698c98837715540dd8b4b1f2a2cf4754835910623fe409b80c5081602ec1c588008817283c5018a0503fa0b8e28b803305c506ee7ca8ea91e9e3fe409b80c503760d641038d9d004e102c6338a2701761d2c3a181fd2215102e2058a2901761d2c2d984611921102e22f877d03fa287405d874a837704dc0628359040e367404980270202286405d874b0b66046463c85ef182506d608c85b282e720f4833409d808a14fa030c06115720274045414388b20aa204ec1bb165101860458061155a02740a1817308f6153459981b482e70f440a1c173073205cc04e8142858727cc4fa81d9030e25a44fc414382860b0c016853316263e6458b417382e62ab20dac40b1f322c0c58b81b51b55102e20589ea8a9b2ccc4f88aff162614fe0da8ea682e705cc23d809d100e27c429f8b208a4b18bc4f38edb159905ce0b9823b07a105ce0b985248a7f20ec5894525813a04dc062902313cd12763828b2088d742642638e3282e705cc57f884f160905ce04e8172819702ac065417387160eb401f81630d260e4c4a58e93064608ac235881102e63f842fd8b35166e2024593446b82c6080c01f8e8f1c66096c1b5909900d2202a04ecaad013a2b3c0cc8ad2813b027456443e5a10e0664596420b89aa14946e080011f821baa04ec03703860f94105821b04b609540ee8f1d0b1e44a4115842d013a2adc55d8915158110b61428f10813b129c04e8b2112d22c9a04ec04d20ce1a94327809d02422cc420bc51d0afe14fa105c20b07cb070c01b83891b36439c02a82b4841702340e18037026e04b61c280770042031c10584c0811b08ec04681c3006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c1f382d5159e2b6c0bf89e685ab10cc1f3844b069e2b3c4f382d5113637521e9c153000a0184563823b00d60f4c46083b1089e119c24bc2092135119e58c86010f562cb2227c3e908660fcc56d851d11da0e4c46243f38866112c3d743e99642199458b43d380b2136c1c28f3921aa15e401c9173024e11646e482dd09120e6c74b85dd06760f4c40a8b23166a0ef42ec88ff1166182447e43d3877614742bf879b0a8201d459043bb964e3cd4598434d8a3a17d20a9c00500c20d340a983bb15ae2b1c26a88c100fa279c1be8b1316420d6c23283e709850eee03e8ad5070645cc1dd89f7164a2cbc59b83bf87ce05fa1ddc4d513ce2b3c1becdff15a5068e1ae823082a7099c46083b106fa0e248bb81d1072a01e4684814f02a6052c74f80db122e231442288ad118e17e40d1437d86b21eec3d84267870a15e401c82ab22e601e46cd81d104ce1f221a6c061158e0d341be437f8a2e23c21becacf166601f41be89f709aa1d644f9437d9bc62b5a1a6c4a5158e0aac46083b1159e1294030835d009a419c34e8ed716360d3428b844b09750d3637684a506b201f458d902d09aa26941f988ea84c3233c81242318b46138a117c34d0a6906be1ae807d07d603b47d18ec90c72363433c85090e190176017807d20b618e4026835d04c218fc6dc863d1bee1a6c6c681fb01ee1c341be837f00be39bc02e822f046215c41dd83bf07a6125c0d79003081218b41f485128893013476b816a885f01f41ae8f9b20cd10368468f9e881708240f28f311d450ea628e857f1d950e961d283a9089d0ff68838daa87df293c521908714910f5e4ce899b199e209465941a18a3a15fc8338d2b0bb210e4308417982f234cc69b8d25121a34b20bcc17903410ad66088a53210e2962091caab21522a4a002c3f10082001415a83d707de0ff420584fd17e6306c2238629184a3c1c61088910c0e401c09183a31f9e2f72205c429094a25944b183c1014a3c1c23343fd9432287c50d822d03e21c0c51043e3a052190431c86ff07c50fbe1eb82b5000a0fc402083ef07fa102c5f984b102523002205c4fd088e102c6128473048a13d477783ab1842378461483c311f63072205c3530c721a6c61090af18390ff66028ea70c921a7c60790af18150fbe50c8a171246247c50d802f088e20945148473048a13d41d585bd1bc228941e18a2111f628b21f1c4d314490f5e15a8005094a0fc402083d702ae0bbe0b58bf682af10a4252844702d6287c61f8c3b05de04c48578be101721a9407e864f1f1a055a1ebc38304662fc450b8bfd1dea30041a986390d3642bc5fc433983fe18ea15ac00507e2010415a83390f1a2fcc4b0895d051220946008f3917ee1c3c5fc43c1980a304c4b2896310490e5e144870f19ae069c66e42b5800a042e0e8838900ee0e5415a844709a10016002810b072e304461184fd144d0e5e085800507e201041cb802906de30147068c1c872f28648648a1a85a70b4c014836f180a0bfc612436fa21e0ff2169ca191452286c22f84e0852b294c52f8929124a2092085c00507e20104085829505a62ffc22388d318be313461983bd05de08240fd877917d21e241e442d385a6285c7068bf885a7111c25b83211c1a312c1698c52864328941698a2c85c72a3454982d38bb210e428e82d2852b001408583f100820a545138c6706a618e434d8c4d215e317a14ac3f1052a010215dc2ff18010a5614a8e0d05630bfc6274295945207fc22f836f1441042e0858ba917e1042e1f8804117e2302c60890670d3a396c7028c1120ce1a9432786a30c56111c0f6818f02163c741ca84f708b241741b583d70a3a305a0c7c44702120d0c70e815922fa032408b82b11a0a4032085cc070402304a075c8e314bd00161f88041000a03ac085818f184607c4626870f188109264de88251ac505e60ff845f214a0b8c37581791a3d068669386651a5d063e0c790871e4630ea0c7cc1d009a3b5c60d410b800a03ac0738bff07e2010401790d508b24174085822d0a3e06b4144818e821715e41c2839b020732d479a8cb881d7153460840058216001407587a302060fc402083970ed606840b68ccc83430fc4020816d199e07fc85286eb0d36419c66341038f4600e4081823b00d606841c290d50ed2115430c8e03003e0c820d0c0dd034103ae002810b07e20104075824903b60f045fb866517f1076e07e8447134e3f3c2e181da84930fc402082eb03a703f422389a71f9e15841da911f052a0c8c1a7844921161882075c10b07e2010416f80e717fe039c5fa8c0117f207ec0e9400582160fc4020800501d63c1c1f88041057605b4424824881d743b411d806b01d62ffc5fc8c01053301340ff877a81d704241a18039088e0e1486a81a102b21da419284550d19001608583f1008200145ec829901d60f060b58ccc81d70f8407583c087c332fc3328cc0878307ec3618bf685d705b45fb4299870a43542bc905d07360a6216fc79f17550a665ff8bf91e6a2ff2002c44701ce0a6425b800502d63102002c00505be30c2002c1fb000a1e043328604800b177c5f08c3b000a30fa16fcca1187214742bf843912090a6614c82bb82da310214cc16d185607ec124cc3b1886074e22f836e82170fc40208bf10216074a0d0c039070a1da429d8e96821703f422380e7134e) (q (ReplayFast.packedGroup 6 0x3761f3807d01ba307403e8dff09aa309206eca6714de387c3a640cf80fa43542bc8f3922ee11641d18c29019e308406e8153030234ba0a9c3e71852176421c807d077a109c36585eb1849037669884d503fe14642c540cf99da33bc6758cf108660d741184073800a01e400a8073045a037406781391431033e0f8907521920c0431c80cf151d052e09c82b481bb0aac06e9075219218e46c68dab189903766089087038d01ce0028079002a307c03989a901ba052c1f3843302a600bc1178a671a5a06c43b3882f0e5a31fc08b80e30b06180a117c433077a05ec83390af14d905ee1f3869d0d42396c367905b084e30642eb85d91852112c2df914e82a730445298ceb029f10bc23390670a1612ba0a5ca6b1a5633bc7068d3281bb26a406e83e70296053c69782ff1a59053e03e870b0eb21a9426a86371a6e0b9c537414b982233c48548cea81bb0b4c6994073983e0e1486a8579007202b42b291730b0e30a421f80730bb230741f38467184501ce695906f1a650056030814b002a01cc5648061029e09142448b3301ba0e6c1f3843302a6177427e89f113f20ef42908d4882a709141d18473045a0e0c22584f509ee167c2df901f1b52191c35f840301c612a488f81df1145053e59980dd029e04ae6d487230255053e4f884b1164904ae1f3835d215e14c44fb40dd89fa27ca039c38300fa43542bc8f3922ee11641d18175029e054c0398b21164a07cc1e640738a4208b479c803906ba013409583e7077a176430584270d961b4435f86bb0a6a183c49c893b15c630d406e8072825700e402c84a500fa24bc498881500e607cc2d189af1f421bc41f58db915c21024162812b14c1054e03e8b37166207cc1f38fa106ba2c9a0a7cb03160e2bfc0bd84d506ba138a00ac14b00c2053c0eb801509fa075c00a8b051c1a2bfa00ac9f313d627d41f38433035a147c439844b13f2176423389f0800f001c00a414f870a43542bc905d0736053c1168395089642dc0a98261045e2c8a130c38521aa41742bc839b029e0e5422581530a4242dc0a982d5165a0ef42ec88fd122e22920a9c3bb1669053e5828aff200a3cca0a5c06115da2bd40a589e91d4e192434f90af15e1052e57a843307ce01f41c290d50af22bc41d1839b06ba052c79c917715f2437c57d414b95e24174356414394a60a5452f80270286138209cc02906dd01e600281530272098425283d302d601e2060d0c11f22030203cc079092e10a46048c3f143e01143b38c3b17c20174431407980f201f461f8a1f187637fc26a8c4280f30e2484d917703a201e46848429072a07b40a7814b0862036c6e980890c8218fc3798db907aa0f9c2028c430b46311a1eace2d1abd0f4e13084a502d630f21dfc51d0afe17643eb8fe70fb5098621483d3077e0f54227847d08920e9c62583e70866098223ec47d188112d62e28f1088fb311c61f851d0afe11e42ec8c2b043e07643448f11098e2462227c5ed089e0e9c224871d0d32190c82d8c2c889f310461d8c2b20ce296c82d43d5982230241d3871d0d1e1a6c8338c0a87a7303461e882902d50efe0b68c0918820bfc62143af82da355a1d4cd4b017e35aa09cc153000a04e219dc07d05c6048c5488a8d086215fc28e84d50b460f9c2ec83218e6a1a9c395860c8463135411842b1809a01f45528321153d048e55183e70245099e1f390a882e7124c79988d707aa200a09cc23b00d604e40b9838322e6113c13382b10676011401791730e621e9c1d483e70a0218e4317905b1fbe021470d8c3503da12d21d4cc610a32319219dc07d144228a4512804d064313543ac42b18f4e304c28c8c1682e708ec0358139067605cc158802f0642313451381af00ba2fa42948c32864305cc158802f06420b9c0d88e0d0c6220bc322872d1cb6045c11585f30e4216ba190c3d314420c845168a25086217641f384668563304460590670d3a1a9472d864f1c0a07b450c8029075e36920b9c1730562304460b8c13069b14642bf85a30fae427c3ec417388960d3c45e825904b608ac0f6834d02e60c045134173805e05cc62784d508be145c7db8a2082e7419c0b9869d022e396c4ed434d9822304c4048c0a85630ac46268c6b144e0efc62f42b18562419c249869d0d461a94376862b0c6e0b9c51683a90a4628a219dc23b00d604e4133838521aa15e401c917321060b74244839b1d2e0cec2ee834d08fa314c2ec85f511be1824458447d80fa01341de8759119a13fc468434d8bba0d342ee8d850f36079c6ed434d869a319209cc47d097e0e0c8b98139089f0914761844f1e0904e609c87a709e214246b585191add14262798c590c720d4a278cd0f0a32344a09cca9902722a7225fcc0d097e315c7068c48897f11f45114299981a315c14c82ff1c1a35aa14cca8b05322a6223ec267070a3ce486a8579007245cc8418395024e11f416e8489073610c41d98e970bba0e7419d84bf09e21e6c6ed8075109636b46b4822b0b9e326a278cd7f1e6a35ba25fcd77069a35ea25dc9f10f5627ba233d067077a394a1f9c57f097d0f4e225834f117a08247df42d5877608be28e905e830308bc4d74153800a0184563815307a60b5446083b115a60f9c1f98adb13ce00ac0bf8b13119e060216acac705aa2b541c18473048a45cc27a84f7089f122410f8ec685ab) (ReplayFast.packedGroup 6 0x5840c581a500ce0d0c15e80570206178c05985cb02aa1e6c071872d0247048c55440cf84b6095c0d2822b0c8902ae0e081770155030605b847b007e14cc10181630d2607740608e5706e611ac06781c101560f742238c4902e6315a067c163040638cc09285c704de08ac05583dd088e033a092c56b212a0f7412884470456033e62c8c491012315a060c47b040600fc0b186930182120c235836b0192070405583931015032638d80ce8183058c101853308f600fc74782e1031a0acc77680c102060d0c24689170192111c442879b18b903261a185fb11de3172055c0ab0191040e225834f064e2772067c203067a38ca060c3430406095a05bc03f070a43542bc8483038601dc68484c106860cdc74b853d05ba37f422386ab202a056200ac015000902a61688188802b005423d83d0802b14cc00a806080bb112c13c4015802a2b5c56784d500fa0df200ac47b002a01741a18217209d005623d801500bb27d44f989f704ce27c200ac38509bd0016002800f002a05c406080cf020602dc02e80a9005e04941d38787110e32d466088ab072d049666383fd196502a66658cb905121c3c66b405d816e05c4002800f002a030408180cf094a1dd405483e702d6331c523805d02fe32fc2f68cd2816f05c4002800f002a0304081802f019e02dc1eb8079180102de002800f002a05c406080cf02a6040a054c00f000a00541c48395089a074403b8d0909a219d405b85770c2e1874054825904b6077c102810d17ea044c1664103819e32ac65380310f0e32a2067ccdf027232dc0cc8cd4818305c400a800f000a2fc45fd80c108e6091479c83a31dea040c27b888704262fd2060c005001e00540b88bfb17e203040674103830232e2067cbfd180201f426a8a171bfe2fe2060d0d50692030466d83fd1979030622c84e117e501ce1ad807d09aa103200ac00f000a05c400a817517e201cc01780c119c633343c38cd8818300bc86480c1196632e43c38cb4818300bc06083e70866033c66383a7204a221c2cf909107c1033e017878720ce033c34e8e5b0bda416c65f40c19996112466b40738182049200ac17517e2040c0bc8bff029e005403941a19e22082422b414f805e06840a78a49008a06c48938767105e038c07b8bd9022e160c660414f88660f9c833814f08ce1a742ec8e5b14a2416c2f68a44834329347068cd682f305d45f8810319c2292c7068cd482070e1486a857920ba0e8c1cd81790206338c66c8887198605ec1fe8cba82f70e141ca85ed0899040e2bc839b07460e140818395089a17b40bd8cd7110e33020bdd0671e661a741de8e5b20b630c20bccce119be3cd466a417582ea2fc2081d0c9020505d615d8bfe82e3003c5624153894a054c0b58cce82a701e45fb4139894a1dc2092cce119923c8c65b40cf8892334c28e857f14221502060ccc90892335203cc3a702e101ce65a813907dd00561f78e0d09fa32ea007c00500f2003c00a80c100e6033c0928153083a04948698a5d033229620a9c0cf024a10748bb8125074e00c40a983e70866066414583c11a1631ec29485a719e9054e1d38031045a26b44d58d17104a148421f8d1506620a2c3cb4125981241d431c8d8d1b5630ea067c0cf03e2049427e870f151607c438791771ace07c438781a71add049611681531aa645dc6ad85210bb20cb2067cd0d0332340a039c01500c2033c092807321a612ec4f9412580c204941d3803302ea1e1c5674175a2ee0e24598852107622312092c06122ee05d458b8b1d0bb2148403083e7045a2c4c7fd83bd0c16109c56e86d10dfe1aec0e6860f163614a458540cf95ea2bbc1f3843321a627a48bb8ca5193e2bc2060c00500f2003c00a84a502f6307c0608125019d05c61ad802f09aa07fc23283f4824b306c01789a9024a1e1c36b87670c52180c63f85291a5d04961d3802f14d634ac36b9007035e18a4071889119020a3469a40cf99d2294c4d189a1074e42fc74d40c1802a05ec60f91771852049460d802f02e211e43c38c19019e34bc060852918fd030621f80ed018105c61d3843f1d3a0a2c34c8c810c86416c60c80cf0a5234d2067c02f019d04966748cef00621e1c675401582f20054092817103e243248b08c4082e3150c6084125824a30340f88f230e1e35a2092cd55219233f200ac061002a0e9c563803303420f9c2198787164600cc1ad807d035a147c230817106d2130c373830f0d1e135c26c856f092a141c3578125085506861f48b2c802b2bbc58b84331632147c1168b13002a124c22589010942229a0bcc17b1836307c6028179074e00c474e86970d1e1a5434c86bb0d3636e432181c720b60f9c2198787218230641ff8d2d01c603b42cf821318fe0b04184832b068e068461441c79a66419c695417982f230120bdc06116062bb457e80330f0e2bfa0a9c7a119f9033e0ff8e5c80e713f44f7401596322c4c58e81ad20ce124c1f9400f80f2001400a8073019e08b40a9817b03e206040e383e7086641d418086390c7e003c6dc8a29048a0e8c78d8f04838f054c3d2418183e208b483a83010c7236346d58a8c82f708b40bd847314323bcc180417b828600a41e04153a1aa3ce422c84e1108641d431c8d8d1b56313a06ec3fd1ae5033e039800500f200540678c051842307c21980dd143630741de817b215d))) (q (ReplayFast.packedGroup 6 0x4dc00980bf01160fc402a84d5001e01f403383e7165a244422e85170d2e1bcc4d784e9166216b40d18c3080ab004c035805500ba0e241b083f107621e7202ec3f109aa0d6c03e805d07ce429c354868f0d3e209c3858b23024a34b202ec0fb00b9015609b800f006e015409b808b00d6004c07d81370116049460e870b0d3a030461140fb824a1c440e3869d01831a44807406b8026135409b800f06b601f405f8bc701160fc402e83e7214e1aa4347869f0e1623d202ecb21165a215448840138026310c00980c100d628a46308c251d4e192434f90af189d004e02e80c1002604dc040808b09aa01f450f8c3f1bfe30ea009c13700ba0204045803d00da0d2c40c8e3101c607b407d8383055225dc22c83a322e6135403e81811f023ac400986c50d7a1bcc6c485230d162fba07dc05d103207b41a580e3007a38c403681370102022c26a80c100fa01ac07d80fd1bfe05f41e5886d221d05f660c822f0a2e34b207ecc3101fa224c75340fd9a66145c11740fb947208c453390a914d901ae754805d826e00546218137002a030402e806b143e306c11681f90601017602e8137001e005406081c50e3601ac07d83f101fa00a40c385d102fa0f9c21982bf093230e20becc311412358207eca83070229fa07dc06b026e003c02e81c50e36129426a8169002a030407d817d0052061c07e8d3b1ab61dcc100839e81fb111c07e81d31872146421c87c681fb1a7413090af01fa1f320c3c34f1f7e09640f6830282fb04dc00a800f02d212940e2871b01f629c453f870b0d3a457c0e940fb93762a0c4dc81a7186101ae09b84d5002a030403e808b162e27bc6ff8b1280bb135409b8015018205f402e818f00fa2c5c4f78afd16320f9c75386d5074101760be83f1026e003c00a80c100ba01ac10b81a3030e06bc12f804500521d9c07d8be084bf10cc1f384d500fa2a1454485170b4617642bf8320835f35741a68d608347085c1a1844b13ba1c6c11b89e080d701740be83f1026e003c00a806b07ce10cc0d185d1057e34f461c82030b4615fc0c387dc83470f9c22587c7057e1c62035c4d51aba3a54618405d82fa135409b800f002a01f458b8b1907ce10cc28b81a3042e017458e81870b4617642bf860d0e561a9c39c8de10e750176219823b00d60fc4225805d0e66038c4608f808347145c09b8015162e10cc1f383f109aa01f433f8b0b03462c742e885d90afe183439587370d4d068e1f384d508960d3c45a8733214e1bac35e84ed05ca10120bec0c1026e0054045817d031f287c0d78c1a82fb05f409b808b001e005406081a3042e063c1c591730752097c6a8418f8e161a94327818f187909860148e8084bf111c13841d38dda396c1008e851c462a220d1cc3b09aa01f41ae870b0d3a1a9c1f68be103a630f20bec137002a03045d48d52818303040be81a3188645dc3b78fd7026e02040459027008631842198c25045a2fac3058c6e834705f40608c431ce6062e43682aa82fb030404881ed1ce2038c01a81051fae04dc040808b1ce601f426a817d22ee1dbc12f818b0866068c61d83e709aa01f41ae90b31fa21af4487418b80fa3534646818b1861097e26a90d50af211641d181811d621b1437985231b2e30a20c0cc310b5a13bc3788db90812101c21f83eb194505f609b80c10102022c0488e7101c600d40828fd71ce63e540be8181183505f686a8385055605f43a242518712439a0d1c4d507e2347c3b081a3185103061288137001e00dc0608055839645dc1c48d91004238dc02a85590ce9030609b80150182306a128c137002a310c09b800f002a094425182170456426c61d88091881094609b800f038600dc49382030ccd092603e84d50b5a0e4211fc4651f3e07f489a4231845a08c453c880914e508c603e8e550dd61a6c11883eb146a419c51d42319c3e2882117c04500fa13542d684ed0dd61a6c60e83b920ce320a0ffc4750b01077e018835b045a01f475383a1060208fc323864d0d221bfc1b383a50e3906de26a825e835f00a41d089c10491069e1008588830301f426a81811a7a353c647818b809a0ee20c0c22d101230ea0bcc35d1be505de2f3875a82eb324c205417383fa0e3a0b0ccf9145101c601b807082b305947984155805a23220a9c459094d053e28f854e82730f3c74e4125806213840fc845d0e1e27244e58824818330ec8438c40815300c443f89df1845019e1d3835b098619e422e868f1d3606da00ac005002a019c05440b790fe388a054c47b015211ec05b80c1024711ec09181250052319c4c28981104904960918a2103322a7a091d087144200a41d040c19846286c60e906709261a8c3528c21184a1bfc32784d50a2e42a428784230e2d02de01f847b02c60e1486a85791c6e1164241858d016e0b7424483b30a960e740128e7b0182138462780c9a10e319a060c3950896221461485dd0f360c6418b8e16816f111c1564067802a001411d806b00cd02ce249890280cf058c1018533018211ec01f81dd0d2602dc03382e106e6120c23581030192069405580b300520de41fd85050c8902ce05982b1189902ce09184170675019e05b803f02c611ec10181dd0a660fc424482dd213a0ba429b839d00ce11ac1b581030bba172c2f48c53216a31aa033c03f02c600941f8848908f6080c2998e8f2072) (q (ReplayFast.packedGroup 6 0x30aa09ac01500e6005c10c80fd008a03446068247187901ce26a800f002e03f404581350432003c5fb8bf517e20e9c10e807304c6024a09ac2190b5a2fdc5f883a7047d03f6754801681f716b407a844100563d3431886bf05ae06fc204401795ae005400b806700c2255c00783f105923d8458b4017802e005406f806681d30e4c3e340df88f602ec02c800f018a1d3c28b8ad480e303a446c4017802e005400280bb00c2003c02c80c50e9e255c02280710a4a13cc58940718706001405d804503060a5a00bc00f002a0164062800501761d3c56a851715ad005600b80150432279a00bc015038600dc06f8017043201841d3800f010603f430a821b03ba096c3098b8b085a01c40a980fb06c5020e0e18037010503f600a801706c2023206fc0150432019e0078ac4802b005c00780df01fa005409a83a70272110403382211f12024c01380e30de9019e50c8a2908820e9c1f88f9f00e61a541f38db91b2a29d410e809301fe019a09cc00f002a285a09ac00f01fa037c00a80d1144503f600b80df13ce0e240e8839500ee03f4092c20908d103f603083a7000a11045638ad703a20e24684807709aa3e7c03980ab0d2a0f9c6dc8d9518622b8417d814920b1037e00b80df01fa0e9c7ca812504423e24049802706ca038c34a8db9026a110437a4135874e3ac40078a4c824b003c062836107e20ec41d38359024a04d451380c508c220341bf8160826b0d841ac813d14be17bc4064125801e285a07ec0df01a23e5451140fb8d1e1a6c8338adf06c2110478885c517562c342cf80f50d81037e00b8ac7190e1a3c34d8ad520ce2b3a06ac35d00fa1f2a055c0e902321b3420040a58f22191c7de40558b5a0e1c81887cf06e5005e00b821900aa279a041c3891b36037c8734055801e08645668053838600dc0964017802e014c50f8ea913cd014e7ca8acd07e2003c86a8579070a004c2b282dd213a0ecc1a48487073a0e540bd844d022a09ec01c82091756186c12b825b046e0544029802503c20b3c565401780c203447ca8ea9150100561c482ae80273ff41a4846e801f04dc02a8081002a005c1f883b101060e9c052800f00261fec2ff904106461ee43d985030f69020e052813700aa02040078015002e0fc40098ed3015600a438686471cb6020c0408857113e0c12055c0ab026e01540408015143d02ae009813700aa020400780a5016d02a66ae83131ac10296009813700aa02040078015002e0fc406780ab073245ea02ac017014a04dc00980a910de005407d804500aa0fc482082b701fa0b0456490d3060a035456e40fd8152004c107886f01f6015402e802715920e8414284f6814b04dc00980a910de005407d805900aa005c0528b1681f7004c054886f0152279c00980b700ab005c009813700aa01640548219073200548bd805907e202ae82087fb02c63c4411b85f7024a02d4160871b026a02ac8684055802e0fc4009805506c202a410c821b0732033c8bd82c2819f086c0e18fbf0d12049202ac013026e02a410c801500aa27ba054c013026e09340b840178026136c09b808b0102003c0b480fb002e033c07e80a903be307a054c0fd019e02a45348a9503322a2a07ec13701160204007801303fe111c06780a9026e022c040800f002a03f40094125a0823c443d685f6819f004c09b808b0102003c10d80a901f600c400a80c1073245ec51180cf068641040b18f110bee10641638dda816f00dc05b805c81f702a409b808b01f604dc040800f002600547698a1f0e1a192434f90af187503f610790410ff6058c7a3831f04720a4c14182a509f611fc2c6838b123503ee09b808b0102005461f40c187322ea2054c013026e022c040800f00aa02a405bc225006e058c7a3818505f217da054c013026e022c040800f00aa01ae01b805d841e41043fd81631e8e0c7c26540558436070c827871b0c25004e09b80550102022c054806b00ba004c51489d1189d02a6630806b80ba004c09b80550102022c1d3835b00fa135403583e71f02429c03986a701c61a3c34e8e2b1d361c2c52c406b80aa21b402e8013026e0154040808b074e01ac86986e114b901ae610801300aa04dc040808b00ce03e473e4067874e303c20d807280bb004c09b80550102022c01a8e711fae0414071805d18c2430435e869b0e16313a02ece7101c60e9c1ad807d09aa3e04618841b0491015602a801300ba019c035803101521e1c62740a99a6a04e46b9406b80aa2b5a033c05d00aa019c6128199189d019e09b808b002634d46bc84471ae6067c6d5405d80aa004c0b68ad680ab04dc007801306b601f426a805500ba01ac054803100ce429c31c868f20523a6c50d40a9802604dc007805500ba01ac1d384d506b601f405283e70866429c33d8fc50d1e1bfc2cf85a30b5a3a6c4fc89ed13d6112c1a39175039902964f990d3160501ae0098137011600c403580c1002602a403584a5026e022c26a816906b6286c0228db712ce25ac5ee80a5016d030681486410c721bfc26940b792f602da054c013026e022c01880a9045a07e418083e28153286c09b808b002602a460f8351184501ae09b808b00cf308411681f90602289202ec0550026135409b800f06b601f405f808b074e01740e2871b00ce10cc85384e30d1e16b474d854480cf004c05f8ad280bb) (ReplayFast.packedGroup 6 0x45468e873c80a71c34877805280ef08140f1825305820bd4179881d0fd21f9c27287e280d30054033801f01760ce46084057899a0c02029c6610601010e00a8067003e02ec01482ff1d9a303a00bc059002e007a01fc01f08f6005c033803f151e3e6454f403f80a6007c00b8a23001e007c0b18017007e0704065820308f607741d688110d26010a029c01f007e3a3c24182031c66058c00b800f00a60f140588f6700ae04e41418235220609da029c0c508f6080c01f8e8f08d60774021c3fb0926288200bc067001e010c00b807707e2110404180370386080c719892702c60774235805318ce4104135825b04ea0bc415180690c32186c0ba8749079206441ec4077802e010c00a800f010600dc0e182031c66077402980a918ce410425b82f104b5014e1018927006e11ac0e183f707f1010e007805309b6020c046401f8086007c00a806700f201dc04b80f3088202e4052802f1f9618fc6dc80eb1756167c20490b9074e2a0a075c16b150d02e622080f311ca3044552802f1756167c2648a9e812f2a5c54c8ef501d501de00a80670102003c04b80f30882049409e802f1f9618fc32d814903a20e2403b8d09017205040a283b1022e0cac68d825b021e082445f8752829300bc7e5863f1b72196c31c8d8d088203cc0a48209175623a42cf812108120e9c6ae41499ac643046c0413d888203cc60881d1071201dc68480b9085204f408c88990ca10496079857906920e8c60886c7005e3f2c31f8db90812167c5d58d80812f00540078097029202a40e8838900ee0e540928c58829315e41a48d7d1ad208240bd8d770736351c1de81fb0ef1029652b83a70d8e297203cc0a5003e010c03c8a19002a019c7ef84d50c7222dc51240eb82d62a02052c01f0086288c03cc4d5002a019c040800f01d603cc22082db014a07441c4834900ee342405c8429027a3f2c03c863f0cb6050408b8d1b17c104f622080f3010210a47e5863f0cb6050408b8d1b17b5029600a806709aa003c0758c111fbe01e431c88b7014a3572075c0971fbe18e431f8d8d0cb603ac0e88389072a01dc684843101721fcc0408be51a36045c0a49097013503ae05280a982d63552052c4db0555025e608834902d633f2021c01f014a010c00a809702d612dc10481d91e0e3bd40858a89150629c42ec81fb0f0901360268caf1fbd025e00a8067021628a47ef86391b1a28840268f591449010e0218f07096e007c00a8067012e05ac0544097951e2aa454f8a79009a048404b838c8153082425b81d919422eac783801500ce1e7c05488751aca1d740bb4043801e0054033801f014a05ac01780eb144e3104017803921aa0e143b4806f08aa21d430c8e030086165c62f40eb827a03ac51d8f55151d04f66478f551a9d03ae1c284b3025e1d7a052c01f1822042c50c406f840a0b047f586aa803f03ac00f806f002a029401784a500ce020400782091e222eac22c859f0abe1c7c115812d027a2bdc07880f3063617146a0413d9a9603cc2208ee107ce3532052c4a5002a019c1048f11175611642af871f045604b467d8fa91a0501be00f8f07003e03ac03784a5096e32840d08015014a11244ca86990c8616ba052c4a500ce12b405483931f3205dc6a8406f81d6007c25280671e22068425b8bab194202942af848b07ee12b42a383b507860e4c405806f102d04d610f83b681d7003c00a8067003e03ac09a80a5005e288400a806720ce3e6434e8e5b1f962a5209cca2100ce14fc50a413581020e140bd8d1d219d03ae00f82df094a019c25b8bab144a3e6454985e505c502963e18a5880e7135417f8cfd05b631e200fc01f002a05b462182ff1811007e00a806700e6007c05281351f322a8417f8a18814b129400a800f21aa15e41558eb308aa07a41608385094a1bec334849312861d4200fc073002a019c007801f12de04d483380a50d3a03ac72d81fb21e9007e252803921aa15e41c282ab0ff23acc22a81e91da20b1430c81331c06007c2ad80da80e7005403381ed040a01cc4b780a5026b2a4417f8a58814b0054833869d1cb602240178e0480e7129401c90d5070a02b40398377095901ce86a8385094a00e4056857900ee422c8044067802a01cc05280670102001400787fb1e2208ac22c870d0c8e1e0c5fb407380ce00540408005001e04d40b58072826b003c5fc80150102001405287fb045604b67819066814b0054033800f05d501ce52380831999019e00a8081000a14cc00a8081000a11ec0338029001e02940398bfe814b339467c813119b501ce28b84d500ce003c03e8bf917fa38e482985490d4a108c327871680cf003c50b80150102001400bc03f001e070c096401580e6086400b801500ce02ec02c800f018a05543a780fd014a255c61d40a5802a019c00b81550176003c02c80c50e9e03f406883b1014a1d1a07ec7b71b3102965098d4a80e7005c00a806100ce255c5664017802e3bac00b8533002a019c05d8ac700560db2033c017002a003c045807300ce08840498bf701c63a6c34a8db921822ff2039c0731dd6005a039c0170a6605c200bc01500b2003c00b80fd043203140398cf9014a0fc445f83b10e8d02960688d57076216143a34073801e005402c8017018a086407e804509aa01cc05d872f026a255c0528c0917c2081c108874303fa)))) (q (q (ReplayFast.packedGroup 6 0x1ce02a84e101ba35cc68a908708f63602038c01500de0014039807100c2048c03b82b480e3001403889e680e70054037800508f601cc030814300ef00bc1f18a2880e701bc002807113e227cc599812a80e3001402a8a2480df00546108f99183901366128c21183a013460240698d8e3082033c005002a286a031c0051516421c54b405b800a2a7c8438a8c80af0484722405581e611040908b630d8e010c325865b1ed1010e090819316c500fe37c87010dfe396c3398fef0276021a00fc1f90a3608b483e86410c721bfc6c685151b5626dc2db401b823210047bd8f96802f135402a4005802a003c00d8bf3000a003c11690d3002e022a00dc005013a0d8400a81b4800b003c00d8bf7003600540078005007a007c856803e803f006c00a800f0086007c00d800f17e20a6c2588cf8803f003c00d801517e5001600d8005002a003c0b88ae508f608b4575812d15d1006e05d801b003e015c75386490c9637dc32d8f4d004e016c0318f4300ce30f483b8101185604fc5f0406781763e3c4098c2b04522f82031c05701760a6c00d8c0880b7015c00d80bb00b2003c0628c430a361d3a02bc01b00a7005460d401f80360014566401b8176006c00f90e300a61e2c14d8c1100b6036462b40538036007c8718059002a062400d801f21c6016400a81d70176003c062874f00ae30140d88740803f006c002801f0f163a9c3248df71e9a009c8568ad4803f006c0028059002a007c013802b215a0624576401f8176001400a8ecd1605006e00d801f08f60364029878b18ae016e75380bb0c96196c3c58f8f1026241a029c47b0176016400a800f018a1d3c02d80151845007e00d803d01760014029801f0f163a9c14d86470c92192c60886ed1bee196c154806308b2304c60682411b2d016e28b8c2480af00546088d2d005603f200fc015003e307a00dc005003611ec02b878b15a9015e00d8005002a037c583401b800a005405d8059001e006c1b8405387e2034200fc015180a02ec2208071002a2f7400a8211183203d47b080fb1a690016007801f17ee02040028015001e010e23d803f8e522ffa00fc015005202ec7a68ecd093e18bc1168d23093e08b402c800f00361a6c00a81c680370e0c7ab401785120c0200ac00f002a019c00b801f003600fc0b6804313c500fe00f803f002e287a021c0e512de01a450a401b803e014c00b801b153200fc540801500ce3c4422c81c915ed006e00a8067002e006c00f803f00a6010c53b8a870ff608ac0968a7e80a7005400b801f007e136c0b68a1e8087005400b801f007e05ac50f403f8036007c00b85331452010c00f80170272005400f803f09aa145c705801b002e288450e830b0259010e00d801f002e11ec513401f8036019c05d80151196127a00dc067003e02ec00a80290036010c029816b10760b642b185b280a7019c05d80150052003c2fe85b28087014c033801f0176005402b8043010633da02bc067003e0054022816b1db60b64317869b20a6302a021c0430036019c00f80bb002a00a402b8f4d1d9a18bc34d90531a99015e69e80f11ec23572021c053001e01a400a801f094a05ac029801b00ce02ec014804300ae082478e805b0262208c7b0405b802a007c0148067186233fc6b08d4d03f6110c07e80e9111d015e0148d01186a07ec7268ed480a7006c033801f01760054029806f00f20814039805b00ad01ce00a801f00520114033800f014601cc03b8f530232323a03bc08101e60a7a029c01b003e019c00a806f00f2014c25a805680a701e400f806700a60052037c01b001e019c00f8015094a05ac1398f61187d014e029822b1bd1016e78884f90abe020c38f40579e4e0eba021c015003e12940b5801b00ce02ec329863a8037019c00f80150086006c037805b1e0e015a037c01b001e01a402dc00f002e007c021806f00ce02ec00a805b0412056424f822b04b901be00d8043003e0054033800f1dea016c03480579766015a034c0af19ed016e18880579ec2318200dc067003e02ec00b80150102003c062801b00ae01a440e810f00b606840f385ed026a1f9c3f285e10a061faa034c0570036019c00f80bb002a016c041885080b7007c00b8067002a3c9c14c4057803600540078d1d00ce007c05d8017018a020408a8f27093e1f9c14c850503421f9200dc04300ce007c00a8ef50fc23d8402d801b00ae11046bc40578fc202ec02b401b85820a7408b806900360382034c38305520dcc23b83b3073a038202dc01500ce1f840078017018a007c05d8029010204543f380fd189d015e46c8bea8087010c0348383002a08ec0a38067003e02ec01480450102003c03b80971b32016c0d28485011a0dcc1ba83ab1d0e029403782c700ae08ac0f584250046038c2da810c814b0054014804500ce003c4a18f611ea6046464a408d803e019c0468014812f18c43178e5b1b1a0d4c85d8c0e811b007405d808d00ae08ac0f281ed0c75023600e80bb0d1a020e115849e80ef003c00b80c5008601a41c1801500ce007c05d8029008a014c115808306e601e403b81a500b618c472d83530ded01de10280770f1e094c0b283411e9619d2041c01500ce007c029822b001e005c06280bb0052011400e8079040a01dc0f181a50582016c40e8ef880f3003c00b80c5002a019c00f80bb0102) (q (ReplayFast.packedGroup 6 0x93401f4049800a012402e8a2b000a31141d380630852018400283650d32190c60a9075184d018e0078005218a2b62030c00f1ffa00fc2148005188a31443c38c6280bb01240028a2b003e003c1f880cf016d01260028c5b00ba01240028a2b003e111c8b88061000a311460a8c271e4631a2030c01f1ce600fa02ec049000a316c0028a2b003e003c03580578b9204244d34049801e007c002804918b60014515801f001e001408581db096e318c6288bed0eae31c2024c049019e2a6a024c21b01820c34495400f801e012401e801f000a0174718805680bb003c024803d1c4a007a02bcc6318a22fb48178c5a80930014636800f009211ec01f800500ae011402a8053984e01367808c1480930174026803f00920014613805318d1017601f805700ab0014628805518c5015e024804d801e15e41cd8385000a318c021c0051de23142007c005188a0014636804300ae003c026800510da28ac02e8c26809b007c01a808f01c60414002886d18b630540268c3680870014636800f0432010a02bc00f000a015c636801f1ce6041c7158005009200dc02ecfaf1829015e02b800f807e0054030805d001d01860028c6c80bb007c05f8005006e15a431c869b0e16314202dc3eb01de450a02bce7f003d015602290af0d3a1a9472d86370c9e388c70d870d03da3e9200fc005003e300a029c0290e2a06cc44e404d874e05ca025c55f08a6122a024c0051455010e0028c5118c6243460a40138432004a01fc00515b100de0028c26803f00146288f9918c500560028c44801f318c002c00f002a00142cd401ba0821fec0b1847100b9005e7588bfc800b005c00d801f000a085401f8037002e020400d801f00ca107c0684037802e020401b801f0036001410a803f8122288a00bc06f0036005c0308243007e2f9c0cc8be2807f01bc00d8061002e007c0028015113e00fc3238e5b1fd2404c4b7806b0f2900fe5b18dab189500de00d8061003e03440808f428037007c00b800508820e9c01f801b008600dc10a8091142900de00f8043007e08b400b8005002a003c44f821501220c1c01b8a248087005c22083a7007e006c11683f1001e010c0dc803717cd010e00f800f002a005c1d3836107e20ec444f811502261d4a01fc01f007e085400a80050122286a01fc015002e0e9c0348ac8806f04848608f7b0135007e00a801f010200fc1f8806501a2228401b403f807e316401f80170b0a007c02184410036448c01f8043186a09fc6304037807e0014514401f807e010c00b8005001e007c1f88061048628a45f5804b182600dc0b186190092386488183250265012643d8048809707c4024c70f189d007e01f8c59007e007c56b403f802a00fc040804907e201940689077039e005c021803f00920fc403284a500960014040911d01a1012e28d84d5045a0cbc0fb87bd1c9e4204336866b0242047c3768d8d0d6613b44e98d971b5206dc0e6845b0096176c714849a809300fc021804900e601240028a22809300fc00b804309aa001422083a7086e02ac3708049206a21b46034049901e286201fc0170086146c26a822d00920fc403080310ad213840fc86830352383c387803f0c82118c0db81cd0ce212ac2c882ed0db9012600b8043009a018401881f90e1e0122026c01706c20ec4021851b074e1ed2021c015184a010c0408015009a0fc403280d11142019a026c015183e010c0028015009a038c7388a1a809b135400b801506c21d841ad807d1f023082021c04307e2018400a800f00a603940788bdd18321aac70c809f02660c94881804c80a7010c1f88061002e00547f486390d3630843858c1c808700545648015183e007e53b8017800a005c00f8043218a287a021c017003e010c02983f10102034483b8c4318561ef461d4053802e310c61e84d51876035461f401f802e30fc00b80550086014c030801f087604845b1864b0cb6225c7838c2a80ab014c00b8c3c80a7010c00b8acd00aa30fa00fc0170086007c1f8806112e2310c4ba84e10b6e20940fc868308b2009c2148087034a03c47098c2a803f005c61e8043002e310c00f8acc8087014c00bc043002e4314021803d215a01c403340178086018c02d8043002e047402b8073989231643de9035185d015e00b838500e6313c6d5864b0d9e015c63040738a361e9a031c01700c601c6002824b144d018e0218005017a288c021838312ee00f415483a308b2129400b8441000a28a426a809901561f0200bc04300ce005c02dc18b07e2019200bc0670af20e8c021809103da39c408e8043007a00546128c1f09aa110400b80ab183203fc5ee40438086003c038805b00c60f945674063802a2b2202dc00f002a010c038805b05a201bc03190871b563044323802f03e2396c044887501ca227c5f44063845a302c6268c4b03e2147c2c9405b801e0054021807100e6016c21d812116c60154323864b00c6396c32d889720ea052c24085671f3230b2039c005002a29ac7cc8a6680e30e0c122847309ea04a41ca909d089a185c13e404380e2435422c806f000a010c03084e1189e36ac3238e5b019211ec83a8846808701c486a845900de08b4220807300ee127402183bd159d01de037807121aa116403984a508f601dc26a8acf1b5603543238af50dda3e1a03bc441000a205459283bd0085) (ReplayFast.packedGroup 6 0x52c86c814c802f02c409e80d3017d004e7ca8069219a0064009851b070a207c22c8977074639c4071809103da02046cb86f11b7200fc00b4019812207b426a801900c2008407f8035028e16b4066913506c500d604882230b9a01a488c810c80430084866810c803302440f68e71006a02041f88e250202022c032810b00d2013c22c8019021a008623280fe80330e240e582511b22008406382a70031013e26a8d970dd604840a690e10295004e738838512ee004c49a806080270e1440f8459002625dc1d1804e802704dc1f8801300d1013e73880e3012207b46cb86f11b723b8c0a64017802e022a01fce7101c602440f6803509b602040368e251fae11bc0459177007e16b435883eb07ce04a2000c001002a146c608816303e6013c40f845912ee0e8c050805f1ce2365c07186f11f0a0302000c001011e00042528015223207cc22f80591ce2038c05880cf12ee0e8c7c5805f80ca018202cc51b002a12940d6823b03ae219a027c0590b290056027800100be0e1408f808f03e6117c00a913080bf013c000808f009e000488c80b0809f020402783830301013e02f851b1822443c0f9802b015e013c41a8d9880bf017c08780a122320e0c06a405f870a0e240b1404f80be013c0c0c10d223203fa0b1c09d2232304202fc16100be000407e406382c2014c031405f8a36017c0b0803d05520e0c0b182cb03ee060409b832f111e219c4578197049e235418e850d11b906061658161007a0aa423b838312ee146c26d808b0b5a12242e988da82c7146c027805f02c200f4154845906ba01840b1817b02fb3b3c0a4417b89aa044c06f81f31c62365c09f88691861058e1c18977074600f415484590a36058c08981f31b2e1bbc3788df71b7218cc2d58e7101c63ac46184163826e40d4056c0c5000b00143a7405f82c200f41c1897707e220b4712808b00be30c41cd8f7480bf08ec19788af06ae11141ca4051808e00b41978e3f00bd013e43681608003146c26a8493000237bc6f386a3045618ac0278051015a116407f803b202e08340b18e2b1c2238d40c682f71dd902b624984d50a3600046f38def0d4618ac34e86ed097a08f46cb40518926146c6de845d047a12f2027c51b092600046f786a30c561ddc08640018926129428d8001008e1bf4436804f022a043c01e90d5070a02b446a404f800200340d6845f0cc61312001c0471f72000c29340119cca0ffa005c0111f4100261de83a708660f9c34786950d361abc35c8db90e120dec83f842707be23e41ff80090016013c02883150b22154415090b306be19f4228852e82ef0f9c41c8ff082eb07e40344005800a082a0b9c005068905c60028946819b00140664165800a25120b0c005155905760028b6682b700145ae4159800a2ef20abc00516f105560028b9682a700145004151800a2d420a6c0051691052e0028b388293001459d4147800a2d020a2c0051279050e0028940828300145df413f800a2d5a09ec00516b104ee0028b64827300145aa4133800a27f2098c00516b504b60028b52825700145b04129800a2d7a092c0051735048e0028ba2824300145a2411f800a281a08ec00516fd04660028a02822b00145c14113800a2e02087c00513fd04360028b3c821300145be4107800a2daa082c00516dd040e0028bc881ff00145a140fd800a2d2a07dc005169d03ce0028bcc81e300145eb40eb800a2dea074c005174103960028ba681c300145cf40df800a2db206ec00516e503660028bb481ab001450240d1800a2e4a067c0051771032e0028b98819300145ba40c1800a2f2a05fc005175d02f60028bc2817300145e740b5800a2e52058c005175902be0028bba815700145b840a9800a2f02052c00517a9028e00289fa81430014506409f800a2f4a04ec0051761026e0028b76813300145b44097800a2e42047c005170902360028b86810f00145c44083800a254a03ec00512a901e6002894e80ef07644464073866a176421e879880df0184034806f072901c60028b4c80d716f4035406f8a4200142228b5080d713e40f6814c80d3001459f4067877a394c3844063800a2f12030c005168d017645d8de1117101560ae885d02b5014e032808a809b083c2ea90411e2215f2024c01b1e8500963fd9041041e17dc0ca84f70b7e16c472880b501420092022c20917563c442af917302063f947df40258ff6058c0ca8025033a08e2021c533031100fe4858c30806f147c439401f9026196474d4015835600ac6fb865f0ad9003e72a85ad065e003c37881a50d0e09b4713400f8a36395419790fe800b00fc00a8005003e011401b800f08f6014a007c037007e007c0228059002a003c002818900a500de00f8055007d007e00a800f000a007c79c8a2a803f00145158015070a007c8b98005006e361c842857f1b0500de00a83850af20e6c0214015802a0174024803f0052013474d86990c6e3b9c3478d8d22c200dc11e870c80bb012401f8029009a3a6c34c86371dce06943478d8d22c207b48618254809b012401f805d00c20114002804d006d018601f804900ba003c00f8005006e316c02b8c3703ea3b4c180405d809200fc02c801f000a01740308d5902ae2ea2030c05d007e012402c801f000a05ac2528efb1752344202ec01f001e012402c80050182316a01fc00f003e))) (q (q (ReplayFast.packedGroup 6 0x5c448a807c802b01c40a6801f001606844558ca1043e076407d801702c203f400a80190d1100561f88121089a0a1c48a80150db6042200cc01f014603ec00b816101fa00a40d28da502410046038800b01f6053400f80fd11562eac03a81508017007c0a680a3002e05840058019013a00a407280f70021006600b8161003e002c0728071029a028c0578043182242ac82d400b828e005c0388021014603ec0b0800b01ee007c0a68029003a112c02281d70f2a022431c869b20a6006405a8433006d00760b080a3003a18e434d9053024100767e6905b0131002e0108071003e05341f380a3002e058401483f10086083c011816501c2007468e800b09cd008e2fb859f07ce00a407b800b1dc100860a880a3002e05840a680fb00420f9c0bf80e8804310d41f380290b4d007e038814d002e0584051807b01f6007c1c1824502420e6c02383e708660ef46ff88cd09fe019a00fc0a3002e0584038814d07ce00a4219801f1d3615d434c859f0c8614e200fc14d014603ec00b816100e202c41f3804703fe007c4e8912502fe041478080d9008a034200fc9d10229005e002801680230f9c008401d808a009200dc44500d500660d881b319d5005e07d800300e10056095815d027604c421f857f0165004e0fc89d91c1d00462198ff2801f01e40418389070a02a406c80110206003c05c4011813e004419f899508b2013404b40118152027c347869b1e5602e2007c3a7086600240bb906302c100361ae8f808013002474e400b88660532002c0fb000a08847c48eeb1e7a009c00e80e3049a2eac0f281e9046e166417e80d7044e06f407f814900c21c1c0a64005842a003400580690022003c009824d042a02440028361221e075c27b84f90abe012c6d7871f058a0c8c11c82930506030c05d87f10fda140c3f74013801601a4008800f04220014016821503fe004c08681ab0eda07bc0104013842a09947a34011849a0522007c00f00d2085400888ab02a214843bf4011842a36c422c8005001e002c034841902be3cec10a800510560044126800b00d2007c04c4011801e09340058069042a024400c882b00220374091808d065e06ac0ad80dd017a04bc08d884d03aa214a008c215001e09340348f1d025e0d5c0ec84f917be008c00e8167012a103c0cd8011066601dc44585031111004606481090a421082007c24d00d2085400a8019001e20ac00d8f1d06ae0ccc27c882b1e3a004c290859f17be007404a840f002e07bc008401b824607bc046400f849a03740348215014e003400740199e0e018200ac21507e2024c132824d03d20f6c0884013987207bc04b401180e630c2007c0df03de0262005c2150122028a002c2150122001440c80d4800b002c007824d00d2147c10a8091021a3834002400f81fe438c07e400d80760122002c0c5000a02aa005cf430076085400d400787e202040294003800e000c0b4800b03e60054007802b035600446cb86ef1bee197c0b7800d20e5004622c8465103e03fa007c0130145002e034800b1d5203fa005c0130146002c6ec800308ca00cc00084d5028e16b40fe91368017001c000912d0295000e00380010026000c0058011001e00d400c8114806b003c009800b0022000c0038001043203448968138801f004c00580110006001c000810d043220fc0688c1901ea1104208400b8006001c0008035001e002c00f81148017002c0a3400f806a001c0008013001d007e00f81128017001c0058000806b000c00380010026084401a906901c6028c07f8fa7029500d61088003000e00040098115021e0066896812c8007001c00080030032146c0038137002602b200cc3f1026e01a427583c68007004c001801100323aa408e4019800e000410c847b1832049406590370d7a1a6c82980b48023054c10c810e8007001c00080130006003e08c810f001707dc07a800e80070004005811308f6039461883e7000603a2005c001000e146c26a80f503ee38240078086800f001c005803d1c620522005c149000e03e40498207000e03e404981ed1c6200ec000801300d2028c08680ff029a06ac1aa846506b60f9c00540078002004c0a58007029200442d680a300b603fa008cecf028d001e000800702960fc400c801100da3aa460c4019878e041a008c0010b5a0fac26a881903da004400c84ed0a2e03f200cc00107d601fc3758e1f1d5202d2008c81903da00f41c182a912ee11641d184dd0021001e0008013000e00640998bd9025600d409e806d027e3954375869b20a604c201ac013026606ec767813e8033001c00083eb00fe004c05180fd1c720482003c51b000221b40be8019006a07cc00385ad02960fac077803f01fd001e0f9851b0026046407081ab007a0aa422c800702f500fe1c186b0806b04b408a811301de0fac1c18654803321b40008ea10219005e04b8087087a176402e40018026028c040808b002e018403280190002047400a80bb0a3604dc009902a803311ec07f806920ee00640fb8146803300b483b8019004303a47568c3080330484016851b09aa3b0422c911b00a1000600b808102d20064252808b00ca00040aa4019802e004c040808b00c6028c03481690176146c09b801303020e0c8154017802e3fe4030401780c202040458ea904323d3c086814709aa005c1ad8db50d1e) (ReplayFast.packedGroup 5 0xe74001816100f6001407180ed0242052c2f580db0d96045c83f40058006058403d84d5001615e41d1800d024100060028149001e028c07d80050002004425280bb018a001c0b080290026129400381610e9e145c28f8159003e02d2008c00f014603ec00283f1002200740314011801e001406280a300020e0c09080bb000205341de912502c21ff41cd8976801f0484000857907360e1486a80fb001e129482e8f350299003e00090d508b20e1407d83f101fa11ec0858473021a01a4037807103e6000c26a8161005e38048144005824203ec0078493094a001409b800107e201040a68069077a0a442a980a2801f0004119838301f9001600080e70002111c1198383000a0d3c00786d90c420a3c14083290571003e223800f0b76008c2478054801f111c31384132116220c3ff400582a215cc2f88de122521572000c01101fe0004002816100620064223816b002a008434e800f0146414c07d400f8002004407f8019000a0584007802080330044000801b01d6001400c8160800303fc008801b07e205b40b080fb000239fc0ab401181fe01a400d8027004a01c40a480fb088e00c428d8010804b006c01383f102c2009402080a4804f006c0a48069088e009c8b8812101fa03ec0a780b70219009e034800502c2028c01380fd0242369c0ff810c804f00140b080690146006c0a481b300ae051c0fa8e23195a190422c867109723bbc0a8401b81fe053400b81610036028c89281208037005c0b0814d0876006c013814a803700ac038801702c200b41c4810b003601a40a88335029a0fc407d806f0b3900b6015807101fa00b422c8461009a0432016c02b00e2005c0b08af70f4605ca015c01702c2136c01580fd02da11740ba8e668057005c0b08031029a042c0ba80850c721a6c09083bd0c520dec0868491228a072c1c484ce804f3db40904025800603ea007c00f02d5008e2ab858c801f00140b0801b006212941198447002a1a746508023001e03c2011c4a50afe008c07984930a3a068448940239e5603ea010c0b1028200140b0816b0036008200fcef5014600a407d801d003e12dc010c0cf077e02a200fce0d002614cc04c401d815e0304892809a8033032408282ef00360efc08440159cb61a4419f871d08b20e8c27b8fd30829004e8298ec51b31004626a80128017053407d800b002e0584051807b09aa0f9c0bc81208017004405180fb002e0584038814d003e002c07e88ab042632840ec84f720ba00541488915185100564b480a8802303ec038814d003e002c07e821f002222ac13481a11e222eac0ec81350abe0e2c1b5846d002a0b044e790211f06)) (q (ReplayFast.packedGroup 1 0x40304003800201840a680ff001615e41cd8039070a000400180fb024201c41de8f39024e3ccc07e400381f610cc1f3800b0af2000486a85650766) (ReplayFast.packedGroup 0 0x400b81608003000c000814d0286051400481208003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24318 : (runProg 6 (evenMask 217) (s24318,get4 s24318 0) p24318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h72 h74 h85 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5015 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,(R Z6736 u71 71),Z1115,Z1115⟩,⟨(R Z2351 u38 38),(R (R Z7199 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3277⟩,⟨⟨Z247,(R Z5412 u120 120),Z247,Z247⟩,⟨(R u91 Z1379 91),Z6842,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2586,(R Z7338 u111 111),Z2586,Z2586⟩,Z3591⟩,⟨⟨Z706,(R Z5843 u120 120),Z706,Z706⟩,⟨Z1538,Z6976,Z1538,Z1538⟩,⟨Z2810,Z7528,Z2810,Z2810⟩,Z3825⟩,⟨⟨Z925,(R (R Z6217 u10 10) u74 74),Z925,Z925⟩,⟨(R Z1791 u39 39),(R Z7084 u71 71),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u44 Z3072 44),(R Z7843 u111 111),(R u44 Z3072 44),(R u44 Z3072 44)⟩,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5053 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R (R (R Z6755 u10 10) u74 74) u99 99),Z1137,Z1137⟩,⟨Z2392,(R (R (R Z7233 u10 10) u74 74) u111 111),Z2392,Z2392⟩,(R Z3315 u120 120)⟩,⟨⟨(R u65 Z450 65),Z5507,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),(R Z6875 u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2645 u99 99) u119 119),(R Z7389 u111 111),(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,Z3647⟩,⟨⟨Z733,(R (R Z5962 u10 10) u74 74),Z733,Z733⟩,⟨(R u91 Z1591 91),(R (R Z7004 u99 99) u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2868,Z7646,Z2868,Z2868⟩,Z3879⟩,⟨⟨(R u91 Z982 91),Z6353,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7119 u71 71) u99 99),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3167,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z5136,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1212,Z6779,Z1212,Z1212⟩,⟨(R u44 Z2448 44),(R (R Z7253 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3378⟩,⟨⟨Z608,Z5750,Z608,Z608⟩,⟨(R u85 Z1481 85),(R Z6900 u71 71),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2673 u36 36),(R Z7435 u99 99),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3745⟩,⟨⟨(R Z799 u8 8),(R (R (R Z6103 u10 10) u71 71) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1643,(R (R (R Z7042 u10 10) u71 71) u74 74),Z1643,Z1643⟩,⟨(R u121 Z2939 121),(R Z7699 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1026,Z6555,Z1026,Z1026⟩,⟨Z2196,(R (R Z7144 u71 71) u99 99),Z2196,Z2196⟩,Z3200,(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5303 u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6804 u119 119),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2557,(R (R (R Z7284 u10 10) u74 74) u111 111),Z2557,Z2557⟩,Z3495⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5789,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1512,(R Z6927 u111 111),Z1512,Z1512⟩,⟨Z2764,Z7475,Z2764,Z2764⟩,Z3789⟩,⟨⟨(R u65 Z859 65),(R (R Z6175 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,(R Z7064 u71 71),Z1712,Z1712⟩,⟨(R u121 Z2978 121),(R Z7762 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R u85 Z1079 85),Z6699,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7178 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z3260 u111 111),(R (R Z4903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5021,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1125 85),(R Z6742 u71 71),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2355 u38 38),(R (R Z7205 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3282⟩,⟨⟨(R Z272 u38 38),Z5459,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1384 91),Z6847,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2590,(R Z7353 u99 99),Z2590,Z2590⟩,Z3603⟩,⟨⟨Z713,(R Z5849 u120 120),Z713,Z713⟩,⟨Z1550,Z6981,Z1550,Z1550⟩,⟨Z2819,(R (R Z7537 u99 99) u119 119),Z2819,Z2819⟩,Z3840⟩,⟨⟨Z932,(R (R Z6221 u10 10) u74 74),Z932,Z932⟩,⟨(R u104 Z1863 104),(R (R Z7090 u71 71) u111 111),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3100,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5084 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z6761 u10 10) u74 74),Z1141,Z1141⟩,⟨(R Z2404 u39 39),(R (R Z7237 u10 10) u74 74),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3322⟩,⟨⟨(R u91 Z544 91),Z5587,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z6880,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2649,(R Z7402 u99 99),Z2649,Z2649⟩,Z3663⟩,⟨⟨Z751,Z5975,Z751,Z751⟩,⟨(R u91 Z1598 91),(R Z7022 u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2877,(R Z7654 u99 99),Z2877,Z2877⟩,Z3886⟩,⟨⟨Z1000,Z6362,Z1000,Z1000⟩,⟨(R u44 Z2131 44),(R Z7125 u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3176,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5184,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1225 u8 8),(R Z6784 u99 99),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2477,(R (R (R Z7259 u10 10) u74 74) u99 99),Z2477,Z2477⟩,Z3385⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z5761 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1496,(R (R Z6905 u10 10) u74 74),Z1496,Z1496⟩,⟨Z2693,Z7447,Z2693,Z2693⟩,Z3750⟩,⟨⟨Z809,(R (R Z6136 u71 71) u99 99),Z809,Z809⟩,⟨Z1649,(R (R (R (R Z7048 u10 10) u71 71) u74 74) u111 111),Z1649,Z1649⟩,⟨(R u121 Z2943 121),(R Z7721 u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1030,(R Z6585 u99 99),Z1030,Z1030⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z7162 u71 71),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3204,(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5382,Z176,Z176⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6823,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2568,(R (R (R Z7288 u10 10) u74 74) u119 119),Z2568,Z2568⟩,Z3543⟩,⟨⟨Z675,Z5794,Z675,Z675⟩,⟨Z1517,(R Z6937 u99 99),Z1517,Z1517⟩,⟨(R Z2774 u38 38),Z7502,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3800⟩,⟨⟨Z883,(R (R Z6186 u10 10) u74 74),Z883,Z883⟩,⟨(R Z1737 u38 38),(R Z7068 u71 71),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2982 121),(R Z7783 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6717,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z2284 37),(R (R Z7184 u10 10) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3265,Z4919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5026,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1129 85),(R (R Z6746 u71 71) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2374,(R (R Z7211 u10 10) u74 74),Z2374,Z2374⟩,Z3289⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5474,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1389 91),(R Z6853 u99 99),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2594,Z7359,Z2594,Z2594⟩,Z3633⟩,⟨⟨(R Z720 u74 74),(R Z5857 u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1570 27),Z6988,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2829 u39 39),(R Z7555 u119 119),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3860⟩,⟨⟨(R u27 Z941 27),(R (R (R Z6226 u10 10) u74 74) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z7094 u71 71),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R u57 Z3106 57),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5091,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,Z6767,Z1168,Z1168⟩,⟨Z2435,(R (R (R Z7243 u10 10) u74 74) u111 111),Z2435,Z2435⟩,Z3352⟩,⟨⟨(R u91 Z554 91),(R Z5716 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R Z6887 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2656,(R Z7409 u119 119),Z2656,Z2656⟩,Z3670⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R Z6084 u111 111),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1621,(R Z7030 u111 111),Z1621,Z1621⟩,⟨(R u121 Z2930 121),Z7675,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4011 u8 8) u36 36) u72 72)⟩,⟨⟨Z1005,Z6399,Z1005,Z1005⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z7133 u71 71),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3186,(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5201,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1248 u72 72),Z6792,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2499 57),(R (R (R (R Z7263 u10 10) u74 74) u99 99) u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3441⟩,⟨⟨Z622,(R Z5767 u36 36),Z622,Z622⟩,⟨Z1503,(R (R Z6911 u10 10) u74 74),Z1503,Z1503⟩,⟨(R Z2698 u120 120),(R Z7451 u119 119),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3755⟩,⟨⟨Z819,(R Z6166 u71 71),Z819,Z819⟩,⟨Z1653,(R (R (R Z7052 u10 10) u71 71) u74 74),Z1653,Z1653⟩,⟨(R u57 Z2947 57),(R Z7740 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨Z1034,Z6659,Z1034,Z1034⟩,⟨(R u44 Z2229 44),(R Z7167 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3208,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5394,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1351,Z6829,Z1351,Z1351⟩,⟨Z2577,(R (R (R Z7292 u10 10) u74 74) u119 119),Z2577,Z2577⟩,Z3550⟩,⟨⟨Z685,(R Z5803 u120 120),Z685,Z685⟩,⟨Z1527,(R Z6950 u99 99),Z1527,Z1527⟩,⟨(R Z2779 u38 38),Z7509,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3814⟩,⟨⟨Z907,(R (R Z6193 u10 10) u74 74),Z907,Z907⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7073 u71 71) u99 99),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7787 u99 99) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z1107,(R Z6722 u99 99),Z1107,Z1107⟩,⟨Z2329,(R (R Z7188 u10 10) u74 74),Z2329,Z2329⟩,Z3269,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5033,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z6750 u10 10) u74 74),Z1133,Z1133⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z7227 u10 10) u74 74),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3303⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5492,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u27 Z1398 27),Z6871,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2616,(R Z7367 u99 99),Z2616,Z2616⟩,Z3641⟩,⟨⟨Z726,(R Z5870 u120 120),Z726,Z726⟩,⟨(R u91 Z1584 91),Z6997,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2861,(R Z7562 u119 119),Z2861,Z2861⟩,Z3873⟩,⟨⟨(R u91 Z973 91),(R Z6276 u111 111),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2086,(R (R Z7113 u71 71) u111 111),Z2086,Z2086⟩,(R u121 Z3138 121),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1199 u71 71) u119 119),(R Z6774 u111 111),(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u44 Z2441 44),(R (R Z7247 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3372⟩,⟨⟨Z565,Z5736,Z565,Z565⟩,⟨Z1470,(R Z6895 u71 71),Z1470,Z1470⟩,⟨Z2665,(R Z7429 u111 111),Z2665,Z2665⟩,Z3729⟩,⟨⟨Z778,Z6090,Z778,Z778⟩,⟨Z1635,(R (R (R Z7037 u10 10) u71 71) u74 74),Z1635,Z1635⟩,⟨(R u121 Z2934 121),(R Z7688 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4723⟩,⟨⟨Z1018,(R Z6549 u111 111),Z1018,Z1018⟩,⟨(R u44 Z2171 44),(R (R (R Z7140 u71 71) u99 99) u111 111),(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3194,(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5285,Z141,Z141⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6797 u99 99),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2541,(R (R Z7280 u10 10) u74 74),Z2541,Z2541⟩,Z3470⟩,⟨⟨(R Z665 u69 69),(R (R Z5783 u36 36) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,(R (R (R Z6915 u10 10) u74 74) u119 119),Z1507,Z1507⟩,⟨(R u37 Z2714 37),(R Z7457 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3780⟩,⟨⟨(R Z827 u72 72),(R (R Z6170 u10 10) u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1658,(R Z7058 u71 71),Z1658,Z1658⟩,⟨(R u121 Z2974 121),(R Z7757 u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1039,(R Z6694 u119 119),Z1039,Z1039⟩,⟨(R u44 Z2236 44),(R (R Z7173 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3219,(R (R (R Z4899 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5404 u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1357 u74 74),Z6835,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2582,Z7310,Z2582,Z2582⟩,Z3575⟩,⟨⟨Z699,Z5820,Z699,Z699⟩,⟨Z1533,Z6956,Z1533,Z1533⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),Z7519,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,Z3820⟩,⟨⟨Z918,(R (R (R Z6200 u10 10) u74 74) u99 99),Z918,Z918⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z7079 u71 71),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7834 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨Z1111,Z6730,Z1111,Z1111⟩,⟨Z2342,(R (R (R Z7193 u10 10) u74 74) u99 99),Z2342,Z2342⟩,Z3273,(R Z5008 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5016 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1122 85),(R Z6737 u71 71),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2352,(R (R (R Z7200 u10 10) u74 74) u119 119),Z2352,Z2352⟩,Z3278⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5431,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R Z6843 u111 111),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2587,Z7339,Z2587,Z2587⟩,Z3596⟩,⟨⟨Z707,Z5844,Z707,Z707⟩,⟨Z1539,(R Z6977 u111 111),Z1539,Z1539⟩,⟨Z2811,(R Z7533 u99 99),Z2811,Z2811⟩,Z3830⟩,⟨⟨Z929,(R (R Z6218 u10 10) u74 74),Z929,Z929⟩,⟨(R u104 Z1856 104),(R Z7085 u71 71),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z3074,(R (R Z7844 u111 111) u119 119),Z3074,Z3074⟩,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5054,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,(R (R Z6758 u10 10) u74 74),Z1138,Z1138⟩,⟨Z2398,(R (R Z7234 u10 10) u74 74),Z2398,Z2398⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z455 u74 74),(R Z5544 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1421 91),(R Z6877 u111 111),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2646 u99 99) u119 119),(R Z7391 u111 111),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,Z3649⟩,⟨⟨Z739,(R (R Z5963 u10 10) u74 74),Z739,Z739⟩,⟨(R u91 Z1592 91),(R Z7005 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2870,(R Z7647 u111 111),Z2870,Z2870⟩,Z3881⟩,⟨⟨Z985,Z6355,Z985,Z985⟩,⟨Z2117,(R Z7122 u71 71),Z2117,Z2117⟩,Z3172,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z88,Z5146,Z88,Z88⟩,⟨Z1214,Z6781,Z1214,Z1214⟩,⟨(R u44 Z2454 44),(R (R Z7254 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3380⟩,⟨⟨(R Z612 u74 74),(R Z5756 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1482 85),(R (R Z6901 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2676,Z7440,Z2676,Z2676⟩,Z3746⟩,⟨⟨(R Z801 u8 8),(R (R (R Z6104 u10 10) u71 71) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1646,(R (R (R Z7043 u10 10) u71 71) u74 74),Z1646,Z1646⟩,⟨(R u121 Z2940 121),(R Z7701 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z1027,(R Z6577 u99 99),Z1027,Z1027⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R Z7158 u71 71) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3201,(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5354,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6805,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2558,(R (R (R (R Z7285 u10 10) u74 74) u111 111) u119 119),Z2558,Z2558⟩,Z3496⟩,⟨⟨Z671,Z5790,Z671,Z671⟩,⟨Z1513,Z6929,Z1513,Z1513⟩,⟨Z2766,(R Z7479 u111 111),Z2766,Z2766⟩,Z3793⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6177 u10 10) u74 74),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7065 u71 71),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2979 121),Z7763,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z6700,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R (R Z3262 u111 111) u119 119),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5022,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1126 85),(R (R Z6743 u71 71) u111 111),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2367,(R (R (R Z7206 u10 10) u74 74) u99 99),Z2367,Z2367⟩,Z3283⟩,⟨⟨Z290,(R Z5460 u120 120),Z290,Z290⟩,⟨(R u91 Z1385 91),(R Z6850 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2591,Z7356,Z2591,Z2591⟩,Z3613⟩,⟨⟨Z717,Z5850,Z717,Z717⟩,⟨Z1551,Z6982,Z1551,Z1551⟩,⟨Z2821,(R Z7538 u99 99),Z2821,Z2821⟩,Z3841⟩,⟨⟨Z933,(R (R Z6222 u10 10) u74 74),Z933,Z933⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7091 u71 71),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R Z3101 u108 108),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5085,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R (R Z6762 u10 10) u74 74) u119 119),Z1148,Z1148⟩,⟨(R Z2406 u39 39),(R (R Z7238 u10 10) u74 74),(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3326⟩,⟨⟨(R u91 Z546 91),Z5677,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z6882,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2651,(R Z7406 u111 111),Z2651,Z2651⟩,Z3665⟩,⟨⟨Z753,Z5976,Z753,Z753⟩,⟨Z1606,Z7024,Z1606,Z1606⟩,⟨(R u57 Z2926 57),(R (R Z7655 u99 99) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3888⟩,⟨⟨Z1001,(R Z6381 u111 111),Z1001,Z1001⟩,⟨Z2148,(R (R Z7126 u71 71) u119 119),Z2148,Z2148⟩,Z3177,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5187 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1227 u8 8),Z6787,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u104 Z2481 104),(R (R (R (R Z7260 u10 10) u74 74) u99 99) u111 111),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3386⟩,⟨⟨(R Z616 u108 108),(R Z5763 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,(R (R Z6906 u10 10) u74 74),Z1500,Z1500⟩,⟨(R Z2694 u120 120),(R Z7448 u111 111),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3752⟩,⟨⟨Z810,(R Z6146 u71 71),Z810,Z810⟩,⟨Z1650,(R (R (R Z7049 u10 10) u71 71) u74 74),Z1650,Z1650⟩,⟨(R u121 Z2944 121),(R Z7735 u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1031,(R Z6587 u99 99),Z1031,Z1031⟩,⟨(R u44 Z2224 44),(R (R Z7163 u71 71) u111 111),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3205,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5383,Z181,Z181⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6824 u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2570,(R (R Z7289 u10 10) u74 74),Z2570,Z2570⟩,Z3545⟩,⟨⟨Z679,Z5796,Z679,Z679⟩,⟨Z1521,Z6942,Z1521,Z1521⟩,⟨(R Z2776 u38 38),(R Z7503 u99 99),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3810⟩,⟨⟨Z894,(R (R Z6187 u10 10) u74 74),Z894,Z894⟩,⟨Z1752,(R Z7070 u71 71),Z1752,Z1752⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7784 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6719,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z2285 37),(R (R Z7185 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3266,Z4920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5027,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1130 85),(R Z6747 u71 71),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z7212 u10 10) u74 74),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3291⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5479,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1390 91),(R Z6855 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2600,(R Z7364 u99 99),Z2600,Z2600⟩,Z3635⟩,⟨⟨(R Z722 u74 74),(R Z5863 u120 120),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1571 27),(R Z6992 u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2830 u39 39),Z7556,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3861⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6227 u10 10) u74 74) u119 119),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u103 Z2042 103) 104),(R Z7108 u71 71),(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,(R u57 Z3112 57),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5093,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1169 u21 21),Z6769,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 Z2436 44),(R (R Z7244 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3353⟩,⟨⟨(R u91 Z555 91),Z5731,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R Z6889 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2658,Z7424,Z2658,Z2658⟩,Z3697⟩,⟨⟨(R (R Z775 u71 71) u111 111),Z6085,(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1622,Z7031,Z1622,Z1622⟩,⟨(R u121 Z2931 121),(R Z7678 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4659 u120 120)⟩,⟨⟨Z1008,Z6477,Z1008,Z1008⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7134 u71 71),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3187,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1249 u120 120),Z6794,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2516 121),(R (R (R Z7264 u10 10) u74 74) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3443⟩,⟨⟨Z640,(R Z5771 u36 36),Z640,Z640⟩,⟨Z1504,(R (R (R Z6912 u10 10) u74 74) u111 111),Z1504,Z1504⟩,⟨(R Z2699 u120 120),Z7452,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3756⟩,⟨⟨Z822,(R Z6167 u71 71),Z822,Z822⟩,⟨Z1654,(R Z7054 u71 71),Z1654,Z1654⟩,⟨(R u57 Z2948 57),(R Z7754 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1035,Z6660,Z1035,Z1035⟩,⟨(R u44 Z2230 44),(R Z7169 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3209,(R (R (R Z4894 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5399 u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1354 u74 74),(R Z6830 u99 99),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2579,Z7293,Z2579,Z2579⟩,Z3551⟩,⟨⟨Z686,(R Z5807 u120 120),Z686,Z686⟩,⟨Z1529,Z6953,Z1529,Z1529⟩,⟨Z2797,Z7512,Z2797,Z2797⟩,Z3816⟩,⟨⟨Z908,(R (R Z6194 u10 10) u74 74),Z908,Z908⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z7076 u71 71),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7788 u99 99) u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨⟨Z1108,(R Z6726 u111 111),Z1108,Z1108⟩,⟨Z2332,(R (R Z7190 u10 10) u74 74),Z2332,Z2332⟩,Z3270,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5034,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1134,(R (R Z6752 u10 10) u74 74),Z1134,Z1134⟩,⟨(R Z2381 u102 102),(R (R Z7228 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3306⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5493,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u27 Z1399 27),(R Z6872 u119 119),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2618,Z7384,Z2618,Z2618⟩,Z3642⟩,⟨⟨Z728,(R Z5871 u120 120),Z728,Z728⟩,⟨(R u91 Z1585 91),Z6998,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2863,(R Z7564 u119 119),Z2863,Z2863⟩,Z3874⟩,⟨⟨(R u91 Z977 91),Z6309,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),(R Z7114 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3144 121),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z6775,Z1201,Z1201⟩,⟨(R u44 Z2442 44),(R (R (R Z7248 u10 10) u74 74) u99 99),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3373⟩,⟨⟨(R u44 Z583 44),Z5737,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1473 u21 21),(R (R Z6896 u71 71) u111 111),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2668 u36 36),Z7430,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3739⟩,⟨⟨Z780,Z6092,Z780,Z780⟩,⟨Z1640,(R (R (R Z7038 u10 10) u71 71) u74 74),Z1640,Z1640⟩,⟨(R u121 Z2936 121),Z7691,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4727⟩,⟨⟨Z1021,(R Z6551 u111 111),Z1021,Z1021⟩,⟨(R u44 Z2172 44),(R (R Z7141 u71 71) u99 99),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z3196,(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5291,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6800,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2547,(R (R (R Z7281 u10 10) u74 74) u119 119),Z2547,Z2547⟩,Z3472⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z5784 u36 36) u120 120),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1508,(R (R Z6916 u10 10) u74 74),Z1508,Z1508⟩,⟨Z2753,(R Z7458 u99 99),Z2753,Z2753⟩,Z3784⟩,⟨⟨(R Z828 u72 72),(R (R Z6171 u10 10) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7059 u71 71) u99 99),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2975 121),Z7758,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1040,(R Z6696 u119 119),Z1040,Z1040⟩,⟨(R u44 Z2239 44),(R (R Z7174 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3234,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5405,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1358 u74 74),Z6836,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2583,(R Z7311 u99 99),Z2583,Z2583⟩,Z3577⟩,⟨⟨Z700,Z5822,Z700,Z700⟩,⟨Z1534,Z6958,Z1534,Z1534⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7522 u99 99),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3821⟩,⟨⟨Z920,(R (R Z6209 u10 10) u74 74),Z920,Z920⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7080 u71 71) u119 119),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z3052,(R Z7836 u111 111),Z3052,Z3052⟩,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1112,(R (R (R Z6731 u10 10) u71 71) u74 74),Z1112,Z1112⟩,⟨Z2345,(R (R Z7196 u10 10) u74 74),Z2345,Z2345⟩,Z3274,Z5010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5017 u36 36) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1123 85),(R Z6738 u71 71),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z2353 u38 38),(R (R Z7203 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3279⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5432,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z6844,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2588,Z7340,Z2588,Z2588⟩,Z3599⟩,⟨⟨Z711,(R Z5847 u120 120),Z711,Z711⟩,⟨Z1544,Z6978,Z1544,Z1544⟩,⟨Z2813,(R Z7535 u99 99),Z2813,Z2813⟩,Z3835⟩,⟨⟨Z930,(R (R Z6219 u10 10) u74 74),Z930,Z930⟩,⟨(R u104 Z1857 104),(R (R Z7086 u71 71) u99 99),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3096,(R Z7845 u111 111),Z3096,Z3096⟩,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5055,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1139,(R (R (R Z6759 u10 10) u74 74) u111 111),Z1139,Z1139⟩,⟨Z2401,(R (R Z7235 u10 10) u74 74),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R u27 Z518 27),(R Z5562 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z6878,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2647,Z7400,Z2647,Z2647⟩,Z3651⟩,⟨⟨Z742,Z5973,Z742,Z742⟩,⟨(R u91 Z1596 91),(R Z7006 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2872,Z7648,Z2872,Z2872⟩,Z3882⟩,⟨⟨Z989,Z6357,Z989,Z989⟩,⟨(R u44 Z2119 44),(R (R Z7123 u71 71) u111 111),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3173,(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5148 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1219,Z6782,Z1219,Z1219⟩,⟨(R u104 Z2475 104),(R (R (R Z7255 u10 10) u74 74) u119 119),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3382⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5757 u36 36) u120 120),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u85 Z1487 85),(R (R Z6902 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2677,(R Z7442 u119 119),Z2677,Z2677⟩,Z3747⟩,⟨⟨(R Z803 u8 8),(R Z6128 u71 71),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1647,(R (R (R (R Z7044 u10 10) u71 71) u74 74) u99 99),Z1647,Z1647⟩,⟨(R u121 Z2941 121),(R Z7702 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1028,(R Z6578 u99 99),Z1028,Z1028⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z7159 u71 71),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,Z3202,(R (R Z4884 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5375 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6819,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2560,(R (R (R Z7286 u10 10) u74 74) u111 111),Z2560,Z2560⟩,Z3508⟩,⟨⟨Z673,(R Z5792 u120 120),Z673,Z673⟩,⟨Z1514,Z6934,Z1514,Z1514⟩,⟨Z2768,(R Z7480 u111 111),Z2768,Z2768⟩,Z3794⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6179 u10 10) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7066 u71 71) u119 119),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2980 121),Z7765,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R (R Z4780 u8 8) u72 72) u120 120)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z6713 u71 71),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7182 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R (R Z3263 u111 111) u119 119),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5023,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1127 85),(R Z6744 u71 71),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2368,(R (R Z7209 u10 10) u74 74),Z2368,Z2368⟩,Z3285⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z5463,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1387 91),(R (R Z6851 u99 99) u111 111),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2592,(R Z7357 u111 111),Z2592,Z2592⟩,Z3620⟩,⟨⟨(R Z718 u74 74),(R Z5853 u120 120),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1552,(R Z6983 u99 99),Z1552,Z1552⟩,⟨Z2824,(R Z7552 u111 111),Z2824,Z2824⟩,Z3854⟩,⟨⟨Z934,(R (R Z6224 u10 10) u74 74),Z934,Z934⟩,⟨(R u37 Z1883 37),(R Z7092 u71 71),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z3102 u108 108),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5089,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z6763 u10 10) u74 74),Z1158,Z1158⟩,⟨(R Z2407 u39 39),(R (R (R Z7239 u10 10) u74 74) u99 99),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3327⟩,⟨⟨(R u91 Z548 91),(R Z5708 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R (R (R Z6884 u10 10) u71 71) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2652,Z7407,Z2652,Z2652⟩,Z3666⟩,⟨⟨(R Z771 u71 71),(R (R Z6034 u10 10) u74 74),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1615,(R Z7027 u111 111),Z1615,Z1615⟩,⟨(R u57 Z2927 57),(R Z7656 u99 99),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3891⟩,⟨⟨Z1002,(R Z6383 u111 111),Z1002,Z1002⟩,⟨Z2160,(R (R Z7128 u71 71) u99 99),Z2160,Z2160⟩,Z3178,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5193,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1232,(R Z6788 u111 111),Z1232,Z1232⟩,⟨(R (R Z2484 u108 108) u111 111),(R (R (R Z7261 u10 10) u74 74) u99 99),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3388⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z5764 u36 36) u120 120),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1501,(R (R Z6907 u10 10) u74 74),Z1501,Z1501⟩,⟨(R Z2695 u120 120),Z7449,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3753⟩,⟨⟨Z815,(R Z6148 u71 71),Z815,Z815⟩,⟨Z1651,(R (R (R Z7050 u10 10) u71 71) u74 74),Z1651,Z1651⟩,⟨(R u121 Z2945 121),(R (R Z7736 u99 99) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4746 u8 8) u72 72)⟩,⟨⟨Z1032,(R Z6654 u111 111),Z1032,Z1032⟩,⟨(R u44 Z2226 44),(R (R (R Z7165 u71 71) u111 111) u119 119),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3206,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5387,Z182,Z182⟩,⟨Z1307,Z6825,Z1307,Z1307⟩,⟨Z2573,(R (R (R Z7290 u10 10) u74 74) u119 119),Z2573,Z2573⟩,Z3546⟩,⟨⟨Z680,(R Z5798 u120 120),Z680,Z680⟩,⟨Z1522,Z6947,Z1522,Z1522⟩,⟨(R Z2777 u38 38),Z7506,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3811⟩,⟨⟨Z896,(R (R Z6189 u10 10) u74 74),Z896,Z896⟩,⟨Z1754,(R Z7071 u71 71),Z1754,Z1754⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7785 u99 99) u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z1095,Z6720,Z1095,Z1095⟩,⟨(R u37 Z2291 37),(R (R (R Z7186 u10 10) u74 74) u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5028,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1131 85),(R (R Z6748 u10 10) u74 74),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R (R Z7213 u10 10) u74 74) u119 119),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3294⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5490 u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1392 91),(R Z6869 u111 111),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2601,(R (R Z7365 u99 99) u111 111),Z2601,Z2601⟩,Z3637⟩,⟨⟨(R Z723 u74 74),(R Z5865 u120 120),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1572 27),Z6995,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2831 u39 39),(R Z7558 u111 111),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3866⟩,⟨⟨(R u91 Z967 91),(R (R Z6229 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R Z7109 u71 71) u99 99),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,(R u57 Z3117 57),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5095,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1175 85),(R Z6770 u99 99),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2438,(R (R Z7245 u10 10) u74 74),Z2438,Z2438⟩,Z3357⟩,⟨⟨(R u91 Z557 91),(R Z5734 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R Z6891 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2660,(R Z7425 u99 99),Z2660,Z2660⟩,Z3719⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z6086,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1626,Z7033,Z1626,Z1626⟩,⟨(R u121 Z2932 121),(R Z7679 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4711 u120 120)⟩,⟨⟨Z1011,Z6479,Z1011,Z1011⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z7136 u71 71),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3192,(R (R (R Z4872 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5218 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6795,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2523 121),(R (R (R Z7278 u10 10) u74 74) u111 111),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3446⟩,⟨⟨Z642,(R (R Z5779 u36 36) u120 120),Z642,Z642⟩,⟨Z1505,(R (R Z6913 u10 10) u74 74),Z1505,Z1505⟩,⟨(R u37 Z2703 37),(R Z7455 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3757⟩,⟨⟨(R Z824 u72 72),(R Z6168 u71 71),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1655,(R Z7056 u71 71),Z1655,Z1655⟩,⟨(R u57 Z2952 57),Z7755,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z1036,(R Z6686 u111 111),Z1036,Z1036⟩,⟨(R u44 Z2233 44),(R (R Z7170 u71 71) u119 119),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3210,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5400,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1355,Z6833,Z1355,Z1355⟩,⟨Z2580,Z7308,Z2580,Z2580⟩,Z3572⟩,⟨⟨Z687,Z5814,Z687,Z687⟩,⟨Z1530,(R Z6954 u111 111),Z1530,Z1530⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z7513 u99 99),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,Z3817⟩,⟨⟨Z911,(R (R Z6195 u10 10) u74 74),Z911,Z911⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z7077 u71 71) u111 111),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7791 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1109,Z6727,Z1109,Z1109⟩,⟨Z2339,(R (R Z7191 u10 10) u74 74),Z2339,Z2339⟩,Z3271,(R Z4962 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5035,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1135,(R (R Z6753 u10 10) u74 74),Z1135,Z1135⟩,⟨Z2388,(R (R (R Z7229 u10 10) u74 74) u99 99),Z2388,Z2388⟩,Z3309⟩,⟨⟨(R Z326 u39 39),(R Z5503 u120 120),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u27 Z1402 27),Z6873,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2641 u99 99) u119 119),(R Z7386 u119 119),(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,Z3644⟩,⟨⟨Z729,Z5872,Z729,Z729⟩,⟨(R u91 Z1586 91),Z7000,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2864,(R Z7566 u119 119),Z2864,Z2864⟩,Z3875⟩,⟨⟨(R u91 Z979 91),Z6311,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),(R Z7115 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3155 u109 109) u117 117),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5125,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,Z6776,Z1202,Z1202⟩,⟨Z2445,(R (R Z7251 u10 10) u74 74),Z2445,Z2445⟩,Z3375⟩,⟨⟨(R u44 Z584 44),(R Z5747 u120 120),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u85 Z1475 85),(R Z6897 u71 71),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2670 u36 36),Z7431,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3742⟩,⟨⟨Z781,(R (R (R Z6101 u10 10) u71 71) u74 74),Z781,Z781⟩,⟨Z1641,(R (R (R Z7039 u10 10) u71 71) u74 74),Z1641,Z1641⟩,⟨(R u121 Z2937 121),Z7693,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z1022,Z6553,Z1022,Z1022⟩,⟨(R u44 Z2175 44),(R (R Z7142 u71 71) u99 99),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3198,(R (R Z4878 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5292,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6801 u111 111),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2553,(R (R Z7282 u10 10) u74 74),Z2553,Z2553⟩,Z3489⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z5785 u36 36) u120 120),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1510,Z6922,Z1510,Z1510⟩,⟨Z2760,(R Z7460 u99 99),Z2760,Z2760⟩,Z3786⟩,⟨⟨(R Z829 u72 72),(R (R Z6173 u10 10) u74 74),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7062 u71 71),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2976 121),(R Z7759 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1041,Z6697,Z1041,Z1041⟩,⟨(R u44 Z2242 44),(R (R Z7176 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R (R Z3258 u111 111) u119 119),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5408 u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1377 27),(R Z6837 u119 119),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2584,(R Z7315 u111 111),Z2584,Z2584⟩,Z3579⟩,⟨⟨Z701,(R Z5834 u120 120),Z701,Z701⟩,⟨Z1536,Z6972,Z1536,Z1536⟩,⟨(R (R Z2805 u102 102) u120 120),Z7525,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3823⟩,⟨⟨Z922,(R (R Z6210 u10 10) u74 74),Z922,Z922⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z7081 u71 71),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u44 Z3066 44),Z7837,(R u44 Z3066 44),(R u44 Z3066 44)⟩,(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z1113,(R Z6732 u71 71),Z1113,Z1113⟩,⟨Z2348,(R (R (R Z7197 u10 10) u74 74) u111 111),Z2348,Z2348⟩,Z3275,(R Z5013 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5018 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1124 85),(R (R Z6739 u71 71) u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2354 u38 38),(R (R Z7204 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3281⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5443,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z6845,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2589,(R Z7351 u119 119),Z2589,Z2589⟩,Z3602⟩,⟨⟨Z712,(R Z5848 u120 120),Z712,Z712⟩,⟨Z1547,Z6979,Z1547,Z1547⟩,⟨Z2817,(R Z7536 u99 99),Z2817,Z2817⟩,Z3839⟩,⟨⟨Z931,(R (R Z6220 u10 10) u74 74),Z931,Z931⟩,⟨Z1860,(R Z7089 u71 71),Z1860,Z1860⟩,⟨(R Z3099 u108 108),(R (R Z7848 u111 111) u119 119),(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R (R Z4822 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z35,Z5083,Z35,Z35⟩,⟨Z1140,(R (R Z6760 u10 10) u74 74),Z1140,Z1140⟩,⟨(R Z2403 u39 39),(R (R (R Z7236 u10 10) u74 74) u119 119),(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3321⟩,⟨⟨(R u91 Z541 91),(R Z5568 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R Z6879 u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2648,Z7401,Z2648,Z2648⟩,Z3661⟩,⟨⟨Z744,Z5974,Z744,Z744⟩,⟨(R u91 Z1597 91),(R Z7008 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2874,Z7649,Z2874,Z2874⟩,Z3883⟩,⟨⟨Z990,Z6359,Z990,Z990⟩,⟨(R u44 Z2128 44),(R Z7124 u71 71),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3174,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5183 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1224 u8 8),Z6783,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u104 Z2476 104),(R (R Z7256 u10 10) u74 74),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3384⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5760 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u85 Z1493 85),(R (R Z6903 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2688,(R Z7444 u99 99),Z2688,Z2688⟩,Z3749⟩,⟨⟨Z807,(R (R Z6134 u71 71) u99 99),Z807,Z807⟩,⟨Z1648,(R (R (R Z7047 u10 10) u71 71) u74 74),Z1648,Z1648⟩,⟨(R u121 Z2942 121),Z7719,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z1029,(R Z6579 u99 99),Z1029,Z1029⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z7161 u71 71) u119 119),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3203,(R (R (R Z4885 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z175,(R (R Z5378 u36 36) u120 120),Z175,Z175⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6820 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2563,(R (R Z7287 u10 10) u74 74),Z2563,Z2563⟩,Z3512⟩,⟨⟨Z674,Z5793,Z674,Z674⟩,⟨Z1516,Z6935,Z1516,Z1516⟩,⟨Z2771,Z7483,Z2771,Z2771⟩,Z3799⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6185 u10 10) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7067 u71 71),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7782 u99 99) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z6714 u10 10) u74 74),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z2278 37),(R (R (R Z7183 u10 10) u74 74) u111 111),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3264,(R Z4917 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5025 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1128 85),(R Z6745 u71 71),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2371,(R (R (R Z7210 u10 10) u74 74) u111 111),Z2371,Z2371⟩,Z3288⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5469 u36 36) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1388 91),(R Z6852 u99 99),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2593,Z7358,Z2593,Z2593⟩,Z3632⟩,⟨⟨(R Z719 u74 74),Z5854,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1565 27),Z6986,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2827 u39 39),Z7554,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3859⟩,⟨⟨Z935,(R (R (R Z6225 u10 10) u74 74) u119 119),Z935,Z935⟩,⟨(R u37 Z1885 37),(R (R Z7093 u71 71) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3103 u108 108),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5090,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z6765,Z1167,Z1167⟩,⟨(R Z2408 u39 39),(R (R Z7242 u10 10) u74 74),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3351⟩,⟨⟨(R u91 Z550 91),(R (R Z5713 u36 36) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R Z6885 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2654,Z7408,Z2654,Z2654⟩,Z3668⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R Z6082 u111 111),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1620,(R Z7028 u111 111),Z1620,Z1620⟩,⟨(R u57 Z2929 57),(R Z7657 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z3975 u8 8) u72 72)⟩,⟨⟨Z1003,Z6397,Z1003,Z1003⟩,⟨(R Z2164 u108 108),(R (R Z7132 u71 71) u111 111),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3181,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5199,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1238,Z6789,Z1238,Z1238⟩,⟨(R u57 Z2490 57),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨Z621,(R Z5765 u36 36),Z621,Z621⟩,⟨Z1502,(R (R (R Z6908 u10 10) u74 74) u99 99),Z1502,Z1502⟩,⟨(R Z2696 u120 120),Z7450,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3754⟩,⟨⟨Z816,(R Z6165 u71 71),Z816,Z816⟩,⟨Z1652,(R (R (R (R Z7051 u10 10) u71 71) u74 74) u119 119),Z1652,Z1652⟩,⟨Z2946,(R Z7737 u99 99),Z2946,Z2946⟩,(R (R (R Z4747 u8 8) u72 72) u120 120)⟩,⟨⟨Z1033,Z6657,Z1033,Z1033⟩,⟨(R u44 Z2227 44),(R (R Z7166 u71 71) u111 111),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3207,(R (R (R Z4890 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨Z187,Z5390,Z187,Z187⟩,⟨Z1344,Z6826,Z1344,Z1344⟩,⟨Z2574,(R (R Z7291 u10 10) u74 74),Z2574,Z2574⟩,Z3547⟩,⟨⟨Z681,Z5799,Z681,Z681⟩,⟨Z1526,Z6949,Z1526,Z1526⟩,⟨(R Z2778 u38 38),(R Z7507 u111 111),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3813⟩,⟨⟨Z906,(R (R Z6191 u10 10) u74 74),Z906,Z906⟩,⟨Z1758,(R Z7072 u71 71),Z1758,Z1758⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7786 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z1106,Z6721,Z1106,Z1106⟩,⟨Z2299,(R (R Z7187 u10 10) u74 74),Z2299,Z2299⟩,Z3268,(R Z4948 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5029,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1132,(R (R Z6749 u10 10) u74 74),Z1132,Z1132⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z7214 u10 10) u74 74),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3302⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5491,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u91 Z1393 91),Z6870,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2606,(R Z7366 u99 99),Z2606,Z2606⟩,Z3639⟩,⟨⟨Z724,(R Z5869 u120 120),Z724,Z724⟩,⟨(R u91 Z1580 91),(R Z6996 u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2860,(R Z7560 u111 111),Z2860,Z2860⟩,Z3868⟩,⟨⟨(R u91 Z971 91),(R (R Z6230 u10 10) u74 74),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2070 57),(R Z7112 u71 71),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3132 121),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5100,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1176 85),Z6773,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2439,(R (R (R Z7246 u10 10) u74 74) u119 119),Z2439,Z2439⟩,Z3359⟩,⟨⟨(R u91 Z558 91),Z5735,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,(R (R Z6892 u71 71) u99 99),Z1447,Z1447⟩,⟨Z2662,Z7428,Z2662,Z2662⟩,Z3727⟩,⟨⟨Z777,Z6087,Z777,Z777⟩,⟨Z1634,Z7035,Z1634,Z1634⟩,⟨(R u121 Z2933 121),Z7682,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4715 u120 120)⟩,⟨⟨Z1016,(R Z6533 u99 99),Z1016,Z1016⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7139 u71 71) u99 99),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3193,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z5282,(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6796,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2529 121),(R (R Z7279 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3469⟩,⟨⟨Z647,(R Z5780 u36 36),Z647,Z647⟩,⟨Z1506,(R (R Z6914 u10 10) u74 74),Z1506,Z1506⟩,⟨(R u37 Z2712 37),(R (R Z7456 u99 99) u111 111),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3763⟩,⟨⟨(R Z825 u72 72),(R (R Z6169 u10 10) u74 74),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1656,(R Z7057 u71 71),Z1656,Z1656⟩,⟨(R u121 Z2973 121),Z7756,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1038,(R Z6688 u111 111),Z1038,Z1038⟩,⟨(R u44 Z2235 44),(R (R Z7172 u71 71) u119 119),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3211,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5403,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1356 u74 74),(R Z6834 u111 111),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2581,Z7309,Z2581,Z2581⟩,Z3574⟩,⟨⟨Z691,(R Z5819 u120 120),Z691,Z691⟩,⟨Z1532,Z6955,Z1532,Z1532⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),Z7518,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,Z3818⟩,⟨⟨Z913,(R (R (R Z6197 u10 10) u74 74) u99 99),Z913,Z913⟩,⟨(R Z1762 u97 97),(R Z7078 u71 71),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7833 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1110,Z6728,Z1110,Z1110⟩,⟨Z2341,(R (R Z7192 u10 10) u74 74),Z2341,Z2341⟩,Z3272,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5039,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R (R Z6754 u10 10) u74 74),Z1136,Z1136⟩,⟨Z2389,(R (R Z7232 u10 10) u74 74),Z2389,Z2389⟩,(R Z3314 u120 120)⟩,⟨⟨(R u65 Z443 65),(R Z5505 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),(R Z6874 u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2642 u119 119),(R Z7388 u111 111),(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3645⟩,⟨⟨Z732,(R (R Z5961 u10 10) u74 74),Z732,Z732⟩,⟨(R u91 Z1590 91),(R Z7003 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2866,(R Z7643 u99 99),Z2866,Z2866⟩,Z3876⟩,⟨⟨(R u91 Z980 91),Z6346,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2106 121),(R Z7118 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3158,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5127,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,Z6778,Z1205,Z1205⟩,⟨(R u44 Z2447 44),(R (R (R Z7252 u10 10) u74 74) u111 111),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3376⟩,⟨⟨Z596,(R Z5748 u120 120),Z596,Z596⟩,⟨Z1476,(R Z6898 u71 71),Z1476,Z1476⟩,⟨(R Z2672 u36 36),Z7434,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3743⟩,⟨⟨(R Z798 u8 8),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1642,(R (R (R Z7041 u10 10) u71 71) u74 74),Z1642,Z1642⟩,⟨(R u121 Z2938 121),Z7696,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z1025,Z6554,Z1025,Z1025⟩,⟨(R u44 Z2179 44),(R (R (R Z7143 u71 71) u99 99) u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3199,(R (R (R Z4879 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5294 u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6803,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2554,(R (R (R Z7283 u10 10) u74 74) u111 111),Z2554,Z2554⟩,Z3491⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5787 u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1511,(R Z6923 u99 99),Z1511,Z1511⟩,⟨Z2762,(R Z7474 u111 111),Z2762,Z2762⟩,Z3787⟩,⟨⟨Z830,(R (R Z6174 u10 10) u74 74),Z830,Z830⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7063 u71 71) u111 111),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2977 121),(R Z7760 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R u85 Z1070 85),Z6698,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7177 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R Z3259 u119 119),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5409,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1378 91),(R Z6839 u99 99),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2585,(R Z7334 u99 99),Z2585,Z2585⟩,Z3589⟩,⟨⟨Z705,Z5836,Z705,Z705⟩,⟨Z1537,(R Z6973 u99 99),Z1537,Z1537⟩,⟨Z2808,(R Z7526 u111 111),Z2808,Z2808⟩,Z3824⟩,⟨⟨Z924,(R (R (R Z6214 u10 10) u74 74) u111 111),Z924,Z924⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z7083 u71 71),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u44 Z3069 44),Z7839,(R u44 Z3069 44),(R u44 Z3069 44)⟩,(R (R (R Z4809 u8 8) u72 72) u120 120)⟩,⟨⟨Z1114,(R Z6734 u71 71),Z1114,Z1114⟩,⟨(R Z2350 u38 38),(R (R Z7198 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3276,(R Z5014 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24318 ok24318)
