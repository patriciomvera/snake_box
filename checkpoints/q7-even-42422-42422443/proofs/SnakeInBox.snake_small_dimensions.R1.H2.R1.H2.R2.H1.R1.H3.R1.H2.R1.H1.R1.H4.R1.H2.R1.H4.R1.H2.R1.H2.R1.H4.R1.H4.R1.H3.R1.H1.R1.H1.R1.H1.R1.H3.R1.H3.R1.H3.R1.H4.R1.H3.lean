import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s29663 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294296514854936) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 94569274638376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 1044933531652653104) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 8560136005003482988558) (lf 1859795) (lf 1859795))) (node (node (lf 9740061028098481635332) (lf 98965375418420) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953460911) (lf 136350985551916) (lf 12953460911) (lf 12953460911)) (node (lf 14698569883) (lf 6051225685288554807304) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719069) (lf 9445624763136495632410) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954862087519223940) (lf 9150341748868272947224) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1531963) (lf 139652204838996) (lf 1531963) (lf 1531963)) (node (lf 59930162274341) (lf 8781713103371979554824) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195149) (lf 120959433146436) (lf 3195149) (lf 3195149))) (node (node (lf 122608365592731) (lf 6862972507520915324956) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 1112518859728715788) (lf 12953575599) (lf 12953575599)) (node (lf 1126030764565946594) (lf 8707745985290935238668) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260743) (lf 8781541999571487998020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138823) (lf 13087506460) (lf 1138823) (lf 1138823)) (node (lf 97318121808009) (lf 9150449844055423057960) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241820741) (lf 990900775847247923) (lf 6241820741) (lf 6241820741)) (node (lf 16980549861) (lf 8707863079980758712334) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 105564793733166) (lf 1466515) (lf 1466515)) (node (lf 138553297944732) (lf 8191093033839028895752) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138711704186634616894) (lf 108862657576996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 204809) (lf 7084387477402337886232) (lf 204809) (lf 204809)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229124) (lf 6936669403027247153164) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 140752253354076) (lf 3178785) (lf 3178785))) (node (node (lf 6509797401) (lf 10469769244) (lf 6509797401) (lf 6509797401)) (node (lf 4362543153) (lf 891790796242968590) (lf 4362543153) (lf 4362543153)) (node (lf 16980484269) (lf 8781650055176219508748) (lf 16980484269) (lf 16980484269)) (node (lf 3293533) (lf 8560289158177139441734) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4630618117) (lf 1134993976845107230) (lf 4630618117) (lf 4630618117)) (node (lf 59927477755949) (lf 9371972902526925963304) (lf 59927477755949) (lf 59927477755949)) (node (lf 122609976533143) (lf 1153042462899437660) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315284712) (lf 8781388854094412939290) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 783713206178758790) (lf 136348770959456) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564857) (lf 9298023803242437673012) (lf 1564857) (lf 1564857)) (node (lf 122610177982622) (lf 8117360100739585015816) (lf 122610177982622) (lf 122610177982622)) (node (lf 70927023611969) (lf 7305793448880598712356) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1286173) (lf 1143997876692320280) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919622172) (lf 9372081021903331885156) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 127008828350631) (lf 8560027917512914272268) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244337) (lf 8781532981377116962864) (lf 3244337) (lf 3244337))) (node (node (lf 55528088969251) (lf 1144000075715575836) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630403) (lf 1112485875318915098) (lf 1630403) (lf 1630403)) (node (lf 140203773485231) (lf 9445426598155821203470) (lf 140203773485231) (lf 140203773485231)) (node (lf 3244397) (lf 9445795942803289505896) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 13087637548) (lf 4764803079) (lf 4764803079)) (node (lf 61027123601455) (lf 7084387488397454164012) (lf 61027123601455) (lf 61027123601455)) (node (lf 1549291054145634328) (lf 7231754255613330292744) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846119099) (lf 8781442897289941483546) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295441555) (lf 7084252369413516525592) (lf 14295441555) (lf 14295441555)) (node (lf 3825639465) (lf 117660629778496) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 8117459179931387346952) (lf 15772459235) (lf 15772459235)) (node (lf 17249050817) (lf 108863462883376) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730843) (lf 7822176177757792567324) (lf 121508719730843) (lf 121508719730843)) (node (lf 103915996946589) (lf 1153057303420731400) (lf 103915996946589) (lf 103915996946589)) (node (lf 16712016103) (lf 8117360102938608271372) (lf 16712016103) (lf 16712016103)) (node (lf 3277117) (lf 7305793462074738245692) (lf 3277117) (lf 3277117))) (node (node (lf 6641602578041397330052) (lf 8412490003615593103390) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200121538) (lf 16577511494) (lf 126458200121538) (lf 126458200121538)) (node (lf 1153052362330144944) (lf 120955809267726) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 3408249)))) (node (node (node (node (lf 286727) (lf 13087473688) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 9297933724652820332584) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989263) (lf 1071955129416925232) (lf 6375989263) (lf 6375989263)) (node (lf 2007157) (lf 8560172033800502018062) (lf 2007157) (lf 2007157))) (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (node (lf 12953460909) (lf 954857685445673004) (lf 12953460909) (lf 12953460909)) (node (lf 68725987057749) (lf 7231817306008113594376) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 8781641055673546145818) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838725143) (lf 7084324427007554584600) (lf 5838725143) (lf 5838725143)) (node (lf 138001528627387) (lf 139652339056726) (lf 138001528627387) (lf 138001528627387)) (node (lf 130307497681093) (lf 78074720927756) (lf 130307497681093) (lf 130307497681093)) (node (lf 3326221) (lf 130855037943876) (lf 3326221) (lf 3326221))) (node (node (lf 999886538786652302) (lf 6862999529118679597084) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 1153057303689166860) (lf 12819325087) (lf 12819325087)) (node (lf 1639370194860933164) (lf 8191246158425383026700) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3195211) (lf 8781641078763290329156) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 1026927927893983260) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 126455112319016) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785989) (lf 1062958375723958342) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443547829) (lf 8781695092272004923406) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716797751741530148) (lf 126455514972206) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701911) (lf 96766150443016) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 129753378816036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 1026937269984690260) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003074083391570215076) (lf 8191048000041778364428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293473) (lf 140752387571806) (lf 3293473) (lf 3293473))) (node (node (lf 1297089471254331416) (lf 138548935098396) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 141300197728433) (lf 1044913185855266830) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826438291503) (lf 9445777877827245113356) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244383) (lf 8781713137456840015942) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074084997) (lf 783718703467708456) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 7084333445201925619756) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553853078) (lf 1071984266676387944) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 120956614574106) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1450127) (lf 139647305891936) (lf 1450127) (lf 1450127)) (node (lf 1564851) (lf 139650057355316) (lf 1564851) (lf 1564851)) (node (lf 6510338141) (lf 8781442887394336833544) (lf 6510338141) (lf 6510338141)) (node (lf 70926620958785) (lf 9445615761434799013924) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 51129237069837) (lf 6420178592157042720796) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187741) (lf 806234502379896840) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076843046387410583718) (lf 96766418878476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 8707755012281399296048) (lf 3391797) (lf 3391797))) (node (node (lf 88253503491431971867082756) (lf 9298275991627431346204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221260487139394) (lf 16577232932) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1958121) (lf 7231862345302922264590) (lf 1958121) (lf 1958121)) (lf 3162479))) (node (node (node (lf 11208302727) (lf 1116987274916986924) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 9150422824656682041388) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241869907) (lf 8707493781512778776584) (lf 6241869907) (lf 6241869907)) (node (lf 68727732019293) (lf 8707709964190497603610) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12147990681) (lf 6346391613663047041048) (lf 12147990681) (lf 12147990681)) (node (lf 4362543129) (lf 139650862661696) (lf 4362543129) (lf 4362543129)) (node (lf 15772442787) (lf 9445624753240890982408) (lf 15772442787) (lf 15772442787)) (node (lf 3252619) (lf 129754184122416) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730829) (lf 9297915703657241051164) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697964) (lf 16577036300) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15638241449) (lf 8781442889593360089100) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 8781532987974186729532) (lf 3408193) (lf 3408193))) (node (node (lf 8412526040113556504708) (lf 7084360459103108497438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 15839158380) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 130851414065166) (lf 2023669) (lf 2023669)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 107212585041944) (lf 548883) (lf 548883)) (node (lf 31339370061833) (lf 8486285992607378423848) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698586323) (lf 891820490371940420) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 8117459183229922230286) (lf 8389566517) (lf 8389566517))) (node (node (lf 11342651529) (lf 1135012668542779456) (lf 11342651529) (lf 11342651529)) (node (lf 12953460905) (lf 9150548925446248644652) (lf 12953460905) (lf 12953460905)) (node (lf 12839492374438441861204) (lf 8781343808202534502408) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 8781650062872800903194) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429659287) (lf 774702705234247704) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 16912449632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132901) (lf 7305550241306580729868) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 127556637229126) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140077751713934) (lf 7084387479601361141788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9530433550) (lf 17114325151) (lf 17114325151)) (node (lf 15906726117) (lf 9445624755439914237964) (lf 15906726117) (lf 15906726117)) (node (lf 3211609) (lf 8707908145663846449220) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 878300893987373086) (lf 1597587) (lf 1597587)) (node (lf 8560118005452542083208) (lf 954855486422417448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832804037) (lf 1153030368271532102) (lf 14832804037) (lf 14832804037)) (node (lf 974951) (lf 9445804900524521013262) (lf 974951) (lf 974951))) (node (node (lf 774704907278172292) (lf 116561319559252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12685058213) (lf 1116988373153349678) (lf 12685058213) (lf 12685058213)) (node (lf 105784551419033653416149022) (lf 120955406614536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881518900173848766) (lf 7305703376888051138596) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85232590957988797898440714) (lf 7896161310237346398232) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311925) (lf 1144031961552781398) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214755541699262988326) (lf 9445426597056309575692) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195173) (lf 140753327095916) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231151792) (lf 1062947927880466446) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13503584176538449985582) (lf 6051225688587089690638) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3514795) (lf 8707908158857985982556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 107213658783784) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 8486285994806401679404) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167513) (lf 1153051258992459884) (lf 5839167513) (lf 5839167513)) (node (lf 17114833147) (lf 130852219371546) (lf 17114833147) (lf 17114833147))) (node (node (lf 96766553849992) (lf 1144050654123114616) (lf 96766553849992) (lf 96766553849992)) (node (lf 1564823) (lf 864793389479493690) (lf 1564823) (lf 1564823)) (node (lf 794719) (lf 8560136001704948105224) (lf 794719) (lf 794719)) (node (lf 141304359002361) (lf 8191345250811324891172) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6241624093) (lf 7895918118056491204636) (lf 6241624093) (lf 6241624093)) (node (lf 103916399599773) (lf 1112485874110955528) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500755045) (lf 120955675049996) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 8707854091473201627184) (lf 3522869) (lf 3522869))) (node (node (lf 125905424130211) (lf 7084306415907579953182) (lf 125905424130211) (lf 125905424130211)) (node (lf 116561454579844) (lf 1112510065246175268) (lf 116561454579844) (lf 116561454579844)) (node (lf 17248919785) (lf 8560027918612425900046) (lf 17248919785) (lf 17248919785)) (lf 3342703))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 864785692898099244) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 78074452492296) (lf 6376087579) (lf 6376087579)) (node (lf 68727329366109) (lf 8191237158922709663770) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295670937) (lf 86871619387416) (lf 14295670937) (lf 14295670937)) (node (lf 12416622745) (lf 1026926274868412480) (lf 12416622745) (lf 12416622745)) (node (lf 59930162520133) (lf 8781641045777941495816) (lf 59930162520133) (lf 59930162520133)) (node (lf 3383707) (lf 108864268189756) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 6862963500321660567580) (lf 6375596059) (lf 6375596059)) (node (lf 9298023808193998979228) (lf 846775145632071692) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 8117414146134136815628) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 8707854098070271393852) (lf 3195205) (lf 3195205))) (node (node (lf 6912548903) (lf 9150449838557864919070) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 17181335680) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 8117360104038119899150) (lf 2007219) (lf 2007219)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1134990678310223896) (lf 1138821) (lf 1138821)) (node (lf 89464347826474012186542088) (lf 8412553059507934543912) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1744981) (lf 1044942877702815812) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 8560280120191559106574) (lf 16980582645) (lf 16980582645))) (node (node (lf 221195) (lf 14362894422) (lf 221195) (lf 221195)) (node (lf 417827) (lf 1135001672419639340) (lf 417827) (lf 417827)) (node (lf 121510733455517) (lf 6936714436824497684488) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872510601273245884) (lf 9445795899922336022554) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429708439) (lf 783709904489005080) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 139653278580836) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081079493) (lf 9445372553860781031436) (lf 134706081079493) (lf 134706081079493)) (node (lf 3195163) (lf 122060555403356) (lf 3195163) (lf 3195163))) (node (node (lf 4362330137) (lf 9150422815860589019164) (lf 4362330137) (lf 4362330137)) (node (lf 4362575929) (lf 1112492471583473678) (lf 4362575929) (lf 4362575929)) (node (lf 130307900350637) (lf 8781641047976964751372) (lf 130307900350637) (lf 130307900350637)) (node (lf 3178845) (lf 8560280150977884684358) (lf 3178845) (lf 3178845)))) (node (node (node (lf 872488965) (lf 963857191004717086) (lf 872488965) (lf 872488965)) (node (lf 33538393350181) (lf 1116985074618466344) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 1062970470351863900) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 7305649328194964455450) (lf 2023655) (lf 2023655))) (node (node (lf 9961593105863866925062) (lf 117657073090646) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 466983) (lf 9150422829054728552500) (lf 466983) (lf 466983)) (node (lf 122610245099679) (lf 130851011411976) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841377) (lf 8781442902787499622436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8043492070650799079562) (lf 9150548914451132366872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33538661785629) (lf 1144040757645852768) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777095) (lf 7231862344203410636812) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375401) (lf 8117450194722365145136) (lf 3375401) (lf 3375401))) (node (node (lf 15235063971) (lf 9371909845535072895004) (lf 15235063971) (lf 15235063971)) (node (lf 581699) (lf 1152999578523328526) (lf 581699) (lf 581699)) (node (lf 17114718439) (lf 7231817309306648477710) (lf 17114718439) (lf 17114718439)) (node (lf 3457383) (lf 9445795936206219739228) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 878297596391964716) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 7084360466799689891884) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120967253) (lf 5682227753418909384712) (lf 8120967253) (lf 8120967253)) (node (lf 17114816747) (lf 8117360110635189665818) (lf 17114816747) (lf 17114816747))) (node (node (lf 1728659) (lf 6198808653873847435288) (lf 1728659) (lf 1728659)) (node (lf 2023575) (lf 138550948364346) (lf 2023575) (lf 2023575)) (node (lf 8657838173) (lf 8191237149027105013768) (lf 8657838173) (lf 8657838173)) (node (lf 141304358969537) (lf 9445795905419894161444) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12684861595) (lf 6420223628153316507676) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 1062947927477813256) (lf 139101174472885) (lf 139101174472885)) (node (lf 1621353597059760168) (lf 130851279847436) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473719) (lf 8781650074967428808752) (lf 3473719) (lf 3473719))) (node (node (lf 125905692598437) (lf 6420241643651337650206) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 16577331248) (lf 1630279) (lf 1630279)) (node (lf 2105577) (lf 96766553096206) (lf 2105577) (lf 2105577)) (lf 3424627))) (node (node (node (lf 1122313) (lf 1116999921649516590) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 116559775957036) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 8190993954647226564616) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792886373586534460) (lf 9445615755937240875034) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 810733705035399300) (lf 7084306412609045069848) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711688377) (lf 1144019866924875840) (lf 16711688377) (lf 16711688377)) (node (lf 59930430971941) (lf 8781650052977196253192) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260681) (lf 129754989428796) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572064459407374) (lf 774704904257503260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341883) (lf 1112510063635562508) (lf 8523341883) (lf 8523341883)) (node (lf 15906726115) (lf 7305793435686459179020) (lf 15906726115) (lf 15906726115)) (node (lf 3342661) (lf 8117459212916736180292) (lf 3342661) (lf 3342661))) (node (node (lf 15503532199) (lf 125354929586206) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 1112497971423395888) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 8781442890692871716878) (lf 2023603) (lf 2023603)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 878300893584719896) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 774711501327269928) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 1112516663121346608) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 8707709957593427836942) (lf 1859763) (lf 1859763))) (node (node (lf 1188972293469052934) (lf 107214464090164) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12953460911) (lf 138550008840236) (lf 12953460911) (lf 12953460911)) (node (lf 16846119067) (lf 84671522357256) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 8191345245313766752282) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 954862087519273092) (lf 6420241640352802766872) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11585104751533025091634) (lf 14362083414) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 107598678058756990325784612) (lf 9445795890026731372552) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244301) (lf 122058944790596) (lf 3244301) (lf 3244301))) (node (node (lf 122606218043535) (lf 7084333436405832597532) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 1071955127001006092) (lf 12953575583) (lf 12953575583)) (node (lf 1941613) (lf 8781532961585907662860) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 8191345268403510935620) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 954848892238331932) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 9371810772940340330536) (lf 128104984289445) (lf 128104984289445)) (node (lf 7852499029) (lf 990900777659367494) (lf 7852499029) (lf 7852499029)) (node (lf 16980549845) (lf 8781650056275731136526) (lf 16980549845) (lf 16980549845))) (node (node (lf 1206980094170578948) (lf 16644137080) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482805) (lf 864786792409727022) (lf 1482805) (lf 1482805)) (node (lf 1135028616763703452) (lf 8707601867903835865096) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304358887647) (lf 120957285662756) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268893321) (lf 837753100017549336) (lf 10268893321) (lf 10268893321)) (node (lf 33539064504349) (lf 139654889193596) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074085041039229092) (lf 7231817308207136849932) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 127558247841886) (lf 3211553) (lf 3211553))) (node (node (lf 6510092317) (lf 125354795368476) (lf 6510092317) (lf 6510092317)) (node (lf 8657575985) (lf 891811142040076302) (lf 8657575985) (lf 8657575985)) (node (lf 139104127590573) (lf 9445732841830971326476) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342685) (lf 8707863110767084290118) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4630814725) (lf 1144001176099864606) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 9298275998224501112872) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951430) (lf 1071978769118249054) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 96767358402586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1171597) (lf 136352529055840) (lf 1171597) (lf 1171597)) (node (lf 1515687) (lf 9371810779537410097204) (lf 1515687) (lf 1515687)) (node (lf 139652943790238) (lf 8191147077034557440008) (lf 139652943790238) (lf 139652943790238)) (node (lf 70926889590881) (lf 8191237164420267802660) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1946378253) (lf 9298275989428408090648) (lf 1946378253) (lf 1946378253)) (node (lf 95509714830349899516968988) (lf 9372081023002843512934) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 131407143297191) (lf 8707601870102859120652) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 8117459201921619902512) (lf 3309873) (lf 3309873))) (node (node (lf 29140078370853) (lf 9150611967044938924060) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 891811142845382682) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 90169483231246) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3260781) (lf 9445804952201567518828) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1543626759) (lf 954857688331354156) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 7822257251347178405932) (lf 61026184060943) (lf 61026184060943)) (node (lf 1549304248956256280) (lf 7305541231908302716936) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 9372081034554964132026) (lf 7231970438291049119770) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12147990675) (lf 85772107743256) (lf 12147990675) (lf 12147990675)) (node (lf 3825639449) (lf 12885688384) (lf 3825639449) (lf 3825639449)) (node (lf 15369789603) (lf 8191246156226359771144) (lf 15369789603) (lf 15369789603)) (node (lf 17249018049) (lf 120958090969136) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684861581) (lf 756690505747988508) (lf 12684861581) (lf 12684861581)) (node (lf 139100905971885) (lf 806222408020246540) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638257833) (lf 8191147079233580695564) (lf 15638257833) (lf 15638257833)) (node (lf 3309885) (lf 8117450201319434911804) (lf 3309885) (lf 3309885))) (node (node (lf 8412526040113757855906) (lf 9371720695450234617886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 14765416540) (lf 117661100425350) (lf 117661100425350)) (node (lf 1007733) (lf 122055320911886) (lf 1007733) (lf 1007733)) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 954846693215076376) (lf 548871) (lf 548871)) (node (lf 57727649128485) (lf 95668786282536) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731087) (lf 1112519961656279088) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 8707745986390446866446) (lf 8121131109) (lf 8121131109))) (node (node (lf 92919001325703) (lf 963875882702389312) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953460909) (lf 9150539918246993887276) (lf 12953460909) (lf 12953460909)) (node (lf 53332555767837) (lf 8117261021547782684680) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 9445723842328297963546) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 15301640288) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681061) (lf 6493893502061884063756) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162383) (lf 140750642741316) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 7084360458003596869660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 806234502782550030) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399517228) (lf 8560181039900245147660) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3244363) (lf 8560289157077627813956) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832804051) (lf 1112518863621029958) (lf 14832804051) (lf 14832804051)) (node (lf 16443416757) (lf 9445777878926756741134) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537246853) (lf 17047249022) (lf 10537246853) (lf 10537246853)) (node (lf 103916265447589) (lf 136351119769646) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 103363220307976) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099734106334) (lf 130852890460196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 32437673631771) (lf 10201333784) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 1117009263874277460) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041038983332) (lf 8559982881516640485388) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326241) (lf 129757942218856) (lf 3326241) (lf 3326241))) (node (node (lf 1297089473536049180) (lf 139648446742556) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 869299194305118384) (lf 1044933529370951694) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13503584176538450182222) (lf 8781713105571002810380) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3277151) (lf 8560289170271767347292) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 864783496760524840) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 95669054717996) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798001593970114710) (lf 1153049059969204328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 122056126218266) (lf 8523849851) (lf 8523849851))) (node (node (lf 1155209) (lf 139651063988320) (lf 1155209) (lf 1155209)) (node (lf 1466535) (lf 1135006070466150452) (lf 1466535) (lf 1466535)) (node (lf 70925010329693) (lf 7231970428395444469768) (lf 70925010329693) (lf 70925010329693)) (node (lf 14167680482238421270592) (lf 8117459195324550135844) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 51131384569883) (lf 6862900449926877265948) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472891) (lf 12013600776) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 103363488743436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 8781541988576371720240) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 9372062967922403770396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459212463387459588) (lf 806241101328810020) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2105583) (lf 7305649321597894688782) (lf 2105583) (lf 2105583)) (lf 3211631))) (node (node (node (lf 13355786375) (lf 1116999921515298860) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082833550) (lf 9297996777246626889772) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8255152219) (lf 8781280757807751200776) (lf 8255152219) (lf 8255152219)) (node (lf 70926889492573) (lf 8781496940485470027802) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14295474329) (lf 6641539518842936737816) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 954868680561950784) (lf 8120639529) (lf 8120639529)) (node (lf 8634112179769926238370) (lf 8191345235418162102280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 130853695766576) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651873420) (lf 9371702679952213475356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697948) (lf 792710503654096908) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835899561) (lf 9445525676248111906828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440961) (lf 8560181066288524214332) (lf 3440961) (lf 3440961))) (node (node (lf 8412526040113757855876) (lf 7084387480700872769566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 16577822828) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 140747018862606) (lf 2056437) (lf 2056437)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 1026927927625547800) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 7084360464600666636328) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698602707) (lf 1112497972765573188) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 8560181040999756775438) (lf 7852564565) (lf 7852564565))) (node (node (lf 756688309476966532) (lf 1144019867797536832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1581233) (lf 9371909854331165917228) (lf 1581233) (lf 1581233)) (node (lf 12839366271999406669852) (lf 9445426594857286320136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 8707908122574102265882) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671546515) (lf 8412490000317058220056) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 17046683744) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 134705812644037) (lf 8190993956846249820172) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293455) (lf 129755660517446) (lf 3293455) (lf 3293455))) (node (node (lf 2080612377) (lf 102265050841116) (lf 2080612377) (lf 2080612377)) (node (lf 1581121) (lf 16577052686) (lf 1581121) (lf 1581121)) (node (lf 16980484331) (lf 8191345237617185357836) (lf 16980484331) (lf 16980484331)) (node (lf 3227993) (lf 8781713136357328388164) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 864777999202385950) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123400) (lf 9150539916047970631720) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16443482325) (lf 1153057307581481030) (lf 16443482325) (lf 16443482325)) (node (lf 974935) (lf 90170288537626) (lf 974935) (lf 974935))) (node (node (lf 1171471) (lf 1117009265149542484) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 7084387492795500675124) (lf 16443220149) (lf 16443220149)) (node (lf 105785658228184424664186910) (lf 122054918258696) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9408965512754617893054) (lf 8117360116132747804708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 85232590957989897410068490) (lf 954846690329395224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738221912093) (lf 1135032458745249888) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777123) (lf 90169349013516) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227941) (lf 140753461313646) (lf 3227941) (lf 3227941))) (node (node (lf 6644080675) (lf 9298113862040845713436) (lf 6644080675) (lf 6644080675)) (node (lf 1153027620231119024) (lf 1071955127135223822) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13503584176538181550126) (lf 84671925010446) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375461) (lf 8781695135152958406748) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1351813) (lf 1116999921246863400) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 9150368781461153497132) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120967255) (lf 1153052358504087662) (lf 8120967255) (lf 8120967255)) (node (lf 16980599019) (lf 140747824168986) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 1144050657881211000) (lf 1204243) (lf 1204243)) (node (lf 2023615) (lf 9150449853951027707962) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 8707709954294892953608) (lf 8657838175) (lf 8657838175)) (node (lf 17249067261) (lf 8707854084876131860516) (lf 17249067261) (lf 17249067261))) (node (node (lf 51131384569869) (lf 711654509474201628) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 882803942382665736) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273498665) (lf 122055186694156) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359031) (lf 8781641067768174051376) (lf 3359031) (lf 3359031))) (node (node (lf 99517413499043) (lf 92369580261406) (lf 99517413499043) (lf 99517413499043)) (node (lf 125357547602052) (lf 1071955128611618852) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941737) (lf 8707601871202370748430) (lf 1941737) (lf 1941737)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 11678081070) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 9150449846254446313516) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 6493893499862860808200) (lf 14967087323) (lf 14967087323)) (node (lf 68726792364093) (lf 8560172040397571784730) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295474309) (lf 711652310450946072) (lf 14295474309) (lf 14295474309)) (node (lf 16711622837) (lf 1035933474257371200) (lf 16711622837) (lf 16711622837)) (node (lf 59930162520101) (lf 9445723832432693313544) (lf 59930162520101) (lf 59930162520101)) (node (lf 3178761) (lf 120958896275516) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 7084324429206577840156) (lf 6375596055) (lf 6375596055)) (node (lf 4362592287) (lf 882803942651101196) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 8560136003903971360780) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 8781641074365243818044) (lf 3227973) (lf 3227973))) (node (node (lf 11342766243) (lf 9371810767442782191646) (lf 11342766243) (lf 11342766243)) (node (lf 12175328519692063621130) (lf 882803945067020336) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056439) (lf 8191147080333092323342) (lf 2056439) (lf 2056439)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 878294296783290396) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 105564391079976) (lf 97318121824421) (lf 97318121824421)) (node (lf 6241820755) (lf 1062957276212330564) (lf 6241820755) (lf 6241820755)) (node (lf 16712114405) (lf 8707854072781503954958) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155211) (lf 1138784) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 1144008871808598060) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 7231862342004387381256) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 9445804907121590779930) (lf 2089087) (lf 2089087))) (node (node (lf 14429642887) (lf 9150368770466037219352) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 136354877866086) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079461) (lf 6051225687487578062860) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277083) (lf 127558113624156) (lf 3277083) (lf 3277083))) (node (node (lf 6509813785) (lf 105563585773596) (lf 6509813785) (lf 6509813785)) (node (lf 4362575921) (lf 882783596854009870) (lf 4362575921) (lf 4362575921)) (node (lf 139104127639725) (lf 9445723834631716569100) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195229) (lf 8707854103567829532742) (lf 3195229) (lf 3195229)))) (node (node (node (lf 2483101701) (lf 86870747512862) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1134999473396383784) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054855) (lf 1112518865097424988) (lf 6376054855) (lf 6376054855)) (node (lf 2023639) (lf 8117306067439661121562) (lf 2023639) (lf 2023639))) (node (node (lf 9961593105864873598986) (lf 1117010364661170262) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516135) (lf 9297996781644673400884) (lf 516135) (lf 516135)) (node (lf 140202699612319) (lf 140746616209416) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841345) (lf 8117414159328276348964) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8043618172539944263818) (lf 1026904284635856920) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810925) (lf 1135043453861691488) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777063) (lf 7305649320498383061004) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457321) (lf 8191237171017337569328) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 1026906483659112476) (lf 15235080355) (lf 15235080355)) (node (lf 680003) (lf 10335182874) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 7305604285601620901902) (lf 16040911023) (lf 16040911023)) (node (lf 3309929) (lf 9445804943405474496604) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006706695) (lf 864785695783780396) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 810742497369554988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510256153) (lf 6051162634893771505672) (lf 6510256153) (lf 6510256153)) (node (lf 17114816731) (lf 8191147086930162090010) (lf 17114816731) (lf 17114816731))) (node (node (lf 10403111059) (lf 6346382606463792283672) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 139650460008506) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1056865) (lf 8560172030501967134728) (lf 1056865) (lf 1056865)) (node (lf 17249067201) (lf 9445804912619148918820) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832345243) (lf 6862945485923151052828) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 1071955126732570632) (lf 106115557073053) (lf 106115557073053)) (node (lf 1621361843598295080) (lf 140746884644876) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3359035) (lf 8707908134668730171440) (lf 3359035) (lf 3359035))) (node (node (lf 125905424130181) (lf 7084324430306089467934) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027664488512300269574) (lf 12617932860) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248886961) (lf 103363622961166) (lf 17248886961) (lf 17248886961)) (lf 3473779))) (node (node (node (lf 9740061028098481635332) (lf 1144009972192886830) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369121227842879528) (lf 117659287601196) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967070931) (lf 8559928836122088685576) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180253) (lf 8191246166121964421146) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 954848893111255172) (lf 92369177608216) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416524441) (lf 9298185939426093072448) (lf 12416524441) (lf 12416524441)) (node (lf 57731139018789) (lf 8707908112678497615880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 130854501072956) (lf 3293449) (lf 3293449))) (node (node (lf 87421577519247) (lf 9150359765465805717532) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 1112511163147206668) (lf 4228243487) (lf 4228243487)) (node (lf 16846266603) (lf 8117450174931155845132) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 8191246189211708604484) (lf 3162439) (lf 3162439))) (node (node (lf 15503515811) (lf 139648580960286) (lf 15503515811) (lf 15503515811)) (node (lf 1794187) (lf 990888681219186736) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 7231970431693979353102) (lf 2056419) (lf 2056419)) (lf 3309953))))) (node (node (node (node (node (lf 548869) (lf 864774700667502616) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8412490009113151242280) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181903) (lf 1062947930162167856) (lf 5302181903) (lf 5302181903)) (node (lf 1728691) (lf 8117450176030667472910) (lf 1728691) (lf 1728691))) (node (node (lf 1188972293469052932) (lf 1116999922052169780) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686313) (lf 139649520484396) (lf 11879686313) (lf 11879686313)) (node (lf 9224371956933029675162) (lf 6493947543058389352456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 8560280126788628873242) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237015) (lf 6641602569237720039448) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 126458199326806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474425541) (lf 9445804897225986129928) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260685) (lf 127556503011396) (lf 3260685) (lf 3260685))) (node (node (lf 122608365592719) (lf 783712103512260636) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 1112519959240359948) (lf 17114341567) (lf 17114341567)) (node (lf 68726792429613) (lf 9445615748240659480588) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342663) (lf 8560280149878373056580) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335431) (lf 85771235885084) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 11275075624) (lf 101716168319113) (lf 101716168319113)) (node (lf 7852433477) (lf 999907980940656710) (lf 7852433477) (lf 7852433477)) (node (lf 16980549813) (lf 9445732842930482954254) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206988890263601156) (lf 16644595832) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568025198314593337380) (lf 11677728814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138553297895580) (lf 8781388844198808289288) (lf 138553297895580) (lf 138553297895580)) (node (lf 141304358756543) (lf 122056797306916) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12416393353) (lf 105563317338136) (lf 12416393353) (lf 12416393353)) (node (lf 68723570860085) (lf 963886874932985940) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 7305604284502109274124) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 129757271130206) (lf 3244321) (lf 3244321))) (node (node (lf 6510092313) (lf 126454307012636) (lf 6510092313) (lf 6510092313)) (node (lf 96718788228421268288241712) (lf 1112497969141694478) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135037413930598572) (lf 8707908114877520871436) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162463) (lf 8781650087062056714310) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9463472261) (lf 774711504212951080) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 9372062974519473537064) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951382) (lf 1112519964743286878) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 103364428267546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11879440521) (lf 138547794247776) (lf 11879440521) (lf 11879440521)) (node (lf 1515671) (lf 125356405981236) (lf 1515671) (lf 1515671)) (node (lf 139652943757470) (lf 8560081958509419560968) (lf 139652943757470) (lf 139652943757470)) (node (lf 70926889590849) (lf 8707745998485074772004) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 4093878299) (lf 9372062965723380514840) (lf 4093878299) (lf 4093878299)) (node (lf 106115557187765) (lf 806221308240166920) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266394310) (lf 8781388846397831544844) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326257) (lf 8191246178216592326704) (lf 3326257) (lf 3326257))) (node (node (lf 55528357437477) (lf 9298185919634883772444) (lf 55528357437477) (lf 55528357437477)) (node (lf 1859779) (lf 990890334647713818) (lf 1859779) (lf 1859779)) (node (lf 17248936173) (lf 6493992582353198022670) (lf 17248936173) (lf 17248936173)) (lf 3309933))) (node (node (node (lf 4764852231) (lf 94567328907308) (lf 4764852231) (lf 4764852231)) (node (lf 131404458745999) (lf 837764095133827116) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794139) (lf 8190984947447971807240) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8117414153830718210074) (lf 2072701) (lf 2072701))) (node (node (lf 14295474323) (lf 702645111196188696) (lf 14295474323) (lf 14295474323)) (node (lf 8120639541) (lf 136352327729216) (lf 8120639541) (lf 8120639541)) (node (lf 15772475619) (lf 8707754990291166740488) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410560) (lf 122057602613296) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 14832345229) (lf 8412471988117571960860) (lf 14832345229) (lf 14832345229)) (node (lf 139100905906333) (lf 806234502648332300) (lf 139100905906333) (lf 139100905906333)) (node (lf 136904835915945) (lf 8560081960708442816524) (lf 136904835915945) (lf 136904835915945)) (node (lf 3350935) (lf 8560172059089269456956) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 16577691740) (lf 126457193447558) (lf 126457193447558)) (node (lf 1007699) (lf 127552879132686) (lf 1007699) (lf 1007699)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 954870333587488792) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 783718700582027304) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704933395) (lf 1071960077420576828) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 8781532962685419290638) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268778629) (lf 105562445185088) (lf 10268778629) (lf 10268778629)) (node (lf 1450157) (lf 9298113870836938735660) (lf 1450157) (lf 1450157)) (node (lf 68725987057693) (lf 8191047997842755108872) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 8560289133987883630618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671562903) (lf 7822194189957278826520) (lf 10671562903) (lf 10671562903)) (node (lf 855787295844221082) (lf 15435874400) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 125909316706469) (lf 6936615359831718608908) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211535) (lf 120959567364166) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459918) (lf 98966515908636) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9529876494) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 8707754992490189996044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342667) (lf 8707863109667572662340) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 1134992877333479452) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 138549740404776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14295916741) (lf 1071965574978715718) (lf 14295916741) (lf 14295916741)) (node (lf 991351) (lf 8781713106670514438158) (lf 991351) (lf 991351))) (node (node (lf 11610988677) (lf 963886881576763476) (lf 11610988677) (lf 11610988677)) (node (lf 12685090997) (lf 139649654702126) (lf 12685090997) (lf 12685090997)) (node (lf 69825498701855) (lf 107761266884616) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106302) (lf 140748495257636) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85232590831888008332066826) (lf 136349643374616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 9298185950421209350228) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 8707556834106585333772) (lf 1892455) (lf 1892455)) (node (lf 3391779) (lf 140753058660456) (lf 3391779) (lf 3391779))) (node (node (lf 1297089473536049176) (lf 954848889352650780) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 9445602264933595545776) (lf 1044913186862333966) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13503584176538450182190) (lf 9445795892225754628108) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3318163) (lf 8707863122861712195676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 13087604776) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 783720899605282860) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510272597) (lf 1071986465699643500) (lf 6510272597) (lf 6510272597)) (node (lf 8389615675) (lf 127553684439066) (lf 8389615675) (lf 8389615675))) (node (node (lf 1450125) (lf 1117019164512288870) (lf 1450125) (lf 1450125)) (node (lf 1466519) (lf 9298185932829023305780) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 7305757404690416893960) (lf 6510338141) (lf 6510338141)) (node (lf 14167680482238152835136) (lf 8191246171619522560036) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 4093878285) (lf 7084261378811794538524) (lf 4093878285) (lf 4093878285)) (node (lf 103916399665325) (lf 16577003528) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870067985174806694) (lf 107761535320076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 8191345257408394657840) (lf 3473717) (lf 3473717))) (node (node (lf 95119098552483) (lf 6346436652957855711262) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459221259480481796) (lf 882803944261713956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17248936113) (lf 8117306060842591354894) (lf 17248936113) (lf 17248936113)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 878300895061114926) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731410574) (lf 105564659515436) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241869851) (lf 9445363544462503018504) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 7305793443383040573466) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12147957893) (lf 6862900447727854010392) (lf 12147957893) (lf 12147957893)) (node (lf 12953526453) (lf 8486457142587358347328) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 8560280116893024223240) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 140749300564016) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 6420241642551826022428) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 792710508217499660) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16712016041) (lf 7231970430594467725324) (lf 16712016041) (lf 16712016041)) (node (lf 3547567) (lf 8191345264005464424508) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 15973376110) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 7231916388498450808846) (lf 2007267) (lf 2007267)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279800709144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 8412526037910170271784) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430134419) (lf 999906875724562483) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8781541969884674048014) (lf 7852564533) (lf 7852564533))) (node (node (lf 106507) (lf 14228217940) (lf 106507) (lf 106507)) (node (lf 434227) (lf 1026915279752134700) (lf 434227) (lf 434227)) (node (lf 12839492374438441861148) (lf 90169080578056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513899808129212) (lf 8781695098869074690074) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 9150359763266782461976) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 126459138850916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134705812644005) (lf 8559928838321111941132) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326223) (lf 130855172161606) (lf 3326223) (lf 3326223))) (node (node (lf 4362330141) (lf 7822257242551085383708) (lf 4362330141) (lf 4362330141)) (node (lf 4362592317) (lf 1112485874513608718) (lf 4362592317) (lf 4362592317)) (node (lf 15906726061) (lf 8560280119092047478796) (lf 15906726061) (lf 15906726061)) (node (lf 3277145) (lf 9445795923012080205892) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 10604339230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034107016) (lf 9298113868637915480104) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16443416773) (lf 1044956071842349148) (lf 16443416773) (lf 16443416773)) (node (lf 2040055) (lf 6493992588950267789338) (lf 2040055) (lf 2040055))) (node (node (lf 9961448981879698046982) (lf 1117009268907638868) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16443154597) (lf 102266661453876) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424664121374) (lf 127552476479496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105473) (lf 8191147092427720228900) (lf 2105473) (lf 2105473))) (node (node (lf 102815008776339) (lf 9150539907251877609496) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311917) (lf 1117019159478976608) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 6493992581253686394892) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309861) (lf 8707709976285125509168) (lf 3309861) (lf 3309861))) (node (node (lf 10699552943005363372067) (lf 9371900838335818137628) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1153027620096901296) (lf 1152999578522771470) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040943847) (lf 6493947546356924235790) (lf 16040943847) (lf 16040943847)) (node (lf 3359079) (lf 9445777921807710224476) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1613957) (lf 1135014319756378152) (lf 1613957) (lf 1613957)) (node (lf 130304812884109) (lf 9371729710346070769708) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510272537) (lf 1153057310265835630) (lf 6510272537) (lf 6510272537)) (node (lf 16980599003) (lf 7231916395095520575514) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237139) (lf 1144052856904466556) (lf 1237139) (lf 1237139)) (node (lf 1368215) (lf 9298023806540972556346) (lf 1368215) (lf 1368215)) (node (lf 8657838173) (lf 8781496930589865377800) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002305) (lf 8781641061171104284708) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10478164998020038606860) (lf 9371657643955939688476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557138605) (lf 1044933528968298504) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500754985) (lf 127552744914956) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408183) (lf 8560289146082511536176) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565667) (lf 756691605259616286) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1153019921904435236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2105581) (lf 8781388847497343172622) (lf 2105581) (lf 2105581)) (lf 3359091))) (node (node (node (lf 13356032135) (lf 107214061436974) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 9298023798844391161900) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853203) (lf 6936615357632695353352) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 8707745992987516633114) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295670941) (lf 9297870665461944008728) (lf 14295670941) (lf 14295670941)) (node (lf 12953526441) (lf 1116998268757999680) (lf 12953526441) (lf 12953526441)) (node (lf 55531981545509) (lf 8560289124092278980616) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211529) (lf 122058407919676) (lf 3211529) (lf 3211529))) (node (node (lf 6375596047) (lf 94568469331996) (lf 6375596047) (lf 6375596047)) (node (lf 8523358271) (lf 891811141905858572) (lf 8523358271) (lf 8523358271)) (node (lf 8255299691) (lf 8707709956493916209164) (lf 8255299691) (lf 8255299691)) (node (lf 3260741) (lf 8707863105269526151228) (lf 3260741) (lf 3260741))) (node (node (lf 11745435815) (lf 117658348077086) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 1112496871911751728) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 8560081961807954444302) (lf 2023651) (lf 2023651)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 878300893853155356) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 864783493874843688) (lf 92919941079177) (lf 92919941079177)) (node (lf 5704933445) (lf 1112518863486812228) (lf 5704933445) (lf 5704933445)) (node (lf 16712114389) (lf 9445723835731228196878) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171595) (lf 1597536) (lf 1171595) (lf 1171595)) (node (lf 1532083) (lf 8486529189186280128556) (lf 1532083) (lf 1532083)) (node (lf 138553297944788) (lf 7305649318299359805448) (lf 138553297944788) (lf 138553297944788)) (node (lf 70927023726687) (lf 96768029491236) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1253401) (lf 810731502253277208) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 139653412798566) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307497435301) (lf 84671790792716) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440925) (lf 129757136912476) (lf 3440925) (lf 3440925))) (node (node (lf 6510092319) (lf 864776896805077020) (lf 6510092319) (lf 6510092319)) (node (lf 70922862567473) (lf 882803942785318926) (lf 70922862567473) (lf 70922862567473)) (node (lf 16980484325) (lf 8560289126291302236172) (lf 16980484325) (lf 16980484325)) (node (lf 3244381) (lf 8781641079862801956934) (lf 3244381) (lf 3244381)))) (node (node (node (lf 4630585349) (lf 1026927928028200990) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 1144006672785342504) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631495) (lf 1071977669606621276) (lf 122609976631495) (lf 122609976631495)) (node (lf 8658034793) (lf 8191093043734633545754) (lf 8658034793) (lf 8658034793))) (node (node (lf 10671480967) (lf 1144031962425442390) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123072213014) (lf 864790090944610356) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 7231916385199915925512) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 8707709969688055742500) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8043618171440365453450) (lf 1116976278525444120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 1144050653250650208) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608413863) (lf 8117306059743079727116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 8560172052492199690288) (lf 3178801) (lf 3178801))) (node (node (lf 1017911383462019235) (lf 1116978477548699676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 811075) (lf 12013748250) (lf 811075) (lf 811075)) (node (lf 17114718383) (lf 8559982882616152113166) (lf 17114718383) (lf 17114718383)) (node (lf 3178861) (lf 8781713150650979549278) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1543577607) (lf 878307491996762156) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 76974940848136) (lf 8120868889) (lf 8120868889)) (node (lf 17114816699) (lf 8560081968405024210970) (lf 17114816699) (lf 17114816699))) (node (node (lf 10537345171) (lf 6641530511643681980440) (lf 10537345171) (lf 10537345171)) (node (lf 1515577) (lf 1135009369001033786) (lf 1515577) (lf 1515577)) (node (lf 6913040483) (lf 8707745983091911983112) (lf 6913040483) (lf 6913040483)) (node (lf 17249050873) (lf 103365904662576) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186381) (lf 7084306414808068325404) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472877) (lf 1112519958971924488) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638257893) (lf 7231916387398939181068) (lf 15638257893) (lf 15638257893)) (node (lf 3391803) (lf 8781695110963702595632) (lf 3391803) (lf 3391803))) (node (node (lf 125906229502117) (lf 7895981169550786134046) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 13154803780) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908913) (lf 107761669537806) (lf 1908913) (lf 1908913)) (lf 3252619))) (node (node (node (lf 1188963496369373188) (lf 1144021519413788718) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381430828) (lf 11543511084) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846151899) (lf 8781289765007005958152) (lf 16846151899) (lf 16846151899)) (node (lf 139105067180221) (lf 8707755000186771390490) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954862087519273106) (lf 7822176175558769311768) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622825) (lf 9298276011418640646208) (lf 16711622825) (lf 16711622825)) (node (lf 64328745918533) (lf 8781695088973470040072) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326217) (lf 140750105870396) (lf 3326217) (lf 3326217))) (node (node (lf 122606218076311) (lf 9297933718055750565916) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341855) (lf 1044933529236733964) (lf 8523341855) (lf 8523341855)) (node (lf 16040943843) (lf 8191237151226128269324) (lf 16040943843) (lf 16040943843)) (node (lf 3211591) (lf 8560181070686570725444) (lf 3211591) (lf 3211591))) (node (node (lf 15503581351) (lf 1144001175227203614) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 990888683031461936) (lf 1925259) (lf 1925259)) (node (lf 2056403) (lf 7305757407988951777294) (lf 2056403) (lf 2056403)) (lf 1138755))))) (node (node (node (node (node (lf 155655) (lf 10201686040) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 9150359772062875484200) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1112518862144634928) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 8191237152325639897102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268778631) (lf 12886040640) (lf 10268778631) (lf 10268778631)) (node (lf 11879686313) (lf 7896161321232462676012) (lf 11879686313) (lf 11879686313)) (node (lf 1810525) (lf 6936669400828223897608) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 8707854079378573721626) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080563219) (lf 6862963498122637312024) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559963) (lf 136353804124246) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474425509) (lf 5682236762817187397644) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 855771350710796430) (lf 9297942725255005323292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 1153019920293822476) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399517284) (lf 8117459182130410602508) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162443) (lf 8707854102468317904964) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 107212853477404) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 125355600674856) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544308438262509879364) (lf 1044943977214443590) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443547861) (lf 8707908115977032499214) (lf 16443547861) (lf 16443547861))) (node (node (lf 1206988891270258698) (lf 16912572540) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11363716799950966136882) (lf 125356003328046) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 9445471630853560107016) (lf 1826911) (lf 1826911)) (node (lf 140204578824415) (lf 127554355527716) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 101165338640520) (lf 864774697781821464) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064438813) (lf 9150548947436481200212) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003056068993060733092) (lf 8117261023746805940236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 130856782774366) (lf 3277089) (lf 3277089))) (node (node (lf 1297071879068287000) (lf 136349911810076) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 141300197744829) (lf 1112511163281424398) (lf 141300197744829) (lf 141300197744829)) (node (lf 1957999) (lf 8781695091172493295628) (lf 1957999) (lf 1957999)) (node (lf 3211615) (lf 9445732873716808532038) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122437) (lf 878296496611885096) (lf 1122437) (lf 1122437)) (node (lf 59926403915789) (lf 9372080988917983051816) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108003719927611542) (lf 1062977067421630568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1121531563521933496) (lf 107762474844186) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1171593) (lf 138551552344160) (lf 1171593) (lf 1171593)) (node (lf 2023609) (lf 138550545711156) (lf 2023609) (lf 2023609)) (node (lf 1144036915530088606) (lf 8707655911099364409352) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889394241) (lf 8781532974780047196196) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6241361947) (lf 9372080980121890029592) (lf 6241361947) (lf 6241361947)) (node (lf 106115557187757) (lf 806222407751811080) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870068535266394278) (lf 9445471633052583362572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 8560181059691454447664) (lf 3375413) (lf 3375413))) (node (node (lf 55528894308389) (lf 9371972895929856196636) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 12013830180) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 6936714440123032567822) (lf 1958125) (lf 1958125)) (lf 3342701))) (node (node (node (lf 10134560903) (lf 107213927219244) (lf 10134560903) (lf 10134560903)) (node (lf 855780697969049742) (lf 8412553061706957799468) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376104027) (lf 8559919828922833928200) (lf 6376104027) (lf 6376104027)) (node (lf 70926889607261) (lf 8560136011600552755226) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10537345157) (lf 9150287705672744402968) (lf 10537345157) (lf 10537345157)) (node (lf 4362543145) (lf 138551351017536) (lf 4362543145) (lf 4362543145)) (node (lf 15504007331) (lf 8781541966586139164680) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 127555160834096) (lf 3162371) (lf 3162371))) (node (node (lf 14832607389) (lf 8486258964412544385052) (lf 14832607389) (lf 14832607389)) (node (lf 7084401006900703232156) (lf 12013633548) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16712016101) (lf 8707655913298387664908) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 8707746011679214305340) (lf 3375425) (lf 3375425))) (node (node (lf 8412526037914533249156) (lf 783713203023888414) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 15570722920) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111830139851395718072385586) (lf 129751902421006) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 83572212629528) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 8412499016312405999656) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 891820483057057843) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 9445615749340171108366) (lf 8389566549) (lf 8389566549))) (node (node (lf 92919001325701) (lf 1116998270033264704) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953460905) (lf 963864884700430380) (lf 12953460905) (lf 12953460905)) (node (lf 68725718556701) (lf 8707556831907562078216) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 8707863086577828479002) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893319) (lf 7895981166252251250712) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065261234) (lf 16643981408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307766132933) (lf 7231763265011608305676) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 122059079008326) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552427150) (lf 9371756723147742019612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 12013649934) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441399468076) (lf 8781541968785162420236) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3490133) (lf 8781650085962545086532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 783713205909569566) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 134705007206597) (lf 1112519963132674118) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040503) (lf 9445795893325266255886) (lf 1040503) (lf 1040503))) (node (node (lf 11611119757) (lf 116557561462868) (lf 11611119757) (lf 11611119757)) (node (lf 12416622757) (lf 954858784957300782) (lf 12416622757) (lf 12416622757)) (node (lf 69825364418591) (lf 108860778528776) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 7231916400593078714404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85232590957989897477251082) (lf 139648178307096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977629) (lf 1117010363385905238) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029942616135) (lf 8781343810401557757964) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457315) (lf 130857722298476) (lf 3457315) (lf 3457315))) (node (node (lf 1297089473536032792) (lf 8412670146501176623132) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1153027620231151800) (lf 1112516660839645198) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13503516619794991923246) (lf 9445804899425009385484) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342687) (lf 8781650099156684619868) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 92368305651752) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 8412499018511429255212) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120885333) (lf 1112519965682810988) (lf 8120885333) (lf 8120885333)) (node (lf 8523833403) (lf 129752707727386) (lf 8523833403) (lf 8523833403))) (node (node (lf 1450121) (lf 1135043458626453624) (lf 1450121) (lf 1450121)) (node (lf 1564839) (lf 105565599039546) (lf 1564839) (lf 1564839)) (node (lf 8657838175) (lf 8117414143935113560072) (lf 8657838175) (lf 8657838175)) (node (lf 14167680481138641207360) (lf 9445624768634053771300) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 6241361933) (lf 86871887822876) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021045) (lf 806241099449761800) (lf 139100906021045) (lf 139100906021045)) (node (lf 1908841) (lf 108861046964236) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 8560280138883256778800) (lf 3506485) (lf 3506485))) (node (node (lf 99517145063587) (lf 6641584558137745408030) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 990890335318802468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958065) (lf 8191093037137563779086) (lf 1958065) (lf 1958065)) (lf 3309935))) (node (node (node (lf 11208351879) (lf 864786795295408174) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 7896071249239915102252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8255168603) (lf 6051171642093026263048) (lf 8255168603) (lf 8255168603)) (node (lf 70926889361469) (lf 8117450182627737239578) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14295441541) (lf 7084261376612771282968) (lf 14295441541) (lf 14295441541)) (node (lf 12416622761) (lf 8486466149786613104704) (lf 12416622761) (lf 12416622761)) (node (lf 59930430972003) (lf 8707854069482969071624) (lf 59930430972003) (lf 59930430972003)) (node (lf 3547567) (lf 107764756545596) (lf 3547567) (lf 3547567))) (node (node (lf 2080595983) (lf 6641602571436743295004) (lf 2080595983) (lf 2080595983)) (node (lf 9298010295745849426076) (lf 1112485874379390988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1117020816129425576) (lf 7305757406889440149516) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178821) (lf 8560280145480326545468) (lf 3178821) (lf 3178821))) (node (node (lf 3154452519) (lf 864777996316704798) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 16577839214) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 7305703364793423233038) (lf 2007251) (lf 2007251)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 7084387486198430908456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8043744303020015894674) (lf 999906877402497092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852433461) (lf 9445624756539425865742) (lf 7852433461) (lf 7852433461))) (node (node (lf 122891) (lf 14228676692) (lf 122891) (lf 122891)) (node (lf 483379) (lf 1116987273641721900) (lf 483379) (lf 483379)) (node (lf 12839492374438441811996) (lf 6493992579054663139336) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9335178535360133824700) (lf 8781713113267584204826) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546503) (lf 9297933715856727310360) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 136354743648356) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 8707502790911056789516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 140750776959046) (lf 3162395) (lf 3162395))) (node (node (lf 6509813789) (lf 837755299040804892) (lf 6509813789) (lf 6509813789)) (node (lf 4362592305) (lf 846775145766289422) (lf 4362592305) (lf 4362592305)) (node (lf 139104127639781) (lf 8707854071681992327180) (lf 139104127639781) (lf 139104127639781)) (node (lf 3342681) (lf 9445804930211334963268) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1026913080728879144) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 1112516666074136668) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 7231862351899992031258) (lf 2089207) (lf 2089207))) (node (node (lf 9961593097067773902854) (lf 1135023663659057236) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857885867424759972) (lf 837768493180338228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612375) (lf 129751499767816) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841401) (lf 8707655926492527198244) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6862900449933387776138) (lf 963853889584152600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 1135033558256894048) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108608643239) (lf 6936714439023520940044) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326245) (lf 7305793455477668479024) (lf 3326245) (lf 3326245))) (node (node (lf 11208532131) (lf 963856088607408156) (lf 11208532131) (lf 11208532131)) (node (lf 565315) (lf 1153019920428040206) (lf 565315) (lf 565315)) (node (lf 17114718443) (lf 6936669404126758780942) (lf 17114718443) (lf 17114718443)) (node (lf 3408231) (lf 8781713149551467921500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221798021) (lf 783720902490964012) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 6862999537914772619308) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120885273) (lf 5239505895649074839560) (lf 8120885273) (lf 8120885273)) (node (lf 16980598971) (lf 7305703371390492999706) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269907) (lf 5829873772398985314328) (lf 1269907) (lf 1269907)) (node (lf 2023591) (lf 9371810782835944980538) (lf 2023591) (lf 2023591)) (node (lf 794717) (lf 8117450172732132589576) (lf 794717) (lf 794717)) (node (lf 17249067257) (lf 8781650068370359042084) (lf 17249067257) (lf 17249067257))) (node (node (lf 10537361549) (lf 6346436651858344083484) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138589) (lf 1112516660436992008) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500738601) (lf 129751768203276) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424567) (lf 8707863098672456384560) (lf 3424567) (lf 3424567))) (node (node (lf 95119098552453) (lf 8412471989217083588638) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276495052932) (lf 12013928496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941681) (lf 9445471634152094990350) (lf 1941681) (lf 1941681)) (lf 3391859))) (node (node (node (lf 7305658333200028598407) (lf 1116988374428614702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622121) (lf 9371810775139363586092) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 7231763262812585050120) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672121417788) (lf 8781532969282489057306) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295670917) (lf 6346436649659320827928) (lf 14295670917) (lf 14295670917)) (node (lf 12953526425) (lf 1135012667535917120) (lf 12953526425) (lf 12953526425)) (node (lf 59930430971973) (lf 8707863076682223829000) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227913) (lf 127555966140476) (lf 3227913) (lf 3227913))) (node (node (lf 52228882915343) (lf 7822194192156302082076) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 1112497969007476748) (lf 4228341791) (lf 4228341791)) (node (lf 16040960235) (lf 8781496932788888633356) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 8781695117560772362300) (lf 3293509) (lf 3293509))) (node (node (lf 11342766215) (lf 10603986974) (lf 11342766215) (lf 11342766215)) (node (lf 1925315) (lf 891811144321777712) (lf 1925315) (lf 1925315)) (node (lf 2023635) (lf 8707655914397899292686) (lf 2023635) (lf 2023635)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 10470121500) (lf 1597573) (lf 1597573)) (node (lf 101716705222821) (lf 8412580081105698816040) (lf 101716705222821) (lf 101716705222821)) (node (lf 51132995625029) (lf 1071964475467087940) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114357) (lf 8560289127390813863950) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269899) (lf 15301959780) (lf 1269899) (lf 1269899)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 121510666338460) (lf 8117306057544056471560) (lf 121510666338460) (lf 121510666338460)) (node (lf 115457138711704186634747966) (lf 107763145932836) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1677910025) (lf 9150395792063801491480) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 134705543946405) (lf 6493947545257412608012) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440927) (lf 130856648556636) (lf 3440927) (lf 3440927))) (node (node (lf 4362313753) (lf 9298023790048298139676) (lf 4362313753) (lf 4362313753)) (node (lf 8657575997) (lf 882783600276701198) (lf 8657575997) (lf 8657575997)) (node (lf 15906676909) (lf 8707863078881247084556) (lf 15906676909) (lf 15906676909)) (node (lf 3277149) (lf 9445723866517553774662) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2483134469) (lf 1116979578335592478) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 9150611973642008690728) (lf 33538393350157) (lf 33538393350157)) (node (lf 118211661586583) (lf 1112519964609069148) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 8707601877799440515098) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745353871) (lf 126456924258400) (lf 11745353871) (lf 11745353871)) (node (lf 1515699) (lf 9150449850652492824628) (lf 1515699) (lf 1515699)) (node (lf 139652943790294) (lf 7305703361494888349704) (lf 139652943790294) (lf 139652943790294)) (node (lf 70927023808577) (lf 8781496945983028166692) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8043618172539877081226) (lf 1134990677303361560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95507501207548606221221916) (lf 1144052852273938528) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 131407143526599) (lf 8191093036038052151308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211569) (lf 8707746005082144538672) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 1134992876326617116) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 806241100657721370) (lf 1614019) (lf 1614019)) (node (lf 131407411994799) (lf 8707556835206096961550) (lf 131407411994799) (lf 131407411994799)) (node (lf 3195245) (lf 9445804944504986124382) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 11543863340) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 9297969755648862617644) (lf 61026184060967) (lf 61026184060967)) (node (lf 8120967193) (lf 6493884492663606050824) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 8707655920994969059354) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147957907) (lf 6862891440528599253016) (lf 12147957907) (lf 12147957907)) (node (lf 4362543157) (lf 9298185936127558189114) (lf 4362543157) (lf 4362543157)) (node (lf 15504023779) (lf 8781532959386884407304) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751809) (lf 107763951239216) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 121506572230797) (lf 92369446043676) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 1153019920025387016) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108608659625) (lf 7305703363693911605260) (lf 128108608659625) (lf 128108608659625)) (node (lf 3522875) (lf 8781713125362212110384) (lf 3522875) (lf 3522875))) (node (node (lf 125906229436549) (lf 774706003769131038) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 13289021510) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105521) (lf 108861181181966) (lf 2105521) (lf 2105521)) (lf 3375481))) (node (node (node (lf 1188972292462395396) (lf 13087703092) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369129474381414440) (lf 126455380754476) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14967070875) (lf 9445372551661757775880) (lf 14967070875) (lf 14967070875)) (node (lf 139105067049149) (lf 8781541976481743814682) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 954862087250788484) (lf 756688306724732952) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711622809) (lf 9372081002112122585152) (lf 16711622809) (lf 16711622809)) (node (lf 64328745918501) (lf 9445777875628221857800) (lf 64328745918501) (lf 64328745918501)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 122606218076303) (lf 9371720694350722990108) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 1062947927746248716) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 8560172032700990390284) (lf 16846282987) (lf 16846282987)) (node (lf 3227975) (lf 8707755023276515573828) (lf 3227975) (lf 3227975))) (node (node (lf 15503515783) (lf 7084324435803647606824) (lf 15503515783) (lf 15503515783)) (node (lf 128657491771530) (lf 1112510066051481648) (lf 128657491771530) (lf 128657491771530)) (node (lf 2056371) (lf 8117414147233648443406) (lf 2056371) (lf 2056371)) (lf 711652313336627224))))))
set_option maxRecDepth 524288 in
private def p29663 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e2845c0390149131e31d8637098d422631d8637097d421e16586030a8d421611280928f771eec1e65083807201fa38dc7cd0e3541ee0258092a0e7099c2e150078416401a82ecfe101494156339824902a6162c7e780a6a087162c81fc7c50f414016150829f00693f867e7858a917708240e448a78072084c80248a38a72406244ac11d034a024c101827e8e871eb43a148918052006c058422984520494049488d80aa10c41e8488b9f9e16223e2c7ad0f89220617d8126909f0fe426048418b6e0ffa41fc115088920d631b838b207d1abe31b86ae861b0d4c32b8692856f0a741a682b7061a014c0e980d700691c2e38587e50de520ce04f809d0311206641988410d8a20fa403c05b0fe7029438087e70dea01f23c6c78d07e5191631a86448c931f7437b418d8c6a1922016c02d031a027c04e87f3031241ec41d86e111011ffe1fd84c3111a12fa3f9c09b013a03441fd801900421b843f984c321020bdc17a8092805b00b4453418d805a063445347bf8e1a1a963f387be831b063444d88870346069440388a308b2207c0758894831b0634352907d0ffe1b7477647ff8d6a1d443a4c6351fc11a960c683fb098641ec41a43e5a0860a9a0c6c02d013e02741f286d3112223140ce8749031a21021f2ceed09b6226a0c8c2ff1fc100b644d8881032219941fd809f005a008404e87ff031241f4086818705a60b3c3528383097e1b942e585d90c8e17bc2f684470a8e0f923ffc83507f641ec261819d0db6221a0c8c7ff1032064440286db109e220626d8eec909f1ffc40c8191100a203c41d8193104a0e1401580190db60ec41d9835b06ae0bd40f08865110241fc42748199136201c3ff81a509b6117c22a8eed11761b6444547ff87f6027c04e8819097e062483d8839107611543ff48199032420c1fd888d098641ec41d87ff0dc6117c41f488d813e02741c18119030d206633283fb013e0064014809d100a062483e84bf0c76046440c86e50bb2191c30e861f01fd206631d802d00423bb43a890730c9217bc223856107c92016402888d1032203a402d05520ba201282ac1a520a9420e1fd8eed0fe6130c83d883b0d72210a840c3850db60eca83fc1c31d390c160a78e58852f0a5c182507d813e0274838c2c50582061a3f9c09f013a41c23f8c7f30fe141ee04f809d20f6396c0b78df2a0f7027c04e817102ea36d283cc63505fa190a83bc47102ee04b283ac2d1076541ce32287508ee31f9c3b8507187060ecc1628186a0df3f4c37f506d876e41960209065014541ae08c9069881e111a833c3b7014a41961e590638e121d943bc506185aa061a82fc77f0fba1c3a3a5c7e30e951d6e3f9875aa0bb06743ff48198332069441d4749918a069440c46ed8dda1d2415350538fc20a9a2b5c6350ad6190a81ec63520792346310859d0d21224e1c183b28ea3234482988928ddf1bbc3a842a7852a0a9a82dc6370ca21aaa82cc09d01360a4c068473b8fa61cea82bcd51028e3472449c8930d92232282ac19b1065414e35e86bf1119411604f829d2089410632886928fc341043f0418d821a0e440c3418983120b440c650518352413e380904d8fce1c8a825c5fb0d2106461c88190a0933a140a18d94a08f137c290504586fe0c320c8c09f013a04640c847b98fa61ee23eac6350c3e0bcc32146f18de21f542f350438ed241063f68748a07f197435747538de21d4c15e47b58fe61ed281ec6190c8540ee2ff82da897b19443034191897a064281cc29b056d40de04d802b0032079c0f2836304b140d674e8ee9048e3522819c2491db940c63268303852e0c0a136c6510d5909ae13582cf04d940be48a8459121940b623c81388d330a7418785f305b51a5634c85eb0d29285e4ae8a130646285a815c63b0222103c22250298bf6148a7edc29d0619288e3118696926f0af47ed87668a5718d449b45258c7207ec2738546876b14942f6852a87630ed416083b09443288c50e86bd1441409e3138520a04b0bec11950239ffe13dc3ddc7770ab21bae37587baa0433ff47ff901f8f821dce3ee8772a03b0be432447918ee21f9c3c8501b80a20f4a80cc3c107c9405e31a82fd0c91234646888c10d82223a49ac93505a21ac280ac63b0b6e0ffc20984b70cb6111416886aea02717ac2fe8436a0230bec49cc111024d24d631b84450bfa1aaa11ac1f90a9508be11782c3046924ce49989351272113449e500f85fe192249bc2ff0c8d24ce4988937089e24ca498c45308b224c2806c1fd09be151a805c61b0c81402608c84bd072211142fe86aea00f00fc11d9005814a400e13d90018e021f9c39f4fff876e13dc01e83cc8dd3029438186e90ee60f327fec4f70b113fee3828ff98f9a1e7a7fbc3b70a02010c1e64ff58c42181a7f9c03b041e01fa7f8c57707fd3fbe3bb87358f5a1cd27f6c0651fd7098c05c4fe988fe0ffa7e6c03f1f9a02927f3c6730b19029604a80a49fcb010c1048fe380c201fa7f0c6190c8902e604b80b89fbf0bdc1d9477b8fca1dea7eec2bd0e8e3f6e3f987529fb3019405c4a7f8a5e29fa7ebc6ff1fab1f943854fd38fca1c5a7e8c7190fce1c327e7c7c50f5a1c1a7e6c1cb0e061cce3ee87329f971224307867481bb0374073803483b718e40fc82da83a307440ed80349f930bdc0934fc783f2151a7e2c1110889) (ReplayFast.packedGroup 6 0xe411d820921161c1c38187350c921dcc84180830796002408e841903920a8c07ec103003603f28c1c039041e45ac89c9082a3031204303517fa22a02927f2c23b1fca4454845517d8a3a41da8bdcfd71fb145e63868701014d45de02b851d07a945d626f8546857b1ee415e5173881e11128a5c40b229545c689c83caa2b3119c8ac516f8e12028a8b6c77b0edd45ae27d83cca2d312c43d58780a2cf1dec3795165807a1dcc8a351638d4612fa188c6610621458608981170069457e7ea80b68e371c6c38880b6a2bb19ac2c7515b8a720f828acc4c90925455e1e891558c4e148a8a9c06b00694546335858aa29f03ec31481dd05e240e28a6c6f30ef60f6a8a5c05b1fd514ce0dc8532a29301c412e80c0a28f10841e55145836e00d23fcc42d0c0d1d7e3af87f8a2870fc424a51418a1a147c303513f9fa611b409680110ea944f629783dca203016c03e50d781ae04e2863c039014541de02a843107a941b602083caa0cb10ec3ee493580b602da498c243211514ce283853309d51fee02d80b88fdb01c4060465d89860e2e32e838b061d1fae1318fd88edb05dc3b687e7800e02da3f2c57304c616c23f1c07111451f7603283da8f6f1edc3d28674836b06d43ac47db853a44023ddc3b70f751f6608681268faf025483247d3848244623e6c095218d1f261db90d68f63025483646e9876e1ba2114c04704511db604c90768ecb18dc49a463f88be24c2298c6310a610f2e1db83ca879f0edc1e743c9876e0f221e6c3b7079918b6316863e8d4318bc350469f8c5e1a7a099c099026504c604c8130825f026409743dd87720f72096c099025902ee04b80ba854b0a5415242a9852a0aa205ac097016902de04b80b687b70ee41ed40a3812a028a053c095014d02a604a80a88caf0a7432b475f8eda1d7a2f3c7e30bcd1cbe3f1872e8e6f1d9439b47158eca1c523abc7e70ead1cc63f387308f1f1ec43c741b58fa606d23d6c7ed0fad1b9e3f686e68f4b1fb43f5475d8fda1d723cac7ad0ff51d8e3d687628f271f343ca478b8fba1e4a3bfc7dd0efd1d563f28754802b1f9400a47898fca1f223c3c7e50f49179e3ec85e68eb31f6c2f343f38f160fca3abc78907e51d563c383f2857b1d6415e472f8eae0af2396c755057906d639781b48dcf1cb40da40158dce00527ecc405012e3f62843c04b07a5064631a8190907f105441f426d8c6e09b22b5c2fd0ad540b604f902ca01318dc804500f8c6a403a805c6352015407631a901ca01b18e480642358c7208d209dc09f027504de04f8136827b027c09e413f813e04fa1f0c3c107c1030604e80c08d5718dc3554315853a0c52189c29d06251ace31b86b28d5b18dc3564139813e04e220bc3c3082d02c604d80b08c8f18d432346438c6a190a320c6350c811ac631b86b08a9318e42a4454d8c7215322a2c6390a893f1e31c8fc68a8f18e42a3454b8c72152a1f3c3c107cd0f8e1e083e289d70f1427543d5877e0f521e9c3bf07a506f614f81bc9f8b18ec7e244438c76110a225c63b0895111631d8444889318ec22443d7877e0f5a2fcc5f9210d406e1df901aa277106424f47ab8f9a1eaa89cc7710de944de11181e487af015c217851f07ad448e23b91228f9f1eb43e751358a0a144c303513380a60792374c041048e1404374513180ce01a416d512f8ae616c2896c3cd2257407c2c451299ada13dc6b946fd8eca1bf2893c6730929449609084d7035d07ae0308d2683c707ac00e81e2a24711d4303512180821ba238cc7e70e3143660418727a1b21c9a88fc02f01fd413624a81af0f3741343cd511d84b207aa1e8c3bf07a1446e7328d21028e35c2732c143029e399288cc2431a95445e1098082a22b1bd4380c7e70e01444e1d18efca223090c77c510f877e015c1e9510d8072438a846c09f21191e7e3cf87cd0ee9442e239849ea213196c35751078ce6162a882c03904260294523d00104fd290e5218a3b0d7a291a881d00104f9440632b84a0a1ff02bc5364311853a0e2418850fd8e021f9c87dc6f51a4f048403e4859829a05140a88d26908f211c42e827710b143e626c8494a1ef0a7418850f58c0e42d41e283fea1e719cc78f50f1a13a069a877c2c304d143b60ad84a0a1d70e6c13e50e980f203423a2c7650e89439e15781e0a1bb005c86e50e5881e181a871c2131fc51f5e3eb85e6a1c301340ab80d70201437e01281e4a1bb00940f050db89da162286cc7cd0df1435e02084f70dd1435626b8492a1a7084c868c1210105433e0b890cd89a2432e09081a8a193009c1ff46f784b229c2042c7dd0dee020e04280010105431e210906ca18b3f2417b90c385a20eaa860c6f70fba1d0285dc3bf217542fe0868fc8a17b1c1484e81aea17701541eb506b8c7641aa223c4bf0c76046422350b98ee21c8a187c29d061d1c5e38b87e50e411cae3b2872aa16f42d41ff50698c7641a285ac57f0afa181a859c05900f942c61cd81aaa15f09644b95041a082130a856c03107fd42ae35484c28caf195c18750a9878a181a853c4d1024206ba852c2f70755428e09282da911b0efc44647618f9a1d82850c241047e3632384c7650e11427e1d181aaa13b1f34393509b8fce1e6a84cc63b088d425e23986a30985425623984c2a127188c349509182a21252847c09f01ae40b2846c0d708fe)) (q (ReplayFast.packedGroup 6 0x18642f789bd135a3f1422789b6a5f7136c0d752f9842e4bde94282a8a5eb0c3c09e4f3587463cd2979c3c107fd4bc60a1929aa5df01c41f152ed85ee0eba975c11121314ba616882c1024d42b6856813ca3ab005c8ea47f380b600e43f9428985120ec2973c05301fe4b9601781e6a5c71a043448f30a5c310e496fc4050fb94b76131827aa5b7021438152d982ee24d296bc20301054b5612280a8a5a7059c07e52d187221ac26e8d2d11b92374427b8dd2a5a34b4427d85011c4d4b4670584f91c114b3e14983b2a59b03bc0708034a59706dc1fa83fb009201a401a4a59a282295e02b83d486670ccc19c8327156525be52b831d12de0c644b9431d94ae0c741918a58a593016c8af807ea57f3cac1248ef694af25c452b832f14c12c1e11f90331dd129ae5358a75a57e2c1a535ca6b20663522535cd371acd297e6ab82451d51043e0878a7514be0c64535410f821e29841928a58821f0c7c1988a568217043c0858034a58f00f403e52c580820292961cb8b00b62d22960c68709494afe1218d368edb3f4c7ea84090ed94af602d806518c546ce02091b2a577045401a4d418a7e0f9a69bcd371e6a091475b4d37847e08ec75e4b079a6e35d411c8d4295b335042808da4925b016c05a492992522b64495845312592b6622b8455161d24a6581892908be2c1a19ec33d06462b6269bc243047a090469b52278c1a489a833c04120cd4ae602d807e965f01cc80c4b2b80a603e2593cdf51a161f246f64b2589ee13e45e6493384fa497c7ec463f926618fc592845508a22caa592cb2708b62cba31fc45d0c7e115c59252b7a262024a95ac2430b154ace0b684c08fcf1f9c09652b19ff6124a957c46d028e4352956c06507b94aae13e873f0e7a1c047ea80a5000202d2907c263241d4aa60a18243014d4a9e0209276a54b3fe424b44b58d3a12d27f0cfe101511ea6200843b0f514a8e1e5879f09254a8609282ad01f14a7e3838713014a000405b529d80c20f6a94dc04101454a6635886ab058217ac32252978b764a560fe8546827711fc09d46558ca619541ff5293802e00940f4529180d6228a932c03f09f24992890c3b722412c5e1bf90f6962b21043564a29962a28ac5148551144d2c5658b85570aaa2c5258bcb1b0aa62c5a947c6510d5d4a3623983fea51700fc944c247014949ae1dc926a8f0715643758782a50f0e44359484f909e12fc1c886aca50b1cec3a65221a442435a941c47309814a061fc849ea4ff01340b280b08ff310d43fc527d88fe49ee0ab90d6a4f300e493bc14f014549d632481eaa4e71994250515fa2be1bca938c41924df05242368492a4db18042c0442f8af615e421784290c0d1cde39b87c6a4d744f42b99238a4d31a0c24e52678d4a1622932c5891f9e02923abc46d0ead498e0ca827ca4c309ec05d925f9faa1cf292ec4df203142160929084a16f0f0485b525b8a7a0b6a896c3b709ee44b292ccfd52475495e0118092a4ab11fc0c75253807a451a928c771079543ee01e90faa49f05fc846514f80a2453a918c629246149360e5924b801201fa8f1c25d23c54926187865f07fd491e01d914c9fdf3fbc0e55245807a490e21090d50f3e0f2a920c6fd00fd48fe23e847b24310f3e0218501079d48f623690d4a477019420280b6a4731dfc1f952378812019421d923589621ebc919c7152389453e06b90e1229e02c2918c1dd207148260909208a45f12c421c83e2a45b098c05d522b827a195c09c4feb88163faa914c66b09b2125a913c2e50c59489616a8268a447128424f86230ca6181a910c3890279487e3c98780926f24dc1d2521d8e4e06a290dc4830902486628485190c0d485e38692158d4a47f2909d159238a484638a87a2a41f05bc20580bb0b5e1f3c389520d880a482e0b78934a413016c8e750d588424352903c1fb09ce06f2902c50123f9480e023843120ee03ec0808629024a40e2900c709015147fe08c8448a3fb15cc2c4479187961e4423051fb880e1d523d4c14308e205c425887a70f521c643bf812d000e0f6a8fcc4170c0d467e8cf80a8a3ef053c8d151f58856466a8f9c451035147c60c1818505b547be20a9098a3db056c8f5c0d7027947a686381eaa29b07ac0308401087645328f3c3ff027a197c18751e588e61272863c6f50e02431a8f1c16d0181478606c843d082d477e160818aa3bb05c4238812c80df01b403782daa27b100c89e51dba3360ffa38bc46d02de04b438b81a8a3b3016c87e51d7885a450238dc46d02de1c6c09651a38772468a8eac02503cd474e85a8fe8a3a344540f551cf82ea13448e291cd8352472e84e8710a3931bcc7ea91c4a38f01d416d51c5881205d405b51c380ca10140b78143238302dc7eb80a29fd3027c7f451bf894604f432bc3890cad46f61078fe2a37703ec080810d23730bc409351b7824244028dac04109ee46ce8cf80a2a363132c24851af809a02c28d6c253009e02c28d5c23b014946a62ce856ea30f187c8c351a78a1e421a8d2d19d1fb1468e21087d68c5703e431580faa343010411d84fb014a467e83183cca33b1c3438080a4a33715ec2bc8606a33318ac81c519788760f6a8cad1230c0e15ec1ff519385a209b28c8c7570f4d463e1df83fea31b1804222518b80aa0f4a8c4d14b0e1601ea8c3c2f30c89461628e910e8207) (ReplayFast.packedGroup 6 0x45aa373c2990dcd4c0e2749302a467011c9195269809249a21bac37526694ab620292ac89bb154c26e51838c1a460a895d12b07994e2e0c2838f01814e2602883d0a70f044483445338afa14ca41fc63b107d15ae30d856a9fa30ac40f141339fa204ca9c2c10d031d4e0e33284a2a7030e8c13e537f870209ba9bec68f20bd4dee23384b0a607197c2c0443f822210fc981537989be157c7e352b380a64aca669d06d19a64a6a9bbc0510161423e0ad908e91770a6414a88baa58f01849635205847a481282fc47902c2128a7f6c065080a417c7f6537585fe19129b9c52f0f754dc606f8034a2cb4594381536f80b647129b6c46709294dae0a787cca6d3090c3e4536787fe42a61e190a8a61b4c3438153658dfa07aa8e4c05b2392349a920c21324823ffa8dfc16501ae11e48df927aa6c71874320536180f600240e545178a2e443a88ac039221a44546ba535f80c2465a9aec50f07a54d6e03086ff0ef6465a79ac4091e694d6602583d09fdf3fbc1e651478ee2451a91ac175081213342339234a6af035c09f5355807246da9a9c41920d949069208778a4d7025c032926aa6a3103c22151fb88ce47ea9a7c05507a11d7e11d80a88d3f0de432783030ebe1a7a9a0d3410fc2489a9a6c0d7026d45161e080752289465e2009196a69717041ff511b8c9a19d242cc615054d18b642c911a85d70bac31653498eb61d1a9a3c2b103d14d160f78216a68715b480b53418c1a0a9299fc62520714cf636f82f90e914cee31e8da4a67304340c353378c32190299ac6bb0d43192c3505333870e0c52998c147016916c620585b0a5131744322522f80824a2483183cea0df11b4917906f014d4cbe04980d0a18f00e402d90c700fd0bce30f82f30c8d23161b184a28ec31d84382482d905a231424788ae916f192403d482d905a122c24688b6905b208c244882c87e71dcc1f94839895212b441c532d87820f0c975532b8282435a800c27f2002029a994c06520bf417c89e47af8e2a1eba993c35b076102ee05d925f04f94c960a780a685cf09ec173827ca64705a498851ab807e46aa990c68d0c0d4c7e104823b04fd4c761838268850b0174142531b80ba01ea98cc07100694c5e0a18e74a5b3102496c5315a4be09ea988c04f26214c4e1cd815122494c4612780b0a61f0bec115530d8c924342376c72d0c2a1bb2842c04921094c2e0de80348b6316c405c530980ca44f2983c11d035d4c161fb8034a2bf457c03e53038c5610dc07d53018d822b9286fc01721bd16c638987cf0b614bfe0128525203146f601d91bc87bb100c1ee52f980d64062973c4df0a893f8e8b38080825b01847f19167227902d60b781ab0e461c8438c8fd5017602d41f4800702594b8e0a890b0a5670ac40f052b182b2493a934c21d036e0782919c0d5024603fa917c149025947a67fd80a6a38f146c2858606a3070b9415445318ce615cc7f044dd83e21374298516f82ea4b228b4c0710a7e4062856c09f09060c2c85647dd880a1f7289dd06500ca48cc3c243db80c210ec8b483daa23f11b40a3812c9eeb05442668467224d3d9e0a680a89e6b119c3c38fd5099a47140ba8059245d1f763bd8fd500ca1f7405b843925653b1602d91829d7b0fe42c984a287bb01841ee4e03841201fa6bac243014934de1d192fa99a7050489d4b178cb22c5256bc039029e47a2569c3cb0f3e124255fc40f157304642224a978aba403253bc14f14bf125452ed16f0f45296e95880a893e741bc05149f188e649a24f5c14f13d34ac405349ad80e6471a340c17f027d0c9e08684c0862301441ea4221a5c6136c110428f80c201f2142c05f0ea5088618892e30c4a1a2431186210d021a3430c8221051e0c9c83b816502b63d9c73489ad1d7a0ce49738289050a3cd44f449ad837e26b479a8121019e334a4d6c1411aea4a6c382909d035605bc70189ad018a048466949ad876234dc12d8a70851f186434686210c461a2431292e306221a04110839f0c120a3c4d6828913d32bd422e8aea935b186434686210c461a2431292e306221a041108609051e0cbc0b2833914bd24ee017801d01fd0ce6029911f03d10cbe54b845d15110a3e49d893d123a0a3c1cf8926851f0b941d8828905020a3c1388911123223fc0e181ef0aae4be2110c339023a0c9c0b290771b020e7c11083b1065e3cfa110c141064e0e7c0d787230e02029c0518237048a00e47628cdd0442078a19cc11d064e05041cf81af0e461c94380864925360ce406680cf019231a468b86f7807a46da19cc3b115c50cbe11f86f6864f050483b816502b63d9c6ba8e6925361c1484e81af03523cd40b780c91c050c4697186250d12188c340868d01fa127c239847906223dd473484d302e226b40a18d75009a02c4144832713de030c0c44327819a3cd2188c6250bd64bfc188832f073e2af41448b1714b60c9c55b432f8bd60cbc191833915c60a2458b8a648623189430c85eb13d20c444f581a3157d27ae1448b1714ba0c9c55c4311865e0c8c19c831105122c5c534431195a60c440cb89f093d3189436486bd13d20c8c19c8a77076227ac56b8311032e27ca4f5d28f106a0e440cb89ea94ef0a4c53b8835051a298253bc28d14ed27a64f48ac385260ec24f4cac3251e0e440cb89e8a5ff136c4d652fd93360a244ba49ad8c46))) (q (q (ReplayFast.packedGroup 6 0x4406020910104064ae2a31c17b1e55512e34785a48bef17dc21b544582f6379a25ac40b08e205dc25a4ebd8d1e3af20bdc0cf02f5510e1c4818ea693056486b4297a6920a5a9cdc29b053e07820bdd39b02f61f22a15c113024d4afe1e683cb09da1064a1547d9883247920bdc041273613dc1e687790e1205ec3ec92a719611f66124817b195608dc9cd854f257e05ec2c183c702ce519410f91b502861f64641542b80a6092c158816727ed4f2e0a6814f199d4e6e0bd85dd19694afea21817b82f603247ff87790dfa153c2c183c7236a1f240a0823704924afc37b8ddb28ca080c86852bf8dee5112863c7490c8a18742514657a11e47b432b93ca82f703240bd85dd008204844038de484470a6ca15417b8b0601041e383b7046e519c11192bf218e05ec05191b30fae1c0c27684190c924b5a0bdc1410286053c7268f1b278a423c0bd888128c9431e2c1946704464afc11b8de52736512c10190c6a73705040a1814f2202393478d821f0fb34f143ec908e8447519c064822304924e6ca25d1b309da010405187030c92092437b944aa73708dc0a781430282088c9cd91011c8a3bcca24d08f08f247b41c487daa2030104a2482b1256613b401783cd16561de408e86fd22014e6e1118b93171e376c6d98de1289647b4a31939aa8cf1ba42ee8ea6a1fb43f405152d784964b5aa32c05305625124959802f0372409c0805463885610cc283830b0c0d51862b9912ca8bf1994a1b545d8cda4feaa2dc2471d55506ea0d9252a8af422c2b99456a8b319ac9fd54578a02222a5abc5fd0d212d565ab8b5505b551562b98586a2bf016c8af5453a242514628084f71d4d513e017801d020112461f88490a89b10847cf47dd88e61f72a25cddb2893092c7e8541d8cca5072a23c573204151163748dc2a8871ba464a5441a72e04faa1fc70f0efe41929d6c0410842054c9d6453182a614c2928c41924a1506ea0d876ea87b1c043b88cd2a87714542838606a873053c87c53cf828605c49e750f98cd643e2a1bc041093a128420c8141275916ae31786310b554f1615893c4a797056c9e55425a84a111296dc20925b646aa2d6c4dd06ea16b2258c4d1096147ce22691f2a86b050c0d4536d899a4db27b6c47f1ed950ce0b384a4a583059c96042998ae63ff20dac29903694e9e20093a6a85f084c09649f3828627cca175431874606ba2bac3c5037200d2237c57508de1d52a17c14323b950b68018d74a8570bb416d542984763aa2a13c407274d509620780faa84718ec31b84c48b1f0904339858e829719cc0a58494a8431b54136541f870209a2a0ec3cd203e1632a0dc77b26bd50662b991faa7a719cc9e9541782da423aa0ac40f1f8a03e2365c66d0d95492e2b984030ea93fbe01e8ff70a0208f410487791fde1bf49255413828e504623692448d630e1435852a5a54a1dd2a07c65f062550360b2849ea81700f40f554098ef21bf48684939907e040407d82f11271501e92581c8a80b07ac7865403837213aaa00c23724fd4fc609093f0a7ff05140d753fd87461a7436553fb8ae6162a9fcc1e7005e04029fbc101005e07a29fac42119dd47ae0ab91eaa7df15cc9f742af873605149ea845b034d049609282aea7e7000c7e9911ea44b0b4491253f188421e4299ac33126694fbe0218501047a44aa9f6c29b053e079a8c1c003223d1f863f09182a7d715c42c553e985360a7c2f886030a42079a9f3c0470246035407d53e5a11e34b2112c225043a0b6a9f1d08f1a3d4f862198606a7bf056409e44b1887612c29eec10d05b50abe1578b2aa1d7090487553db8ef644f29ecc17127a9496e0b3849e845308a492d9018870f0e1c13450e780920894873514984fa05b48a453d785624b4a9eac1452161441e1209106892711b4249515d87464f248ae53d3835e1e6c24b53618e6a46fe3249360918b43840ab847924fe23148df53d1a792163a249c14709254f3e1d184d303554f3612792b2a79711e425144b182e211c425853c9a78e09fa821cf750ce6410a9e3c6a50e7d4f1606b815916554e9e04c93a6a6af11fc9ab53c38a0208f42c453c1a4460ffa9dfc38307554ef60ab934ca7770e8c13f53b982a213347ba879b21611a363469122a3db11e48f653b789b20e7c0d553b585360a7c0f453b3a6ae05aa9d8c46d029212527b6c17f0182008c09f43e78c7218ec03883e69d7b3af42d24e6582820534732924f1ed94ebe2078436a75b02a483183ca991b11b42338c8ca757053c8ac53a988064a729d3c4710ea94b5e158833903c6047496b53a580c244f2097c47102e204ba9d1c29b053a0dba9d0c2a1053a04f2089c113021a2caa3b0c2370842419a19fc0a90ec20cfa9cfc68f273b058423c84a0a733035c0ac9398a737035c9ccc053056204029cbc48323014e560bf908ea7270fe42d244638c7a118a9c8c01f00660782155c2ab03c54e3e3149038a71b18ec08c82daa4d7053c8d9443f822a10fa7f7c0431fdd45be201926a8a630924298471b828e1c6a38bc1470e2d44fe04c913ea0df052483743db88020f6a89dc40522750cce204916e863b0ccc18e5265848e49928a7d14f06214d0601e8d26a0ab025482a48bb807622ea99ac2e5268120b60a0882ca0cb10148324f6780723d9a583c317160d40ce1219032a543011c950516b8076) (ReplayFast.packedGroup 6 0x54be0a4840b02de44fc37f92770002000c38d552da0663be2a95c16f12a5380e01d8e02aa53094c93f51d7a3ae0f42a93c6010a45549611e81caaa4747f43df87eaaa4301449ae551f846e419aa8ec05526b94ad62b992b4a00f098c803517b84c645eaa51c421029e528c953506b848e15cc8355417a0164d8c85d52fb8e16445a916c40b245943c62eb87d6a05b0e8c09092fa952f43c438845bb8b762a5a06dd41722bd01ce03980db07c60464816551b87c22cbc8b95429878219542ec85d30d2529ee121942894f329e4540844f14f5546601f80a4a75b08fc9d655178a5e15cc20185aeaa2b16f41c7c38f0d59544e310904b0a511e7e3cf83ceaa2308ec1218ed2aa1f0e34137550d8d6e1af457b4605859a18142224ad9aa122b62a85cf0709f234e2a84c4f709f6350a98ad3150171541e21888c4a937526c387550588f2056c24f45bf8b7e07f4a535213a756053c90987a30002540e3849276a7bf120c9ef52038096035c0ad843124060d3e1a7905e862313b41885501873e06baa7fc47f269153f629f9154a9f7012c84383d10c4e138429153b3a76604eaa7cc47f013e4bca8d7c255235d313e04d927f02ca313aa7bcfd51fd553d6303842d082d53ce00b807522ea0f4aa78c573220d53be30e8646a9db05fc26154eba4a6519e01e805b28cd50e612193250e0e1c143e28ff922a20fc4a1c53c7a78e4e02a74c4732879539e843915526b15396239868f29c7059c2504c4f989e1282a70c0390151537e0ae931089cf07ec2738548a9bb05bc91d54db814e1c1c38287c51ff2450e8a1858c869f059c06b834f23d9536637185670c854cd63629334a5eb1584320818d0bda0b0c2a3501381ae049404f85f729b2404c024913125ea03c409182db044a06dc0f380350c4e42a297ac0d7202618ac9e2843708224bd22fbc5e90bed536630285f1086d25be28e9086863b25bc18e94d913120c6c4c554d9865a0c844c8534780a64d1aa6bc57909d541ae335905c8c9f11cc8b1906b212d0c0e3278302a9ab016c0b7871b0006457aa18c4d92861534e30e8644a9a315dc78454cd80e24062055c2cb057e533405585110465432604e90c9018102ae14f829b04a646b405581e8a99f083c1058b4ea99b0a7c14d804f04a6078298cc09d053e0a841e093188ecf0a143b354cb97ae08ec5e354c997da098c5c754c784a20da2a62c08f011600d2a61c41b0bcd267e14e829b133e262aa60d4b3047e2f6aa5fc05704a252d2565c2bf059a0a6c1508aca929308e45ed485d87362172493c0af12912386470819b03262672470c927032e2382a5ecb5b04122f4a92fd25f21d552de04d94b6a977026c1df8051200952e61238be8a96f01148a9525585920b3414e82a1026e49549d04bbda3da2ef292cd2590dfd52d614f829b0a3a07a2a59c2cb05920afc166947ca2a70a7c15083c122a552c623883da933f267c1928990956f058455b54af8c22446a56ec16706d52b2e09380f8957b09540584ab788f24e8218fc29d05362af418f8add06322b2a18fc29d05360c7c1988ab6957b0a7414d8abd15a20c9457b530b80e20f0404e92ef203220fc29e930aa953050ca5454ad828638eaa55c14d0286398a90ed21d010552a67e99427002247729efc0d706164f7aa46c15129195176124945ca4db17f493654a789ca151aa52c1a926f61e1c39054a38e0a3fe426b8496a943059c25153dba8c20a6400093db0f7908d611a92e70a4a0792a4fc1431cdd5276019930307fd526e3249340a93305fc060549788fe05fc2605495860204faa49c17f26ad04b601d812ca923035c9ef548f88da051c87c412d841e04b2900d2010f8d48e691c935ea2ff00ec8bf54559ffe45b49d247838cd651521eec52f041e13e43c183dc9fc701841078fe3227952363398496a91719642c0548988ce0f6a8bfc1eb048e45faa43d19b28951cde39b8588a5ab00fc96a548589c216042f58522a90744fc3cc4a9d89f22a72a40c5fd0d2551fe0888448a8fb2da45b382daa6e713ec9b9546f828a35ca54eca9d140a155454f47a989a21ea2a35c14f28d551260a18e88989f19ec344859b26cd31366268c4f05b539960a78e64a88b1a1c9ce53218cfe4c8281dc5f3207550ae2f68580a7ef0ac41b353f58856036407d52d78562014c9fb47d7819e1f5a95fc39f100f136c0d547d7a88a1f5c40351018cca479287ed25502790d861b080fe99a71f7437f876f19a539a6202915e843f102c8af421b843e086c16d47d7819e51143eb817b28ea32da3ebd4630a9e08dca2290fd0fae05ec7348f71829a053c7b84e6982f6050c0a0814d289239a23ebc17b00820edc95f91012366028c3eb84ed0e06106432492d727e94406158805302f601040a0942b22021bd43b893f7879a0f2c276841927ed50ae0a78ceea57f0ac40bd8041078e059c95f94650ef2080c10f87090dfa4ae40518143191e423ca1593c4a1fb05eca319445019e43f47628cb6a1fb0104651805b21fa053c0a18ed328de38faa3dc06b07c551e6146829314d951de1809356966310ec267869d1661201e403817b196d201e0208121100d51d60209473a3b2028aa38c40922bd518e2eb85dd28c551be02d804108f2349ca36d43d0de951ae0a18e86a8d344e4929511f82de447a1a7c34f0201519e3bc86fd1a4d)) (q (ReplayFast.packedGroup 6 0x74e9c984c2839f27144d784891375023e82282f1011e0b3c1d54135895a0df4350408f826a153c179813501d2037c599904503a6153c178822d204a023c04581cf03bf207c410803483a704d40748b330bb60bc4314938f03be411409a854f01d22ccc07883d112be411c8ba85c5076104d609a86e1208a0ec209ac0e916662d0409a80f105e225b491889710c26182c0e98417136226644e489cb137a12244d183030fd2446a20bcb3301d226840788b3301d225c409a882501e22d0459980e905e225b491889710c26074c30584170c9a3f243ef830308b226d23efc6c30fbe1fa41758fcb01222582309c9af138611644dd460b8c16184c4d841d392e204d45a094d9166655744b690451f92074c12d85d50761105e4d989bf08b227220e9c0f105a6074c0748823082e01ac1d881d301d203c425282f124620e0c4a8897b098a25f42e8825892fb3eac6ce8f55275a42ec7c5497b85a603c4a3f87ff2abd2546253947f12a125c6178861f134d25b6aae80e916662d04822813512e225b40789145094a26544bd84891dc525ee178897d08b2272430f8d491dce4a24583496d826a51bc599955d01d241145a0897112da03c48a2897b047e09cc25289951aa212244b4809107621764812497b81e204d4599955d01d241145a08971228a261c4c0845912f125de048812692e303c44c3956312fa25dc4bf897112f6193435b83030fd23f2c4bc5563a232558c1d851199dba446477c55638ba23bda4d3c6e30c89261e37183b08c1f25f44bb897f12e225ec4ab860f0d6e0c0c3ef82ea930326644e4832912f525b64c08987065225b24d1c6c30d72272a4cac997132a26fa4afc95f134d176e2ed89a296670504a6c8383026a4d34aae8b33028a053468e4b339a96050c7224b2d87f6127a594cb29091612345964b299652123c59955618372181aaafc087082f0ad406f80ed05364b7c2ba83f507ee4cb420b555d85e2032c093555b9dde054478055599462123c51d54d985e241141d5546fa08a0bc41c083aa90570e0c0c54823904620aa4cac32912f120964ca899908b2265a411c82308b22092976c1b703c9489e0a38db6a28b25dc4ca8329136544ce56c8d7ea1fb518c78250bfa17e51bc69550bf828605347335045819e46e281dc2491e0d40e681c8e67028e3dba81cc151028a3a124d2c38312a9257e4af85551349105e20b86630c0d2d0631b8385044526e635e86c3168125562e681868d331adc51e45db92be155c4d345cda1fa04da10dc1fb043504d6178837f026a536481c421b83fe4b7a09ac37f05e20a6c0748955061e17cc09a9131217d04d64dc904505e20dfc187903b075603a44aa8fdb026a03b48a2829b0be6086c976869904020a2c2ed85cd25ce44ca4dcc2f106fe0a041d549b7849219cca6d495586fe255486b8fda92ab0fd4913495192a225544db84af1381255625684ab137125464a9895109522552a6cc5eb061d4dc64bc897d091225da34cc1b70d314b7e076937083ef07dca6c4b1f8c7a2c7a22ac45525bd476601c91d8a46f05d42668467246d555e2de8268aaab15fc1ff5503aa061e8aaa9c419269d554626a866b2761553e1f083e309be07fc3039175090615fc979554d886a2962aa5c473281948d602d9234aa9300f48a6547182ea51c28cec041233a4712a06c4312819551e3ee86f299a711cc6695545a4f2053c85e4aa19542550e55286c1155955060ba922ca9b307cc01a544389c600d29b3c6590d553af60b38ebca65311cc34189f10942106455952018082480414c4ff1813a3fc293dc03b00f545b68b68eb329b2327a8b6d16d1e9e0824676516d8416083c6604f858a0213e47c24ff7a0ca45b47fb52499d1e05d46df50298bd640a28a1c4e30379121630085fb09092bce84d86a522852bbe30085ed086d2bb65798aed089a2bba1efc83f006a0f7c08d8448a48301e409351af82c646ba913cfdb061e035c24191e6a4330b3c160822aa3b700f49205171877e48fc8ed50538f8247f238bc1470e2e05bc00181a90e4e46da818c47f24f647ac0c094df24912aee01e91708b3348fc2cc918e8cf719ec2c9868926cd2ace0a087b08aef15dc8c74a9b80aa0efc84383d10c4e48fc21691da9527051c8674a8f80aa48641e949e38dfe49e2039d08f23da056c039944293bb050c3b686ff25e11e660ba83da8eb700e48a643038eb60c0a33cd32929b919de79a8798877b0ef40d9801484cb099406045e38cee178c33c42ef85360bbc16d48c98706063a45ec377206122e619d83291565210e3069053244d20e641c88c9117212bc41d4839907222f42558842865b0cb454789df095e2a6a196c32d13ba12a44f1432d895612b4549431b86360cd41968abaaa7f0b0c16a8126aa7b012ca96c06b0125543610494d984263a9a583cb072a5952d635f950ca95f0c94a5753a787724e9a8a7c157229d1f9620587e4a4430be4a6c51ef81ae48821bcc05729690c0e1bc8302a3c311ec8f04115822a47ba3edc4730fb5479e04f91e6a4470fe4911553b8cb20ffaa9cc6eb0df554de1098084916f082401c91ab1f9a1c0c00488b6a7e7135c4f450d582de135c210846d21aa4a8c9f98798a2e345c48db553581ae48848094fe380763f8a8ecd1d924f154ce2169134aa63001c9a0422980d608a2925c3b92495) (ReplayFast.packedGroup 6 0x75c80c929300b2089c16485ff0d5a080c15f886d17622d1c43883ad063d21c61278b632992400c498431f976e2ec42ff85f10d262e5c1ce866d063e2bfc35e8afc90db098c205931483af080c2e983191142153c2b4856d0bb225b41138bd712a215cc16582c904de0b3403b85ff0d5a53240df820305920afc14d827b0e7e1c04352858b03ae026c0279005076621e4436933510e1075e4b881d712fa25fc43d887d200925fe35b86b9156125f65c3908b16bd25c614f829b03d2294c52a80370d6e02945c3496d859217fc3568203059609bc15f822b210e4be406583b304ae2fb45eb94c912a225b45248a5314aa1afc5ea496da99225842808a4e92c32e7420b8c1092a32ec420b8c289143158c2fc48698a5e2282431c04927d9210e0b789e4907313b407645298ae62fb220bc065080a098c98a42e585ca210a18cc5c706310c8e1d189fe86332fa42e782bf059620e42e482330a52169c30185f105920a7414d85cb0c86105c06183b310c60c8c09585231452406c2dc8b25143e285450c831907f90c8e15f82c907660b2c11985ff0be20a7c14e829b009e0784057824f0d260c8c5af8efd04260e6c50b4323853a0a6c1d18bdb0cda267c56a83231581218e15f82c9076617c432182cb046617fc14f82cd053a0a6c1508eed10c6013c0f080af049e173476e8693177e05141cf899e90c72d3c15f82cb0466180c2f88523179628a480d94cf0a5a408c5f94839819614a62e7852917ad20b62c484ed210d14a62e585c717d214a410194b30b8b0a745f8943907462f8c13f873f0e024aa45de45298b92171c2e585c517d20b2c16482bf059a14a402493e907a251f45f8943908622f8a294cbc70b92171c2e28be90be2180c29190870b9e2f9c1058528904b35d4a8c8041179917162e585c90b8a2d2c5f38bf116ce0e8c8824823a62a09ec1f592670e7d208627682cb05920afc1668b5509f213dc5a485d116a51ffe2768bab09f213dc5c585d117391fa623994e28ba3015c9f645c58b9e2f5a294cb2504ae281220bc5c917cd0ff651f8a3714821af434f42238bfe17c416482bf053a0a6c18b866d075a1a4c57d8acd06322b7a095d50d05960b2415f82cd16aa082c5a440ed809e4fb2047c51922e101167e4808f05620112062cedf04863532022c045011e03141d48821025618a41aa835706b203c4960822307fa021c07643fd904620b4350886310ca11644344223877e0f1429385d10a5103b609580df01da00d427180f1018a18a42ec8824808b023c1aa8357008a02c2062c08f056204ac31480f101da0ff4412808f068a0d5409582f105060ff41ab895101be03b407880910bea18041e284df09c625840628223070a021c047835706b212944108035104620b43ff8fc51072105a111c29b044644c410043fd85e204ac1fe829307660b3c8a143fd85e2037c076829307660e0c84083fd098a1ffc996808700690ff614d82f1011e0d141ab812b01be03b41ac8355104203c414983b305a625841c190810aba1294314896d010e1fa41fe8663215200d404d882d20321a8420b947f0b8925b6078829b1046021c3f483fd006a198c854496988fe52424b0c89f269925469bb91af07690a0e1c082830765227e1c192ce904b0f442934821825618a491046a19aa2183e771823b1d45182ea4f8d7a8b8b129c196848d870a1aba245c0b101a10e9e1218ee2843b35ac3358d66825703c409541cf809208720e2c1472a5504ae047835506ae03b405883a7011e0d5c1ac81cf05e203b404782b112ee0e9c1ea812b06aa0d5c1ac848b038a34e2245c5c50256023c15883a7091614041aa835706b212342c2860b1a8e1364588460b8752086a245c5c5011e0ac409582f112ee0e9c1aa835706b2350c0e2c48d038a122a1d3c12b0c16354404780ed06aa0d5c058421ba06a08f4699412b904a25c430585c5011e0d541ab834506b20c5c17880ed01be0ac44bb812b074e0a4c10d43a792ea51ac9a69491134a02f43f492071452053c7d8421b8a9e42042ec848d07660e0c3078143269a3a1a095c29301da0f5404782b1104a25c4305835506ae0d141ac82f112ea053c10d83a7210217641d98383269a527c0958501295904ae5338a9f152a26e44f0812b1d150e9e04782b30562037c07680a106ae0d14178811d053630dc7538f4f0c263e1445b809f269a25b467683830d41086e178808f068a0d5c1aa85c512e2209415880ed07aa25d40a780a10c162084514821b07660e0c9a687c9293d086e2a780ed07aa037c412860b011e0d541a283a70b96088c29281ff0fd25244a4f886109ee227c10d48258b8a023c15880a105261f7a247cad92a1644ca0e7cb29039d12369b8848d104a2a62246c48f091a2a22245c48b12a212342448960891728d451d848b12d125eea888d97047a34f24b6d49127be46024a8d55912c520962458a8c904318e45ff8b7918762f4411d8a9c87fb0ff498247e987f60fd401a40c58706061c06283b28fbf29ec81a46a1878a0a6c1119131037600d2326d2190765087610e92ec8c17023c1ab835901e212922e2c08f0c1646e4043835906aa171418185a50af20ac40de92de8c274124309814f1a55184e0a390488c170a4c17882cf0baa0eca2edcc5f1aca083c69a45c587fa169220bcd9302863a0a181c3f70b49)))) (q (q (q (ReplayFast.packedGroup 6 0x171c2fc80ed057e0b2c0df822d0be217543218a2884632fa40768089047a2f5a076c0cd16ce02242eb94b90bae2fa42ef85d70bfe17c411886910462175c2ee8089046e2f1c095829101da022411b829d0536059c1b34231819a175c2ee8089046e0a7414d8bc702560a441b48b6704922f6a095c6030be20a7c14d81e103c6015c29040ed8bfe17c42eb85df0d2502e601c905c811302240648089019e04aca598b4b011208c414380ed09da02e41ce80890bba0afc2f885df0c860b242ff83190d5a175c62894790a521b2435f8b128a530a3454042878112175c09582871e0e1f5c5bf4287811217740958287183205ec5be4287817215cc143902117b90a1e04485d702562d4c3eb8b4484630b2c04485dd057e08c418c85f90be2177c32185d70c06148c05c812b050e28a416582c9057e0b346238c1916aa2df4a2b8ea6850f02242ee85d700aa17c4301852307a504ae066808881db015c2e88287276902e618c8bec81130b242ff831901da175435685d317ae022416582bf0766031c11985510a5204ac02980b88aa30afc16580ed0ba602240638233059217541d985f10c860c642fc829d053628a42cf859d06d2043c5ed4529857e17c43218c4b082f0e8c51040b981724fb21fec039285d03b60768be887d70104a30431f899a4dea111c1710d3a134c4fe40ed81da0b2c16482bf059a51f404480c716960c7c04482c906320b2c13485290bfe180c2c080ed17ae0afc14e829b007224c482e87070dfe1c1433287c5213a162427682230bb20ecc1f58c530cda2b7460643eb857e0b241d98095013a0b342e2820307d60ffc232847308f2492c0c587ed184a30c49e78bc287d7007c42393ed04ad088e2fc94cd04450c7e04483190596031c2948bd7057e2f8ca1c8bf10bb217e411994cd264a1c1c3e285891042088e1118c2d222a3122111cbe7007250bc5ef40ed818602260448bd68173167c9cd408985960b2418c826f0be20afc16680b9063e153ca64808901da0fac62640ed81720c7c07692f907fa3fb45ef40898632022405c831f01da4be41fe94c917da032c2c1854f0c0617c420b82990aa2148460888630a5e088a2a8c5731059105e3de87c70f1253dc3849517000202945ba43fd817203b497c831f01120b2c164831904de2e8ca648319176614bc5088a5104162e2c43184ed0b3e2ec4a8b92150f9503b605c831f0a9e0b2c164831904de17c415f80ed07fa105c5d843fd81da02e418f854f05960b2418c826f0be20afc16683fd0426016c4368c4d082f1754321855087fb03b405c831f0a9e0b2c164831904de17c415f8b5b16b2098c1f5c5d50c86105a076c0b9063e153c044831901da0fac1fe8b5b10422d1439ec5730b121ef43e38fd50e123fac00080a487fb084c02d886d1706532445343eb97662d1c3ff8b63073b422c0ebcfcf23f903b605c831f0a9e0c642c1808905960b2413786030be20e7407684ed0a42075ca5d805907d62d1c1098a0a87d72d2c1098822873b153c18c812b073a0fac27c8bd3258621b21f5c3190b06153c2f886030a4604aca648a0e873b160c2a785f10c06148c5d98b470ae6408480d8b9c81732e3c18c82cb0c0615342fc85d30aba14b404480b9296e218c8438be904470c645f68263081615cc2d787cb0e021a944128b65240a2dca05ccb4b059217fc18c85f90bb21ab42e9808905960afc16680b9189a314c1118b8321161bfc7ea87070f8a075c29487fb125a4544204816d10f5088e2fc85d918a60b242e982cd05960afc62685ff0d5a15742b0829d01da406ca5e8bd3183e140411183fd14310c7e18f85d917cd02e602d826310da02e413e820922961c3438987010d4a1f3c845839d07462f521cec39d0ae61f941f58b8721b603b21f5c6bb27f50e766288b7f073a013c77c824f27350c7e16485ff06321ab418f82cb04de0afc16683eb18922eac5aa8c4b04c6452c38987432a8609f21f5c87105920c6404482cb04de075c5a585d3059217fc18c86ad017209f413d839304120fac8a5870d0e021a945508c5117aa47f441c897c87d709f41c982c90bfe0c643568aa118a502e602d82c90bfe1ab416582bf059a1cfc39e86a51faa452c49680b9189a314c0b683eb0812454443dcc43212a30f2438c2c9057e0ecc5db8319059217fc35682cb04de075c550431f863e2f9c5c792f917be0c640eb82c90bfe176435685d3059609bc7ec87130e8609f4065825714aa29343608bf0863f4be4044886300924e6c2cf84ed171e0c645f68be92a462f7a0ebd4c917ad022618c88a1057e0b2c0eb823325f2080c164826f0be202242ea9079063e15465eb94c9082f2aa45258aab0b3e1544553408983ae0c6415f82cb046608b4164826f0c0617c420b8521077e2f5c0ec83190542532442b808903a1105e18c820303ae0afc165823311424be418f9087082e30245f98c0527b62fda20bd087082e25844a8829927b61f1c5d1874525b9105e84382cb05920afc1668c4d183e13dc89080cb17050c7e6008c491756105c61341d78632228410185ff0be20b2c16482bf059a15a42b685d90ba61ab44b6822703ae31346048c5316b60c7c1d68693181a0e743368aff296a2bf218fcc09063e2e0c84587070e86532413d431f809e093c9da41d797ae0c6445085690ada17642e9896d0536) (ReplayFast.packedGroup 6 0x1d368c380fe8e8f116c22e8a388e7715cca28912a8ddf2d846818961194d1b7e45888b50d930f0c1e0845f08a6203497588ac8d271884290467588421b22322c09d08fa5552033c06b00ce426230fc2c520e9187689d8d868c23487c23045e58bde52021a8c03102720d4409f45e3a39642c22e8c49d01ea1282288c5111aa9171622294f9213112ae25584ad895a2c22294c6df0ba1122623e91c6889b3bf411f8eec884f37d4a318e08882318f426d8b0e86f7366c0a38d3086f30f14a2142a9848621b4131800128590a960488880852b194430c86d10d250a4617a829121010866817845b08be2a2a092d0e7005e04920f6c47f29d9076e2088436821318440e182a5250a1712082c6e30c8a182430f861b15922c6429482ff02122ba40f68a2f03b6403c2a78561163a18c40f88283155a071c1708295055208643a38079020a049a0f6d34303b704243718ae88213186c58c861f1592186459182df0662216429481db201e04242b68a2e82131d1c3da81ed13f614a40ed900f0c322c8c30f8ac905be186c58c85ef038e158458e863109ba07c41ec837925d6042458441ed8a52076c807854f0c3e2b2416f82ff0c362c642f88635021a049c03c81ed06f628ba0f6c1ed0431076e0ed89fb033a2c4a0edc6090c322c8c30f8ac906620b7c15386ef0fde1d3c3c7874d0e761ad429482ff0c362c6430e8b010be217bc31a810d0912178ca57867515b617941c4842709ee1404589844d16124bac4d6901903b6282c51788391559122630e8b010c322c8c2448b128a5324bc30e8b0108b62c4a1bdc2fb100107be5908b1303de116458041ef96422ba4589845f125e068c07589aa820b0414086837b0ea507b60f681ef0a522ab2400c10d12ed0dee1bd89fa8b8b09cc9a2448d88e612821add53b162901be03780c0803300a400c80f88513283c14983850db60a241ad83ad142e0954127809b070a0a4c36d83b305f20b147ef848d0b8a1ab42fe865b0cb2285426045c585260e1436d8fdf07660b1417a82f90136123450f85c90b7221041df83b514523a9c2e288011062064c40148019026214c400845f10a1204e0e3883d0326204a2e2c81b103a071c414448d8db6171424685fd0cb24bcc2258928942f0e1414986db07660bd45078fdf142e28642e2848d0d6219642de88412192009c00f932e94330a4c1c286db1fbe283c1d982c505ea0be450b8a19143f12dc4944a1994320fdc58b4a1989820ffc1e18a14942f008400c809320b128569799098941f28541c282930db60ecc83e82c51fbe0a241ad83ad142e1abc25d8a0f1081285e2db86a7215a062a50ac38505261b6c7ef828906b60eb43568a0f0cb2196c1c282930db60ecc83e83fe94230a4c17c908085c70b8c153464585f21912144c6db0511283e018801f01f10eb617683550759282e31c81fd05b5152683893be89cf139c2a483c5006927867d389dd1d01272e215843321e927261cd814d2001271611d8d4c9387098c784488b91164a2a4dfc0cb0fbf086c3ef8d56937b446458382411a91086e3ef821a9377108456949b9808235d24dac251290d24e6451915b002e24e2251c4770caa128a4d9c477094526c633e868b22ee1474216956112a126be158825106e1269e99084a080173f542b9875500163faa4d2d2e71609268e1059372933f13ec3dd4995a2464f024c3c63b0c720f824c0d225088925fe89c9116916f08ec45b46c5967a2cfc3628af892fb14fca014971858a0b040c7496d8b2e0ffa1b0c36101f50d3e02a8431069d15de91f857692c32284128830292a309449a3494982c64c42496c623086d228633e868b215121f6233866b23611c2e104803b0e1521ee32a909290e30b3c160823290c712e455c48478ac63f1a41cc1ef04ee085a126c24d016120b623f8138904b15cc932473d84861cf20bbc15b08f2423c8f7818e826705dc96c84710265208e06c805302ce0ac42158100904311ec1ff47ff80b6476a03ac0750a8640623fdc67324a61084952470b80b64ae43858fea8a7314e4a8d4789a10e137ca7346c98082052423692a28d0301541ea91e1011d18563398a5e86f30a541b98fdd06f1174617c86428b8b0e1488445518562014c9fc4529871a4f721bcc61106620a921b4c61d26e90c6602581f720f50c4636a83590759046e08d92ba843318540e392f704310a8620c8310853b03ec07f82b102d50a1e06487d6846315cc205878c8257033c5eb40ed848e27a2055c29d054211fc3404089a9d21bd2027c2870156013c2e98be6809f013c0448be9047a2f1a027c04f0ba60c62027c08904620da40768089046e0b2c16482bf053e0b3414d812b0ad2013c0f4412b811208dc16582c9057e0a7c166829b03c2013e027947c81db03b4044823705960afc119812a86d3022411b80492736089c18ccbe70157153c18c82870b8e17e45f680ab25f2031c5ef8fed171d02ae0448237063203b405594cb06f20a1c5ee80a12982153c16582bf053608cc0f184ed0b3a46cc0a093a2863303b45eb80ab011208c61218be88157153c16582c9057e0b3411880ab28fa0224076823705960afc065823302562f1a143c0ed17ad02ae11880ed178e2d9c06580aa846308c4076808912922f5a118c2bf0462175416480ed011208dc14e829b07660da42ce854f0462)) (q (ReplayFast.packedGroup 6 0x6640ca88e48ec3027c24190b68e37189c87246e3a8f64be4843935926f240aca9e46db82ca49fc04d8479022d0ade7348f44822f007c06b804d23d604e48f7818f12e2043408b862b056e03e236ccae515c6114c57046d78242436489246d580ca101438d800323851abe00f815b08f2035c8f791e689774df432b444b8d6a1d220ffc01f03f607fc01a43c3803e4424a9d86ae8317062c03743c199fa082c65243af828645e4a6e430582860c12100c06904010dee25d9108866f0f8ca7983e08663084c1078eb486070274135428d829e1fba0aec39b217904d61c282f90db20eba082c2c5218501f60ae8abc8067098c02091a4806302449874027879e407c9e1401f809e041400f80270dae20443b04027851a227200fc889113a22ac14686c100fa00cc00f802700621b744548135066e0cc40ef887f01d2202407a845b112d04d6360807d0dba22a409a87f50f4a192c019801f004e00c47e58897034606940ef80eb101104d61ba8135094e12a441b844b11310416082829306f60e1436a8fdf009e0f0c181437b820a227445586e100fa1af499e88a4820b22a408286db1152041444e83c10dc60dea1e1c6230c320f0a409c2c705a60eaa408c619060520361c1810d12a9200e67d8cd10ce633b236fc4fb0a023d6a2aac041233d0fd616282d504650f0e36f83c308ba116c46143c39022155440b43c187ea0f0c1e084430f1b426408c84c288970f0c1e0811908951ce60fa950e8ddf0c9417246c987f2213a2aac4590d9114a61e1882086230e141884335866a22e2258c401096111be239925a878b01041e641358d7204d21dfc6190a510eb6209886285230e14a1041058cca0412145c4cd29490a1e0a390d483c3101c237410982a24eda082c76105260a2c3b0807d020a0efc148908105da0ec418b82dd05860e14aab81e10b720eb4429886b10f2221446682870211078603e8105077e1d841c290810586555c1d8831705da0b741458291078a0f042a681e1075b1b0c42887390aaa22fa145c76100fa04141df8385003e00c41459327075a1bba0f0c1e110f10b861708108820b1d843c68a1102091d863b0888883c321ac4428033003e214c0f0827320fd200616782c3259d1e36454807d0d7222723b0c8a900fa1b1c44e47538c321944348474f8e561e3239cc86710a221d44418109118d1bbe07c82f7210115ae6a6903b1ddd15160628f06877f0efc2a288cb0d6e231a2a2c6bd0d8623521dfc8cf11a61ae446143698faa4d8c80780fe86af0e4413643499bba270c76f43038c6e19448544287850e215442986c310a10a1e2aa88a480fb0efc78587530e720da403e80330606153c1ab83491a060a1c776874f1fca0c5c76c934725660ac42b5887f05ca2292143c357050e0d262e983038ea60d241818dad0a8a175c776454586d20d241818c6d007a36a43a98dad0e7250bc2e38dae86070da43a9873907ea15147768f2d0e9e0c0c681910d0dea50f438092a71f710c0e1b491a1009e1d4c39c807d0ec20c0c37788a107fa171c62a4761808213b41e687790dfa438c65d454587821d4c39c83c50b9e175c2a28fc310d23f023a9c3bf1e161d840bd87528fdf05d48e047618ea601f41a483bf0066007c6c2876109da13dc2808da9226e351a3b0c3bf069236141b48c6d007a0f343bc86fd077e0d246c2873906d2502c63647538692356c776824300fa21823a7c44d1dda01f477e83b110b9193617a828286d3227426b8f2107ea007c013828d2686024c1b4819109390a361bd932d05190dee452845311310a36404845f114901f603e83490c9a366c26b875308420f046c888b1051a31b401e8351a8d207aa146c07d069219346cd84d70ea610841e08d91051a0fd41df801f078600c421b874f0c560474413837b06a247bc0b690131a8e010c1e587910ede10ec7ea8da324761fbc68c474f8282056469890d5018e3462326c28d02ce0d2403e828d078a0f0c5c48b8726420fd4250407d851a01f4326841907ea007c018949102b20d34080464daa3e1d4a147d2c50e06192402081ea80fb19343a98237051e419c063841919261d3c11b8753258a1c0c3248041051a007c018807c851f08dc3a992c50e061dcc9a98753008208dc96287030c921d3c00f8031051a0d8408e828f07ea0f141e1880110062d846798b5f0ec1200e063864c90031d4c3a7814323451fbe0bf83508e9f0f046198c31046e1d4c14683f5078a0f0c83384190e9e3e7c3b0d32129411d3e3b087528c9b0f0432682370ea6419ca2682370ea6419c20c83c10c9a385c6198c31051a0f141e1932120be47944f0464d9bd608dc3a992c50dfe3f54020828d238648ec0b68e5306a30fd41a8407d80c201f408e836087ef01948ce428d87ee0a3477643f784e20ec477e839b11110d5e6ad834981960d5c1fb8889019a030c77685c70ba60d2432683c1109a54343a743f786ae46bc066880286af20043f7434987ee0fd4019801f07624c44127835706920d7c9c881e905ea0ecc16982c9070a21c433185152151193617a864c90032004066894907622222400c7ef1002252477e4801819a2002401cefd10030e6c77647ef819a3bb406587531e623ab47f78cba8f1f18e416982d70c6e41ca39cc3c11e2d085e39c82168ea70efc785474f99d231fc67f8fed1a09) (ReplayFast.packedGroup 6 0x2cee1318f1e80c7308c0318f9c9667047402482268aab13dc2aa4add87722b723afc03f0ebd2ca692c80a6964b056c5704b21807a472258ec03b2591003e123800f20dd2c5e3a187cf1faa018a2bac0d70aea1c6a42cc859211d2c560b38550960b13443f34b0188f205848478affa3de4e149e2485988f2027c029815b23de216257ec4d127b11f9e2048471028a1f9a113c2272a591f9e3f393d495f715cc0134ae1a1ae47bc9f3818e8803100491c4adf859a0b2c03b883883e30f8459781f084630edc118954095bb08c43f54aab807232b2248c03915550a862c782a109212b6e10584f92a492b5627c91fc947f543451f4ad3907e5054080481782a647a440b4acd8bde549a564c17527712b1e09087f295830484268846083ef07dc1154ab588ce21c253bc2d52285288e01c8a768f5f1ebc9bd400f801e3f324bed0b512f91a5e7c584f91d85147e90383de86fb05bc9ea42e789f213dc76142bd886610ac43041f1907e5092031c2430ae6098c205873d05523fac3f287eb245a0b9c2d781f109ba018c1be82bc84631c5411843d58d2e288c28f83d4948b3b540a78d449487261c6174a39a79e413c97849c985060e0487749bda6ce1aac32d83fe935b053c78f49a9823a54b24cac23f22064b12197d2d90f5e12d210cc219065d238655c8fdb013e0ffa333c46b0ccd22be23e88e08e372adc4d643c1aa1a0f0230bd00b115d0c6e31b831a8b4b52fc2d2433b8c761c6a170c33b05c10c46176831085c7185c17149938a1626524c6c09f2a9d21be2c189bc8017025c005429d80a60a7233dc04f0cf5086e2c1821a90b708fc4e4431980d20c62118c09704611e263c492f890a7027c4294857859e01da34cc1ef0d321afe5878ae30d7e07ba424c57523f121162f6864284eb2c4c58886b7161d09ce1398857108a09d4424485784f209dc42b427390b6212c139886e865f0cbc48848c19182381c0b78e70918305d40b88db8864f1104193448988f61222155c2f5055522be3ea901703c5203e52186b90d862912362c7d520f2078a34cc6bd26010cf634c833d156a0cac56346999352264c192898c897b22bc460845d101d1136521869914710cd62268d5a86431b14a5a8b3b0d762bd218dc6230979043e18d810f066a2b041908ad4927724ec91990a286370e4c18d810e957b035c029953502012ae6330830e956301340ab80b0873f002470141098cde04241cf816d292a0d02556d30d24ed2aae02d828c9553016c7f941c582de071405789de954311b4921478788da21c218fc7051ff2427437f8787029e05d4204831f27551f9e39187210e323f543f34a9f808e292a54ec047240e292a54cc17521610c7e8f9831e951b0ab41164a3f947e319a544c15325aa3fec8ac44238846530a52dc1f704590aae12882aa829311b40a48a5a8ccf1364333849494cf0e8c26c81aa94ab00fc8e14a538dfa1de496b4a51874609f48f181aa90e3053c9f941e987ea21c40f44a4f8166034251fca3f0416316a525c09f01ae00d236bc21302a20e6c36b4a41813e486c1ff42ef85de31ba51fd50d0bb50bbe11c8c7483d30bbc0f44a3b97b2283a51bc09f01ae013c02b824b0562283c2ba850d252528d60a48c82945f090c6544a2d995208fc6554a218862195a50fc24b28c92866813944e942f07fc2a64a1583724aca508c87501fd283e9ef87f9273116968bb8435085a466c28e85a49417053c0a68f7293c3423c68e49c393e226c621991f4935b208c9cc93df27c126ae0b6816f27c9268e218834f0cad0dc6347816704a20ac41b7837106fe0c520a5c46d0295233621491768037006c972457b8af623324cac5792805106e211841b0f59139e0ff84e692ef104c2214391872209924b6c47707fd25864db8ef490b321640c74955829a3b72497c25712f1238623d9135210d22460af8479273e12842cd88912455235664d84f919b9234e8a3870c919f10b441448a19142397a385c70b196912463398491220d233623e83fe919709447e848c782da3b9493e8e429187252477b48bf88fa15fc1ff48b98e564c4a45ac2a12919131e16c82d3030e131a458c4732112026c41b857f02ca272c94048ad89d6448a455c3b115c622a64348eed073e3b72452d13b1aa5228606b882d1ead227621693df226922663399090912f1064a46488982ae035c442d1ef1061220e261938d097d21fe3f5826324bd21ee1cd93fe90f3328493e8c8090eb006c92b486b81ba4ada3abc7571f5d21a61cd911290cf0544913475782da05bc93e8e888c8b02643ab401f803e1912431c01f12d9128e00f84a290c3007c4ca435b803e0d6a42ec01f10f5216600f91608633007c18c411b803e046a42ac01f2989214e00f903083ef007c0fb410b803e042a428c01f25bd213e00f8ff087bf007c1ef484d803e4652420c01f269520f600f92cc9073007c8024655803e195241bc01f251920c600f91e69053007c8e94827803e3fa239bc01f1081193e00f901483a3007c0e843ff803e0ffa06ec01f01b900d600f80348b4b09444d885a487df193c24f438d8ae21622009c01307de1cdc0e5426f871a418413743138cc20c4a410c0431345207637e91bc903747c4037481782a6449a408c6c314590116091804490130d8c99f47f5a2ae421a3f7c579231e2bba3d2c8e1033a))) (q (q (ReplayFast.packedGroup 6 0x1bd40b6816f13560f248478d2a9087012462e43c989ee0f223eed49b229516c62d8851700921f744528c63108636223eec5b100924af46a785170fba1bcc62e93411a99210e5908d788fb336448a68da28b6301244468c5d1a9e35546ab94551a9914964528d4e844f042c09340499a1214942e985250b624be429a8049044e51ec06785a70fb2098c4218fc50bfa11d4135858107fe027c41989e0908714d4296899f04c6102c2d388370ae216bc3e88715245a05b4a4590948b63149406787d904c6145c2d888431b1a35e46c4954104621c4c23887431a4a43ac5808d6e9087098c2d38c251b3e21fc77a8b01031234a413588428b63267c13185a708e60ffc2ec85710b622b6c6c845b180ca16c47ec47d9819e3522292cd09019e01242d387d928f64be4292826b10d60f7c04f802d1066098c4f0c82f02ea2782435c98700d64be4a3d85a7087a267c43547d98fb2033c2d3826b0baa308c6af8d9104c62a92611cd4904c63fb46d48aa589b62a923ecc0cf0092169c3ec947b25f201ac4c3899f082b149401a83df082a21aa4cfc5a7005a0c0c131887290d711cc29285f907fe529c27282c3059e07e443592228fb3033c44687d9184630ba3ecc473133e1f646a74c2f9abe36346c58d791b1208c40008471168a2c046924c23986235946128d9c800315cc8968ffd000253dc3de499f9aca36946118d8a8fb33fb461793091ace13dc3be83c98ae61a943b88587079219943ec41c38386267c6844c19a8e2457c4f0c16f1a51267e62e8121081634cc01d915f02da05bc4f047bba8ce3ffa040c03b01010f761ee8d548387033c68481c30ba61eea499d13b1abd1eee0e18d490f76098c20592f9184e176429689331aae15cc11e85af0f961f44352874527864e046c2493384c6102c6a18d470ae616bc3e88745137e4e023ddcd4904c6070c2d3888d0f7611cc2ec899f126636b456dc3a309b62b8c60c8aa49267098c11e89331af236449e39204933f34ec6118d428f77267c3dd8d8d184a367a3ddc23d126636246bc85010f7524ce11e857304c63f64499870d07461a949e18aa78bb236124cfcd3b184a34fa436c3a312651eee90b95408387070c6844739841608f456d800110d9070e6aa85a71866070c44687bb133e4be42968d3304161ce24cfcc331a9d1eee0238bd716de00b46af947b25f24bfc1ef8473106e26c433d91e48e733534021899e8387223461985a718864be403592ff0a5a2a7c0e18ea71afe35946d28d2b02de1efa0e1ca9f076a169c0e18263188e082c3dd8ad927de289c55389ab0e7227e23ddcd810f76348a623cd431a361eee2b9920e8387011c1da8d67005a34d46ae86df0ae6010c3dd81c3040621440494c439abe34ec6bc93ef1b192b6e1058263047a2b6a619cd5518633fb46a44c2f9aba3fb46bf4ac588f22c920e1d12b158a070c3dd4c2da296048497d4085810a1c3a614d10b10ba1232613d0870aba4be21abc35709813096a1f87ea984715cc13180650fd616c62d8870f0d361dfc97084be8d7f1b640f786c10d7d2b6e436827b00122b6c39f44b58816133c25a435786ae12fa040c63d010126969ac908726a22692040c20f09f20204a9c855a87bb31741ee8d3296ef4dac7a943e787ce2dda610d2ff153d27660b69476924f249c4ec4c1985060b0c9bf4c11846e4b5a50fc159143d15d604f857496c73b745b18eec981b05c44fb411382b2044a25ac4710969302636d8e5a95b71cc456d412582b20492602c167143d300645f87f897ef05bca1a4bf382de498220dc41b0e592fc69a393792565286602a80eb07a10e7e66884f91931093e12793cd02c60ac40dc8a1903c5072e1cf81ca8543426c35282a084f308dc13c9377028244925f6c47f07fd2f9e5d1847d12f92f8e8758cce932b0e6c4ca4b49a5e205bc5a446318286320a317d149034d16ce31786310b6512d604b8573232212d25efd06325ad2f7674984fb1c7d2dfe5bf8d0c97b7083ca044bd5807a4fc25e9c03d22ca49da5e6c313281e4bca5e5c8bf174625f25e3c16f239a482a5e1c14524112efe8af816f1c912ef60b792488c234d7c21d8610976f00ec8e44a59886250ca4beca59228210d44be87f8948317b482548e18e021c648c192768cc3197c33047ef8a322902187c30f0cbe2382340c57b0d021fbc3fc4bb3885a1112442c47f11092e8e21691e08c8b19143be4a41a33629025cbc05f00ba0dcc49b4b6584922d925c5c2491df5205e124881696ff09246844b7da03614149c4809b22b614e445f833a911311fc4444b79a27e1c821d4c3a927ed198633083fe957b0ac4128939902b204948098aef272e0c1c345836e8f7f48143df922c824b0ac455e4113856204949a491ef24d2044c16d4aff95fe4d224c1ca49015e260a3e3d4f104c61f1c3a290ea953b4be40358a9c8bc7054426685e296eb11fc9d94b73841613e49e845e382ea178caa0406380c638425b2d05507e2205a5b1c66d0cde3d425b0c2470f912d7e11f911096b7103c24e4b558d3a2ba206fc0df00352d4e01a86010379018e7cd8d750dfe3f5438387cf0e8630840318f9a969f090c58b80a496933f5c9164b4784c635625a2d0a11df2090c6b747d38fa62c1c6ab41db8c56076c07d4b178e0e2c5c37f4b3f847e440c0534b3d84c63c52469c8d30fd5) (ReplayFast.packedGroup 6 0x2260518089019e092c2b98b4d19624154a978cab146e320a051c121049600e420580a3108646dca38915f0dea05bc06d8e4729d2392a06dc0a301b6092a421c88d01450a4e21e83dc81470484125803908162bfc8ec91b728e2457c37a8f1902da1c0423f932b014502261258293007204844218bbf28e22ecc8db8ea501123a7a5d9c24b052617745df90fd17663b142eb8f0681b7048401c840b01b52efe4468842976705ec4128f0495ff00e48ec8121177d210e149824b15fe210c2eb8b7fa3b23c7257fd1d91d45210e12585dd104a3c6c4d585df1e591df609084d72a89075e0eb80a68e2b0534124866d1fc10a4e1258293019e1c5412582930efa033c6588cb5192a210ca8e8cb6908726ac2ec8cba8efb033c149824b111a1c56a318cac8cbf512c4d88ebc8527175c149824b01661f5c78388251d3d0a4e2a7824b0b4e015432f8789111a0cdc1e883d30c4e10b4814915509be138480c8b2f0042111497984b70bbe0a4ca0b88430d2219e626d83208cbf092c067865f0cf24c243be87850e021c5491d816d15fe423c5bf8ca319de00fc93b4b7f8496209464a4aff9902209464748439a062094653465f99ca209464e424b8bae033412543dda282443a125caff0166000ca758d4d07ba02cc0018aff00f2169c09084d70a2e197c125885710860cdc49592ff20224aca42bca37278a0b6416381268cbf2bfc1ee8517081602cc001812109ae2dcc02780570b4e215c1e8899f066e443c286833b1a3a035ca7c8b7f0cbe4d5a42bc3dd15fe17c4059800309ae0484027805700f2210c42b892b25d254fc03b81b9270a0c3c06b934d288205049048b7a80ef027c03b8a4a90af035c04f805700f2102c05985a708fe0ffc5bf935726060c3c52582d110ad2dfe23f816d030224d40a088308cbb11fc32e935690872bfc1ee8517081602cc001812109ae2dcc4214935a39a24d21eec5dd07b91e5e2ec8efc87bb102c57f80b30006048426b8b7329d6169c1ee8d811a86369409687971b190f762058aff0166000c09084d716e653ac2d383dd1a9a1e5e090805507a20cdc1e98419085a10e48aa846109be13843cb8b2f0dfa17148db803b1a350f7603c83dd1a9d2dce0a38bc6908702cc0018d2d1a56210c6924aff819a033c62e4adb828e05bca4184929087210c8b74abd9fda3c1252eca5d22b12a9605987d6952f305c60a8b4f1e7516be2b985ae94eb3b8c6698ee0944f169455e49e182b22bfa4e4c23d16e50f5602b83d488030ee4200411782ae045a4d5c03f20d50a0614089c8931b134c9fe47618bfa1d823e9c27114e91eae13887d28be317c43d54983a35e1aba49dc09d013e2302424c839109104260a88108924f261c4c64117813e045a448c29f1275222e2b98d588ec317cc3b0400b8816002a421c46d1a391f7665a8fed195d1eee32a86908f5717a42f785eb2a991aae9b1900b14ad01de08580768cb7416c355865b09391cee02a83d3113a0f42385c06b1841187608380148b6315cc123888a8027046c5d94005800a004a28cd03f0f05087e28c84352175057e001888d043e057c23c927f0db647ac8f7848d06a61f6a10fc0850196102c10f85b10076048425a83a98752033472145b1810a032c10f85b10c3a46bc385816f19051c2e65687bf196d1876641826324fe03342d38cab046e0e6c13584b08b630334654421fa4fe08dc0668c95043e098c197914b0e261d0c9c085d91d91087e0908eaf1c6a00f410f44b58076016c104918889630c5c0b78145124e15244c14085810a00046f28001111a032ca948de70ae649fc11b8ddd204231c2000c88d019603340008f051dce0cbc65a421f82de087a1e4c39b02de05141e440018196223499186af2a52033493f8237096212d41978001196d12d625a8c85288e397a25ac16f096a331c090803d043d12d62b99021195112c676f8c2d19590f2654b922c810b03340428de5111a032c1178dc31bb2082c93f823718e2048404186fb0e8609fc1cd83c9235e376a1e4c3b51ba2289a042c0cd01960214753870b1dcd0216446840b079212c425a8263010a46bc105927f0d5e08dc5f98c82896b102c5eb84b5008632a41078b21259205b40b78c0908e6508c62744b58816026c65e8121007651c48af8f3b02de20dc4488e54896312d474e43c9845e0ed425883c90e72082c0428cdd09f6289a1e4c4b1076a08bc2d8940107923ba22d8ccbd1e7e083c27c8a26896312c425acc95010b0484a868085229512c675b8c970f763aba231ceb122763ad21e4c0430e750ea60b7915e865f016c3ee4003800635420e1d0192a36005c1e840498c3a364a001c1c3009203442eb804901a21774001832f1a26345c2b9804918ae169c68a83a91a22267c68783b71ffe1dbca1388591a0d0ea662b8061227a51543c08d0f0f5612c44d18d06865f17740018d170ae6012462b81211a2a223468783c920421bd40418203180a2dfa099c4db08c5000e02480d10bba210c2d8840b0b4e267c25a812110b23064001803d1afa348c2689209065e04cc0a081451b0a0c046b6824b075112d62d385b11086267c0248c6918ca31841db885918b212d42ef8c6c90b3027c23c8859293a47b24cfd10f00ae0cdc1e8850d081e1114452c2d50a8e2cba421c5dd111a102c421805b0242353401e934122be)) (q (ReplayFast.packedGroup 6 0x178c39c843b19991fae19b89870c0a0cca2fcc0cb235e332c66c8cd709a205d43f389831911154e8d780cb1996178c66c44b5800201942a987cb096a2af403285530f96000425a8eff000201942a987cb096a3c042fc804700ca00042a987cb096a098c04485a725f201aca3d8987082a0c0c435893b106620ba2fcc0650002154c3e585f9096b461425a47af99c23fb467644b58166000c13185a7178e223425a85d51e1a3fb475387af1f691f4610d8cf51fda338a3e5c5d300011ebe11d886c8bf3086c6564553800201942a985f90ba635342d3800100ca086c6568f051fda3bfc97c92ff0f963bbc1288bf08bf3019400085531a9a019400084d70aa62f1c2fc814f1dfe1ebc74f47cb84c616ca3d7d17b0ebd17e613185f90baa2a746c28d2307464cc239cc40b02ea1ebcaa045f980d64be40238263029e17549038f0b14960e8c05a8e468b67053c1cd8b3e8aa70224059855312de03422a9c2630b4e2f1c25a85531fda353c7f690071d41154e2d38263178e12d402a935d1aaa3a9c11d93250dfe3f543f58f10896b4d64216908700aa4d7497c86e3130e17e48068873011d02eea94815e8003000425a821b019632b2000c4b500ca098c10d85531292145c00080cb017633bc77c84d70736178c0a880b519ee214c64740bb8196145c000894904c6086c20585a70b66333c1cd887f048202ec670816d02de267c93e8c8a8b671f1c26b85730a2e2524026821b0816169c6688fed199a0f444cf841910a62b6c6414553896a032c03284b50aa602845d9821b1961154e065821b09ae32dc06587c70ae6102c2a98cb50e7232522a9c04d07a64e2420c8adb19562d345a5889d190512d6032821b096a16cc78380b30006098c20582430e7a0aa43a285af0a5a154c6568f0525f2176477f886d1e151d163e587d10f9e1c043a2929f24c6029a2d9c065096a353410d8065096a32b4783824304c6102c99287070dfe1f3c7ea85b30b5e1fac58b852d25f2303a25ac0b3096a000c02a83d3111a13b439e8f1c92672274a3544b589ae22845e3908726b213b42868419118e24cc6ab93590832421c28685170b4e3cac5f48beb1fda283c78984b525f24bfc11b8bf09267102c2b9873d15b62da45b38a0f1a39231e26b82630112169c05988c384d609643d58a4c9143135c13180890b4e02cc13587df0b9b095c52644b590e211b472743c982de124c908922c87530b6416985cc80cb0194197c0cb014501960448065065e3b7c1d48089005a2f5c2d3888d17fe2a6c7a686e322763d0a1d4c08904362234660432f80ca02240168bd70436169c1978b6f1aba317c54d8d630dc624ca197c06501123b7c044802d17ae028c9ac841924263b945ec8a9a851b00b45eb828d15362f044c386d517f10a369ac84192426396c37186d51e89028e044821b195101960328c05014501960448d49011200b45eb821b0b4e0194197828d0be20ea46638c071cbe421c9ac86d52a5e14342168f490ae2181c371847d25e50ea62b9952f1c850cbe03280a3029e135c044821b1dd20cbc8438ca8865f14342768bd7136e28ec76e406581120194146805507a21f7c20c887108da390a146cf3f1caa15cca974065829e135c2438089005a086c2d3806500aa0f4c1e887df08324c94438870508ca3fe41ff849709c252142c085d927be2d8a032ccbd1e7e0a340328a9d1e6d0a36757803f029e102c14691c1152e05b423f934916ca3b7213cc9b71db9086e13c805b26821bd43b88701007a102c090915f02de05b459094eb065e086c04480b3096a000c1d48983079112d63f9929b078a41b411b8141029a13b420c8edd1d7a3d348468e58843709e402d93410dea1dc4380803d081604848af816f02da2c84a75832f0112086c1d4908f079349f47a643a984f20cbc01e840b02420ea210dc03d0166000c94d908b028208dc4aa88a125ae086a199c05126ba026c80d83d1066e4bfc216811b011e111213cc40b024209e457f833322961c4484e83c9096a46b41298ab902425354989893487930ccc8a587130e862bfc13c8121096a2fcc131894911861abc46383c91ddd2fce25a833322961c4484e8aff04f24c4c4a48eee896b0ccc09084b504f23a7a57fc27915fe353255cd1af156205947b183c91cdd24d68d78ab11cc5231e73190eb1ce9230e7c390eb1ec50cce0518279824209e45f99521066630b425a91851d4d0cce13c918501122f5c13c8bf32a42026c57f807908162ecc4618f4f1d662ffc8b6812d00764b241998f4302de3d34340847f1cb1230e090840b29aa135c04491af1dba054490488c7126909e65f982790a2e223455c8263185a452c389874311863ec487589491edd230e8a58711213a30b498988c295732ae4602c88d01123b8a55cc1210816535426b80790112252476e8151126a05b44a4892b25d2390c09cc15701ae04e455c93bc84f32fcc028812115fe2ecc602914b096a1c3438787110d4a192484e83d3010613b4751827923fa3aa2602c0891dc60484044840b29aa3a74205803b28e2231c8af4bf380f22f1e0448a4e977f02246a44bb38166121c0af4aff80f20224421c0b30497028406840db87461df2051cedf0113033c0518089049602cc8788cac8113223405180cf1962033c051808904964dac65640898146033c04485d7196d) (q (ReplayFast.packedGroup 6 0x8c404b8263019e3b7a131c0470256035c04f80cf210e4d644468435085a098c7598bff251620a485a86ff1e9a0ffc7ea9397238a01641bc4263a6b210d420c908709da033c02380d7013e135c0a789b724263b740ac92a10b921fd4a7d8a5b0c8e137c5f6895f1ea908c604b800104623c240959087111a13b428680cf18163d4c50784d7029e09e2118c097000208c40678f40846304ac04f8001210e4d6444684ed0832033c6058f5309ae053c4db92131dba3d6444e948517d9070e0e18f38812f025c42141c388f21abc38d857d07fd025e04b85cf0385086e2f8934f0ec2261c216897c83870004784800110ae070c10d8a2119e1086e000812117161fca0e1c00109ae053c8ec8cd5049226dc99284ed0e0a295c7fc88968273027c09c8827117e057e2be87f8827342ec02a80d7104e15f4291862901fe54fc8a18076822701549a7898707a610d4216882929fa070a04bc5cf0002044c09c80970436268c0af421b8002135c0a791d9194a33f4673824709f244ec59489b719f205b4a7f8cd4812f00040898139111a02ec3828ff9012e057e6788ed522fe3e7204bc00109ae025a09ccec719be45fc7c04097829e027c02a804f07a60f4428284192426025c9ef889d0b022fb4622411380021774089812128b61fca089c09f19be0cdc02a934f07a64bfc21694850236171205dd28b194a49e476a40a3930e1cea04bd229291a1e5a044c237022640ca005c16f11c21c8c5fb40039ff64c92000c00b0436000c0008089019632c2044c0a1016602ea000c0030196000421084d701120f2404b821b1905022604b800101120a1c72140978016000c00083c700c702cc5588983235e032c2fc803381ae055c026811703b64ba49c281388007002c00080890b4e02cc0318263012e000c5a4826b006639240518e450d1e059c24681891c9613440ba89e68147098c4ca40338002018c05980970006002c051939f016602240058063012e000400180a301a2056492a8be5144e00ca051c6af04c6265477940338112183c0198a9d1e19025e031800109ae10841e4833b1a3a0cec04b8001090e018c1e3809f01ae056405180472542057c6a9847f105a47bc092817d28fa34cc0ff804325f2234c6a7415f89ae309439c843928f6353a051c33b0436317204bc4d700c6098c00580890b4e02cc13585d510d20ec455140638016000404480b300c6000c04b80a31dc61a3c0b3848d1c86277477240a3a73e3b8a04bc0b300c6000c00080410146011c0058089012e3b8c72189dd23863b9477085d310d5025e03180890d5e3b8a031c33b177d002e03180cb0002025c059815f090e000c5a4800b043608c47278479211e056c9d0816d245a1c3438092c5046e2d7c65b8beb022508c600080970166057c24380031692002c13182311c7e468411d91ab1d261c1c3a185d927023a62118d08f02da48b4386870114f64b120afc00b1e3a002c04b800109ae10841e48e4f02be018c0058001078e02cc06b82311df20ac4092815927324f7c9e292a108fe120496592550bee2bbc30381230c460b6c183934d11920daa118c4d7012e098c04485a701660c5c461415f9142025a031c00b043632da005c097001602cc03184870112086c050815f2646032c93f82370d5e32ac2d380b304d6098c1cd84b11905018e031800b0002025c10d80cb04c608c43df922d193e1c4c4a4874317c508c60b6816f02ea322c93e8cea80c7002c00080970ae60f1c10d840b09ae108456d823115f61f1c2d380cb00c6252464388531de9018e026809b1902328443c8c9902ae035c9ef847f237612d41ff400b8002025c2b98263081602cc0058487000601044dc873d04860aa44ca905d00661d1438384fd0b5e1f943a184dd0c964e043db400b8002025c131840b0b4e02cc5e3800b0006010412180330e8a018c2d7852d25f1002e00080970ae6102c26b842115b6002c68e857304c6102c02082430e8a16ac5dd8b4e8017000404b823109ae2f1c02383c701120cbc0ac8553024a0ac4232847f15a6002c56e947b0dfe4a9c6c4455384c6169c059826b137e1732197c8c7012d08c62338230812f0cbc04b44b595de160204bc0891dd202cc25a84870006028c044802d17ae025c23983ff2112154c0a08143029a442c76e8e43057a035c8f784e9254244c454f4553811212d404b85730166121c00180010082154c20c846f23ca40cc332905c8aa71ec40004097816612d42438003000215cc1db80890816025c2a981410286053476e86031d3a1404123928b245e1c1c37f84190f8a1d542c684652705180e04480b31602390a2a9c0b3096a121c00180010ae6028c1db80890816025c8da929b0dfe1c143bd8755213a11943748e9d0aa610645928ee509a205d44ee9065035239745998e568aa7000425a80b3090e1ec400144b5811235240448ee306774dac00040b58c064552032ccc3227632fa000c21b0166019400084b50f960cec05a80850196335a05ac001096a154c2fc80650f960cec8d782630436121c26b955b0196332c644839b016917e68d788888bc7035c442455380ca000425a87cb0676086c2a985f88677169c19d87eb0bc62234065821b0f5d0cee06585a70676086c3ee433b813615ec026901b07a20cdc284804f0675178e8d785a70fd6032c26b821b0fa2) (ReplayFast.packedGroup 6 0x41a4364440ba276363a19dc16710464c84246418f8a7224e205dc47902b6035c84791ed23de20c40c7830b05b202ea192c8eb11ea0c944764231813e08c210ec8232641022610e8ee3001e08746a480cb01120874a758ca8843b022400780cf043a03346a8421d819a53ac62e40898112070c7714089843a032c0444293a07e48a2044c21d03863b7c26b802d17ae00040448f5f198e04841498f5702ea102423383db16e63d2472f8b7d043607c2149ccc7024200047af8c0700a2135c0168bd7117e1c5c72f80d717da055c93e815f82be46ea044c4d717ae0004149833b19923d64090817508124824233923507b62dcc0a884391e9639840448edc86770a4c2e4840b12923b74231867302a2330c19d867726d9118e4a48edd02a24824772440b805a2f5c0f8833b0242102a0f8c0512036261c1e88acd0c4e455485b848509be055c4938fc503e1102e231803b28e23b92149c0011dd6135c14988531952390c1eac1210e2d0a4e149812119510a4e01685c909ae0f5497484b508160a4a25ac8bf00a22f5c80d898707a22e8c31385cb26c6455485b86911dda3f7c29f83e1096e0c82205c0b317ae172426b87171c862f6409c429396a22f5c0598139197e32140b7814705250f5626b8051005a22fc80d83d10c4e172c77686910cd624fa1e4c65507a90cee6619237197d08760e1802d17ae003c0008d5d1ad2293c10e8d63246e357c025c04b07d108765eb8b6f210e4d64313842d216a0ffc45f85cb115e087477694170d222c7c6b24293a39a48ea0e8c05507a654cc1e841c3801e173c06680c580023562045c4d700023684635817508124824233923502422dcc0a883db087234bc6bb8d8f0113028c19b400f801e02240628f5103a23cfc0458f492276334c7ab408b801e02240e88f3f018a3d440e180011ebe00b497c808b01663d5c03989dd1cbd08c645f80ba83a3022400780c5111a3d420e1c089108503160078089018a4dac79f40c5801e02240008f5f180e00b45eb80c5210e4d64313841924263d5c45f81c303a23d2436a88cf1cbd0746a3d82930f11070e0008f5f005a4d6420c92131eae22fc8438c0717ae54ca062c00f01124764663408981661f5c06780c50112003c446830719b90316044800f018a173c0008d011f52048401c9471236e551c7de40c58112003c000888d183630747c98e75013e11e4979857f017711e404f89cb2a090226067800f16fe32da007c001001e010406280bb005a0744044814325e227748e191b50e0a42740e18f551eba3d1c41b85b525f1070e00085d90b923bb47a584db25f2011c5fb8535108e26a2044c00f018a02ec0e88001038608c4044833b07921f248198e43090e02cc53a8b0087933d1c89d8cd31ea90cee01692f91c8611e4154c5b507fd02260278c0b1cc23d7423c80890f9108c61e38001076a08c4a2885cb1dda136c58542319d722d847ae41c38b9208c400780bb03a2000473081c31e9644ec6698f588387003c06280bb03a211e40008c0b005a013c02092f928f64bcc2ec85350ae23bb4154843d24461c540e142a9801e02ec0e880b310b108c600780bb000217243748eb883a307449b58f4f074e1f220e8c5c900022dda062c00f018a2a94654823108e60742118c05b28da4d020e8cb211dc903b672d8b21190903160078041017603149b58cc100b604849a086f505521fcc3b8814118222552062c0c50dd23aca062d4eb084248bc64b40bb954a003e05080bb01da0cec0e880cf001e03140168143075e029c79b86ff25f21db479d808b8b6a20da007c0ed011602ec19d81d1019e05bc0a180a11e72135c36a846d00163cdc08e806b2522011c0498f3d0406003c75785450461003e27c800e83a303b40458e4681db02ec045833b0792033c0169359210e013c44680ed0a1a012c0e88bff1e861fe489d88bf1e9907460168419009e1b549098f4517f23002025d359085a421c025947b00d6261c5e58fc5107e074404940eda6b2106406783e90816135c076440b9d6629547a140ed82861b5423680ed1d610fa694887888793033c5e0802d26b210648438627009e22342168e59060a42d426b921307fe396c232847d13d245041238e34867702ec2e78842846341bc11889e88177022c05d80011e1102ee05d8001019e3baa131cfaf0daa3e9205dc88d017608960008e61199208947a940bb800202ec1318e89065f33c4183c143055300e4a3942638002098c93c8cb884c7135c05086ff0e061c147e986491ff20424005911f09260474118c0d308320a72084c00126aa324205dc00101761c147fc87030c9208c42ee81088463015400084d7029e08c413195530925098e0008c911c822aa474a42318bb20f4420c849324523a6a112c12109ae002a0e1c1611db904260008ed519e22aa47d940b7a0a2029a04bc00123b233e2045c09f012e08c4131808b019e2fd40e1808b019e2fd4023812b01ae135c0a782791dba40cc40b932507d2119423387070dfe1c1479d87631faa42740848eed0d46458c261811902da06040d480b7044a047402c809284f3121c0509399024a151420c846510e1022e09580cf210e4d64446821b0a2e17c4216808b17fe3d0c414913b1e99022e28684ed0256035c04f84d7029e26dc76e93c502b2283c29586391806257c04581d084c7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc781816f0242016c268936f08e20f6c3878ec10c9212d207fc121164200f47f7915f080a3b3206ac0d51c6e39c49238e6c81ab2c847f78e3c80cf02cc02481890032032c4a4800f04e208bc1da80672a1a03540b789d728a21a5c26889d481ab03547398b211d1903563ff8e4680eb082c4eb40678196320c0b789f709a232ca025c8d519b5012600c8163009a02c406589490136028418b800f04e202cc09480d701760d1c08b848103b60474974953f00624e149a6834d21c22bbc21b81bd0c12189c52582270b92016416e916d0092055438e874b054e273c0ca8a128093473c4b282e71f55006600782710166034400c800f04e202cc024804b00ce053c03a85cb1c9e05bc470872314ce3cc203ad3590832090ca1c88710b9611b47294067a6b210b421a815924aa019c414847f2111012e00780190092012c6ab800f0b9634740b780d51ab5012e9ac842d086a09c4059815924aa019c5b4882880930064024804b00ea053c3e68e470daa3bfa03ac0190096012400785c902b2053c26b848704e201d423f81250fbe24ba03ac0d702b24a8404f804704e24dac13c83b514b601d47bf92371f1901d60a78243014e0c7c7c58ec30d2e082c4b2404b8032012c6a682871a39012e2e4801909ae121c0078271009611fc09287df076a095c2478a9480971494024c01909ae121c00780b300d64a4403a8049009603fc0ec86751e0d03fe0a7804709ae121c1388243014e1c147fc822d02de002c8378493023a034c20c8093053a2a3407f422da8724dac2e58e7883b34dac73a404b81660064243804928f6012c97c40d5828e523c3cd8a668097135c68e816f00960eb444d82a88097135c4fb404980ea261ca3d80d702b249549508523045a0b6c0c0882c8033003c13880b300320342015cceb2276338200cc049111a3c7400c800f009203549ac888d0056172412185cb26c607641d7804b09b63e7a0ecce8508223a2a025c24302de050c95483af0e0a3e7c84e909e805722346a840198092223478e929100924d64843862707d201ac842864728f6003c06a888d00aa09c40598d51048603c42e5844100320b242ff8bc522a631040c383b30d2205bc40c4019a8f603c422085cb26b2421c31383e900d6421403a8987085a2234025897d216a2f9c16d86a70612198c00c836510bd006601582b100320244959835d103e221c0a183a31d1503c69ac908707d251ec302902b009654f40ec885e81ab4d6421690870c4e223413880b302b249540338be51051019e04f815924aa012c9ac90870b92189c06b92a10c8e10b402a844300ce45541bc80871251019e0ac92550a1a27841fc878e8093003c13880b301a2012478e800f04e202cc0b380bb01e2019c78385c9016602ec0b3800f04e20354020823113ba470c7d142319d1e44ec73e40679a5a363489d94dd1b3e1c4c2e4848d07de1e543328dad0746136c99d86ce8093003c033804904623544121843f001e019c02482311aa239240b789b90dfe3f5491d8f0c887f39bc1d78f788463019c0078d511e024a4412187c91e350126033800f009211fc09285c904e21a846a894531e0101260ac80d7254202cc92a822d0092090c21f85c90461118e89d8f0c887f1f247c1913b1ef108c62318faa845b011c97c947b0c72150c21f844505b612048f74067801e09c40598167017603c403385c904620356239846f091a0fbc263842b0cfe111c35480d509824e1c83482cd0c3e20144e540d58cfe059c023827120e2224c0c382cd05aa035409189cb04ce03e41588809045a09ca118c5c909a2003c04482310567090c1d78fa10f923dea044c0891ce108c626d84d10b96368a033c00f04e203c405980bb02ce08c4239846f091a0fbc263842b0cfe111c35482b30982019c9c390690c3e1e92159c0bb02ce011c0c382b301aa048c4df82b101f1019e2158473008e130441d80671072272a159c67f02ce011c8388187059a035409189cb01f2219415888088463172405980bb031208c40b789f6846302cc05d800f031216bc4fb40f182ce011c97c947b00d64a4431c85430a7e08c42d58ad30c0a0ab4159822d2246024c078849e8b8b110ca3f93f48b5f05d404488c08b57123421e804f264108c60b382b115a6013c19d40bb88f22adc05d9089046115fe84d8673116a2bca22ad4dd0e1e1c443bf909d27aa11540d3434782ae035c1aa834701f220349de450d81ae027c02a8a0f05624f1428681b910aa079a2a9c727034d14ae0a5879b06f9148e023812327ce18ac9d744fd934227dc0ca8ae287df11cc1f744dd93a6279413b89ec896f23cc4f7819f12a512d6104927a890b0c7c9924463a2763e62223c473088e425215bccb3227632ba0e1c39b27a503b60a191b4811334a474793691d19019643483b114d9003e00080890386003c03280cb19920594076888d1e8103b60008b21007a1bdc7ac86f524a2442a032c089001e070c0328bd711610196007808901661b6c03281c308c603b476e888d197a3cec5e18e5481db4c8c4468cbd1e762edc75740658386003c2318089016612140b286db031203b40b784b5031e01940908b21007a0ada25ac4b512923b740a2894e896b0f1c1da945113f112166638b211ead118e065800f801e070c6a4430b813e056c84791ed17da5414614817d0616) (ReplayFast.packedGroup 6 0x11cc1ab8447232641a2033c473091a1a1c1ab92f90b5614d42f0404b8056059c00c800f04e200040598189004e012c1d1806701a2223406a80f1011204a674b8f9313ba3ef2078c11d034a12da06ace9b1f7e27747cb408984862234000802702ce4b042ec80b50286235c4a9902b09a251ec04440b59cee1f2474a406782ce368426884fc809706244a6888d00ce012c0d089ee80cf36ac0a18e968097012c12181431d2239dc26892c5209e06b2025cda109a227ba015c167001e09c405991ed211e5114015834b112612344b8402ba7be511404f8019001e09c4059802b17da0c2c2c084e525f20342015c019001e09c4059816708f247bca22908f00022c040bb938512e21f7c12b8119218e012c0158a6f08ae29ca025c90900570e8c799402782de05d47484019801e09c400c8067001e00640158271004e172c0258889015e026c45f869510d2048405a84db115502d603c8efd15ce249497490f7159e0ca419590ff25f900ae00c800f04e2019c02580cb004e006400785cb015e00ac4348ae2815f026c0b28c2880cf172c1d8405b84e21eac857402b89b6135c67940278166003c00c80270056016c03380b501aa223409080af1f463eb4118840529a902be05981891dea0e6c090807904e209040788e4b02de02bc47490c513b503c605981891dea0e6c1388e4b028a238c862816f1299035603c804d1dea09c40ab80b1046e03542e480f0824f427498940f187360484a8680830df61d0c13f40d5809a055c058811709060fe48a7842d01362b7c3c79141203502d60078019004e00ac033888d00b63bd404d812100f202cc9a7901b016a0f2406a8189179a03c40578a1901ea03fc1928241177903fe090890a81e3013405881dd0679035602681571596086a033c02700b603c4033800f0b920352033c0791f1a53ac03340f1801e006402d8ef50056009c05986db01e203fa092c145129a431446b40ff9e0603fc0b78e4a81ff048437b803d0dea1be48af8771213a10141e582af1cf503c60158165001e016c0138079031e3c9406acf030ffe3c8a02dc02b009a009c09080790032003c268817516424dbc904870f0e220504324877f213a2b2c9af81ad0736445c02d888d01aa17247b540d5a69e14e4024821b2071016e7b0818f1ec900ae013807901aa003a013c027019632cc02d80f1004e02d40658019001e22340159237199a2b2467240b5a69e406c29c80b5009103c601380cb009a0064093800e804f016c01340d584e2293a044c2b30111009e00782710032096c3e9802680b70064007805b1df2049406a80cb19ee2d6426881750fce44ec647821b19c90356092805b0032003c13880b301a22234078812901fe03547d141299f3644ec7d640f18f5603c207fd237168a12146c640d5a46e3c92032c1751e6a1c84971405b8032049402d80cb001e03544468cb080b7049400c800f04e202cc068908709da22343d580f100b6135c03280ff029e2582092c0530032003c13880b30096032c092412784e202cc092c033190632cc655811382de2c12019c6af02ae00cc24540ff959248dc77840d599662b246554075a64a0c7c77a40659aa62b246a540278032009c007405b88c63c62025c019001e09c43d58259004f09c42e58064803302cc00c804d02c625240658acb004e012c45885c900ea048402d8f1d17d6135c38b8e4f022604e202dc00f00322524026816301962b2c013804b013622fc2e480752a1a048402d88b1016208dc06a84d701fe49ec37a86f321363f5409281270b9604a472694dd1e2104a626b812100b6020438b8e52824f02cc06b882d027205b491d8be0824b4d3c80d8ba3083210d44c385cb09da124c414915d1ca503fe26b812115962f2438b8e3301ae20b40af882681ab3c6c75180810b963c8203ac019019632dc00c81630196003c4a4804d1596012c2e488b1016208dc6588c95196a13e4105915d0b9632ea025c0270032058c02680cb15962524007804902c6013405889490166012c02d812100ea0354104927b0de63f543bd936f1e1e483491d8fd9255a392c0b6825d0a5a045c9a683f90b86172c41a40d59d4a48dc7504075911a01d478c92471e1901d602681630162252403a888d1da23b2c71d84d102ea52c203ac0b32a0e045c7688ecb08ca13443cc404b81960ada024c09b111a2df40f840278032003c024804b004e01d4a758f0680eb003c00c804900960354013c4d7004e0484a7580750e2e391a03ac05b02c6013405882370196252405980d712d220b4413834706a60d340be857101f2049c74f82ff041249ec37a86a522a23c2c35186e4804f032c4a48027195a135c2108c83192a1e7c249402782c6013405880cb129225a4413834d0ae2438420c8c95004e32b2025c0ff00920064007804b29d625242e4950d1e063a7c0ba84091639012e02484870032032c007804b195a0a1c641404b82c6013405880cb129209c405980d7022e076c24092e92a7e00c49c2934d069a438421b86270b9201d4a28804a80eb32cc65a8c9502ea01d2024c01902c601340658acb009222c478e8019009a058c0658acb009222c44a4800f19623c047f78ea28093012407fc0ff1e0e2c8479240ff803203560658cb680cf33bc7c38b211f59012600c816301962524007804900ce063c15b80d502de)) (q (ReplayFast.packedGroup 6 0x36646978d7709ae14aa05ac02b00160064007800101f6011c44680c516be04a41cd814d016a3a5c7c9816f25e22ca438387051f521d0c84e806b06fa057644a81a6816b05341cd8001014e1c1c3a1815d016a066c22d8b290f623e040358894816b05340538705213a1c1c3ca839b00020df40d580b502da176484a8e9b0d361b2a0aec0a70e0a427400081a71a6e05bc05a85d91d3504a65af80011cd63be47b4816f02864aa43e487051eee42742ec8869100e3bf207dc02b001600640078001004e223407d8b5f02520e6c0a680a70e0a427485881a709a2116c3d88f8e825339ac77a89dd1ed103ee0008d2f1aee044c6d0402b801600640078001005601d40948b5f141605747db8ef909ae4c94382909d01f642c20aec00102522d7c23f80a70e0e1c143e28763213a05741cd816902da06040be81ab1652135c7ce9089187a08a4385416980024d5c18090f30681057604f80011ee64dac7b4908717da13b41c641299b5636646bb84d70ce609040a88129045a125a094c15107361e843d187630e560d044ec92e280eb002c357402b801600640078001005604a45af8a0b00ea05747db84851f790576000804b014e1c1484e8ff9216205d47d7948d083210849ac8f8e80eb000403a8f72825336ac0b48d98805700ac00580190166011c06b815b211e2b1407c897110b24662015c00b0032003c00080b3023a00ac24384d7038a04a46d58ef91ee22d7c0ae93248253035c26b8487023a09c40e18b5f14164c9405b870502da427441681af04d603ac1cd93591ed2108404881288387135c6bb8151038608b620c842126b2360a0e2c00b0032003c00081c502d236aa0e2c4d7090e002c00c800f00022d7c99284850e0a3bd484e839b141606ba0b4cd7715923682015c11d0016006400780010166048c0158d9902d23dcc505839b014e1c1484e81af034e012c07dc16d0cb900ae23c815b23da05dc8f787da80170064000802b01f6002c0b180cb038a08c426b822d028e23940908cb88463000478f41c5803202cc005804d02c602c411b80cb01f600ac00092e926723c7c26b81c51ca1002e07d802b0032003c13880010166002c0688f1f030e08b40b7823084c7098c3718f8e8463011c11882431e5d08c623684d720de21c4069841906c229f2116c0011ca107de20c9358830f000400c8d58827336640b48e89075e3e72005c019005603ec000800f04e202cc068813903ee047400081f1030e08b4075935900161c8ca1881a902de3a5c6978e9b0486176405a400b80021c0484d823100164a6c73b42319a5e48f46c1422d8122047413880010166254c0b78e971a5e090c9928705213a06bc1c9826b03b1061e0f88d9902d23a240b780b68273003c13880b301a2048c00c802b01f600041378187070604e40fbc4d71e3d04e60b68091023a00040f881a903b21c8c075870126b204e40fb84211b06002c73b41f79f6e36644dc8f8883e307c40a3814f1a5d07c6a248d9883b73c5459d8f351e4d07464f7827713a903ee0158019001e09c400080b3013e035c9ef815924aa03ec4a4804d019602c4135834703e203e41568363069a47ac4b493bd03b6012c94383ad03ee0ea40e8833705e608b459e83210dca2cec91b8fbe845b0f0450641f181f601340ac80b127be027c015801903e225a45f6834d0b02438457784e1203507c6007827101f62524065953f00624ba405980190056000402593851d5632e4793820902ea27520ecc99d130a09dc4b140fb801e09c405980d103b24f14059815924aa035c04f802b0032003c1388001008e4a8407d80f9083209ac12b87df03e211fc4b4882d23de0d140be8231148a08b40a78b471206067c524422d987e08b418c82da8463236c4b981a512f107c600c800f04e202cc1358001009629340008b471676121479341d9801e09c405980d103b200649ac9087008e02cc0ac925527be035c04f8001010e0de45f787f883b34f7c04f802b0032003c0ec8aef03e216045f6422d9f6e36649178f8883e31064000902b28f6057c0f881dd2426089e8fb8fa483e33ebc0b48f8907ee3e720ecc09f003207644b48087153e4c0c5f641d9a73205640158019000202cc0258ae108ca12047e2947b02be07640ee814f24d61084a5191f713d216147d441dd80023e3c91b8f8083b300047d78fb71f123e747fb8ed482d33edc1218d9882732bac094caaf04ee28c204bc0971f5d012e26884d71f5d00ae00c800f04e20004059802b01364c8c0b480cb009a49fc565826b0252012c239846f091a0ffc263940d08561a1c1ae932103ba13841d184db15e22a8c1a48f2f0a023aaa025c0b3005604a400c800f04e209ac93f80cb00020624013813903ba136c0ec861f06aa3f2496984310096279a0eec0011e6507661d184db13dd04e613880b304d600043438a590096279c2688f26825349fc0b488c523da1b6ca228433061a1232025c271000202cc1a4804599722c84793402b8032003c13880010166059c01581390312009c02581290c3e0344022947b02be253c0a18e91227639fa0afc00108163682022c047088a2b4c02293f4825302cc0078271003200ac09c8001004e06240b3868714b217640af8129048602d40a1894e82bf36840aac4d113ed04e60b3847308de1234263842b0d0e022403380d08113) (ReplayFast.packedGroup 6 0x9c459845f1015009e01384591029012ea07831307fd01162f78b56805719ac2c3402982ca013445880cb1595009e08e841908b612f200cc09f08f20ffa005c0bb0d5d0006000800b0056006401380450052018c8d7951d019a012c253806500d6135c1ea8001197101ae06691af000230f461f8f531ee60ccc0a2811680cb3a246488e951cd61b5c730404b80020334a8e91af0fd6012c045812502ba048438b8e91246e39fa031c029008a002c00c802b000207c4031806502de01ac112807d11c20c1c3918a670baa341203ec001065d01ae2eb800a80cb000474491d91921018e0008d2f18d601ac6cc4045819600a4013800b003200ac00081f112de4d6420c80cf008a1754728816f00c6019414688e108da1c8c4388a6704763b6a032c5d512de3b547a98fbb04760e8c59d92aa80c7469c2ea941700022e145c18da71ad236bc54d863d06062d1c43b4045a6b210641e380010dc604a409c913b04c63a42014c88d004f0064015800b000202cc014802700c601148d780cd197201947c48f691e82135c1cd834926610196a75800100ca3d4a035c12109ae1c5a032c16f000233c47b981210dee05141cd8552808b00ac00c8029004e018c00080650032009c015800103e200a407d94750225009e01480270056002c0598473008a01340b28acb098e313a022c02b004e0064014800b29ca00040228e7700cb360c1838cde808b0004239804502de0314a1e83072652050c3918cd5257e3412022c0011a5e51b408440298196002c2e9800b0056006400080cf008a07c40148e771b063d047c4816f11c21c8c53380b4805300040f8802900824a6c382909d0f9a2ddc3d88e8902de470c7ce82af1ee64bfc8d987b109da10844a88fb31ea6468476a40458002006401380cf1e120064059800b005611cc2638001008a13046ac806529ca011c03592f90baa10541d888a9110d011600c80011ab20114032ccd31e29011600594e5016600ac2a4801908e6131c023800100d651ec97c85d520124bd420a87511e6500a60008d2f050e3662013c00b0056006401480cd235e032c01380010089009e00080271cee3d047c78b051ed100a6005802b0032000401380b30312175401484db13ed00a606a8dae8043008401481de80c700047448e7729d63242028c7a511ae03c44a6402b80160064031802b00a201f4a838157235a093406585f92a3a00040af808b024a0f040ae812100020194041803b0df2049c75f415d8002339c91b8cf8824b00047b9839b0249022e0008f531eb248dc7a5402b8056018a032c00128e23c9a031c00b0032018c032808b02ba027c5f6857b0af205d423f80d72a3a05a40be80550166027c56f85790af600048ec8b5d0ff2164485d417d803205741184175a69e261c02787f882d315ec10f8001170a2e0c6358da70d0253d43fc8d8f087245dc202929d1a8a20743c240978bae0342045c00100320194031800b02ba022c0af80972276102467384911f39025e000809682bf0154a8e934f130e0cdc1e9842d0c0a1fba045c0011706022c6cc415d9346018a032c00b00c6027c03290870b222fb2032c06500c6006400093590dc61064094813922763c9a09ccfa524263e72094c0011b32368491b8d8e80cb002c031917d2405018e00c800100ca018c0948f891b06476466f4129800203ec08994eb1e3d044e9b58cf081f700046cc94eb18d501d623c809f07fe26c425d406580c6027c005800100ca2fb403a94d0816b17547cb407580ea4dac00c823080eb0064062406580c60064000807500ca02d47c48f8f090a033c11f8f40816b0534000804b019e010494d86ff0e0a427405a842114ba3d6411383d903b616ca05acf5315323eba032c001009636640af8da1019e01946b4407580c600640058001016a03ec7c48f69183e01d40ee40fb803200044d6800b0032010400080b301f6056492a80751e3e10848fb8a5d1f4901d6023809f07b251ec97c8a4300e903ee0208f731dea108452e40b5808e027c0008b851706057c6bb947b25f201d6513851e80c7002c9cf86ae8057018c00540198b8e002a007c27101a1002e000800f0032002c0158075016a044c07d82311e5e054426b8001048214ac64894eb262604a473b411787360004744875708aa3e72089c0011ee639ac26b80cb07aa335205ac02b0016055c2f1802b009a055c05880fb001e044c1cd807500320004059804b024a045c23281391a0202d47de413980022b2444c8cf911721e8a094c57f0e4504960008cf1016a3eba089c00b0032049203ac02b001600640078271000203ec03a8113024a0e6c0b2927f2a96442c11b841919722aec059826b1cee0d24258412580023bea089c07501f600ac0058019001e09c400080b30312009c094839b02ca044c09080b5024a3a42089c0011922044c67c41298002006407d800b19aa3bd4590888d1ed103ee065802b830e003c00c800b00562d7c0008ac7197102d609084d102ea4dbc8e581ac8057002c00c800f000200ac05a80fb16be04a409c8fb71d2e135c0b788e10e460df209cc00f00020064005802b016a03ec5af81290736011c31680a70e0e1c143a1909d02d2135c744813902de01ac0ae416980020df47448673136e528c27690871ced04a67b98e6b09ae11b433a887103ee3da207dc0011b56))) (q (q (ReplayFast.packedGroup 6 0xd14a90853f0196548415991af230a000411783c70416135c5014109881254848c2832f067a084ca9080cb045e0f54100833d015a46bc2d3812d02120d8425e8332821308e450040ad81960cf40848255046e02b42e982db08160cbc104839b09f604aa056c109015a046ca9084088237169c04d82db09820804204832f007650bc195901b066e0f442848599023645ca084c25307a900ce0198543047a14e401d8209021247f43e086490e664932084c4ed0a02406c20440338482032c0198485021202bc066834128261152120c0cb0066121408480af04820334a6f83411dba0c7e0a884d70ff509062a48033821202bc2a9850b048200cc1ed8117079109062858553015e032c2b983e9078e09048218853063d142e06582db0aa615fc057850b0b0a118ea0884628b0b045c057457f821210222bcc66b09b20e8c82641098212154e4a483d4821304242a14549819a0fba2a1c0cd0679121606684848213032c16d80af07aa14ec20582130211044e11e81128a8325fc7ff40af81960b6c0ee80850a82033406580af07de04842ec829d09b60e8c49592e91fbe2b8a057d3230b06169c04d85d9076222a405789bd05ba2ba434e83248a8315040ee888d08110c3626884db0619150606693ef067914fe04281de8227044c829453b8a2e0cba084c241021114e606582da8a5700f426b80108927124c3cd8a928a4b188c3dd4523888611242f782c50c8d0f8e9b1933723c90046929842102421de43c886fd08724d0402c83e2801b004400694188a3f2a4c0a3817116f1146e121833c8a33540c9d54293852651620e2c251038a197c411851b1099143604e883685df136c528400180020bba285c00110cd109e000842689fb00046e844cf80022c9a263c001176113060008b92897b00045cc44bb8002370225ac00118f912c60008e1a82f300040bc44918002382a247c0011bed122e0008df0890b0004639448380022e7a240c001173911c60008e1488c700046db445b800236e222bc0011b6511560008db4889f00046dd4441800236c221fc0011b7910de0008df4886b00045d74415800237fa205c0011bb510260008ddc880b00045c643f780022e421f9c00117490fbe0008dc487d3000463a43db800237221eac0011b850f260008dc6878f000463743c1800236fa1d7c0011c310ea60008e1c871b0004684437d8002388a1bcc0011bf10dd60008e3086e300046f44361800237f21aac0011c010d360008dfa869300047074347800238321a2c00118ed0d060008dec867b00046ec432f80023792195c0011bbd0ca60008df2864b00046f143218002387a18fc00118f10c660008e0686270004710430d80023892185c0011bdd0c260008e12860f000470b42e7800238b216ec0011bd50b6e0008c70856f000471442b3800231ea157c0011c550ab60008e08855300046ea42a78002374a14ec0011bad0a360008dca850f00046e64279800238ba137c0011bcd098e0008e04849b00046e7424980022eb211ac001177108c60008ba6845b00045cd422980022e82113c001175108960008baa843f00045da420180022e3a0fbc20b04fd05f6158817d03cd07960f2890f1522117454341e583ca243422b8a8a83cb11442278914822b04545a9909882fb06dc4484139a4f21c1484e8138825709fc089874081f3008c00b80f882372cbc452811b0a2e481a039c24302f9019e0ef80c700022e5409585a700e600b40f281f71bea08040338dec8403309c8439359085206ac89a40678002032c68581f71bea174c6fb802d08e63bb41ff857100821c5476e8001172a11bc0b3842b091a019c04441f780023bb4239802d172a153c2f0867b23ca4d8c20841e58002032c68585d50bb237dc6fa81e503d31a1c3f441e5800220946e28edd206605340eb920109da443c6f640738002079477681f700e617646fa40738002511476e80cb1a16053403980010a9e37cc2d38def087614bc4d28ded0baa07a20fbc0011be636d40c481f189a230320f4cdf7206648020f2c0011be61a7435a85a7099e0794a3d876500e600046f981891b6a05c44fe41e5800237cc34e86b50b4e37bc0f2908f1b6a00046f9843b02e227d43b289fa83cb00046f98def08761a7435a85a725a247fc58441df83ba031c65841dd800237820d7c1af07fd076e3638b128397264c0dc850b046a15040f481e4838b18042f6850b1369070e28c9228835f1b240c384be835717f423e81870f1a12fa0c3c47d0cb20ffa0c0c6010b0214a2019d4df019a214c019417d814e3f3c95a4175a4f2413c53340fb80aa03ec547416f82ce0dc434789b282d315cc1248fe682bf0004713415382a618520aed4f1207e22620abd48d207e53c209ec095076e0fcc929413989ae432a094c23f1ecd049e13e8375225d00c6a9f8030824b048496d4117a62642e49294113841200ec324873303950426a78839b279103ee21683d081e3090413f4077809a026c0ab80d708fe214c5f68889019602c409e857d069a03e4a9f81bd00ed00ce02680cb006503562e38f06805743e41f8802a818b33fc662943919d902ee33584d929b502d651f85da81670e6c33989c88117359c7ff8d6480fb1a541d888a91dfa19ac57b406b8a760802032c5c928a1004e02a934f066e4bfc009406399924da467e4027897a) (ReplayFast.packedGroup 6 0x10040a9830b1dba027c28b83ef048e4d3c05184190292115204fc437133e20941f74005827a013c04a857308ce100404f800503ee0a341239553156907de23380390992054c203857303ee0f24051851f088107de2b982472516004e38387c50b1213b48c54005812a15cc2338401000a129c4f191fb0ffa004a002c095051a0c2412384f9041e080400294190f79027e23384a70ae6025428b899f0802027c2ef8306813f145c35a86ab0996119c2b980950802027c184413d8812101c2338573027904be2038467027a1022078c13d06810316238826e814f034404dc371000200cc1374063822e3be2006c213222e4304078400383ee15240a780c5014e1c147fc806304a6000c6598f751955000e2a481f70566000c0a780c505264e6416d853f0136095c0ac84cd12f1000e0fb8063191a152451a80c50566026c6598ca9196e320c0019439099a05c49548ab511c241bc05b86ff0f4e3f4c006812f0d3e11442594003813632dc0318cb303ee32342a480c50ce6133400141f799620a4c0fb934f195907de12982b319520a4c0fb92c1197615240318cb3018a28e49628c830e0e00649cc87c50ae24f0c64a41f78526195c2a480c50c62320c0538705213a07dc0318cb315fa32aa09bd31d026d0b6e0318cb285270b6c218854908320a4a16dc549018a10642cc4293818a018c6598ab519610316159809b145e32da059c5eb2855018e29f8c5d0566094c51780630bb20acc29f80d100c6172412982b3197602cc6648573018a077c0a7866b05263f8420c803707a2114a062c06304a60acc06280a52516114c28b8c96818b094c2b982b30e0e1f142c5945d0cca1fa476e40b380c61724027809d04a650e40ef84730a1a06bc0e5857101661c1c38287c50e8642742c5866523ca1234834814100e20bba059c25301364aa40538c83028202cc614406380c6172c1eb93250e0a3fe416d834f04a603143e48cad09ae0acc455805525620e7a1ebc34f19610e7e641927107a1031612982b301890d3e159853f01a2018c11f80630a1a15f404e85cb08e6026c0278737097e111c207816707a9018e0fb8cb904a632d40318631190648040eb8cad09da41dc85d81df08321e1a031c063056614fc95880d08167094c4dc9325195a0d3c0ef406384a6026c1eb81df27964c9438387c500c601cc8fe94f1100613b427b839f221e32b2031c1df264a1c1c3b187c52796094c159809b0a7e33f40318cd5195a02cc42d839b0ce60d0c2c78ca504060a8c276805722390f5e12983d723ca442c332814100e6029c25a87070a1a1f149f543d78832419c2188cac84a7026c65b423f813a45a4a6692ef252e16d43f684b907fd072e16282d105aa0d6c441409f8c7a2c3a04dc2db019216bc2f1853f18ba175465d809b1966027c0ef8467195208fc655814f09a60e8c2d792a714721c14641909d260e4f1204fc09b1966175465d8ca90a7e31745a68b4b013e15fc656409f8baa2d345a5853f18ba174c16d809d0b8e16bc1eb8057119a16540e5884c8137027c04d8c94847f19bc11f8494813714fc62e82db0b4a2d2c5a685f10a1a0324516809b0d0627c4129842f1959026e2d282db0192174c65a8cab19520e6c516814d19760ec404d863d0b8517c62ed85e3a30a32b22d2d4e50bb632b45a685a48bb74dac0ef45cd82fe07b41c58b748b87185c53945af992a027e2e9809e83ef0acc654409f8baa14fc62e82db013e0324654409f83ee32c40a7823b013e1d7a04dcca90b5e026a0fbc5d5056632a40fb804f0a9216542e1859119562d3432f45c3847600fc00c86310152027e38387430b5e027a2cacca90b2a16bc04d80190c610ace06482da83ef0b6c0648549007e09140a68ca901521c1c3a1839b013f07dc65a409b8b8e173465d809b19f2134c2e1409b8b8e173465d853f013e319434e84d30136176a04fc5d30b8e173465d809f056633d404e869d09a6176e4de8af9264e270204fc5cd1952171c2cf8cbb046e176c0ef84d9264a1c1c38287430f2a42749dd8cb30d3a4f3c3668c830aae027c4de8b188bb717346548595197608dc0538705213a006464193cf196517362ca853f01a214340ef8cbb09b2170e4d0932715c516ce1d8816b133916be1d18cba8b5714342cd848c8b33419c656449589b2000e0a780030929161e32a8ff48b0b1f8c97792f3075a104c4c087ec8aff28e403a8c828a93317429fc0c305b50fd61fa88808a17084c284d40924a5130604e8bed0b7e526225ecd2309ae2f52242c20f04263ac223ec7790e1249e2238c001012d118e986927888a7010455543e988e606bc0d5818107d1103e23990892216103c91144158486517c82e43e9a132111c16886ac87ab17945ad43c78c321a421c4d29b2a6e1c0a1a2c3ff0a5211f489a4333813a19ec24e431584861c0435280a9256a0504939430f8002034212ac911121e114c48a416182c20c3a129c473286d09069928ffb26d908e600080330625082e7d582131e990806238830915aa0a32096d333062a0e24060412b82e2398a000c5c7000102b6066834080030dc406680ad0a72000419e927f025a02b402680b1028246bc93f8ab1000204ac29c412d822e0772095c4630829046e4928ae3033627b204dc09b013a0e32084c3a309b228742e9950c80030cf405680cb0212)) (q (ReplayFast.packedGroup 6 0x173c071d36b081202bc8c5826f09da4c9438387c504964d6420c887107e2162206cc18908aa0ca41118eec80a301443d284b70342068c47740b982be15e415740af8a3609ba053c00100661242051c429159a015c1e8406b848609ba033c07900ce0de2034c49f0d1a1292010c093012e008403c85da8043033c04980970082011c03481fb153e008403581f9014610dc016845503fe050c06991b313e613b427d832907de442c07181e681470b3c0fd806b004201a454f8093012e033c9ac82c3014610fc0a192f123661ec438284ed213a029c27e85d5031a0abc1d984db074634dc22e8af4814f024c04b806903f62a7c035843f25e21c1484e87070ec6050c023802103f20b3c16b817d03ce073c1aa82a3046e0e6c57e834322020c82051c2cf03f607e40108069153e011c049809705ae4da48d080a3054e0f040a192f123661c1c38284ed0ec642740be81e716be3be4151839b15fa0d0c88083128147024c04b91a103f601ac0108069153e033c16185d5031a104414e84bb028605bc8d988a909da0b0c16780cf0766063402381f903f601a40f381cf046e4b143818773078a028c0ff885110e9028e44785571095027e19083090f5210fa04bc0cb0719024e01093590811023630c8646804307e403480cb071a07ec54f8047012603ac41e80210286115a035c069019e01ac03c80cb071a02340ef82d50a7a41a429b81fb059e0b0c16582d70bb215841d986d9125222a4075883d08560fec4d3408d83f207ec034814f008e024c0758021107901ae9ac840900d6032c1c6853d012d01ae0fc80cf00d2032c29e853703f607f403582cb05ae01e40ef809f011a174c2ec85611002028c1fd802d04e62cb412c83650939028e06e8a172216171425280d90db24c84454409f83f20b3c16182cb05ae011c95b409789ae07ec03491f70cea2a7c227407b87c640749b18523266e4a6497a8aed00f61b1c3608b4280f72bb459b86bb1671005600a854f000a0dc403d838d000202bc04284b080f7001403d81dc80bb00e402e407b802a028403d80968137104416e40978a9e025c06885df07c6104413c407b911a00541b884730006026c03d817b0811026e01c8213062a1bd4868407b8142153c28d84ce80bb4e948b381ea802b005400283710006017403d848b075e0c3c2ec851709620ea41438033074608f4104838d148e422a03dc88d002901762ee832e802b029c066838d28c61022009c573082900260ee800586e2026c1c680c5000a002400a89ab00250026001809b071a00e400292770e061e2c31980c500ba027c241400586e2000c004801501360e3401c92770e0a3fe43818649029e029c062800500ba14c42a7858300f60f6c116834d02721df48688d2706e6080c10a80a3143e554422d407b86e2000c004801501360e3401c92770dfe1dec9d287030f16029c06285310a9e001403d83370872027e00184d70242554c230407b800600e493b87051ff21c0c324814f051a0fcc114836102721df48688d27146e0dcc10a80a32aa2113a02ec47d1ffd0056002807b06e20314001809b071a00e400a9277029e1c1c38287c51ff21e0c914851b083213b40bd800721760f6a00ac371018a19ac2b98003013602e41c6400986e2031404d838d1356026c1c680c506e22094062800301360e3401c837124ee1c1c3e28015001205a42798015007249dc3828ff90e0619240a784d702724344693877d02a652341b98205041a0174235841a802b087c2ec82268013000c04d838d000a03141b8877d071a15cc123803924ee1c1c3e280150e6a002415d82b9040a06c41d283e5039100261c6814f00120dcc09c407b80f63bb42ee82ae80f7177c2ec8436802b19c427f858c801300e493b8705213a1c0c32487070e6a053c123809f001201ec10683a50ed61da439784d70352041c00a866908d6297a00ac09524ee1bfc1de814f048e005421189ea802b091c04a83ed08d200540d981c10f5a19c4a6d40098012028c10682df0391028e3b383a4813f0ba408f8936800b0dc4062857301360e3400180391262090c82a905d0e0e1c0c33587c50e861cd43248589024e001445d931f104a082413d82610026501c01c82df013e1bb2009c2350bb20922002c0c506e2026c1c682430ae6000c49887070f8a162401c905d0cd60fdc00284f109de001c14e85d91d4d001e29d8408800b026c1c680030efa026c1c680c5000624c437f83710ae603c42348005048641543838fd3080a1d0c09387030c9200e482e814f072e0e84009827701461b9c04f872f0e3e04bc003813d0eba22f40988178827b053c09c412f88d20eec01c809500f600540d2840d13d5004e12189310e0e1d0c2b987c50b121f3c01c905d0ce2229c00987b30a06107c3d840138f6a1fc4009412784be081c13d40f186e2026c002838d00060314121857312621c1c37f84050f8a1624382909d0e0619243e787430072417433486710de2179c3ac87ad0f661fdc3dc801304c2097c0da8039012a053c051910504fe140c10883b70e5a047c02e861d034d028e13b83a10e5a027e08f931a802715cc093827d04f6100c2d64005818a0dc404d838d0ae6000c09780c506e2001404d838d048615cc0018013126100161b8840708ce129c062857301360e340018039012a00145eb80f10992) (ReplayFast.packedGroup 6 0x23fa024c00100e21304a664047960e21bc6ab403f8242000a016c001018600b42e68033a5620002016c005000211fc055817f212a20dca4b90ab108215f47b68161081d00a69ca8000804f03240004021800a11cc8448687264210f40d740158d26409c8f24013800a17f40c0400b818e0002004c0c30001001604e8001800a174c004800500020e34005936b03b9002e00a8473211200142eb85c704d61754a7283b107c6004c2438067001647942d0867b04e60244013400b802a00142ea85c70012002c1ec8001071a106421580891566123200ac013002a00a40168929010e0244010402d808e00142ea82f3201e4d8c9a18a108053002c1ec844912ee4d442e892328043008425080eb09390086004800b07b200142ea85c70bae0b74000838d0026048c0bb809f0c7a0dc42978047009e0fec23a8477137a03645988821049a08c48e380df061a139c59a4015800a175400583d9266e005431d897728fe4d4400280270cf5005600285d50bae1a3c1d8933711521b62009c47100090026004888d000a17542eb85c70012002c1ec8001071a0ab41a38341069214bc1fe807b0c7a000c0108b1a8013004c00580050b8e175400a834704c600241a4852f09aa00142e38b0d0043002c1ec80930a95005600285d5282e01542e3800b07b246141e992e70b3e00142ea85d70b8e00041c6801506f20dd4154863d04762a0200ac00b000a17542eb8001071a14bc53f8b1b0c7a3bb411d829c80270014000838d0b0610d411282ad075e175c2ea80c5086e0abc843935912de13542c880fb08323a9c01f823b029210fc41393df06422a241aa400b801600142e9832e801700142e3800b06e1003e5ed916a8013169c004400b800a000419585d721d2000c97c85a70a9e00842a385ed0a9e00142ea86410135001e121839c800b00b44468007005a002c2048005071a03340b280cb086e123c0018033007a0dc4014818f0652453418540058016001c002800f084e033c2e48066801f028420487d701a1002e2048007005a004c007800b002a172c2e48321055e28e421f400f8026003c00380490059013606e883d093d012600a806b008202541db80490bb2057c19082b7137215cc20386ff20ba52a43aa8665087e11948764049808e09c42f0804928f64be429a88472a5a40ac7e2847524b60f52024c271012a4b1437f832b20ce012420c846508f225dc32d8189009a10ec58184ad13e90136189924b06f9012696287030ee6011c050943720ce0f1420c84ed093e059c2f2844300924d0c8c38191142101260238a791252096c04880e92239004e0078007005a0054035804108e6012400985d9009a50dc8338357083211bc1ea844723264262026c04f0bb211cc8448047014209c4a3d92f9087a14d4423855d2a5a013403b91e501d6123203bc0a104e21994990825b076201dc1ff94290ae24174110407784e20c0c139404d88e6422419d911d056a1744074903710c1004e003802d009211cc00a804102be004c15b40498b920cba007c007005a0054050800e802b0e340658049002a0dc436d8033047206240f883c080930e3401480cb02ca01240c7832e8093000c01e8003064a4534195402d800a0772003c005000e1024016838d0fae122c24780ed08aa002c28d83eb06f100b60038409005a153c00280cd0916123c19486db0196115400181211ffe1dd43bc909d0dfa433c04181450406083c76e824f07dd00b62a78005005a01341c680cd0092122a026c7d7091e3b74819814d0aa90126042802906e100b6002802d071a0334065848b00520052016c0050fae0104245802d091e11cc0b383ff09ee123405785712839001e003838d00924da42044007800e14e2024c0070006011c24880cb000a12c41c691a100820a9c03580a520ce1c1c38184190e861dcc1e284ed0092080c58a838d014a1c1484e87070ec6001425882711df244740a6839b05460cfc1a183010cca47b48f283c115fa0c4a024c419000a12c49dd82792582216c77c400784e2001403c81210426434c37a8701000e1244024838d015e4b12024c4c7000a12c4138854f010a0b9c00588b107820c4c0c484d102e223cc1fa89d4800f434c37a87710e0224c47ff838d04c612040538371001622c418c88c103120552002c0050812013400380490006038c1c68fff0ef21bf406690d30679013600380050092000c071838d019a123c28584908093038c04b400581c60e34065800501c6150c1c640058006048426b8007000a09bc2a780e3071a0334109892b21a24ba4a9f90250dea1bec15087430092121c2e5807c8093001c26b854f01c60e3402680cd1292058c13380b1046e09fc13d839303b206540e893852672209c2be901b22aa4d3a003c00704dd010e1048508800f012400380e3071a00cc06684d700ee02b421b83790842010c06583cf00061de409086fd0f2210e4963915b061501de024800701c60e3406580031fde1022024c0e3071a01242e480cb0009012600380e3071a00cc15b80e3071a012421f814708da033421b80cb000604842e580b8809310d411281bf01c60e34065800300ee406c024934f0c4e2b344144077861201dc9238320800f038c1c6832f0066001c28b85c90551001e06580030aa6001c1ed831f0791001e003831f0815038e07180cf000a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac28e800b000600e4050803b09da01dc753823b0242038c93b81290ebe3dbc062861300663eaa03bd18b00d614740058003007201dc871942f0dea1c0493b80d11daa2f3c5e882690eb63b42068c00b000600e403b90e30dea1c0493b942f00aa01ac3af81411596491c8c58be51e3209a478f40779e1a002c231800280d701ac00580030072434437a870124ee3c72035c00b00064c34498403b81a2462c28785170016000c27680df007600e40a792770e0a4274090902d116e01ac2ec8ed880d7002c001918b09da00ec06880df024222dc01c92770e0a42740a7902d0a2e001c03582050bb23b6a035c00b0006462c276803b01a2037c09088b7007249dc382909d029e40b456b85170bb23b3a013c02700ed0136013806a808f009c0234005800a0132186c02709090c2e0028660800316ac0004031804e00c211fc23f00010c260008005004e1612183c0270b65072e00281ca860b009c88e412d825a0002181c5cd00010bce286800085df00142c342e9800a15ea173c33300010b7e00283e8835700140d54187800a061a08ac0050229022e013808a85bb00143dd404b800a012a16dc02711550af60028c2885770f9c00042b9800a2f2a15bc02710dd0ad631780008567009ca0f42af800a26f2156c00505790aa60138334854f0e4400042a3800a2122150c02711510a7601393e2852700141e1428d90360002143c027066109ee013830484f3009c36f4277804e1512082c027020909ce013881283db07b40004271804e4efa00fc01f000109be013861e84d700144314269800a15da133c0050945099600289ca84c700144304261804e1f7a12fc00506b5096e01390a480df01bc0004259800a217212bc0271fbd094e0028528849f009c18840b5804e02d2126c027074d092e01386a0811f0014047410b800a042a124c84f000108f6002867a847300141ef4235804e45b2119c0271db908c60138eec845f0994000422da92e0002115d4cd000108a698c8000844f009c1c34225a9260002111d30b000108868f88000843f4bbc0004211804e4892107ce65000108363f6800084174e2c0004207800a2102102c7e300010806002883c83ff001441c41fb800a19520fbc0050e6d07c6002864e83bf009c7af41dd804e1782060c0c1000107660138b6c83a3009c5b541cf804e2ff2036c06d000107260138d66838f009c7a841c5804e3d6a0e1c0271dd107060138f56836b009c7aa41b3804e3d320d8c0271dc506be0138e5c8323009c5b7418f804e2ffa0c5c0271ea506260138d60830b009c5fd4183800a0ffa0c0c02704d105fe0138e5e82fb009c72c417b804e38d20bcc0271a3d05de01383aa82df009c7a74169804e09620b2c02704b5058e0138ede82c3009c773415f804e3d0a0aac0271dc1054e0138f4682a3009c5fc4149804e08ca09ec027045504de013822e8263009c69a412f804e3ada093c0271d65048e0138eb8806b001401a411f82fe0002089c1850001041e0c18000817b02f400040bf817e0002078c0271ac503b60138d6881d3009c6af40cd804e3592038c071000100ee0008027000a0344005800301d20824004918b0a1e145c090803b00e253342af934f04ae1f7c903883d11ed00ee00285d901d20344004918b0a1e144c005800309da00ec9a7842d019a36b45c48b87068a044c85a8dae819b001406f8487001600ec8c585130a1e17643dd800301a203a4104918b0ad2159c02780df269e135c28280cd0c6e113201dc0052316144c06f84870a1e17643dd84d701a2002c00180e9041200ec00487d90b92159c2b489bd089903a600485171a65037e004851701be03a44468d3c81d3037c06880090016000c8c584ed041203a411e888d024203b49dd85d91b3503b601d873f0e821cc48df40e981be00248c5850f111a365a06fc0d10012462c28785170016000c276803901be4d3c446897b1da630e461d82090242038c09480a912663be2071c70726c21c0a06fc0010a2e002c07187e301a2000c49887030c9200e48c584ed111a037c0f58eca81c7002c001918b09da03440038517111a3b5406fc121116d0376013808515ae3d12068c02701a2176477640d1804e0004004918b0a1e002c00180d1111a03746b38f511ebe00e493b87e30e0649d47a440dd911a0344004918b0a2e13b42e480bb804e3ae46b48f53048e053c05d40d18012462c287851709da034444680d9804e35847a885b11d65034635a918b0016000c27684d901a200e493b87070f8a1e0caa98001004e462c287800b000600e493b87051ff2053c2438085092e49bc7ab8b632562397a068c027000200248c5850f09da359c3c187c31ff2523c68f934f0832070c43e8141249e358a02ec02715ae01747a940678e8e019a067c0050a49033600281ab0ff1032e0138a6a8193009c5ec40c79b2a36746c584d702421842062d14d1f31030e013820a8173009c6b081511db902c65018a090d86281a057c001004e02fc0fe8136815b009c12b40ab800a0712053c4db2a01027e0028473035d02766b68ef51ae2506c6b7407b894e05c4266807a81374e9ca138d8e812f062c0004093858a477a044c0050d6619644b6408788ce288a042c0390a3101f64b589c7038e263a03dcd7d291235e203bc51d0a1e08ba035c2570fbe255a033c90108b2) (ReplayFast.packedGroup 6 0x45c6a640e585ee4902031c62d0252004400384d7006e018c08b8d6d073617540724117822e49142368d2080c7018c6c041298c5a004400381291ada3484236812fa48a00da094c4d702ba055c23684211a45048e16182c10301000600082bc80f301e40a4411980f204f207dc079026d03a6264849281cb18b4183400d801a003a00ac0070029038e0a7824081bf0e2400740dda8a22f72068c541001d024603b90d08063024401840c5840a08fa061c9c500d502ee88b800e81731b443a940b580121442055c0711a81029608f813a8117261c61540778426003a021d09708e60924820400b800e261c60940038016000c01e80090086494c3bc86fd03d614ac69d40118016000c004818909ae0042015cd23028e182a014c071203214d4451849b09321744423855d03c6039407992070069009e007800900d6174c9b580cc80230184035803d0021003e014802b004e053411981210a9e003c20c92c10171003e014802b004e0534119806b001e050c090814100c2261c027906720da08dc3ba87790f261bf409990d10462080ca2292c102f6285415640298056009c0a781b0804f01ac004806101a20024090802b00d6153c03c80270e461c943b886490116020c05a800900c2261c02780750156029411940278242153c05c8009005203c4268812100560504030898700e2013c03b944525821a1c0bc82ad02e217ec0d68393025a17540134077801208cc35780a4805300240158141091a01dc34382330052029203bc54f01b900ae035854f001202ec062808b0eea4274015818900ee03c406180dd87c6104411840c3801202ec015818900d603140e4854f01161dd484e87770f8a030c06e85cb01d9037615b829880ef002486780772199030e004944503d2030a015c12100d6002405d854f018a022c3bc86fd010608549a087751ff242743bb87c5039213dc0e881d909ae1fec0159125172e06a2068c52b03110316090854f0baa02e6118863d0171030e07890cf02f102ee03591b50386153c035812123664a6c381864921a2155c2ea80b98462136c587900f125502960a2814d02f1028e029857480cb018403888a300d6019413c812e811f01ac0ef81230a0202ea042c0b9029a08ca040c4e10a4101de0b6829c80c30184004806b007a01dc0c4835101d101de03b84a700d601849b5812102be4b1c37a870125e24a6c0be8033041d01de030807700d600f49b5914d036501de030806b02be108406e406182aa01ac03090fb0ee21c04035803d00ee0204978929b258a41b41e28141029a08dc20c84ed04663af496b817f0dd205ea040c0770ee201840358009007a013c0c88179010203c41798d2702421be484e808529ca26c44f8823304620514053408580d6018401e80091a4e1be484e812101160f2c20c846f221608cc0a080a70bb208c2040d54900d501de0358009007a00a403b914d01e101de3b88701001201ac94d92c520da0f140a68237083213b41198ebd27320982035c00702c50176106822b03fa0c241fc8227027d015e13d8189028e05e2024c0091a9e00ee96d80378016000a013c36d06d60ac4056401f84421312003c009000e009c00f80f100ba03a4005800300c2465c3c286fd09a2048430884191a4e00dc1e8401f8016000c003802700ba0024074803b019a007c0768191009e462c0908fe302621474024401f8012002c0018027000e04848c5804f032209a40e4805d01d2018401d80cd003e172c11880810262015c8eb405d8076017411f821f00d604648b9934e80d7087c115820d007616fc0c184131f8a009c004800701e201ac0c484cd0016000c090892a80d7462c11580772316017401d821f0232171c051844480bb462c115803b0016137c2a3953f004e001c0048003024224ac446805589ae062201fc00b007d009e004800b0006048401391170df61bac1098007231613b42ac855b0a5a18f4115805500ba172c6ad405d8016000c09091170de61dec030913d000e356202ac0071a9d009e0048026809306ac0099140804f00ec6aa8007911a01548c5803b004e002c00180492a1a14741098039014213b461a8fb1186e35d400387030e0a3ecc324909d03d63e6415c821b1f56184c8678e8480ab462c01d80270016000c0248213029e2b5c09c816d018a3c42024c0270076002c001918b009e4d3c20c842d08620154038898724ba0174024823522aa0214047828680bb4d3c218803b01be05ba024c00b269e10c48c5851d014a1c0c3c58055043e10e420c8027000600ec276805d038e04840998ac10462030c2e58049031609ec12681d680bb002c9a784312316147405287030f16015410f84390832000c09084d708c101569a784312316009c0058003007200ec02a934f086210b420c804f004e00ec005800302a605440af830d07ba06ac06e405580aa14748e880a480ab000c56b8234804f002c0018039155a002c8c580e3004e2234068805500d6013c001818f024201740af83d101f6087c47d842d05d23f1202ec18f009e01743ad82690365038e446806b0016000c98680a5800600e493b81c7049a029206fc03b0016000c8c5814f15ae04e40a9816d0189034601d806b02c1031611580778b760832035c88d231601ac28e8077130e08ac10f8055269e08a4216808f088a29dc11c4077a316)) (q (ReplayFast.packedGroup 6 0xa82046c5c9217d01d62e3804f0baa02cc03a8473013e072c844906905cd01d605980750c764d444bb82e680eb17542e98075031a171c1578037013a023449480a3821a490204ec18d1e5224a4920826f0d7d02360518b13095627ea03ac5c70166174c161854b058a112416082c70baa0abc01b8061009e048c06b900f04ae0a9403a81ef0126030426e8025013a023433c8f2881af171c2ea85d301660b142248123058e013c03a80930182008c00b8369125102ce02780b3043e08ac2e989870b8e035c10683ad157e0b9a06bd2950422463206ac445043d032e137828110560302064c10b054902be0fa8078814702744fa84a913ed027625784ab1605023602786890b261674456823c811700f426a89ba810300cc0094063857e0b249674047a4da060a020c00900c60104003827704c2011c01b82430192013c030800f02c24dac126822b043e014c15881670a6a0cec569404180c6001c13b804126d63c72020c037000e09dc0318041008e098411b816725ae1de438486fd25e24d040f580590116028c727407b88da051c097406783d20b7a031c00704ee011c130823700ce3544031803680cf2da45b3806705e60cec27084e9268d019e0b382b100a62b4c6a98037007a4b5c3b7877b26be01ea031c04704c2001c13b803d046e018c96b87751ff20ac4029806715a6354ca0d807b843e353a033c00704ee011c01992af1a39018e0038277008e05040b381591aa22a8468e405d861604b202ac055023623c40ce892a80ab047408d81a5033227da01ac56503f20bf403c4015806e04846a88015005e35442958036805f001c6a64015802a494c3bc86fd258e353a00ac015002200dc09080071afa00bc6bc802b0c221064031402f802a004401b8121000e35ec6be802f083200d46bf80770176487437c8171213a348c9898d6d02b24e6407d8962806b001c6be8d7b006e00d4691807b00aa08142038d82806b00bc20c80071afa35ec00880370242018c1028d83006a101c02e40639afa35ec6bc935f248e1e0469c909d27324c4c04e405d841a087c0b6843905150156090800700f605c41458439043d00d605f80071afa004401b80d7006a1c843bd935f00ba35e201ac007006e40b4553402f800e35f46bd8015002200dc09086111af201c48ac80e90f3a1e8c69186490e56035c05d9313035235fc6b6816d040a056406080af045500a60c080c0802b135c2688d928027000411280010606000408f838b2129000601b8007002618b40908001002a018c00881171b0635b4691887b0e46426c0a580d4802b04840b5862d031235c41cd88e3003a266a000c013000205ac31684d709b606246b8839b13360dfc0bb82f505da007417c81308003004c0b5862d0002005409088de802b004c0b5862d000200744c880152482041c4a5819d132d00560b5862d05fe0bec178899912b6262403b80150d6a0b944cb839b00a9007608280e4802b2b0c150899080270004239803705e642240098121002a03aca07804f1362011c0b48906802b00048f2801d009e005200ec001006e048402381690096241c5328a63026a490422c82ff14d10056239908905e6270c2cd804b15860a845308ad109b60aa2009c0370242442c1798013002a4e1c07080ef00e200d411484e9081d0056179940f000204cc49188df03462482009d10b091a11cc25f801d0da60962000c12908e642240098001058a0b3416882d5051a220c1038210802704a4239908905e6019c009801523ca123407a8029060205a40878d4a80532d9c4d8401588e612fc00e8294802704a40098015006d00761798473097e196412486830d91005631f801505e611cc844804f13610056023816902420952000c013025211cc1798007006e019c1808015003a00048f2848d0ba241a403880f3086607fc059804702d200a4087812101023be48948912800304a401b801300ce0c04017849b00021a0c02381690242010e48889090346236a000c47321120bcc15e800113620a6c18e8b70805f11cc84482e7008e05a410c401d803a00bc8f286dd0e9100be2ec94d2803b0234a7791e4802b004c01b8015008e05a407f4015857e02cc0944013825211cc84482f3006e032c0d5813524820a9415f82c305820bc400a906925d647942f78601002602f484a804304da270c2c04013826a41a488580e723ca4bac1798473000a045400e80130b960f5200ec26b0b36078a00ac47321120bcc94180bd000a13a40de80150492270c364401585e611cc00284e9003a00bc8448013060a099400a8515054504d608381112505032e094803708e60c9c92082a505860bc42398071000a0a7c05982f309d200740de8013060a081400a40b388e6422417989b105cd004e17984e9053e11cc84480b300261604131865301d64792033c0370252013c09a80cb00ce0bd40bb8271070a4252065c4730ba20bb412780ca826b0be409a80cb84e24252033c129020a039409982f3000e2b0c13989c3019601dc033813711fa28c422f8a32826f153c0798433010235340238169060a542450240cb82520414072813305e62b0c0658053060a13842ec801481972b0c35a80cb02ca086424d8121122a2414377891682672b0c370848c8263004409088e711b22374306820900ee1f841754129806e354400880070c5a) (ReplayFast.packedGroup 6 0x5c080405380a6016c35a82810706030400b8023006e0b041688067a9a603943a6405b80a61ad402d8037045601841d184db15c5016e16082cf0ac221142a340538d6a0124025800c80a3159c30d8642801b0144573800d15d101460288b110d822c8a028c6bb03b5012e14981870d59012617c92ce808f030c74f403f901e113201dc0011259006e00085e90be61a4200cc2c705a64b3a006c6b915c5002e53e8a850d7a1b0435c8a8114da0efc54140018002059c01b801b0016003400081410542048400c87b12536106438187050c9242749a0902d214e069c02c8f2902da0bcc8f280c1212a07ec2e0838e8033003400480130032002c16d401d89b60b6a00dc00102ce00dc005800d0002050456182a104660024118800f00c2048405387230e024a6c00980cd01e208141578b5501d9002e01b800b001e17640b0400b8002059c01b800102820034005803f01a2176400d929b048600ec382909d003a0e6c77a815b219e399a00ec00d006e00040a0801b25361c1484e800b048600ec2ec803f01a2429c791401b806e00040a0800d001600fc06885d90012004c6b98d9d0736056c853801b1a55002e2ec8037007e00240068001028201d400e8ef90736011c0098da5001602ec39390a6808f01d42ec8037001a00fc000814101be3caa01dc00d006e00040a087b1083200f417991e50ae219947f0401b8e461c9438c86492a624772006c00102ce00dc00d80010282001c03a803b00123604150812100d6001c0098d6d1b0a35f400680a70cda35fc39487210f2a1dec4c6935f1b0608146bc403b806e048400d806b000e01d401080091ada0e6c00685d91afd00860038f06803700dc03580010282001c03a80a1003600742b594e10e061c14324909d012240b47c885d91f2900760b38000803700040b3806b006e24c4382909d0e0619241218039000205040038021003a0e6c09081eb214e00ec7bd8ec10106080c01b803901420bcc23985710035010e121910480430004035803712621c1484e87030c921c1c3a182430282001c090809100423d941cd82b4804300040a0806b006e04842ec82a1056900760f58f608037014c01b908b0e0e1f1403a858920ba13b433285d10609006601b812109b6134479485d9001700dc03a8d9f01a23672002c009005d00060008075008200dc09086af23da4e741a9834b0086541484780bd003211e4027803700d2001427482ac8003002401b8075000202b40b482b100a6002c00d803d003a012c02480470042019c692914d1a51007600480370bea0aec00e914d16f5012601b80090016006c01e83b7024201d400080ad00a605a4158804b008e008403380510092222c3b7877901361bf49638d8880a3002401b807500b645346c6404b803600240058037024201d402580d11aad012e004800b1aa9012601b803d00a60ac41e583cd083213b49eb944f0192154200dc009005e002e03a8009000205a40568041000e00dc024806b001653844989316801701d40208009000202b40b48049006e00e43818649003607ac005401b801201d400080ad02d20ac401b80390e06192402580511656034c37f8fd30082012400380730112080c03b801b0a0e138473982f3028647747c540898e061924868803680e7013c1564051801201d400080ad00a600dc028806900e607340644073801201d400080ad00a605a4158804f03ce06e4156406985b20b1c9204051823a002403a8001015a00dc0ea90b30401012e03a8041001200040568169009200dc02988230562013c003826727ae513c080811d0216032405d924100360b1ca1d8f048093014c1589067258a106438193d7289e04043b980c9078a13b400d402180422b4c10f40478a66013c10e804f055a129200ec04f08e6422419d400180ea01044ba800100ea010401b801d008e01240a192c50e061924030803d020607ac0258e38809300dc0238061003a00f4000800902420144024914d258e1bd43b8805b1fde0f2c69f841908dd016e02780751702367c239846f00ce06ac1324049809234ea028c01d0012011c0008d4f006e048401e8a53258d012e5ef92c4808f002401b8047001e012c0d781430199012e000802100b6012a010c22b0a6a081402780210919012e11585350bb20814038805d130e000402780cb04460d9c07b8068808f01c402e8987003a000403a80410012013c003804b00b6014410285d9043e08ac065853506da4c84209804680b701c402e89870002013c158882300a60d9c1b7932115a61a1c05580ca80a300dc03a83b52a1a03ec50280dd02862b62025c987009e0bcc23782ad09ca08aa00ec0071c8e002400381431a990006000804b00ea010401b808900e6014400e81770226016a044c037033e068c0ca89110146277a039c075008200dc028801d020a20ac02d405194e2065c0d089db01462422025c075008225d2000c075008200240278007058e012c239848d0002442c33281fb0832099483394ab00d63c240398f0680970b0c049804b00a22b0c17680f90182172c159405b80b623a40cb891080b7064c0d089de80a3012c04980508097024c16082c3058a012c03a80410012001c01b811d054a096c178831d1df23bd4046805b03020224106947f0659023603b80d10256273202dc233013a023402d409d8b96))) (q (q (ReplayFast.packedGroup 6 0xdc07d80192a1a00940208322803300dc0308019040a0162012c35f009900660008009006e00343328061001e014403282051d4e07140b780cd048e536a005c00b0012005c2e380ac8017002c0208001002e001c004800b008e0034332803704921194045824a8017005c0058001001a1ad42e382dc801700640a08017001a1ad42f586230c4a0d9c012800b005a20d2005c5c9001500960a0805b025900660a0800d06b2009400c862301fa0bdc02d8062804b171c00b401980021ad416e800c802f00dc01280170ba6016200bc029001a005c00c83a3006100660148017006a002400c803b0092354c269804a809308ec0248ea500971a7451e40498002134c26c8ed0807700640068665009208ec01d84d31dad01260048d588077000411d8ed7010e3b52018ca1b06ba2802014c0250ba6543402c40258d6a07740008017006a006401286b5000e0034a8982dd0c3215bc014806d0d6a15344008698805301c40318698804b000435a8007001a544c16e86190ade01b402282c5058603542a640198002001c00686b5004a011400b8035003200a401d81ed00620e8c000800d0d6a0b7431284db15c60d7c024403180020024035808f00ae00443e6803080930bdc07e4025802e0064014804f001a19f4345802504d611ec30384df009601c402483e0809700340128017003219f4027859704d611ec2e9868b0c0e138c35a900b00950096006868b0d6a00942e98640804b174c0068017003200a401280710b26060c10f80498972048c06040258002005c01a801900520b0c2a580592a1a0034345867d0012013c2c981ed04a628a43038ea70c26012c01281230182105c0b6835f06b2019c4b3807d0b52256200cc001000e003435a86390bd217d431a89870032006c03091a90a4e28a40848c36805300a400480ad0b420032014c001000e005c00686b500520124a898055240e15bc03440638d6a018a036c001001a1ad4520405588960032024c00d0d6a1d24014800d0cfa1a2c012804f006a005c35a80490c0e174c0dd8059044254340608283082d0126024800c8053015403682d105aa041c0144055801a1ad43a4805500021ad400680cf2482010410c40698d6a077202ac00d0b260034345867d009e1ad412985d30c0e40f4025807100b20154031c89f0506030202ac00d0d6a40f401a801700a90166000800f004e05ba02ad50d082d012e000800d0cfa00d400b86b500c2543446884eb0a96200420b40358002003435a905b0ca209b410582cf00e2009401a85ed0d22174c2a5859d29ad00d631b800d0d6a416c13682c90012194401a80ad0d16166c1298606806b1ad4006826d059e416c10580710a9a18dc16480610ca20a4400b80350d16181c024c59304a500d60008007001a1ad4a8980b900820e8c4ff856f2a19005e01b80fb0ba6005a018c001011a01aa00bc01705fa0bec162803701f6158c00086b5001a011411590991251005e01b80fb001a046416a82d705960b3c0f981f903ea002400b85d30002010435a800d008a00dc08c81f905aa07ec06783c7045600c484c81e4802f02b42cd85a30cfa1a2c0c194d7272e181c23d8096801b005c00682f50d6a4b3c01b80230ba600d435a800d002e0bd41c9889f006e1934106806104060024020827f000e1cfc3a080c10e021a9432480590092420c03f803d1b01012600080611262222c8a88d7b007a01fa01ac6b5001a005c17a8037259e1724011400d801a00dc00b86b500e200d433c803f054e0314149403f855e082c0254035806a08aa006c03700c20e8c01f8037009e005c35a800d15c62b9c31b86c315ca0bf42b680af03ba008c037837b03ed00fe01b80170d6a174c2e3800d0096008e16782c100f1005e01b803f002e19e435a8023055e012c16882c10226490402a40238cf21ad42dc81f10456008c36c403f80d2012401b86b5002e00fc03080c5041a0e040258076807f00fc024803700d21ad41378801002e01dc00b86b5070a2d0414481872a2a012c06085c921ba0104a8680b0807f01a402480370d6a2b0c031801905d2171c2e9807300ea005c261803f08f6543412891c703a501a600b86b500d21ac403b4073806e1ad404940698b8e00040048015000201cc024808900820e4c01b809b0012001c04f8f87258a1c1c3a180691f36083412e827c80d30f64034409f80020e4c02185c91e3501ce0448037013601cc04ec0010012005204dc001001201840078205038a03340b781b5008219ac071409380c20a04106408d824e071c28080d881131ad4358801700ef136c13a4075870a012a024c049006d019e0008da71f66014e0a781748093005c02486b5113e0bb417b8077024202fc029893f1232247449e82e10d6e2444144894080a70e0c05f86b500a6250c35e894706f6097a029c6b90d86246c4a2891f05120b8448a4049802e28ac4088a2480470e8c0304017802e014c024802280a3000401b8061040a13640b74049801200dc35a85c70b7a16e42e485b7008208ac0c187d500c2012405e806700ea01448ea80ad064501d617f83a3143a27440cd88f880cf02f401b80610d6a1f54a8691d500a20bfc02a4049854e0dec0604023801a005e02980370d6a0be4024889f045e008c00b82f904de019a039c0db006d01a60008f9b1f0e0a3c6cb405b8046) (ReplayFast.packedGroup 5 0x246a880370046002400c85d900020094007816e804b0004a8690d10dea1c0412592c48047000400380231e01005e1588685135e056400b4023800a00dc93c87030c92024401180071e09008e2ec8018803f000400480370032001c006801f00d60e6c7b192790e06192404885d91ec9007e0008009001a00dc9b5802300020024006803702420094253820f01be4dac00f816f0dd2174c0e34025800200dc004800d26d60edc04a8121004a003c0308233010a007c0b781cf030a06cc1ca839925361ec48d98245040a134437f8703083a109427a80b70316078432481730f5a4d0402f872c804b000401b8009001a4dac011c39b024a3aec00081bf003e0e6c779401f800200dc0908009001e0044119808526d60e541cc929b039e061438186492682020c02f8285042d00762ea8018803700040058007003500660058009000e00646ad401b9b0a366c03d8d30803300040058f2100164dac785401780ba531a009c0011af603446cb400b8d6a002c00e400d80260272005c001002e006c11b80370016007c01c80a90e0a4274011800d205a071a006c0230016006c11b8017006e007c01c80a90e0a3fe484e800d06a60d941b18019062e199426c80e30cce4ec424b80250746014ca18898b13220ddc14b82e2804b05fc05281c08047002c00d8237006e007c01c80a90e0a3fe401194392452108403540238002002c00d8237006e007c01c80a90e0a427481681b0803f0004005800d00360d9400480190046007c0c440238002136400883a31339007e1d1899a8017000400b800b0012008c00686b5003e1a44311939920ad008e000800d0d6a005c00f86910c46002c0a781432732392200fc1fb0019006e0008017001a1ad400d862505b9006e00580232526003435a801b003e009482d401f8002005c00c800d0d6a07ec1e386988037000400b804f0016008c0f186b5001a006c01480cf268e0ce40db82fb003e044415240298002005c027800b00464a4c03686b5001a006c02286510636082c35692930416078c014802d05f60ce2016c5bd051900a60f181f3268d0096153928e8047000400b800d0d6a188416e40198002005c03686b5001a006c022800b06b20d74027801905de4a4c0f1864d01810066000804f001a0d741ac801700da1ad400d80450016227c17a82ef03c5005e006859d001a005c1ac800b04a20aac9498062802f174c006859d001609442e38017001a1a2c35a86c50d31005e01b804f001a1ad431b905b04da00fc01190df091209aa005c0170b8e005c2e4800d002e002c00c8009006e03eca86802500520d941d1895c8053003400b80090016)) (q (ReplayFast.packedGroup 4 0xa402383b92752100c2b986448003001c00f80010006003c391870112621c94324877100160024003925301220092005c003001e1c8c38089310015003e0078007003e002e00480070bb214ac005400f802600240038045028e003a009c01f000d003e00180150242020469580d10075001e00480130006160c00780230242001a007c0170026003c01c40178026000c008803480271764010400380320074004802d004e00bc92987790dfa43440488203001a000c05a88ca800f001c0094011802e010a000c001002100ae00080070055012600080c6808f001c25e4045802e4492020c0071f1500fe0038f7c8077001c6914039800205ba018c0071af100a60038d82804b001c6bf400b800e002c6c240238002365200ec019003e0072010c00b00023c8200fc0170ef9007600580010baa3c8200cc04100320084833842100023c7200cc0090032005600080148033000400380091b02365c040807b1a59005e00f80370052008c1c98019004a0074038801700824b143818649012200c42ec803580023c6a00ec023005200c401b801d000200f402092c50e061924a024029800200a4018c001006e008c090800900324dac929807b002a1de404086fd0176176469540258002008c012936b00060042016c001005300246a840258002) (q (ReplayFast.packedGroup 2 0x5a000c5d9000201840018007000a0044498803f26b60102002c005000f176400392530ef21bf4210809100320004004804880332f4c0034017845a004c0008003000e003c01d8031005600a404c846d0772100c02285730e9d003e0008007007a494c03d877926ca3492005c0010006001c00980810062) (ReplayFast.packedGroup 1 0x6e004c0008009002a0034019801a800300240008003003202040074003800200242e5800b0872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29663 : (runProg 6 (evenMask 217) (s29663,get4 s29663 0) p29663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29663 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R (R Z5317 u36 36) u100 100),Z985,Z985⟩,⟨(R u37 Z1969 37),Z6478,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2942 121),Z7124,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4442 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u72 Z1235 72),(R (R Z5470 u36 36) u100 100),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z2320 101),Z6765,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3196,Z7369,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z510 74),Z4949,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1447,(R (R Z5760 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2560,Z6881,Z2560,Z2560⟩,⟨Z3373,(R (R Z7591 u21 21) u85 85),Z3373,Z3373⟩⟩,⟨⟨Z766,Z5103,Z766,Z766⟩,⟨(R u91 Z1584 91),Z6092,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2748 u85 85),Z6998,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3647,Z7739,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4152 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,Z5370,Z1027,Z1027⟩,⟨(R u44 Z2128 44),Z6577,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2977 121),Z7164,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z247,(R (R Z4572 u36 36) u100 100),Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5532 u36 36) u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2379 u102 102) u112 112),Z6801,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3234,(R (R Z7492 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4991,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1505,(R (R Z5787 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2588,Z6921,Z2588,Z2588⟩,⟨Z3469,(R (R Z7622 u21 21) u85 85),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z5150 u36 36) u100 100) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),Z6133,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u120 Z2794 120),Z7029,(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3747,Z7787,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4246,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,Z5407,Z1110,Z1110⟩,⟨Z2214,Z6670,Z2214,Z2214⟩,⟨(R Z3099 u108 108),Z7318,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4662 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1379 91),Z5606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2430 u103 103) u112 112),Z6823,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3274,Z7522,Z3274,Z3274⟩⟩,⟨⟨Z671,(R Z5041 u112 112),Z671,Z671⟩,⟨Z1524,Z5862,Z1524,Z1524⟩,⟨Z2636,Z6955,Z2636,Z2636⟩,⟨Z3547,Z7650,Z3547,Z3547⟩⟩,⟨⟨Z887,(R Z5177 u112 112),Z887,Z887⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6248,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2847,Z7067,Z2847,Z2847⟩,⟨Z3813,Z7850,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4332 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1157,Z5443,Z1157,Z1157⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6721,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3150 121),Z7341,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4910,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1396 27),(R (R Z5709 u36 36) u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2519 121),Z6850,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3305 120),(R (R Z7569 u21 21) u85 85),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z707,Z5079,Z707,Z707⟩,⟨Z1543,Z6028,Z1543,Z1543⟩,⟨(R u120 Z2678 120),Z6976,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3602,Z7688,Z3602,Z3602⟩⟩,⟨⟨Z930,Z5216,Z930,Z930⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6416 u21 21) u85 85),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 Z2907 120),(R (R Z7101 u21 21) u85 85),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4084 u36 36) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1001,Z5325,Z1001,Z1001⟩,⟨(R u37 Z1973 37),Z6486,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2946,Z7133,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4516 u36 36) u100 100),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1241 72),(R Z5474 u112 112),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2341,Z6769,Z2341,Z2341⟩,⟨Z3201,Z7386,Z3201,Z3201⟩⟩,⟨⟨(R u27 Z531 27),Z4955,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1477,(R (R Z5767 u36 36) u100 100),Z1477,Z1477⟩,⟨Z2573,(R (R Z6888 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3380,(R (R Z7595 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨(R Z772 u80 80),Z5115,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),Z6100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7004,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3663,Z7757,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1035,(R (R Z5377 u36 36) u100 100),Z1035,Z1035⟩,⟨Z2148,Z6590,Z2148,Z2148⟩,⟨(R u121 Z2981 121),Z7168,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4584 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1331 u10 10),(R (R Z5546 u36 36) u100 100),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2388,(R (R Z6806 u21 21) u85 85),Z2388,Z2388⟩,⟨Z3257,(R (R Z7498 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z618,(R (R Z5013 u36 36) u100 100),Z618,Z618⟩,⟨Z1509,(R Z5796 u112 112),Z1509,Z1509⟩,⟨Z2592,Z6927,Z2592,Z2592⟩,⟨Z3473,(R (R Z7626 u21 21) u85 85),Z3473,Z3473⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z5155 u36 36) u100 100),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1647,Z6153,Z1647,Z1647⟩,⟨Z2824,Z7033,Z2824,Z2824⟩,⟨Z3753,Z7794,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4258,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,Z5420,Z1115,Z1115⟩,⟨(R Z2221 u108 108),Z6694,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3103 u108 108),(R (R Z7326 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z4670 u112 112),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u91 Z1383 91),(R (R Z5616 u36 36) u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2436 44),Z6827,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3283,Z7530,Z3283,Z3283⟩⟩,⟨⟨Z680,Z5059,Z680,Z680⟩,⟨Z1529,Z5974,Z1529,Z1529⟩,⟨Z2644,(R (R Z6959 u21 21) u85 85),Z2644,Z2644⟩,⟨Z3564,Z7657,Z3564,Z3564⟩⟩,⟨⟨Z904,Z5190,Z904,Z904⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6352 u21 21) u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7085,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4358,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),Z5451,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2281 37),Z6728,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3166,Z7350,Z3166,Z3166⟩⟩,⟨⟨(R u74 Z497 74),Z4922,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1400 27),(R (R Z5716 u36 36) u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2532 121),Z6855,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3322,(R (R Z7575 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z717,Z5086,Z717,Z717⟩,⟨Z1548,(R (R Z6052 u21 21) u85 85),Z1548,Z1548⟩,⟨(R u120 Z2686 120),Z6980,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3615,Z7695,Z3615,Z3615⟩⟩,⟨⟨Z934,Z5236,Z934,Z934⟩,⟨(R u37 Z1879 37),(R (R Z6438 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1006,Z5335,Z1006,Z1006⟩,⟨(R u121 Z2096 121),Z6534,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),Z7139,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z184 72),Z4546,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u120 Z1245 120),Z5485,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2350 u38 38),Z6777,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3205,Z7390,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z548 91),(R Z4959 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1496,(R (R (R Z5772 u36 36) u100 100) u112 112),Z1496,Z1496⟩,⟨Z2580,Z6892,Z2580,Z2580⟩,⟨Z3386,(R (R Z7601 u21 21) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z776,Z5127,Z776,Z776⟩,⟨(R u91 Z1598 91),(R (R Z6119 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u120 Z2780 120),Z7008,(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3726,Z7763,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,(R Z5383 u112 112),Z1039,Z1039⟩,⟨(R u74 Z2161 74),Z6598,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7172,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4596 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u74 Z1350 74),(R Z5569 u112 112),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2404,(R (R Z6812 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3262,Z7503,Z3262,Z3262⟩⟩,⟨⟨Z643,Z5021,Z643,Z643⟩,⟨Z1513,(R Z5822 u112 112),Z1513,Z1513⟩,⟨Z2618,Z6931,Z2618,Z2618⟩,⟨Z3489,(R (R Z7631 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z833 1),Z5162,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1656 u80 80),Z6158,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2830 u56 56),Z7054,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3763,Z7837,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4288 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z5426,Z1139,Z1139⟩,⟨(R u44 Z2227 44),Z6706,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3132 121),(R (R Z7330 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4726,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u91 Z1388 91),(R Z5656 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6835,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3291,Z7552,Z3291,Z3291⟩⟩,⟨⟨(R u16 Z687 16),Z5065,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1534,Z5984,Z1534,Z1534⟩,⟨Z2649,(R (R Z6965 u21 21) u85 85),Z2649,Z2649⟩,⟨Z3570,Z7675,Z3570,Z3570⟩⟩,⟨⟨Z913,Z5197,Z913,Z913⟩,⟨(R (R Z1760 u100 100) u102 102),Z6380,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u120 Z2896 120),Z7091,(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4380,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,(R Z5457 u112 112),Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R (R Z6735 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3175,Z7357,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4927 u36 36) u100 100),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1423 91),(R Z5732 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2547,Z6872,Z2547,Z2547⟩,⟨Z3341,(R (R Z7579 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z728 16),Z5090,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1552,Z6058,Z1552,Z1552⟩,⟨Z2700,Z6986,Z2700,Z2700⟩,⟨Z3633,Z7720,Z3633,Z3633⟩⟩,⟨⟨(R u27 Z945 27),Z5265,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),(R (R Z6446 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z7112,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4114,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1013,Z5357,Z1013,Z1013⟩,⟨Z2117,Z6554,Z2117,Z2117⟩,⟨(R u121 Z2973 121),Z7159,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4560 u36 36) u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5492 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2362,Z6795,Z2362,Z2362⟩,⟨Z3210,Z7396,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z557 91),(R Z4972 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R (R Z5778 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2584,Z6900,Z2584,Z2584⟩,⟨Z3443,(R (R Z7618 u21 21) u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u16 Z783 16),Z5135,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1618 16),Z6128,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2786,Z7025,Z2786,Z2786⟩,⟨Z3742,Z7783,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4222,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R Z5400 u112 112),Z1106,Z1106⟩,⟨Z2170,Z6662,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7311,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4622 u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1364 27),Z5595,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2421,(R (R Z6816 u21 21) u85 85),Z2421,Z2421⟩,⟨Z3267,Z7510,Z3267,Z3267⟩⟩,⟨⟨Z666,Z5033,Z666,Z666⟩,⟨Z1517,(R Z5846 u112 112),Z1517,Z1517⟩,⟨Z2626,Z6949,Z2626,Z2626⟩,⟨Z3508,Z7646,Z3508,Z3508⟩⟩,⟨⟨(R u65 Z866 65),Z5171,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6167,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2837 120),Z7058,(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3789,Z7841,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨(R Z1145 u85 85),Z5432,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2235 44),Z6715,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3142 121),Z7337,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4905,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1392 91),(R (R Z5670 u36 36) u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u16 Z2451 16),Z6843,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3297,Z7565,Z3297,Z3297⟩⟩,⟨⟨(R u74 Z703 74),Z5074,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1539,Z6018,Z1539,Z1539⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6969 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3577,Z7680,Z3577,Z3577⟩⟩,⟨⟨Z922,Z5208,Z922,Z922⟩,⟨Z1765,(R (R Z6404 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7095 u21 21) u85 85),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,Z3837⟩⟩,⟨⟨⟨Z141,Z4412,Z141,Z141⟩,⟨Z1212,(R (R Z5464 u36 36) u100 100),Z1212,Z1212⟩,⟨(R u101 Z2311 101),Z6743,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3184,Z7361,Z3184,Z3184⟩⟩,⟨⟨(R u74 Z506 74),Z4941,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1427 91),(R Z5737 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2554,Z6876,Z2554,Z2554⟩,⟨Z3355,(R (R Z7585 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z750,(R Z5095 u112 112),Z750,Z750⟩,⟨(R u27 Z1566 27),Z6080,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2732 101),Z6992,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3641,Z7735,Z3641,Z3641⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z5271 u36 36) u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),Z6460,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),Z7116,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z5320 u112 112),Z989,Z989⟩,⟨(R u37 Z1970 37),Z6480,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),Z7125,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z4444 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u120 Z1236 120),(R (R Z5471 u36 36) u100 100),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u101 Z2322 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,Z7383,Z3198,Z3198⟩⟩,⟨⟨(R u74 Z511 74),Z4952,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1469 u21 21),(R (R (R Z5761 u36 36) u100 100) u112 112),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2565,Z6882,Z2565,Z2565⟩,⟨Z3375,(R (R Z7592 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z768,Z5104,Z768,Z768⟩,⟨(R u91 Z1585 91),Z6094,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2753,Z6999,Z2753,Z2753⟩,⟨Z3649,Z7754,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,Z5372,Z1028,Z1028⟩,⟨(R u44 Z2129 44),Z6579,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2978 121),Z7165,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4578 u36 36) u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1307,(R Z5535 u112 112),Z1307,Z1307⟩,⟨(R Z2380 u102 102),Z6803,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3245,(R (R Z7495 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u74 Z593 74),(R Z4995 u112 112),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1506,(R (R Z5788 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2589,Z6922,Z2589,Z2589⟩,⟨Z3470,(R (R Z7623 u21 21) u85 85),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z5151 u36 36) u100 100),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1626 16),Z6134,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2797,Z7030,Z2797,Z2797⟩,⟨Z3749,Z7788,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4250,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5415,Z1111,Z1111⟩,⟨(R Z2217 u108 108),Z6682,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3100,(R (R Z7320 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4664 u112 112),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1380 91),Z5607,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2432 u103 103) u112 112),Z6824,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3276,Z7526,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z673 16),Z5054,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1526,Z5868,Z1526,Z1526⟩,⟨Z2639,Z6956,Z2639,Z2639⟩,⟨Z3550,Z7654,Z3550,Z3550⟩⟩,⟨⟨Z894,Z5180,Z894,Z894⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6258,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2858 u103 103),(R (R Z7082 u21 21) u85 85),(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3814,Z7852,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,Z5445,Z1158,Z1158⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6722,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3155,Z7343,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4911 u36 36) u100 100),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1397 27),(R (R (R Z5710 u36 36) u100 100) u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2523 121),Z6851,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3308 120),(R (R Z7572 u21 21) u85 85),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u74 Z714 74),(R Z5081 u112 112),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1544,Z6030,Z1544,Z1544⟩,⟨(R u120 Z2680 120),Z6977,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3603,Z7691,Z3603,Z3603⟩⟩,⟨⟨Z931,Z5221,Z931,Z931⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6426 u21 21) u85 85),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z2915 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1002,(R (R Z5330 u36 36) u100 100),Z1002,Z1002⟩,⟨(R u37 Z1974 37),Z6488,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),Z7134,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z175,Z4522,Z175,Z175⟩,⟨(R u120 Z1242 120),Z5478,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2342,Z6773,Z2342,Z2342⟩,⟨Z3202,Z7387,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4956 u36 36) u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1483,(R (R (R Z5768 u36 36) u100 100) u112 112),Z1483,Z1483⟩,⟨Z2574,Z6889,Z2574,Z2574⟩,⟨Z3382,(R (R Z7596 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨(R Z773 u80 80),Z5116,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),Z6114,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7005,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3665,Z7759,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1036,(R (R Z5379 u36 36) u100 100),Z1036,Z1036⟩,⟨(R u74 Z2150 74),Z6592,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2982 121),Z7169,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4588 u36 36) u100 100),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1344,(R (R Z5548 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2389,(R (R Z6807 u21 21) u85 85),Z2389,Z2389⟩,⟨Z3258,(R (R Z7499 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z621,(R (R (R Z5014 u36 36) u100 100) u112 112),Z621,Z621⟩,⟨Z1510,(R Z5799 u112 112),Z1510,Z1510⟩,⟨Z2593,Z6928,Z2593,Z2593⟩,⟨Z3475,(R (R Z7627 u21 21) u85 85),Z3475,Z3475⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z5156 u36 36) u100 100),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1653 u80 80),Z6154,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2827 u56 56),Z7034,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3754,Z7833,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4270,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1132,(R (R Z5421 u36 36) u100 100),Z1132,Z1132⟩,⟨Z2222,Z6698,Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R (R Z7327 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R Z4672 u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1384 91),(R Z5636 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2438,Z6829,Z2438,Z2438⟩,⟨(R Z3288 u56 56),Z7533,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z681,Z5061,Z681,Z681⟩,⟨Z1530,(R (R Z5978 u21 21) u85 85),Z1530,Z1530⟩,⟨Z2645,(R (R Z6960 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3566,Z7658,Z3566,Z3566⟩⟩,⟨⟨Z906,Z5191,Z906,Z906⟩,⟨(R (R Z1734 u36 36) u38 38),Z6354,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7086,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u85 85),Z5452,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2284 37),Z6729,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3172,Z7351,Z3172,Z3172⟩⟩,⟨⟨(R u74 Z498 74),Z4924,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),(R Z5718 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2537,Z6869,Z2537,Z2537⟩,⟨Z3326,(R (R Z7576 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u80 80),Z5087,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1549,Z6053,Z1549,Z1549⟩,⟨Z2688,Z6981,Z2688,Z2688⟩,⟨Z3616,Z7701,Z3616,Z3616⟩⟩,⟨⟨Z935,Z5247,Z935,Z935⟩,⟨(R u37 Z1880 37),(R (R Z6440 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1008,Z5341,Z1008,Z1008⟩,⟨(R u121 Z2102 121),Z6536,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),Z7141,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z191 u100 100),Z4550,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u120 (R u72 Z1247 72) 120),Z5487,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,⟨(R Z2351 u38 38),Z6778,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3206,Z7392,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z550 91),Z4960,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),(R (R (R Z5773 u36 36) u100 100) u112 112),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2581,Z6896,Z2581,Z2581⟩,⟨Z3388,(R (R Z7602 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5128 u36 36) u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1606,(R (R Z6120 u21 21) u85 85),Z1606,Z1606⟩,⟨(R u120 Z2781 120),Z7022,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3727,Z7766,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4210,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1040,Z5387,Z1040,Z1040⟩,⟨(R u74 Z2162 74),Z6600,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7307 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z300,Z4610,Z300,Z300⟩,⟨(R u74 Z1352 74),Z5587,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2405,(R (R Z6813 u21 21) u85 85),Z2405,Z2405⟩,⟨Z3263,Z7506,Z3263,Z3263⟩⟩,⟨⟨Z644,(R Z5022 u112 112),Z644,Z644⟩,⟨Z1514,(R Z5841 u112 112),Z1514,Z1514⟩,⟨Z2621,(R (R Z6946 u21 21) u85 85),Z2621,Z2621⟩,⟨Z3491,(R (R Z7632 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z840 1),Z5163,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1657 u80 80),Z6162,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2831 u56 56),(R (R Z7055 u21 21) u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3775,Z7838,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4304,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1140,Z5428,Z1140,Z1140⟩,⟨(R u44 Z2229 44),Z6710,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3136 121),(R (R Z7331 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z406,Z4728,Z406,Z406⟩,⟨(R u91 Z1389 91),Z5660,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u16 Z2445 16),Z6836,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u120 Z3292 120),Z7554,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z691,(R Z5066 u112 112),Z691,Z691⟩,⟨Z1535,Z5990,Z1535,Z1535⟩,⟨Z2651,(R (R Z6966 u21 21) u85 85),Z2651,Z2651⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩,⟨⟨Z914,(R (R Z5198 u36 36) u100 100),Z914,Z914⟩,⟨(R (R Z1761 u100 100) u102 102),Z6394,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7092,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4382 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,Z5461,Z1202,Z1202⟩,⟨(R u101 Z2304 101),Z6736,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3178,Z7358,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z503 74),(R Z4930 u112 112),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1424 91),(R Z5733 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2548,Z6873,Z2548,Z2548⟩,⟨Z3351,(R (R Z7582 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z731 16),Z5091,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1559 27),Z6062,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2703 37),Z6988,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3635,Z7721,Z3635,Z3635⟩⟩,⟨⟨(R u91 Z964 91),Z5267,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6454,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2935 121),Z7113,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R (R Z5363 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u44 Z2118 44),Z6558,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2974 121),Z7160,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4562 u36 36) u100 100) u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5493 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,Z6796,Z2374,Z2374⟩,⟨Z3211,Z7397,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z558 91),Z4976,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,(R (R Z5780 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2585,Z6918,Z2585,Z2585⟩,⟨Z3446,(R (R Z7619 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z5138 u36 36) u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1620 16),Z6129,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2788,Z7026,Z2788,Z2788⟩,⟨Z3743,Z7784,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4226 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z5401 u112 112),Z1107,Z1107⟩,⟨(R u44 Z2175 44),Z6664,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7314,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4638,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1371 27),Z5596,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2424,(R (R Z6817 u21 21) u85 85),Z2424,Z2424⟩,⟨Z3268,Z7516,Z3268,Z3268⟩⟩,⟨⟨Z668,(R Z5036 u112 112),Z668,Z668⟩,⟨Z1518,(R Z5850 u112 112),Z1518,Z1518⟩,⟨Z2627,Z6950,Z2627,Z2627⟩,⟨Z3512,Z7647,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z872 65),(R Z5172 u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6241 u21 21) u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2839 120),Z7059,(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3799,Z7842,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4326,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,(R Z5436 u112 112),Z1147,Z1147⟩,⟨(R u44 Z2236 44),Z6717,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3143 121),Z7338,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4906,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R (R Z5671 u36 36) u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6844,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨(R u120 Z3299 120),Z7566,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u74 Z704 74),Z5076,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1540,Z6022,Z1540,Z1540⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6970 u21 21) u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3589,Z7682,Z3589,Z3589⟩⟩,⟨⟨Z925,Z5211,Z925,Z925⟩,⟨(R Z1787 u36 36),(R (R Z6406 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2903 120),(R (R Z7096 u21 21) u85 85),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3839⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4418,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5465 u36 36) u100 100),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),Z6744,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3192,Z7365,Z3192,Z3192⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4942 u36 36) u100 100),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1428 91),Z5741,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2557,Z6878,Z2557,Z2557⟩,⟨Z3357,(R (R Z7586 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z761,Z5099,Z761,Z761⟩,⟨(R u27 Z1570 27),Z6084,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2734 101),Z6995,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3642,Z7736,Z3642,Z3642⟩⟩,⟨⟨(R u91 Z977 91),(R (R Z5276 u36 36) u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1902 101),Z6469,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),Z7118,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4078,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z992,Z5321,Z992,Z992⟩,⟨(R u37 Z1971 37),Z6482,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2944 121),Z7131,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4460,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u72 Z1239 72),(R (R Z5472 u36 36) u100 100),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2325,Z6767,Z2325,Z2325⟩,⟨Z3199,Z7384,Z3199,Z3199⟩⟩,⟨⟨Z512,Z4953,Z512,Z512⟩,⟨Z1470,(R (R Z5763 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2570,Z6883,Z2570,Z2570⟩,⟨Z3376,(R (R Z7593 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z770,(R Z5108 u112 112),Z770,Z770⟩,⟨(R u91 Z1586 91),Z6096,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2771,Z7000,Z2771,Z2771⟩,⟨Z3651,Z7755,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4162 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R (R (R Z5375 u36 36) u100 100) u112 112),Z1029,Z1029⟩,⟨(R u44 Z2131 44),Z6582,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2979 121),Z7166,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4580 u36 36) u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1329,(R (R (R Z5544 u36 36) u100 100) u112 112),Z1329,Z1329⟩,⟨(R (R Z2381 u102 102) u112 112),Z6804,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3247,(R (R Z7496 u21 21) u85 85),Z3247,Z3247⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z5002 u36 36) u100 100),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1507,(R Z5789 u112 112),Z1507,Z1507⟩,⟨Z2590,Z6923,Z2590,Z2590⟩,⟨Z3471,(R (R Z7624 u21 21) u85 85),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z5152 u36 36) u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1628,Z6136,Z1628,Z1628⟩,⟨(R Z2804 u102 102),Z7031,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3750,Z7789,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4254,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5416,Z1112,Z1112⟩,⟨(R Z2219 u108 108),Z6684,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3101 u108 108),(R (R Z7321 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4666 u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1381 91),(R (R Z5611 u36 36) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6825,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3277,Z7528,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z674 16),Z5055,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1527,Z5954,Z1527,Z1527⟩,⟨Z2641,Z6957,Z2641,Z2641⟩,⟨Z3551,Z7655,Z3551,Z3551⟩⟩,⟨⟨Z896,Z5181,Z896,Z896⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6270,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2887 120),Z7083,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4342 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1194,(R Z5447 u112 112),Z1194,Z1194⟩,⟨Z2276,Z6726,Z2276,Z2276⟩,⟨Z3158,Z7347,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z492 74),(R Z4914 u112 112),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1398 27),(R (R Z5714 u36 36) u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2525 121),Z6853,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3313 u112 112),(R (R Z7573 u21 21) u85 85),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u74 Z715 74),Z5082,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1546,Z6046,Z1546,Z1546⟩,⟨Z2682,Z6978,Z2682,Z2682⟩,⟨Z3613,Z7693,Z3613,Z3613⟩⟩,⟨⟨Z932,(R (R Z5225 u36 36) u100 100),Z932,Z932⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6428 u21 21) u85 85),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2924 57),(R (R Z7103 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4088,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1003,(R Z5333 u112 112),Z1003,Z1003⟩,⟨(R u57 Z2074 57),Z6526,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2950 57),Z7135,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4526 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u120 (R u72 Z1243 72) 120),Z5479,(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨Z2345,Z6774,Z2345,Z2345⟩,⟨Z3203,Z7388,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z544 91),Z4957,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1494 u85 85),(R (R (R Z5769 u36 36) u100 100) u112 112),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2577,Z6890,Z2577,Z2577⟩,⟨Z3384,(R (R Z7599 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5117 u36 36) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z6117 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),Z7006,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3670,Z7760,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4182,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R (R Z5380 u36 36) u100 100),Z1037,Z1037⟩,⟨(R u74 Z2152 74),Z6594,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7170,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u72 Z285 72),Z4592,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u74 Z1345 74),(R (R Z5550 u36 36) u100 100),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2392,(R (R Z6808 u21 21) u85 85),Z2392,Z2392⟩,⟨Z3259,(R (R Z7500 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z640,(R (R Z5018 u36 36) u100 100),Z640,Z640⟩,⟨Z1511,Z5805,Z1511,Z1511⟩,⟨Z2594,Z6929,Z2594,Z2594⟩,⟨Z3479,(R (R Z7629 u21 21) u85 85),Z3479,Z3479⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5158 u112 112),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1654,Z6155,Z1654,Z1654⟩,⟨(R Z2828 u56 56),Z7035,(R Z2828 u56 56),(R Z2828 u56 56)⟩,⟨Z3756,Z7834,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4276 u36 36) u100 100),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1137,(R Z5424 u112 112),Z1137,Z1137⟩,⟨(R u44 Z2224 44),Z6702,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3112 57),(R (R Z7328 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4700,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u91 Z1385 91),Z5641,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u16 Z2439 16),Z6830,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3289 u56 56),Z7534,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u16 Z685 16),Z5062,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1531,(R (R Z5980 u21 21) u85 85),Z1531,Z1531⟩,⟨Z2646,(R (R Z6961 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3568,Z7673,Z3568,Z3568⟩⟩,⟨⟨Z910,Z5193,Z910,Z910⟩,⟨(R (R Z1735 u36 36) u38 38),Z6362,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u120 Z2894 120),Z7089,(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4372,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1198 u85 85),(R (R Z5454 u36 36) u100 100),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2285 37),Z6730,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,Z7353,Z3173,Z3173⟩⟩,⟨⟨(R u74 Z499 74),Z4925,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1421 91),Z5720,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,Z6870,Z2541,Z2541⟩,⟨Z3331,(R (R Z7577 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z724,Z5088,Z724,Z724⟩,⟨Z1550,Z6055,Z1550,Z1550⟩,⟨(R u120 Z2691 120),Z6982,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3620,Z7718,Z3620,Z3620⟩⟩,⟨⟨Z936,(R (R Z5258 u36 36) u100 100),Z936,Z936⟩,⟨(R u37 Z1882 37),(R (R Z6442 u21 21) u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),Z7108,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4110,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,Z5346,Z1009,Z1009⟩,⟨(R u121 Z2106 121),Z6549,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7143,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4554 u36 36) u100 100),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5488 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2353 u38 38),(R (R Z6793 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3208,Z7393,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z554 91),Z4963,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),(R (R Z5774 u36 36) u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2582,Z6897,Z2582,Z2582⟩,⟨Z3390,(R (R Z7603 u21 21) u85 85),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z780 16),Z5129,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1609 16),Z6124,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u120 Z2783 120),Z7023,(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3729,Z7767,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4214 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,Z5388,Z1041,Z1041⟩,⟨(R u74 Z2163 74),Z6658,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7308,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4612,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u74 Z1353 74),(R (R Z5588 u36 36) u100 100),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2406,(R (R Z6814 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3264,Z7507,Z3264,Z3264⟩⟩,⟨⟨Z656,Z5026,Z656,Z656⟩,⟨Z1515,(R Z5844 u112 112),Z1515,Z1515⟩,⟨Z2623,Z6947,Z2623,Z2623⟩,⟨Z3495,Z7640,Z3495,Z3495⟩⟩,⟨⟨(R Z852 u21 21),Z5164,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R Z1658 u80 80),Z6165,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u120 Z2833 120),Z7056,(R u120 Z2833 120),(R u120 Z2833 120)⟩,⟨Z3784,Z7839,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4308,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1141,Z5430,Z1141,Z1141⟩,⟨(R u44 Z2230 44),Z6712,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3137 121),Z7333,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4732,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),Z5661,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2447 44),Z6837,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3294,Z7555,Z3294,Z3294⟩⟩,⟨⟨(R Z696 u10 10),Z5072,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1537,Z6014,Z1537,Z1537⟩,⟨Z2656,(R (R Z6967 u21 21) u85 85),Z2656,Z2656⟩,⟨Z3574,Z7678,Z3574,Z3574⟩⟩,⟨⟨Z916,(R Z5201 u112 112),Z916,Z916⟩,⟨(R Z1762 u100 100),Z6398,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7093,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4396 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5462,Z1203,Z1203⟩,⟨(R u101 Z2307 101),Z6737,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,Z7359,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z504 74),Z4935,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1425 91),(R Z5735 u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2551,Z6874,Z2551,Z2551⟩,⟨Z3352,(R (R Z7583 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z5092 u36 36) u100 100),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1560 27),Z6066,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2714 37),Z6989,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3637,Z7724,Z3637,Z3637⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z5269 u36 36) u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),Z6456,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),Z7114,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,(R Z5366 u112 112),Z1018,Z1018⟩,⟨(R u44 Z2119 44),Z6560,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2975 121),Z7162,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4564 u36 36) u100 100) u112 112),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5494,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6797,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3219,(R (R Z7489 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨Z565,(R Z4984 u112 112),Z565,Z565⟩,⟨Z1503,(R (R Z5782 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2586,(R (R Z6919 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3454,(R (R Z7620 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u16 Z787 16),(R Z5141 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1621,Z6130,Z1621,Z1621⟩,⟨(R u120 Z2790 120),Z7027,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3745,Z7785,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z5402 u112 112),Z1108,Z1108⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨(R u44 Z3069 44),Z7315,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u72 Z331 72),Z4646,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1377 27),(R Z5601 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,Z6819,Z2427,Z2427⟩,⟨Z3270,Z7519,Z3270,Z3270⟩⟩,⟨⟨Z669,(R Z5039 u112 112),Z669,Z669⟩,⟨Z1519,(R Z5851 u112 112),Z1519,Z1519⟩,⟨Z2630,Z6953,Z2630,Z2630⟩,⟨Z3545,Z7648,Z3545,Z3545⟩⟩,⟨⟨(R Z878 u85 85),(R Z5175 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6242 u21 21) u85 85),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u120 Z2841 120),Z7064,(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3810,Z7846,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5440,Z1148,Z1148⟩,⟨(R u44 Z2239 44),(R (R Z6718 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3144 121),Z7339,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4908,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1394,(R Z5691 u112 112),Z1394,Z1394⟩,⟨(R u57 Z2490 57),Z6845,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3301 120),(R (R Z7567 u21 21) u85 85),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z705,Z5077,Z705,Z705⟩,⟨Z1541,Z6024,Z1541,Z1541⟩,⟨(R u120 Z2674 120),Z6972,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3591,Z7683,Z3591,Z3591⟩⟩,⟨⟨Z927,Z5214,Z927,Z927⟩,⟨(R Z1788 u36 36),(R (R Z6410 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7097 u21 21) u85 85),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4420,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z5466 u36 36) u100 100) u112 112),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),Z6746,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3193,Z7367,Z3193,Z3193⟩⟩,⟨⟨(R u74 Z508 74),Z4943,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1429 91),Z5750,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2558,Z6879,Z2558,Z2558⟩,⟨Z3359,(R (R Z7587 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z763,Z5100,Z763,Z763⟩,⟨(R u27 Z1572 27),Z6086,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2738 101),Z6996,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3644,Z7737,Z3644,Z3644⟩⟩,⟨⟨(R u91 Z980 91),(R Z5297 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z6471,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2940 121),Z7119,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z3935 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4082 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z995,Z5324,Z995,Z995⟩,⟨(R u37 Z1972 37),Z6484,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2945 121),Z7132,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4514 u36 36) u100 100),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u120 Z1240 120),Z5473,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2329,Z6768,Z2329,Z2329⟩,⟨Z3200,Z7385,Z3200,Z3200⟩⟩,⟨⟨(R u27 Z524 27),Z4954,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1476,(R (R Z5765 u36 36) u100 100),Z1476,Z1476⟩,⟨Z2571,Z6885,Z2571,Z2571⟩,⟨Z3378,(R (R Z7594 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨(R Z771 u80 80),Z5113,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),Z6098,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7003,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3661,Z7756,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4164 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R (R Z5376 u36 36) u100 100),Z1031,Z1031⟩,⟨(R Z2142 u10 10),Z6586,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2980 121),Z7167,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4582 u36 36) u100 100),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1330 u10 10),(R (R Z5545 u36 36) u100 100),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2382,Z6805,Z2382,Z2382⟩,⟨Z3251,(R (R Z7497 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5005 u112 112),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1508,Z5793,Z1508,Z1508⟩,⟨Z2591,Z6926,Z2591,Z2591⟩,⟨Z3472,(R (R Z7625 u21 21) u85 85),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z5154 u36 36) u100 100),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1636,Z6152,Z1636,Z1636⟩,⟨Z2806,Z7032,Z2806,Z2806⟩,⟨Z3752,Z7790,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4256,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨(R Z2220 u108 108),Z6690,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3102 u108 108),(R (R Z7322 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4668 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1382 91),(R (R Z5615 u36 36) u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2434 u103 103),Z6826,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3280,Z7529,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z675 16),Z5056,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1528,Z5958,Z1528,Z1528⟩,⟨Z2642,Z6958,Z2642,Z2642⟩,⟨Z3563,Z7656,Z3563,Z3563⟩⟩,⟨⟨Z898,Z5182,Z898,Z898⟩,⟨Z1712,(R (R Z6350 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7084,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4344 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1195 u85 85),Z5448,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2278 37),Z6727,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3161,Z7349,Z3161,Z3161⟩⟩,⟨⟨(R u74 Z496 74),Z4918,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1399 27),(R (R Z5715 u36 36) u100 100),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2529 121),Z6854,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R (R Z7574 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z716 74),Z5083,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1547,(R (R Z6050 u21 21) u85 85),Z1547,Z1547⟩,⟨(R u120 Z2684 120),Z6979,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3614,Z7694,Z3614,Z3614⟩⟩,⟨⟨Z933,(R Z5228 u112 112),Z933,Z933⟩,⟨(R Z1815 u100 100),(R (R Z6434 u21 21) u85 85),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2929 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4094 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,Z5334,Z1005,Z1005⟩,⟨(R u121 Z2093 121),Z6533,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2952 57),Z7136,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z181,Z4542,Z181,Z181⟩,⟨(R u72 Z1244 72),(R Z5481 u112 112),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2348,Z6776,Z2348,Z2348⟩,⟨Z3204,Z7389,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z546 91),Z4958,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1495 u85 85),(R (R (R Z5771 u36 36) u100 100) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2579,Z6891,Z2579,Z2579⟩,⟨Z3385,(R (R Z7600 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R Z775 u80 80),Z5126,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z6118 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7007,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3713,Z7761,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4198,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z5381 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2160,Z6596,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7171,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4594 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u74 Z1347 74),(R Z5552 u112 112),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2401,(R (R Z6809 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3260,Z7502,Z3260,Z3260⟩⟩,⟨⟨Z642,(R (R Z5020 u36 36) u100 100),Z642,Z642⟩,⟨Z1512,(R Z5820 u112 112),Z1512,Z1512⟩,⟨Z2600,Z6930,Z2600,Z2600⟩,⟨Z3483,(R (R Z7630 u21 21) u85 85),Z3483,Z3483⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5159,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1655 u80 80),Z6156,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2829 u56 56),Z7036,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3757,Z7835,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4286 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5425,Z1138,Z1138⟩,⟨(R u44 Z2226 44),Z6704,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z3118 57),(R (R Z7329 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4724,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u91 Z1387 91),(R (R Z5653 u36 36) u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2441 44),Z6833,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3290 u56 56),Z7538,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u16 Z686 16),(R (R Z5063 u36 36) u100 100),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1533,Z5982,Z1533,Z1533⟩,⟨Z2647,(R (R Z6962 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3569,Z7674,Z3569,Z3569⟩⟩,⟨⟨Z911,Z5195,Z911,Z911⟩,⟨(R Z1737 u38 38),Z6378,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7090,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4378,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,Z5456,Z1199,Z1199⟩,⟨(R u37 Z2290 37),Z6734,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3174,Z7356,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z500 74),Z4926,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1422 91),Z5727,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2542,Z6871,Z2542,Z2542⟩,⟨Z3339,(R (R Z7578 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u16 Z726 16),Z5089,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1551,Z6056,Z1551,Z1551⟩,⟨(R Z2697 u100 100),Z6983,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3632,Z7719,Z3632,Z3632⟩⟩,⟨⟨(R u27 Z941 27),(R Z5261 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),(R (R Z6444 u21 21) u85 85),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),Z7109,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1011,Z5352,Z1011,Z1011⟩,⟨Z2112,Z6551,Z2112,Z2112⟩,⟨(R u57 Z2956 57),Z7144,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4556 u36 36) u100 100),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5491 u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2355 u38 38),Z6794,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3209,Z7395,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z555 91),Z4964,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,(R (R Z5776 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2583,Z6898,Z2583,Z2583⟩,⟨Z3441,(R (R Z7604 u21 21) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u16 Z781 16),(R Z5131 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1614 16),Z6126,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2784,Z7024,Z2784,Z2784⟩,⟨Z3732,Z7768,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4216 u36 36) u100 100),Z35,Z35⟩,⟨Z1095,(R Z5397 u112 112),Z1095,Z1095⟩,⟨(R Z2164 u108 108),Z6660,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7310,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4614,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1355,(R Z5591 u112 112),Z1355,Z1355⟩,⟨Z2420,(R (R Z6815 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3265,Z7509,Z3265,Z3265⟩⟩,⟨⟨Z665,(R Z5029 u112 112),Z665,Z665⟩,⟨Z1516,(R Z5845 u112 112),Z1516,Z1516⟩,⟨Z2624,Z6948,Z2624,Z2624⟩,⟨Z3496,Z7643,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z859 65),(R Z5165 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6166,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2834 120),Z7057,(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3786,Z7840,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u85 85),Z5431,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2233 44),Z6713,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3138 121),Z7334,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4904,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),Z5662,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6842,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨(R u120 Z3295 120),Z7559,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u74 Z702 74),Z5073,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1538,Z6016,Z1538,Z1538⟩,⟨Z2662,(R (R Z6968 u21 21) u85 85),Z2662,Z2662⟩,⟨Z3575,Z7679,Z3575,Z3575⟩⟩,⟨⟨Z921,Z5202,Z921,Z921⟩,⟨(R Z1763 u102 102),(R (R Z6402 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7094,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,Z3835⟩⟩,⟨⟨⟨Z139,Z4410,Z139,Z139⟩,⟨Z1206,Z5463,Z1206,Z1206⟩,⟨(R u101 Z2310 101),Z6738,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3182,Z7360,Z3182,Z3182⟩⟩,⟨⟨(R u74 Z505 74),Z4937,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u91 Z1426 91),(R Z5736 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2553,Z6875,Z2553,Z2553⟩,⟨Z3353,(R (R Z7584 u21 21) u85 85),Z3353,Z3353⟩⟩,⟨⟨Z739,Z5093,Z739,Z739⟩,⟨(R u27 Z1565 27),Z6068,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2729 101),Z6990,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3639,Z7728,Z3639,Z3639⟩⟩,⟨⟨(R u91 Z970 91),(R (R (R Z5270 u36 36) u100 100) u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1899 101),Z6458,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2937 121),Z7115,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4150 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1026,Z5367,Z1026,Z1026⟩,⟨Z2122,Z6562,Z2122,Z2122⟩,⟨(R u121 Z2976 121),Z7163,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4566 u36 36) u100 100),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5496,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6800,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3233,(R (R Z7491 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z570 16),Z4988,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1504,(R (R Z5786 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2587,Z6920,Z2587,Z2587⟩,⟨Z3463,(R (R Z7621 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z789 16),Z5146,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1622 16),Z6131,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u120 Z2792 120),Z7028,(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3746,Z7786,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4242,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,Z5405,Z1109,Z1109⟩,⟨Z2211,Z6668,Z2211,Z2211⟩,⟨Z3074,Z7317,Z3074,Z3074⟩⟩,⟨⟨(R u72 Z334 72),(R Z4656 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1378 91),Z5605,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2429 u103 103) u112 112),Z6820,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3271,Z7520,Z3271,Z3271⟩⟩,⟨⟨Z670,(R Z5040 u112 112),Z670,Z670⟩,⟨Z1521,(R Z5852 u112 112),Z1521,Z1521⟩,⟨Z2632,Z6954,Z2632,Z2632⟩,⟨Z3546,Z7649,Z3546,Z3546⟩⟩,⟨⟨Z883,(R Z5176 u112 112),Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6246,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2845,Z7065,Z2845,Z2845⟩,⟨Z3811,Z7848,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4330 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,Z5441,Z1155,Z1155⟩,⟨(R u44 Z2242 44),Z6719,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3149 121),Z7340,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4909,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),Z5696,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2516 121),Z6846,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3303,(R (R Z7568 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z706,(R (R Z5078 u36 36) u100 100),Z706,Z706⟩,⟨Z1542,Z6026,Z1542,Z1542⟩,⟨Z2677,Z6973,Z2677,Z2677⟩,⟨Z3596,Z7685,Z3596,Z3596⟩⟩,⟨⟨Z929,(R Z5215 u112 112),Z929,Z929⟩,⟨Z1811,(R (R Z6414 u21 21) u85 85),Z1811,Z1811⟩,⟨(R u120 (R u104 Z2905 104) 120),(R (R Z7098 u21 21) u85 85),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4432 u36 36) u100 100),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5468 u36 36) u100 100),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z6747,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3194,Z7368,Z3194,Z3194⟩⟩,⟨⟨(R u74 Z509 74),(R Z4945 u112 112),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1430 91),Z5752,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2559,Z6880,Z2559,Z2559⟩,⟨Z3372,(R (R Z7588 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z765,Z5101,Z765,Z765⟩,⟨(R u91 Z1580 91),Z6090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2740 101),Z6997,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3645,Z7738,Z3645,Z3645⟩⟩,⟨⟨(R u91 Z982 91),Z5316,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z6472,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z7122,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29663 ok29663)
