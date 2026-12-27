import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 122059079008326) (lf 57349)) (node (lf 11745435815) (lf 1144021519279570988) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747592) (lf 9150593959243499175976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835899593) (lf 1112519965414375528) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1138699) (lf 3162443) (lf 8191345269503022563398) (lf 1138699)) (node (lf 61027123585039) (lf 123158725681248) (lf 61027123585039) (lf 61027123585039)) (node (lf 6241820741) (lf 1008916280176803898) (lf 6241820741) (lf 6241820741)) (node (lf 62129856946281) (lf 9445372553860781031436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 1135043458626453624) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 9150621013826612281444) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034793) (lf 9445471634152094990350) (lf 8658034793) (lf 8658034793))) (node (node (lf 14966579343) (lf 1116978478823964700) (lf 14966579343) (lf 14966579343)) (node (lf 8523358271) (lf 8264979100320919928860) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 2023492) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985951) (lf 846766893926006820) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1204363) (lf 3326235) (lf 127558247841886) (lf 1204363)) (node (lf 92919941079177) (lf 954870335466537012) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794187) (lf 8412553061706957799468) (lf 1794187) (lf 1794187)) (node (lf 7449960491) (lf 8707502788712033533960) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907278172292) (lf 3244381) (lf 8560289163674697580624) (lf 774704907278172292)) (node (lf 1466531) (lf 1035944475614822484) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 1116998268758130752) (lf 122609976631495) (lf 122609976631495)) (node (lf 958563) (lf 846753699786473484) (lf 958563) (lf 958563))) (node (node (lf 85232590831888008332066826) (lf 774702708119928856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026797) (lf 7084360455804573614104) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232909938719) (lf 1112516660436992008) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599003) (lf 8560136005003482988558) (lf 16980599003) (lf 16980599003))) (node (node (lf 15101075613) (lf 954870333990141982) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 1144024266984898588) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304034852) (lf 15570108467) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70927023808625) (lf 990882084149559332) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 565253) (lf 3309867) (lf 8781541995173441486908) (lf 565253)) (node (lf 58827026554915) (lf 963877535123947578) (lf 58827026554915) (lf 58827026554915)) (node (lf 16040730831) (lf 9371954890327439704108) (lf 16040730831) (lf 16040730831)) (node (lf 13429734148749317144620) (lf 130851011411976) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171593) (lf 3539303) (lf 1171593) (lf 1171593)) (node (lf 1515699) (lf 1144031966183538774) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 1135030264822464608) (lf 6510256153) (lf 6510256153)) (node (lf 1728691) (lf 8560136003903971360780) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569883) (lf 83572212760600) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810925) (lf 9150593950447406153752) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 16577052686) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 8781650056275731136526) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29140078370853) (lf 109964250382376) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9372062967922403770396) (lf 581699) (lf 581699)) (node (lf 57731273252903) (lf 135802974158916) (lf 57731273252903) (lf 57731273252903)) (node (lf 116061638510497148122693696) (lf 15972810794) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 1044956066809086020) (lf 11208351879)) (node (lf 59926403915789) (lf 963877535526600768) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448521) (lf 8265006135112823734324) (lf 14027448521) (lf 14027448521)) (node (lf 69826438291503) (lf 8560280116893024223240) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704491027) (lf 3424627) (lf 5704491027) (lf 5704491027)) (node (lf 4362543157) (lf 1117018065000661092) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 9150593983432754987092) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8560280119092047478796) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651873420) (lf 878304192388087836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557073053) (lf 7084324429206577840156) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450695248) (lf 417834) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664527069) (lf 846761396904886298) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499013) (lf 864785695783780396) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 954873083440300072) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 1112510067527876678) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162371) (lf 114361826410556) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286727) (lf 3211535) (lf 140750776959046) (lf 286727)) (node (lf 11745419399) (lf 963865987097739310) (lf 11745419399) (lf 11745419399)) (node (lf 647235) (lf 1035920280788975656) (lf 647235) (lf 647235)) (node (lf 1117020816129425608) (lf 76974940848136) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 352267) (lf 3293515) (lf 8560289158177139441734) (lf 352267)) (node (lf 104465350049934) (lf 13422911600) (lf 104465350049934) (lf 104465350049934)) (node (lf 696389) (lf 9298167921729048674362) (lf 696389) (lf 696389)) (node (lf 62129856913489) (lf 7305604284502109274124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 204809) (lf 3539327) (lf 204809) (lf 204809)) (node (lf 94905178124558541550665754) (lf 1144052856904466556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520916) (lf 1144050653250650224) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141303956185273) (lf 103363622961166) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592719) (lf 1144000076588236828) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 7822284264148849655836) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 13959299123) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 108862657576996) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597587) (lf 3490079) (lf 129757942218856) (lf 1597587)) (node (lf 128105521160357) (lf 1026927929504596020) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 9298023798844391161900) (lf 5436465223) (lf 5436465223)) (node (lf 16040943843) (lf 7305604282303086018568) (lf 16040943843) (lf 16040943843))) (node (node (lf 43433863667727) (lf 3211615) (lf 9445777915210640457808) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 1117009268907638868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 9372062987713613070400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056437) (lf 9395798028) (lf 2056437) (lf 2056437))) (node (node (lf 120407060603027) (lf 837753102903230488) (lf 120407060603027) (lf 120407060603027)) (node (lf 33539064504349) (lf 954873082366558232) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 9396215820) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816699) (lf 1044913185855406094) (lf 17114816699) (lf 17114816699))) (node (node (lf 1843393) (lf 1008913529518686238) (lf 1843393) (lf 1843393)) (node (lf 11806492703664705601592) (lf 1008892085954936860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134706081112293) (lf 16577822828) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023743041) (lf 8117459195324550135844) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 999907975236206660) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 1026927929907249210) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893165199) (lf 9372062976718496792620) (lf 13893165199) (lf 13893165199)) (node (lf 130307900350637) (lf 891787497708224520) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14026907785) (lf 3309933) (lf 14026907785) (lf 14026907785)) (node (lf 2023609) (lf 123154631360608) (lf 2023609) (lf 2023609)) (node (lf 1549291054145634328) (lf 1117018065336205412) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8121131109) (lf 1062926485121695756) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569869) (lf 1135014318682636312) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 9150296715071022415900) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 12013748250) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768237) (lf 738675005847797786) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274378863047984037892) (lf 1008898684836642856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 1144024267119116318) (lf 1859779) (lf 1859779)) (node (lf 128108608643271) (lf 122057803939908) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969569) (lf 120952453627946) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 1062971565098647620) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1026927930309902400) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1008916279774150708) (lf 6107619411) (lf 6107619411)) (node (lf 110621361578709332299202606) (lf 9445777875628221857800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704687645) (lf 3408249) (lf 5704687645) (lf 5704687645)) (node (lf 8120705081) (lf 1144039662764933220) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 9372062998708729348180) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 8560289126291302236172) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636696870927) (lf 109964250284060) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971869) (lf 7822203199355556839452) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 12013043754) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345131228) (lf 999883785980379162) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6641602578041397330052) (lf 954857688331354156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 109962437984296) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500754985) (lf 990906279244038224) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293443) (lf 130854501072956) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 129756331606096) (lf 1138821)) (node (lf 1384489) (lf 107214061568046) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063621130) (lf 6862999537914772619308) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1117020815994978472) (lf 8190984947447971807240) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1155085) (lf 3244369) (lf 8781695123058330501190) (lf 1155085)) (node (lf 1071961176664227982) (lf 138551888011388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 109964048597056) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186193) (lf 8559982881516640485388) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1269787) (lf 86870747275294) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 900812294651707416) (lf 138001528610971) (lf 138001528610971)) (node (lf 1135030266232471708) (lf 806221308240166920) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1121531563521933496) (lf 120955809267726) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15100797081) (lf 810734803673841694) (lf 15100797081) (lf 15100797081)) (node (lf 12953575599) (lf 9298023790048298139676) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 14764703795) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099733975230) (lf 127554355527716) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3375401) (lf 140753461313646) (lf 872488965)) (node (lf 1044936279962468516) (lf 1135006071473012788) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6375989319) (lf 1035937877001551916) (lf 6375989319) (lf 6375989319)) (node (lf 62129722712165) (lf 103363220307976) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9961593105864873598986) (lf 3391845) (lf 9445777921807710224476) (lf 9961593105864873598986)) (node (lf 9002857885867424759972) (lf 1008923977362178134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1117009269243183188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 122055186694156) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 954846693215076376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1144024266716463128) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162911) (lf 135799081828364) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 9445624756539425865742) (lf 2072701) (lf 2072701))) (node (node (lf 2886000675) (lf 1116999920575774750) (lf 2886000675) (lf 2886000675)) (node (lf 12953575613) (lf 1026906484464451612) (lf 12953575613) (lf 12953575613)) (node (lf 1099008067021611234) (lf 17181335680) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590849) (lf 12616957994) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 1153030364848504900) (lf 4764803079)) (node (lf 33538124898341) (lf 1116999922454822970) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 1008901981559586862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307833233580) (lf 1062924286098440200) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 1135030260728823904) (lf 1564839) (lf 1564839)) (node (lf 6376087579) (lf 1144040762612105318) (lf 6376087579) (lf 6376087579)) (node (lf 8389566549) (lf 8191246158425383026700) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345243) (lf 878294296783290396) (lf 14832345243) (lf 14832345243)) (node (lf 103916399665309) (lf 900812294920142876) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329693) (lf 135800021352474) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067180221) (lf 108861986488346) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499043) (lf 107213658914856) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940565910645915652) (lf 8486276985408123666472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526599) (lf 127551335628868) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751809) (lf 1044943972181000234) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1188972293469052932) (lf 3293509) (lf 1071984262045827140) (lf 1188972293469052932)) (node (lf 129753983254668) (lf 1116998270033264704) (lf 129753983254668) (lf 129753983254668)) (node (lf 14295916691) (lf 1008905280094470196) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 78074720927756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 1144040762276560998) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 1144031961552912470) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 8781695091172493295628) (lf 1040503) (lf 1040503))) (node (node (lf 10551960982613777367054) (lf 963877533110681628) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401697948) (lf 900818891990007836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101305041) (lf 122052099334186) (lf 15101305041) (lf 15101305041)) (node (lf 9335178535360133824700) (lf 8191291202118238208026) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 1026915282369413164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 7896161319033439420456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 1153035865829670992) (lf 66528037642281) (lf 66528037642281)) (node (lf 3383707) (lf 14764703812) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 127558113624156) (lf 1138823)) (node (lf 57728185999369) (lf 837768496066019380) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695883) (lf 9297969755648862617644) (lf 1695883) (lf 1695883)) (node (lf 8255283307) (lf 9445363544462503018504) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206988891270258698) (lf 3211609) (lf 8560280156475442823248) (lf 1206988891270258698)) (node (lf 417827) (lf 1008922874092453972) (lf 417827) (lf 417827)) (node (lf 134155184283858) (lf 1008911877164236864) (lf 134155184283858) (lf 134155184283858)) (node (lf 13577380161132323242064) (lf 7674584201973245181964) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 50031738724379) (lf 702645114081869848) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450842) (lf 8264916047727113371672) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701911) (lf 9127780360) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 130851414065166) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286297) (lf 878307491057238046) (lf 1286297) (lf 1286297)) (node (lf 12819325087) (lf 1026930676673052700) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 14898937907) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841401) (lf 7305757420083579682852) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 106501) (lf 3522857) (lf 1071960072789721148) (lf 106501)) (node (lf 1044936279962452104) (lf 878307492936286266) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6375989263) (lf 8265096202707324796972) (lf 6375989263) (lf 6375989263)) (node (lf 62129722662957) (lf 120955406614536) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7600842271574514024582) (lf 3359079) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 516153) (lf 117657073221718) (lf 516153) (lf 516153)) (node (lf 8120967255) (lf 1144031966519083094) (lf 8120967255) (lf 8120967255)) (node (lf 2056403) (lf 140746884644876) (lf 2056403) (lf 2056403))) (node (node (lf 4093878299) (lf 1008913529116033048) (lf 4093878299) (lf 4093878299)) (node (lf 35738221912093) (lf 9150539907251877609496) (lf 35738221912093) (lf 35738221912093)) (node (lf 122610245099679) (lf 1044933529236733964) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 8560280120191559106574) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1017911383462019235) (lf 878300894658461736) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17248559289) (lf 1116978477548830748) (lf 17248559289) (lf 17248559289)) (node (lf 1099008066820260004) (lf 135802303053884) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089889) (lf 14764703786) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 1062963868517138500) (lf 9597689991)) (node (lf 59927477723179) (lf 109964048818240) (lf 59927477723179) (lf 59927477723179)) (node (lf 184725470322766) (lf 8264979113515059462196) (lf 184725470322766) (lf 184725470322766)) (node (lf 1957999) (lf 9445624753240890982408) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3506545) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 1035953271707844708) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 1144052857240010876) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 8191291194421656813580) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861581) (lf 878297595318222876) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021021) (lf 756690506821730332) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 846775147242684452) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719037) (lf 127553684439066) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 95119098552453) (lf 1144021519011135528) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736546106338197510) (lf 810740299420041256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 130853897093188) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124410560) (lf 999920069864292394) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13490135177) (lf 3227975) (lf 8191291226307494019142) (lf 13490135177)) (node (lf 25841409253391) (lf 1144019867797536832) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 1144013269855240244) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1076488969238724782) (lf 8190993956846249820172) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 138551552344176) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 9298276029010826690656) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 7305604285601620901902) (lf 2089207) (lf 2089207))) (node (node (lf 14966579355) (lf 1026927927893983260) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 9297969746852769595420) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 12617932860) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 8707854079378573721626) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3154452519) (lf 107213927350316) (lf 3154452519) (lf 3154452519)) (node (lf 128106595147913) (lf 8265105207707556298792) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659625) (lf 1112516666074136668) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326217) (lf 15972810820) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 127556637229126) (lf 286725)) (node (lf 15503532199) (lf 878304193596047406) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325832) (lf 8486529186987256873000) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 1153057309863182440) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 106507) (lf 3195211) (lf 8560280150977884684358) (lf 106507)) (node (lf 11142328850567594852390) (lf 125357748478052) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852499029) (lf 1135017069743407162) (lf 7852499029) (lf 7852499029)) (node (lf 70926084202605) (lf 84671790792716) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 1144050654123114616) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 1117018059967430756) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 9529802766) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966841503) (lf 1116999920441557020) (lf 14966841503) (lf 14966841503)) (node (lf 4228341807) (lf 9150422815860589019164) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 13288128563) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887647) (lf 90164517224484) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335435) (lf 3490077) (lf 129757271130206) (lf 1335435)) (node (lf 128104447402149) (lf 963877534721294388) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925259) (lf 837764096207568940) (lf 1925259) (lf 1925259)) (node (lf 16040960235) (lf 9445372551661757775880) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3277149) (lf 8707863116264642429008) (lf 1171471)) (node (lf 1466515) (lf 116557561593940) (lf 1466515) (lf 1466515)) (node (lf 122609976631447) (lf 1135012667536048192) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007715) (lf 76970377691148) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957988797898440714) (lf 878296495538143256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 900818891721572376) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 1112473779751305228) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 891790796243107854) (lf 16980598971) (lf 16980598971))) (node (node (lf 1581209) (lf 963857191004717086) (lf 1581209) (lf 1581209)) (node (lf 1581121) (lf 8265105201110486532124) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 15570722920) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 999889283538518052) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 8560280145480326545468) (lf 4630814725)) (node (lf 58827831894059) (lf 1008908580441292858) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448463) (lf 1026915280557473836) (lf 14027448463) (lf 14027448463)) (node (lf 13429788193594314407980) (lf 140746616209416) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14026924169) (lf 3309929) (lf 14026924169) (lf 14026924169)) (node (lf 1564857) (lf 1026943869671735392) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 1144037464077221984) (lf 8120868889) (lf 8120868889)) (node (lf 9224480056518695862450) (lf 936825693676273676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093878285) (lf 107212585173016) (lf 4093878285) (lf 4093878285)) (node (lf 68723570810909) (lf 7822131141761518780444) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 891811142040076302) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658288700) (lf 9445777878926756741134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528357437477) (lf 954855489308098600) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 9372080982320913285148) (lf 680003) (lf 680003)) (node (lf 108203214782563847118798918) (lf 114361222430788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304359002361) (lf 17180917802) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 1062970465587003460) (lf 13355835527)) (node (lf 59927477723149) (lf 1008911878976176192) (lf 59927477723149) (lf 59927477723149)) (node (lf 15101206729) (lf 864790092018352180) (lf 15101206729) (lf 15101206729)) (node (lf 110621361578709332567834702) (lf 9445723832432693313544) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3557007385) (lf 3473779) (lf 3557007385) (lf 3557007385)) (node (lf 8120639541) (lf 1135032459752079460) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 9298167936022699835476) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 8707854071681992327180) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302559) (lf 864776899690758172) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 900814493943431196) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212113) (lf 1466410) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527037) (lf 8117414153830718210074) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 1008916278968844328) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273498665) (lf 1112511167039520838) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195139) (lf 120958896275516) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 120960238452816) (lf 286739)) (node (lf 15503581351) (lf 1008901983371526190) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 9150620980841263448104) (lf 745551) (lf 745551)) (node (lf 1117020816129425576) (lf 630578719186059272) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1155211) (lf 3342667) (lf 8707863110767084290118) (lf 1155211)) (node (lf 130854635823270) (lf 13423370352) (lf 130854635823270) (lf 130854635823270)) (node (lf 64327672045637) (lf 1135009369001164858) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084202577) (lf 7674539165976971395084) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10268893321) (lf 3309953) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559963) (lf 5829873772398985314328) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008927827197329564) (lf 1144052852273938544) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315284712) (lf 9530015758) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140077751713934) (lf 1144021518205829148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 8265006121918684200988) (lf 8523341871) (lf 8523341871)) (node (lf 59930162520133) (lf 13960110160) (lf 59930162520133) (lf 59930162520133)) (node (lf 140203773386943) (lf 114360215797796) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3178789) (lf 130857453863016) (lf 1597603)) (node (lf 128104447385737) (lf 1035935128759353396) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 954873083708735532) (lf 6376005711) (lf 6376005711)) (node (lf 16846282987) (lf 90169080578056) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 8560289170271767347292) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 1135023663659057236) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 9372081002112122585152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007267) (lf 108861046964236) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 878304192119652376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860085) (lf 963880281621315608) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 16577036300) (lf 123710025195735) (lf 123710025195735)) (node (lf 16846250171) (lf 1062927584633323534) (lf 16846250171) (lf 16846250171))) (node (node (lf 1008911880251736216) (lf 1026907585788018718) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1441222253865320508) (lf 9150593952646429409308) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 130307766132901) (lf 15972810803) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023611969) (lf 8191246171619522560036) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 90169349832837) (lf 3424565) (lf 1044943972181000260) (lf 90169349832837)) (node (lf 90068884532266470469812234) (lf 1035935129162006586) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040845519) (lf 837765195719196718) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639725) (lf 936823494653018120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712269) (lf 3162479) (lf 1712269) (lf 1712269)) (node (lf 1564851) (lf 123158389456992) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 1144039663100477540) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 1152998479011282956) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478164998020038606860) (lf 1144021517937393688) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557187741) (lf 9371657643955939688476) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 10335739930) (lf 1843297) (lf 1843297)) (node (lf 141304224768221) (lf 10335109146) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044026257412) (lf 1008913530189774888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221260487139394) (lf 1008893185466564638) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407277777095) (lf 135804584968260) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969537) (lf 127550328700970) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1071978764487606340) (lf 1122313)) (node (lf 130304812884109) (lf 1035935129564659776) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107586579) (lf 109963243290676) (lf 6107586579) (lf 6107586579)) (node (lf 140203773485287) (lf 5682236762817187397644) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182981046451145162756) (lf 3424633) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3825541145) (lf 126456924340326) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 1008923971792142422) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 8707863078881247084556) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882915343) (lf 954848892238331932) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 8264925057125391384604) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321425) (lf 16576446506) (lf 15101321425) (lf 15101321425)) (node (lf 9445872513900345131196) (lf 1044919782925172762) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113757855906) (lf 954870334929666092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489772093634) (lf 1117002670025932840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642341) (lf 1044949474772582480) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 140750105870396) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 130855843250256) (lf 1204357)) (node (lf 22542605918217) (lf 1116999921649516590) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695939) (lf 7084360466799689891884) (lf 1695939) (lf 1695939)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3260753) (lf 9445777909713082318918) (lf 9887652997285959254020)) (node (lf 1466419) (lf 138551888470140) (lf 1466419) (lf 1466419)) (node (lf 14765695186) (lf 1117002671636545600) (lf 14765695186) (lf 14765695186)) (node (lf 70926084153425) (lf 9445426597056309575692) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 17044376608787) (lf 102263910064186) (lf 17044376608787) (lf 17044376608787)) (node (lf 855787295844221082) (lf 8264898033328603856920) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 74770213584904) (lf 1826911) (lf 1826911)) (node (lf 1153058410315186360) (lf 122055320911886) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1581215) (lf 878300893987373086) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 954873082634993692) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 14765416540) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881518900173848766) (lf 129753378816036) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 73733) (lf 3408169) (lf 891816085010546748) (lf 73733)) (node (lf 1044928033423917192) (lf 1135014320561684532) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 109962706419756) (lf 7449731143) (lf 7449731143)) (node (lf 62129722712109) (lf 9127362568) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 81605370723245044522893318) (lf 3424613) (lf 9445777922907221852254) (lf 81605370723245044522893318)) (node (lf 1098981675520925874) (lf 1026938372113596502) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510272597) (lf 1144030867007455316) (lf 6510272597) (lf 6510272597)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 954870333587488792) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 7896161310237346398232) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862863) (lf 1112497969007476748) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889607277) (lf 8560226076996030562318) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 11208532131) (lf 1134993976845107230) (lf 11208532131) (lf 11208532131)) (node (lf 17248559295) (lf 9150611967044938924060) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041039229092) (lf 17180917879) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889525345) (lf 557098) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 990906273405468740) (lf 1543626759)) (node (lf 24741897609229) (lf 1135009370007896122) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1035923579323858990) (lf 1712209) (lf 1712209)) (node (lf 138554371817644) (lf 8117459179931387346952) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 221203) (lf 3408241) (lf 221203) (lf 221203)) (node (lf 1564823) (lf 1135030264486920288) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 136352864600176) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 8560181039900245147660) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186381) (lf 774704907143184412) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021045) (lf 8264898035527627112476) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 936847139119169562) (lf 6510338129) (lf 6510338129)) (node (lf 139105067049149) (lf 114359544709146) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125905692565667) (lf 1116985075893731368) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 774711502401011752) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 135805256138820) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224555201) (lf 990906273405468714) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11342520455) (lf 3342661) (lf 1153049056546455620) (lf 11342520455)) (node (lf 129754989961356) (lf 1116999922857476160) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698602707) (lf 9298167918430513791028) (lf 14698602707) (lf 14698602707)) (node (lf 140203773255855) (lf 6936615359831718608908) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838675991) (lf 3187075) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 136348770959472) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 1117015860944175200) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 9445777877827245113356) (lf 974951) (lf 974951))) (node (node (lf 10671579287) (lf 1008892087766876188) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401632412) (lf 8264952078723155656732) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821469) (lf 127550328561706) (lf 17248821469) (lf 17248821469)) (node (lf 9445872510601273245884) (lf 8560226083593100328986) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8412526040113757855876) (lf 1026927928967725100) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 8265096200508301541416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 1044956066809086003) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178761) (lf 14898937924) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 129757136912476) (lf 1204359)) (node (lf 10920940896786378440740) (lf 878304193998700596) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794243) (lf 7084387488397454164012) (lf 1794243) (lf 1794243)) (node (lf 7315742763) (lf 6051171642093026263048) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887652997285959254020) (lf 3277145) (lf 8707854109065387671632) (lf 9887652997285959254020)) (node (lf 417811) (lf 1008922877850550356) (lf 417811) (lf 417811)) (node (lf 16376365269) (lf 9150593972437638709312) (lf 16376365269) (lf 16376365269)) (node (lf 13577380161132323209296) (lf 8117306059743079727116) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 50031738740763) (lf 878287699444989976) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004372998078618) (lf 9150359763266782461976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 16577003528) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 140747018862606) (lf 8523833403) (lf 8523833403))) (node (node (lf 15100780697) (lf 109961767116830) (lf 15100780697) (lf 15100780697)) (node (lf 17114325179) (lf 109961632677916) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 14899634270) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841393) (lf 8117414159328276348964) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 1153024867290349628) (lf 2483134469)) (node (lf 25841543503907) (lf 109964250529850) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731087) (lf 9150539918246993887276) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930605) (lf 122054918258696) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722761) (lf 3408231) (lf 9597722761) (lf 9597722761)) (node (lf 417831) (lf 117660831318102) (lf 417831) (lf 417831)) (node (lf 6510272537) (lf 1026943873765376096) (lf 6510272537) (lf 6510272537)) (node (lf 2056371) (lf 846753700323491852) (lf 2056371) (lf 2056371))) (node (node (lf 6241361947) (lf 1026904287253135384) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311917) (lf 8265105198911463276568) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612319) (lf 1112516660705427468) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889361469) (lf 8707854072781503954958) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1351717) (lf 878304193193394216) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1134992876326748188) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008067021611172) (lf 990895284127760444) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926621089857) (lf 14898937898) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 1071971067906097220) (lf 10134560903)) (node (lf 59926403964941) (lf 109964250579008) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890756686) (lf 837768494254080052) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 69826572574823) (lf 8117504215927661133832) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 945853788618670227) (lf 3539313) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023575) (lf 125353654616164) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 8265105231896812109908) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 8560226075896518934540) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832345229) (lf 810733704162213916) (lf 14832345229) (lf 14832345229)) (node (lf 106115557138605) (lf 9150341751067296202780) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 98417297096740) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 129752707727386) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905692598437) (lf 878300894926897196) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 900822191330246696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 135805658841156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124213952) (lf 1153049056546455594) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13490266249) (lf 3260743) (lf 8560226107782356140102) (lf 13490266249)) (node (lf 34637770743823) (lf 1144021520621748288) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 8265006138411358617658) (lf 1744981) (lf 1744981)) (node (lf 1144045712696787118) (lf 8559928838321111941132) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 139647305891952) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 9372063005305799114848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023655) (lf 738668407033200654) (lf 2023655) (lf 2023655))) (node (node (lf 10671546511) (lf 1035935127148740636) (lf 10671546511) (lf 10671546511)) (node (lf 4362592315) (lf 7084387479601361141788) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 557107) (lf 6778806307) (lf 6778806307)) (node (lf 115457138711704186634616894) (lf 9445723842328297963546) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6912548903) (lf 1116999921515298860) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035209) (lf 9150548923247225389096) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 1062970465587003443) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178765) (lf 17180917828) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 129755660517446) (lf 548869)) (node (lf 11745419427) (lf 878307492130979886) (lf 11745419427) (lf 11745419427)) (node (lf 1044949476249747592) (lf 1026913081534218280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108474212521) (lf 5239505895649074839560) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 122891) (lf 3244363) (lf 8707854103567829532742) (lf 122891)) (node (lf 131403384938639) (lf 125357748936804) (lf 131403384938639) (lf 131403384938639)) (node (lf 761941) (lf 1144024268998164538) (lf 761941) (lf 761941)) (node (lf 62129856946257) (lf 6936669403027247153164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910025) (lf 3441023) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1144050657881211000) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 1117019159479058534) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956283625) (lf 846754799298101262) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014032031887) (lf 1134992877333479452) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 9297996768450533867548) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 13289021510) (lf 15772442787) (lf 15772442787)) (node (lf 141304358887615) (lf 1071946878649974820) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3359007) (lf 130856782774366) (lf 1597579)) (node (lf 128104447402121) (lf 1008913530995081268) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398139018) (lf 9297996777246626889772) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 15906726115) (lf 84671522357256) (lf 15906726115) (lf 15906726115))) (node (node (lf 25840603750407) (lf 3342685) (lf 8781650092559614853200) (lf 25840603750407)) (node (lf 1482805) (lf 116561319690324) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1144019866925006912) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 1044912086343565324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897410068490) (lf 783709907374686232) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311931) (lf 900825488791437336) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186958) (lf 9395658764) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 990869989521653774) (lf 17114816747) (lf 17114816747))) (node (node (lf 1843353) (lf 963877533244899358) (lf 1843353) (lf 1843353)) (node (lf 1441187619047702584) (lf 9371909845535072895004) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 128108474425509) (lf 15570231400) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808577) (lf 1062939679261229092) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 936857579513495620) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1008913531397734458) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1116987273641852972) (lf 14966972615) (lf 14966972615)) (node (lf 13429788191944845590572) (lf 846751501300236296) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1712271) (lf 3195245) (lf 1712271) (lf 1712271)) (node (lf 1515687) (lf 1026943873429831776) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 1035953272043389028) (lf 8120967193) (lf 8120967193)) (node (lf 2007157) (lf 990868890010025996) (lf 2007157) (lf 2007157))) (node (node (lf 6241361933) (lf 1116999920173121560) (lf 6241361933) (lf 6241361933)) (node (lf 68723570745373) (lf 7895918118056491204636) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161129118) (lf 1112497969141694478) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672121417788) (lf 8781713106670514438158) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 55528894308389) (lf 954870334661230632) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 8264898036627138740254) (lf 1630403) (lf 1630403)) (node (lf 108203214782563847118798886) (lf 120958292295748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002337) (lf 103358656905258) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 1153042459476590660) (lf 13355901063)) (node (lf 103915460010125) (lf 1008913531800387648) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751240) (lf 9298023803242437673012) (lf 123159329751240) (lf 123159329751240)) (node (lf 110620845065368920025317422) (lf 8560289124092278980616) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704491033) (lf 3252619) (lf 5704491033) (lf 5704491033)) (node (lf 4362543145) (lf 1135032463510175844) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 1117009263874408532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 8781641047976964751372) (lf 16980549813) (lf 16980549813))) (node (node (lf 17044242358287) (lf 878307490923020316) (lf 17044242358287) (lf 17044242358287)) (node (lf 103915996946589) (lf 9297933718055750565916) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490653) (lf 974890) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 8560136011600552755226) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905692565637) (lf 109962706640940) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520135) (lf 1026930677478359080) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642343) (lf 1044943973187911750) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227907) (lf 122058407919676) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 122059750096976) (lf 77978150488493595035746308)) (node (lf 15503515783) (lf 1026916381881040942) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 1116985074618597416) (lf 876623) (lf 876623)) (node (lf 1049465172316979368) (lf 7674476113383164837896) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171595) (lf 3178833) (lf 8781650087062056714310) (lf 1171595)) (node (lf 130853629116558) (lf 136352864755832) (lf 130853629116558) (lf 130853629116558)) (node (lf 6241820741) (lf 954873085050912832) (lf 6241820741) (lf 6241820741)) (node (lf 70926084186217) (lf 8117261023746805940236) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416393353) (lf 83572212391960) (lf 12416393353) (lf 12416393353)) (node (lf 138001528627387) (lf 7084252369413516525592) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135030266232520860) (lf 9372081032898448162936) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302812360888) (lf 108861181181966) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302685) (lf 878294296917508126) (lf 1302685) (lf 1302685)) (node (lf 8523341855) (lf 864776897878818844) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520101) (lf 13959618640) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445881521099734106334) (lf 120957285662756) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 130857722298476) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 107214464221236) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 1008916279237279788) (lf 7449747535) (lf 7449747535)) (node (lf 1126030764565946594) (lf 7305649318299359805448) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9961593097067773902854) (lf 3490145) (lf 8707863122861712195676) (lf 9961593097067773902854)) (node (lf 134702859460773) (lf 1135023667417153620) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108003719927611542) (lf 1008922878186094676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007251) (lf 114358605185036) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 878307490654584856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064438813) (lf 1008916277895102488) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862875) (lf 1112492471449255948) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 8191246159524894654478) (lf 16846119099) (lf 16846119099))) (node (node (lf 1335331) (lf 107212987826206) (lf 1335331) (lf 1335331)) (node (lf 1441222253865320504) (lf 9298167905236374257692) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 134705812644005) (lf 15973376110) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590897) (lf 9445624768634053771300) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1105927) (lf 3473717) (lf 1062958370958917700) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 102263910432826) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972559) (lf 1144024268192858158) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590573) (lf 990866690986770440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1712265) (lf 3285391) (lf 1712265) (lf 1712265)) (node (lf 1466535) (lf 1117015862219309152) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 126457259884646) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 7674737324360576057356) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537361549) (lf 711654512359882780) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472891) (lf 6641584557038233780252) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338141) (lf 16577151002) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768189) (lf 103364428267546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 95119098552483) (lf 1026927928699289640) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459212463387459588) (lf 900814494748737576) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777063) (lf 127550328700979) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 129749620391978) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1188963496369373188) (lf 3227973) (lf 1153043558988234820) (lf 1188963496369373188)) (node (lf 103365704188044) (lf 105562445316160) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150867) (lf 1135017069340753972) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 6051171644292049518604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645284696068) (lf 3449251) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 8120639529) (lf 1117019164512288870) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 9150593984532266614870) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298276040562678857908) (lf 8781650055176219508748) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52231030431771) (lf 954870333855924252) (lf 52231030431771) (lf 52231030431771)) (node (lf 7084401006900703232156) (lf 6862999529118679597084) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821471) (lf 114354578415658) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345000124) (lf 8560181047596826542106) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412490009117514285188) (lf 1008900883859898412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 1135017068535447592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 1112516665268830288) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326211) (lf 13288128580) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 140751448047696) (lf 1335429)) (node (lf 31338833158153) (lf 1135014320159031342) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794255) (lf 900818893063749676) (lf 1794255) (lf 1794255)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3293521) (lf 8781713137456840015942) (lf 1206980094170578948)) (node (lf 434227) (lf 139651400097918) (lf 434227) (lf 434227)) (node (lf 134155184283858) (lf 1144024269400817728) (lf 134155184283858) (lf 134155184283858)) (node (lf 111225898279995991999184976) (lf 90169349013516) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 32437673631771) (lf 105562444947520) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 900814493674995736) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034775) (lf 9127223304) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056315) (lf 127552879132686) (lf 2056315) (lf 2056315))) (node (node (lf 1843359) (lf 837756401438113822) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 963880281889751068) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 14764925020) (lf 64328745918533) (lf 64328745918533)) (node (lf 9408965512754617893054) (lf 130852890460196) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 990895278289092668) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 1144021519816441908) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302181903) (lf 1144024268058640428) (lf 5302181903) (lf 5302181903)) (node (lf 68726792478821) (lf 108860778528776) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11745222791) (lf 3457381) (lf 8781713150650979549278) (lf 11745222791)) (node (lf 1098979476296319140) (lf 1026938375871692886) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120885333) (lf 1008923977697722454) (lf 8120885333) (lf 8120885333)) (node (lf 2023603) (lf 129751768203276) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 963877532842246168) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 8265096191712208519192) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 936847138179645452) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727732019261) (lf 8707800029585975410702) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15235063971) (lf 1144021518340046878) (lf 15235063971) (lf 15235063971)) (node (lf 12953559225) (lf 1035913683719208988) (lf 12953559225) (lf 12953559225)) (node (lf 1062977070778040484) (lf 17181892736) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889525313) (lf 13288128554) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 999913472794427460) (lf 2617368583)) (node (lf 59926403964965) (lf 1135014320964337722) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271053890756686) (lf 7084387492795500675124) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135037413930598572) (lf 8191246156226359771144) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403111059) (lf 3457393) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 1144037459983581280) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 139651399532656) (lf 14832853203) (lf 14832853203)) (node (lf 7852564565) (lf 9445624755439914237964) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230797) (lf 878296495806578716) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 8412471988117571960860) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838175) (lf 11006271524) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719085) (lf 120956614574106) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229436579) (lf 1116999921246863400) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736550504854511682) (lf 900818892795314216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266394310) (lf 129754385449028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956119745) (lf 999913472794427434) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 110512261111943) (lf 3162439) (lf 1071986461069115460) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 1135012668542779456) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1116991671688364084) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983758) (lf 639588117464072204) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 136352529055856) (lf 12416622745) (lf 12416622745)) (node (lf 12839366271999406669852) (lf 1135030259722092640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 8781713105571002810380) (lf 974935) (lf 974935))) (node (node (lf 10671579279) (lf 1008913529384468508) (lf 10671579279) (lf 10671579279)) (node (lf 9298010295745849426076) (lf 810733702350274588) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17248821457) (lf 140746078707754) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 8191345245313766752282) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1035935128222482476) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 954855487496159272) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835916005) (lf 1044956071842349148) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211529) (lf 15570108484) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 130856648556636) (lf 1335431)) (node (lf 89464347826474012186542088) (lf 878307492533633076) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925315) (lf 900822191598682156) (lf 1925315) (lf 1925315)) (node (lf 7449960547) (lf 78074452492296) (lf 7449960547) (lf 7449960547))) (node (node (lf 11610988677) (lf 3178845) (lf 8781641085360360095824) (lf 11610988677)) (node (lf 1482931) (lf 1026937272601968724) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 13577380161132188991568) (lf 9445471633052583362572) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 50031738707987) (lf 711652313336627224) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 7822203197156533583896) (lf 1548349) (lf 1548349)) (node (lf 69825498701855) (lf 936847137911209992) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 846754799835119630) (lf 17114833147) (lf 17114833147))) (node (node (lf 1581213) (lf 109964250300446) (lf 1581213) (lf 1581213)) (node (lf 12819226783) (lf 1117002669220626460) (lf 12819226783) (lf 12819226783)) (node (lf 107598382910851810972958756) (lf 14899142750) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023841377) (lf 8781496945983028166692) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 8117459208518689669180) (lf 4630618117)) (node (lf 32438747504683) (lf 954865384912748602) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448519) (lf 1008900882047959084) (lf 14027448519) (lf 14027448519)) (node (lf 68726792429613) (lf 127552476479496) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171597) (lf 3424615) (lf 1171597) (lf 1171597)) (node (lf 516135) (lf 1117010368419266646) (lf 516135) (lf 516135)) (node (lf 8120885273) (lf 123158725001312) (lf 8120885273) (lf 8120885273)) (node (lf 1859795) (lf 7305757406889440149516) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 1026927927625547800) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 9150548914451132366872) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 9529876494) (lf 140202699579551) (lf 140202699579551)) (node (lf 68726792364093) (lf 9445723835731228196878) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 24741763391523) (lf 878307491728326696) (lf 24741763391523) (lf 24741763391523)) (node (lf 1597507) (lf 1144000075715706908) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1112510066856788028) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 15570108458) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 1153035862406725700) (lf 11208302727)) (node (lf 33538124849165) (lf 954870336271843392) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756686) (lf 9297996781644673400884) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856897071) (lf 8560226073697495678984) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1946361875) (lf 3359091) (lf 1946361875) (lf 1946361875)) (node (lf 9076653869361316282518) (lf 125357412712548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 9150548947436481200212) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 9445669791436188024844) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 878300893853155356) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138589) (lf 6641602571436743295004) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 135800692441124) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224653501) (lf 130852219371546) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229469349) (lf 837764098019508268) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 8265006128515753967656) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 936857586157355078) (lf 1908841) (lf 1908841)) (node (lf 1157564758855778496) (lf 12617023548) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 110512261243017) (lf 3293511) (lf 8781587036667273412678) (lf 110512261243017)) (node (lf 61026049810447) (lf 116561655914580) (lf 61026049810447) (lf 61026049810447)) (node (lf 5704933445) (lf 864793390553235514) (lf 5704933445) (lf 5704933445)) (node (lf 1144045712428351662) (lf 8707502790911056789516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429708439) (lf 3539325) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 139651063988336) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218715) (lf 9372081019704308629600) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 90169483231246) (lf 2023639) (lf 2023639))) (node (node (lf 14966579351) (lf 85771236016156) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 900822190524940316) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 1466436) (lf 7181492323) (lf 7181492323)) (node (lf 115457138711701987074490430) (lf 9445777885523826507802) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6912598055) (lf 1135001673426501676) (lf 6912598055) (lf 6912598055)) (node (lf 127557309112518) (lf 8412724196293774934056) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835915945) (lf 1062970470351863900) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195149) (lf 114362497499206) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155655) (lf 3162383) (lf 130855172161606) (lf 155655)) (node (lf 15503515811) (lf 109964250431534) (lf 15503515811) (lf 15503515811)) (node (lf 127557309112456) (lf 9150611973642008690728) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835670185) (lf 630578717441228808) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 221195) (lf 3260747) (lf 9445723866517553774662) (lf 221195)) (node (lf 131404458745999) (lf 126457260564582) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433477) (lf 1008908578629353530) (lf 7852433477) (lf 7852433477)) (node (lf 70926084202601) (lf 693631312992616460) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410057) (lf 3473791) (lf 3825410057) (lf 3825410057)) (node (lf 33539064422427) (lf 1144052853146370172) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053717661) (lf 1135043453861691504) (lf 139103053717661) (lf 139103053717661)) (node (lf 136905641238713) (lf 936826793187688462) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218076303) (lf 1135014318951071772) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 900825489059872796) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 16577511494) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358756543) (lf 11006410788) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3440927) (lf 140752387571806) (lf 1335443)) (node (lf 101716168319113) (lf 1026919680415924276) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 900825490133614636) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 693629113969360904) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794823) (lf 3162463) (lf 9445732879214366670928) (lf 43432789794823)) (node (lf 4094074917) (lf 1117009265149542484) (lf 4094074917) (lf 4094074917)) (node (lf 122609976533143) (lf 9298276011418640646208) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 103363488743436) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 878300893584719896) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 7822284261949826400280) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 12013633548) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816731) (lf 999877188910612494) (lf 17114816731) (lf 17114816731))) (node (node (lf 15101075609) (lf 1008893187278503966) (lf 15101075609) (lf 15101075609)) (node (lf 11806492703664705601592) (lf 8412724189696705167388) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681061) (lf 15839158380) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743073) (lf 1153011673150816292) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 990900775847247940) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1026922978950807610) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 1144008871808729132) (lf 16040714439) (lf 16040714439)) (node (lf 139104127639781) (lf 8560136001704948105224) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1155209) (lf 3244397) (lf 1155209) (lf 1155209)) (node (lf 1515671) (lf 1035951072684589152) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272724) (lf 125357748256868) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389599349) (lf 1044912086343778316) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241624093) (lf 1134990678310223896) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187765) (lf 8264852999531353325596) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 10335182874) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792886373586534460) (lf 90170288537626) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 55528894341157) (lf 963877533915988008) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 900822190659158046) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 135804450734148) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002305) (lf 1071960072789655594) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 1044957166320730180) (lf 13356032135)) (node (lf 130304812884133) (lf 1026926277485690944) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 954873084245606452) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 9445732839631948070920) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5704687641) (lf 3375481) (lf 5704687641) (lf 5704687641)) (node (lf 4362543129) (lf 1144039659006836836) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 9298276022413756923988) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 9445723834631716569100) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882915351) (lf 109961632899100) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 6862972507520915324956) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 2023466) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 990876586591420442) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125906229436549) (lf 109964250415148) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 1035937876733116456) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 1112516664597741638) (lf 62129454243881) (lf 62129454243881)) (node (lf 3252619) (lf 129754989428796) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 127557308317776) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1035935128356700206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 783720900679024684) (lf 876635) (lf 876635)) (node (lf 1117020816129196200) (lf 8117197971152999383048) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1269899) (lf 3211601) (lf 9445732873716808532038) (lf 1269899)) (node (lf 130854635823246) (lf 136352865214584) (lf 130854635823246) (lf 130854635823246)) (node (lf 7852433477) (lf 1008916280579457088) (lf 7852433477) (lf 7852433477)) (node (lf 62129722695761) (lf 8191048000041778364428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101165338640520) (lf 85771235647516) (lf 101165338640520) (lf 101165338640520)) (node (lf 138001394393243) (lf 900805697581842456) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763703452) (lf 1466487) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315284664) (lf 114358739402766) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302681) (lf 783713205909569566) (lf 1302681) (lf 1302681)) (node (lf 12953575611) (lf 9150449837458353291292) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 16577593424) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099734106302) (lf 122056797306916) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1089541) (lf 3309861) (lf 140753327095916) (lf 1089541)) (node (lf 828755251310133384) (lf 1116999922052169780) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 1026930677746794540) (lf 5436465167) (lf 5436465167)) (node (lf 1941613) (lf 9127149576) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 3514795) (lf 9445732885811436437596) (lf 9961593105863866925062)) (node (lf 846777897163571364) (lf 1144030866671910996) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1108007568553853078) (lf 116561655234644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007219) (lf 120955675049996) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 109964250251288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860077) (lf 1117002668952191000) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 98415686483980) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 8560181040999756775438) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2885984291) (lf 1116979578335592478) (lf 2885984291) (lf 2885984291)) (node (lf 1441222253865304120) (lf 9371954881531346681884) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 134706081079461) (lf 17180917811) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590881) (lf 8117504231320823922724) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1071965570347876420) (lf 1006706695)) (node (lf 1417261) (lf 107214866874426) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 8265096203806836424750) (lf 16040714383) (lf 16040714383)) (node (lf 138554371817700) (lf 1044909887320522760) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114358739894408) (lf 3309935) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466519) (lf 1117015865977405536) (lf 1466519) (lf 1466519)) (node (lf 6241869851) (lf 1117019164847833190) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 8117459182130410602508) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861595) (lf 756690508633669660) (lf 12684861595) (lf 12684861595)) (node (lf 103916399665325) (lf 6862945485923151052828) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051153) (lf 98416626008090) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180253) (lf 10335322138) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130211) (lf 1035935127954047016) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221259480481796) (lf 8412490009113151242280) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608413863) (lf 127555362160708) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751841) (lf 130849266237482) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1188972292462395396) (lf 3260741) (lf 1062977062656868420) (lf 1188972292462395396)) (node (lf 129754989961380) (lf 107215269527616) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698586323) (lf 1144024268595511348) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452495) (lf 639588115719241740) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981059645553131524) (lf 3473785) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8120639513) (lf 1135033563021803622) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 9150621006130030886998) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 9445732841830971326476) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777399830) (lf 963856091493089308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9298023808194401697964) (lf 7084360458003596869660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345474257) (lf 120952453488682) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513899808129212) (lf 8117504225823265783834) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526037914533249156) (lf 1008913530458210348) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1144024267790204968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 1062963873282097232) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 13959299140) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 122060555403356) (lf 1597573)) (node (lf 57727112224777) (lf 1144021519413788718) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925327) (lf 8412526040109193527340) (lf 1925327) (lf 1925327)) (node (lf 7315742819) (lf 8781280757807751200776) (lf 7315742819) (lf 7315742819))) (node (node (lf 1206988890263601156) (lf 3342673) (lf 8191345275000580702288) (lf 1206988890263601156)) (node (lf 483379) (lf 963886881576763476) (lf 483379) (lf 483379)) (node (lf 16376307922) (lf 9150539929242110165056) (lf 16376307922) (lf 16376307922)) (node (lf 13577380161132323242088) (lf 738667309266403340) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 50029859676187) (lf 13087145995) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 7822194189957278826520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034719) (lf 12013600776) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523849851) (lf 129751902421006) (lf 8523849851) (lf 8523849851))) (node (node (lf 15101075615) (lf 864777999202385950) (lf 15101075615) (lf 15101075615)) (node (lf 12819325103) (lf 1008916278163537948) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 16577691740) (lf 59930162274341) (lf 59930162274341)) (node (lf 2105473) (lf 846766894463025188) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 1044938474622844988) (lf 4630585349)) (node (lf 1044936279962468488) (lf 864793392365174842) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7449862223) (lf 7896161321232462676012) (lf 7449862223) (lf 7449862223)) (node (lf 68727060930661) (lf 114358336749576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745353871) (lf 3539301) (lf 8781713156148537688168) (lf 11745353871)) (node (lf 1098981675319574692) (lf 1035945575126450262) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167513) (lf 1117010368754810966) (lf 5839167513) (lf 5839167513)) (node (lf 2056419) (lf 130851279847436) (lf 2056419) (lf 2056419))) (node (node (lf 1946378253) (lf 1008889888743620632) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311925) (lf 954846691403137048) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 1112510063635562508) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 8191345238716696985614) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 15235080355) (lf 878296496611885096) (lf 15235080355) (lf 15235080355)) (node (lf 17248559293) (lf 9150620974244193681436) (lf 17248559293) (lf 17248559293)) (node (lf 1099005867797004452) (lf 103366106054716) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889394241) (lf 13959299114) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 1044949469739221060) (lf 4764852231)) (node (lf 33538124898317) (lf 1144021520219095098) (lf 33538124898317) (lf 33538124898317)) (node (lf 184724396580942) (lf 900822192135553076) (lf 184724396580942) (lf 184724396580942)) (node (lf 138554371768492) (lf 8560181037701221892104) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 1144037463741677664) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 1144050658216755320) (lf 16846135515) (lf 16846135515)) (node (lf 7852564533) (lf 8117504218126684389388) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730843) (lf 783712106397941788) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 8486258964412544385052) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329681) (lf 12013830180) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 122056126218266) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413531813) (lf 1135014319756378152) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027664488512300269574) (lf 8412526037910170271784) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 135805524607044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564759124410592) (lf 1044949469739221034) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 11342651529) (lf 3211591) (lf 8117504250012521594950) (lf 11342651529)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1135006070466281524) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983726) (lf 8117206980551277395980) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429659287) (lf 3391869) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 138547794247792) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 1144037459111051360) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 84671925010446) (lf 2040055) (lf 2040055))) (node (node (lf 12819095707) (lf 1026906486276390940) (lf 12819095707) (lf 12819095707)) (node (lf 9298023808193998979228) (lf 9150395794262824747036) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564942032) (lf 12616958003) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023726687) (lf 8560280126788628873242) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2751782947) (lf 94567329038380) (lf 2751782947) (lf 2751782947)) (node (lf 114912455614601) (lf 9150539916047970631720) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608659657) (lf 1044956067815817308) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227913) (lf 15838576708) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 140752253354076) (lf 1597575)) (node (lf 10920940896786378440712) (lf 109964250480692) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925339) (lf 8264979109117012951084) (lf 1925339) (lf 1925339)) (node (lf 8255299691) (lf 639585918440816648) (lf 8255299691) (lf 8255299691))) (node (node (lf 11611119757) (lf 3195229) (lf 9445723872015111913552) (lf 11611119757)) (node (lf 1532083) (lf 1026937276360065108) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 9371954901322555981888) (lf 6376054855) (lf 6376054855)) (node (lf 1007733) (lf 9395585036) (lf 1007733) (lf 1007733))) (node (node (lf 85231410240267290920763402) (lf 878294296514854936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738222026805) (lf 8264925054926368129048) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364451415) (lf 1044933528968298504) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599019) (lf 8117414147233648443406) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843357) (lf 954849991749959710) (lf 1843357) (lf 1843357)) (node (lf 17114325167) (lf 1135017067730141212) (lf 17114325167) (lf 17114325167)) (node (lf 107598678058756990325784612) (lf 16577708126) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023841345) (lf 891802890871013412) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 303109) (lf 3244331) (lf 8560181066288524214332) (lf 303109)) (node (lf 58827831877675) (lf 954870335869190202) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 9150593961442522431532) (lf 14966989007) (lf 14966989007)) (node (lf 13429788193594314408036) (lf 129751499767816) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14026924173) (lf 3506535) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730989123072213014) (lf 1135024766928781398) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 1117015866312949856) (lf 8120967253) (lf 8120967253)) (node (lf 1859763) (lf 8117414146134136815628) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069837) (lf 1035935126880305176) (lf 51129237069837) (lf 51129237069837)) (node (lf 33538661785629) (lf 1008889886931681304) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 12013649934) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419804) (lf 8707863079980758712334) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528088969251) (lf 109962438205480) (lf 55528088969251) (lf 55528088969251)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 61029942616135) (lf 108863664209988) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926084087873) (lf 15838576682) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 999920069864292420) (lf 13355786375)) (node (lf 59927477723173) (lf 963875882702389312) (lf 59927477723173) (lf 59927477723173)) (node (lf 184725470445649) (lf 7822284277342989189172) (lf 184725470445649) (lf 184725470445649)) (node (lf 69826572574767) (lf 8191345235418162102280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704458259) (lf 3391859) (lf 5704458259) (lf 5704458259)) (node (lf 1515577) (lf 1117018061242564708) (lf 1515577) (lf 1515577)) (node (lf 14967070875) (lf 1008922872280514644) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 8191345237617185357836) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 837755301926486044) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472885) (lf 6862963500321660567580) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838161) (lf 936847139790258212) (lf 8657838161) (lf 8657838161)) (node (lf 141304224522429) (lf 140747824168986) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905424130181) (lf 878304193461829676) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007486189767) (lf 8412580081105698816040) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 1112503470458011718) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157563659344150720) (lf 108864268189756) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 7379454317793297612932) (lf 3342663) (lf 9445669823322025230406) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 117661167542358) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 9298023806540972556346) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372022478413690945710) (lf 8781289767206029213708) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642887) (lf 3359103) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 1135043454868357240) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766813) (lf 1035953266137808996) (lf 139103053766813) (lf 139103053766813)) (node (lf 2039929) (lf 6936714440123032567822) (lf 2039929) (lf 2039929))) (node (node (lf 12819095695) (lf 107212853608476) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 7822257242551085383708) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 974916) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985967) (lf 11006197796) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11342766243) (lf 1135014320024813612) (lf 11342766243) (lf 11342766243)) (node (lf 114362699792520) (lf 8486511172588747358248) (lf 114362699792520) (lf 114362699792520)) (node (lf 128108608430249) (lf 1062971565098647603) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244301) (lf 120959567364166) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p38112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1540d880d30072003404a90eb0fc121ae47a886a922b1d9c286490d811a3c6c0478f5f02ca36cc7e1808b1d7236bc0408279015224a401c890d012a447c4ab490d922a263c48649299252263c51b495782364662121c081121e255c4af80a9048608f408d8411223e02624c7c2e72249244602989a71336022c75c8ffb007a3f0c0468f1b131e09f48188911084610644cf8e43009e19ec4278995047a025c40287fd10ba23d443987f5079a1304036499f80f2247426284bb098226bc4d1899f23571b74897499b80a6266a8d4c121234f438c3fd51a5877e402601e90090129126e303849aa34703f48cdc46d0959452e1df809720130f34055c80510ba21ca029c08f1ebe022c75c813702c6023478d8db31f8636bc0408193031a063c48c896305ce402447a880900a610ec81880ab2336255c8a5827912de03cc8924053815a02c402a80532249468604580391d7140260458eb901021ff401c80948157063c0c68163011a3c6c2118081004a006420c8277073a0a2410580ab1c86033480a842f0162201c40688f310ba223443f84570cea452c1f990090782015c1eb919f097624628cfc08f1ebe022c09b8eb88157023478d808f1ebe022c75c80810062013c055880911ea1ff409b8094a33b21e4472880aa337108c20c867aa333090c20848fd914e23cc446486590ca219c47e484b91da212a8cbc20105120b0c1185195873a0a228c9c08f06a644aa8c8c2030bb10e9643083a4a31f0e448c3518d8b461b0a8acc6f705fe45628c5c6f70c061c328c4c6f722b12c0e5798b030f4e2b328c3c2010511453e35c876c94db0e7c33c4a6394c62b2457987bd14d9298e8a791870f72298a8c3c7bb0f7a2b228bac39507752bee8ba87b90f462bea8c2c21b21db0afc8768830a3071b9415a5181828e3a328bcc9730f5e2612427c39b22f11fbe3f7884ea2ff1be438e878ca2fb258c3dd897c9323038c4c8517b853a0d7c17886e505652bde57b87b10f5a29b257bcaf70f7629d241bc8d7106d45e6047829f0e520c6a56ac86311d723b44754ad1a2f22b543cc8ad0a2f31ebc3d18b06a2ef1b843b6517595921e8456a42b7853a0ada8b1c08f053e458a8b9c71d0ed545c641b88d711dd45be14e82f1056545b642488e8a2d71adc3b4514b8742452a8b4c6e50ed9459e3f78864a2cb04dc76f5163871e0c4a8a5c08f011a03f48a551618dee1b6c8af82c50e19237637b86df05ee1c323f8c7f111ba1a928afc57f0bb1212647c8848a2bb1ca43c848518fe2214415f515b90c620d647688349173240445c51598db21c3246ac8d711a9455e35d82dca2ab1c7436151538dd20ad28a8c85f0749453e53887bf1599453608082dca29714f40c550d5853e43528a4c29f0df21ca436142b1853a0ac215ac29d0569451e7fb87371fe144f6045913d228b450c7df82611d3d450e12982551d69450657f8b030f3e29c289fc2631f61435639490d4a27b022c89dcf931d2a44e612d8f7ea26f070c10d513591722404418428f8e3a1e3a146c28d05a20a3a898d13101d52c6e17e9132962f2c6c25f8b16a26703dc087420f8366083a898c86f102b233440a512f88da125a896c4d902591dce0bb817302620a7c18a86b105b90abe14e82ae8edf1dcc354876ea2570a7c3918318a2531bf407b846d0955449e37b86db1671274e14f831293931b8c3b849c39392274c25f89c2a24b0df4891c3ad22430afc876885e97e31bdc5f845bb8df6081c2c185d68b6b16d435585baa23f43ac4404d07993e33dc3dd8cfa98033284683879f1a11230e17e82368fd71fac4614bfba2264454463c8c710db23944364bf985f208dc5a0c2d107752cf617d8712913321ac47a889887df0f141f7466b8dee126e17f87128927124c356849a84731bec00b80110cd61094393852d0f2103e615180f921ad08ce11982c504712ce617f8710966b2cd459c8b3d09662d025f9c3010e252fc6180871096772cec5fd8c0109662fda59dcb3b17f212d45f94b3b897212fc5f84b3596662cec25a8b34966712e425f8b32a23b15ac2a3511b8db61c2a88cc0fd0a7a0e8425586b90f21091e0448246907723cc41d5117877e1fec43483cd08f6026c09a850ea22b0efc2c78037079d1f9e04b87ff0fce21b41e751138b1e1902888c801221f2334451510d877e165c1e7510b877e165c02183cea21300d410b806ea20f1fac42051058056008c22091038c461092880c043077e0f3c0e590ff90e220be455882ea1fb136c36150fb8c46194241ec8f5107943e687890dfa1be20f287bc4df0849436e01d90db012f020c04b50f580a201ba879c6d90e1d43c604280ae90eb23cc43a50ef857e211c876c90110a143ae47987faa1d3015c05750d987421c7486c50e78ff6439647988068217042c16e50e391e62062870c81b21bf23d440450dd919222ac40150db839220b63ff88e5105922b645788aca1b31be429a87c50f21435e37d820305b943561cd831aa1a70e6c3948316a1a3113c05c50cf839e077c01650cd86fe0eb2682c6f90ce2303610585da9817303468285ed181530362ef85e31819432e2ef8cd2a193080c2eb50c78bbe15e42cd50c5813e09d2861c2e1052a071c19982a8a18303dc2554cef8de61bd467750bf85c20c7c1d350bd8af2171285dc423083a42e60e681d90059) (ReplayFast.packedGroup 6 0x112c26985670a8147ce01991f2a26b44d410d51f9918e19028fac03d23e947de01891f48ff321743fc51f5812a2016402885d112e11628f9c10900d947c639e84f683e7014485741eb84520b7200ac1f3002a07aa8f7c6e10ee147b626a86c2a14b00f43f3507da0fa10c421990a4845b08b416e4857857e219c42b51b78fb646dc3ee481b91ea206a8f5c7050fbd47a6023822b03e5479e3fa87fd91ea1ff28f2c1db0465478e1e38424a07740d439b903aa1a70a7c86944098082102c204848d09f20f34451c8a3119a21ba7bac4d30a153a3e7ba8edf02823a3a7bac13d02923dd28f0c7270f21477e3c282870cf50c5e14f8399062d477635b862b0bb219fa8edc29f062d22f647688bca3b3050c0a38ed6a3af11b436148df91be1a928eac01d03d120a64578828a3a700f42c787e6a3a3121427a51cf913e223a462c8c511ea223a8e6c47b0a1d449601e9125012d204647a8810a39712048d251a38dfa468a8e4c0ef102723944094819903223cc43451c784020a2a8e2c10900e300cc0384315853e0c524cdc4d31335470e8e08424a3371bf48cd51c18c5618a436151bf83021d6283ed08d20fa10dc83c508d885a10ac84651bd805210923acc56d0eb112b616382c9095946ee3c58544a3731e0c33d51b78db21dc28dac723062946ce1e486c2a363154427b51af85f20eea8d6c85d1009227e47a889ea3431bf4256519989a615128bcc4d30f0615942a2515d8dc61daa8a0c55f08bd4496402885d112e117a88fc031012d43ce37e86f90a7d43ae16686bf0bad1c1e38386c2a15f00c4037481f919a207a3acc7830a891d363a687590d85429e144867ea06336bc04b4db587660ee416e4db385460a840164dafa1ba190a583c1810a812bfe44b88a508ae102c27a4af795e62bdc2a98559215d2bde579909f0a9a429a579c5550abe156c84b4ad18042004c05041ff878a435c16e83ef07e207fc20c8445005a11d4255417b82f605fc16e48c983f642f22a3c8ab1191150e2a384150a8529e620b841f0a8129d607d84aa94e31be41cd915c8f231be43c84a3185fe08da4d9c7170de21e6c32f8778935f0a7417a82b2934f023c189c29f0625268e8a089a314ea1e6453c49a38f4a1ec4583499f95ee29c457f87b515e5263e0368807900e23cc3f9470f931e04d41218421011602344cf8d2b1ce204ec757850d0a1e159c2b98eb100a605ac38789a292270b1c161818a8e1f023c04686dd0e1e0b1c16182f703160c0448949a3832a265c4d987b1135d267e09b898f826a1084047808b1d06263c7ab81451eaa266e2b3850c932b025c4c8c7fd11ea1fd4036498f826a023c0458e83011a3bdc21c898f12ad222e4458410931f022c0478e8308421434287854b0ae211ec7a98f4f13130efc01e8457079a258e435888e929b00f4498c0971223115c487c80510ba225a189c3990625090e210808b0352067428689310486243c4888141027e3a9a488ceaf027a3f8a487c08f0116243a121c93122c6064c0d1819d035225cc48c895f0486014c48887cb098a2602488c94d12e6108404784190a8a262428e8fe51eae0c1c7dd4243930a1e5c488824305f645d2498c1a9033a068c1db83b500a624c48bc89191302251c36e86df12d6039c4ad49478dee1c3a498c947076e014c0d48421033a14340c989630ab624c24b1c08f0116269c52181151d06255e0a28f54928f0edc02983b1076a06a4210819d0a1a064c0d1808f08320a7c427831b068e151456886b10d52255c4b18985128e038c518496380a6090c277870f1599255e047808b011a3c447578f55202e05ac09b894c9263023c04589299d5e04dc7aa491d860e04f44af49139322247224dc6f709351fde47287f6922345e44c047138dee1c4a487cf4d1d0605247aa490d91ea231247fc6f721e5210618090f2861307047bf424392e61e744c44117852e045418440a9852e0c22049c85f0103240447f405589a205ac09040538842023c04580810832023475c8f5f1f863c6c02a8053122205ac8138545109e243c8d080a9026a06640ce815d121a3fac12b830701a6024c40187fb115623cc42088190492103c09140a980aa243c8d08053083210840478f5f011a3c6c488816b204e15144278fc301163ae4040850d0486045409e811712263fac3b3902f04b6186c04b8803100a22ac42e8841111609240548410848736d402a842100a610640478f5f011a3c6c488816b204e1504487850b08da36c42a2850d0e3a1b8c36187312342213c7e1808b1d72108c04080250046257c04a830710063fac4558767119240bc12d861b0c8a090c2c4828d0ce2161a487c08f1ebe022c75c8081203e04fc494890f23420254402885d1ff621cc24083cc925306640478f5f203e133c0458eb9027e020401c8095100a2174452848509ea407c24284930ab2405449880cd0212390a488c08f1ebe022c75c80812342244480f813f099e02543fd88f31032034c09049119222014c8cf815d1299244602a891100a63f0c0478f5f1b623fac1838995072e0c4a0d8c0ab012d01560478f5f01163ae409b808f1ebe023478d8055203e06c40ca819f129906c60b58567204d01560468f1b1b663f0c0478f5f01163ae46d78081027e06540d281a9033e24644b1894d121e03c4173837f075a218c4768855057e)) (q (ReplayFast.packedGroup 6 0x5ac05852df8ae6143296ec09725b702ac1e752d98ffa025a96bc62725ab189436152d384024b22968c653084a1cc426584f8a59f1ba415b52cd82f204b2965c0d3026e0152964c1e903da16bc15940ed804e03440f482a501d94b1e1ec82770b7a19e2962c25324594b0e24f83d6a45b18840d7922ca58347b4361862708494afe046844f2557188c2d592aaa57b188444052bb8b120f3a95cc6bd09554ade108806ea5330efc94c52b58c4647da94ac43925294ace17b8946a563009c0f652af85ee0aca956c3d9233a43a2955c5a52539479e88f91e7215d4aa64359210a54f002486d52a5849e025a904c031042e499490490aea54705d405c52a189c21b0a94fc8bb1156166a94ec64f23c71d843a791ed23c61b0a94dc3971165493609b924c932300c40a281091322025294cc145252f1234804529582d602b2949c7fd01354a463aa86c2a51f1d6c32750bf90061fec88390e5217d4a3604d928b8ffe21b4908528989124022943c7fb01354a161cd87290f2946362d4918ca50715fc2eb52818146033a442c59b116a221293fc7c30ed949f621d827d239549ee20b8650a4f31ffc3fb91c4a4ef11b42555275903e1042939c3bf00a21fb443983cca4e31bac4d7410b821a042a937c4a7020148f6266923ca4db21cc935d1ad012949a61e6926790ea21a2932c593079d498e0e183cea4c31c04670525f8dc61db292ec8750fe5496e4369232a48b491492852598fda21ca918c7590f0648c292bd107048d49560018246a4a71e0c29f525181a604ec090524fa1ca02b2926c0d30241492e0bb8131062a22cc35c86a9092e143a924c0b321be091a923c6e70931491640c9222a48706bc12352418b960faa91fc869099e214a91ec54d09e943de22590f6a4771f843f9806ea473017c0165237883e1d6291ac61b035e1fb44455233808248a2918c41f0ce916960da85a4a45f232c45d522d84fa091a1edc5bd093a0f6a915c03d245312041e65227836600b2912c4df0eb1488e24683d0a44315fc2d9521f8f061f6a90ec1450131486e267921981a6048a90bc5bf07b121f61ec8665119e21f290ac04f00d9484e0188094a42312241e6520f807a0f328fec49f219547de22385cb0cf1477e268907ca3bb013c05651d3888e0fb22d2c5a50b8e161a8e5c04f21e146fe29088528e8721943a151bb8892018c05c51b58ffa46a601c8096a34b1ca41cd8314a32305ac02a8007015945e624488f6a23b172c1f750cb80ae0f5a85fd0f10012091a85ec03123f91dce0478772a11b1ac48ee50098106402211cc66f047141f601c91a8966710a48fb490b88521162480c083239523e61df91d291ef020c8d247e7877e1f9a47ac44f23bd1d66225875891e7113c8df48ed889646ea02ac08700a9232637988c891cb1bac24b48e3887e4472470c4c51665091604482448497022412548df8de642f22e1c6f30b85171637985c4879b0efc1e6424d81120932124c08904910f461df83d087970efc1e543cf877e0f3a381c6ef0e051dee378877a8efb1bc43be47798de21de21edc3c107b504960438124823f021c08f4123810e048a1eac3c107a90f661e083d891af17848654121810e0482058c08501610aa614a82a88167021405940ad810a02b21ebc3c107ad23361bd90be812b020c04a40998106026204dc083013522ce14f91b4915f41f4214908c90cf112c8bc483990ce20e2352c8ed0d490afe47682be90bb23b445947ed90ba1fb2421c85d1085208642e8820902f217440b480d90ba2032440c8f51101003647a800c904722bc41148b591ae22d2465c8f911bd22c647c88f6915723e4458485991f22162412c9011049229e455890a9137233444d47e591ca1f9243cc8e510f1214e47988528fc323cc3f0488991e6232a443c8f3114d1a9647086a4910b238c3524411910e1042441c88508212206441841090ab222420848539102104215fc855057d1f8e42982be801b1f8c00647ed8fda00323f4c7e900191f963f2800c8fc31f8400650e9886a021487448418dee21024d9c38b1365462e37d919094eb11d453a428f8df20a3a8b0c2ff2315457e2fa9160a25b1bec8af511b811e44b288cc6f922312fce37b8bf2a1d71bdc88d4b3d8dee2cf259cc6f7167104be047812e8257023c0954131811e04c2099c08f02650fce1e283f287d70f141f550d1811a434205cc08d01711e3637c878c86370a7c18d4319853e0c623cac6f90f291e3e37c878e825b023c0964479878e11e2050c08b01411c4637b87108e1b1bdc386470b8dee1c2a3c9c6f90f25036e15180da85670a7415945d98df61762606c6fb1819176e37d85da8bab1bec2ea50c38dae430a864c6fb2191175e37d85d687e30f141f843ed878a0fb22c3c3c90b0d06e615081b8a1831bf486044a98dfa12a2258c6fd096112ae37e84aa895f1bf425746b58d6a43aa893c603224d33be3778ceea41b11ec28551a9810604dc06991a90135482e1df8109091201b41e6920990d61fd2903c447084947b626b91eca40b105428548cf9156233a901c7770ccd2c1e22684d30ace2c1a057c057010a0f043fa880910ee01b403780ad015e0f5c079838903f247f23f3c03d04c2165c3f3405d80b60172900c5bd0c1947de04191f680bb017416e51ff8c2a199a8fed0af00da46161759184a3f7) (q (ReplayFast.packedGroup 6 0x44fe12d913ea86304e47a7542f879e50b64b18456a85700dc0365429807a025aa13c42f21e15096217898f809e263c878542382ba1d7c288542182ba0edc3af8370a83f46444468458a323438c8728439232150762c783cea837168c8f652eb807a4baaa0cc0572739505e07d802ca82b17441f954138df61be433f4cb79fce09747c94b2f8eae1b9c2884b2b965632d459684b9165d32d625e84bb197d2cae65a8b2b098a32da04ec09d04ea011c06740b380ae10d40594c8386860ca464154118aa6503e215845ca81b10bc22c540b92c61162a04c0410799501e22c80412789501609b88f681633d3c06980b0a63f1b3498f4bb58bd22ed2a01c5f10bce333a7b5cf6b1e523b1c83e9066a29700f48a55401883e10549ffc6fb0df219d29fec057009e38d29fdc04f00dd4fe609e8098a7ef01941f753f5809e4e72676c3bf0286402266ecf151ce223e47854cdb8836108416780691b6502c67f980b11e152cd687290e8816302c402ad0e100a9238659a88e119b612ec25b8ce099b733742608cec91c3130c47084bd19b54fce2fb912ca7e3017403f53efa7de4fc466385ef19a54fc62f685f119914fbe5f48beb0bd62f929f6c49f1d614fae2208464a7d312149f153e78c2a10b4429452982c612742945353a6a6116a9f2c1630a814f8e0a2847f222213d292dc4f524b622829f0c48109e54f7e02f83eca7bb13342158880a647022499153dba7a64f66447886b24654f5e3ff87fd10da223c1e6845708f6152c28853d580ae0f629e9c55908ad36be6d7809aa7a3054488d53cf89be05e42a040efa43603bc19584f8a4a3133c928523d890a48f29e6c8a309f14f2e1e688a309e94f26487845aa497492c09650af8062013c8e580ad215e01b41c480f103f242f230cc5531311185e30d824a8917115c44787fd08ff00e40a2809482d301441eb4165806e0efc2678087111e2234448886b110243943fb83cd0c2e1864056806d00de122c23f88cb02ca05a417581f90fc54f1e2ac848108ae4f164b183cca78704fc9e0c03d01294ece17293b2a77f18bc13853bd8f261e3416186a9128d4eee3038b38a773082c2eb53b785ae17629dac4df025d08160168db3040a0b729d9c21f22b7456c1d6471f8e3e1c8421253b187161de29d7c00f003a07c288ec3f900be44729d6c15b0a15437601d859121b942961df90a4a7571c743e28768a7531c6c05453a78e2e1de29d2c37f07511ace35386b3092d4e8e37289aea743049c18b539f8856115447e852497f744545fd886d081a224422c539d885e116440690f0a737188c32953998e3a1e428d8c4cd23614e5e042816b09a24cb4056539589a64e4e2258424a72310b43448458a71f2034874538d80a24e2e90b868927134d14485538787421e529c2c55d0d1611529c1c41714f214fc1d0878ea7034d8c0f6537f8c46193a419c21b1066166a9a1c4d326854df620f8650a6f7054426c850a906722ac4195379883e142a9bbc70315aa0e9a9bac56524a54dce4068456a6e346b457f535980624d629b7d34b08ad4db6398850ca6d71fdc8f9536980a247ca929c44b24a5493e92787f2823320f43fe80830c36096c4408099012e0464001824aa6cf104488784f2a6cb1bdc3055363835a003296ac6570ca21c7c96a52cd89be4b329b0c7e50ffd204e01c813701a602543fd87ff10ea204c1eb9311097603aa989d23d099a4c4a9afc75b0ae614349aec41f0c9d4d6e35e862ca6b3025c9aac7fd26aa223c22b535580a21fec3ff88750fee4d529abc1af00194d5603684bb07ad4d46217935108ad20364068896a6a7214c4465351911a43948ee534d8d1e4d329a7c88d08a94d3601a92f112164d2e3fc8896a683186c34780510852242c447888d1122243443a87f70c824cd699a83d8966710a49a08b32a1b7085c12990daa6931d6c2845347916604ca0e4c1af03914d1643c8890a68711342a0534180a202543fd87ff10ea1fdc1ec85e703e54cfe320933d918a242a86ec64121ba025a99dc90b2673243c04b5337899e22028dac459236a223a99ac5e321e94cce2b2850ca3870f148e15331a1ca4c9a914c03724514cbe311867aa41700dc905532d901a222a908c03724214c96374932480130f3c4388873105e1fe40e4800900dd49d693a8122a3b71c8c8ed50ffa1fe072295ec43325794cae3fc806ea653499c1e7532780ae10d4056532583c60ac2991c61b11014c863c18674a387111c8e142478c36091a979c13125e604b298fc2e30e054c7613e90e8a6370b5c1454007800e03aa98cc50d0a161b8c38f86c2800f001c03653178e520e6c3c750f9a1f248b298ac8b10e8121ee44d887aa627443c208531189660f5a987c58921b5226607e84ae845b0f3444c84c8844b0894116530d886e214a985d2db01354c2640b88a4a60f0a1414382dca60b11d48d0530389a61422980c4a108f14bfe0ea802ca5fb188412352178866485a89ac1fb226a232294bc3c1252d4bee00e81eea5cf0f1497352f980ce0b721ccc39906294bde1e09288a5eb188c87bc08f21ed4bce1cc88b2a5e3085c87a52ef84b623e2976c03d0b1e4bae96d8094a23b111c88e52e984d2012405052e78c46481a972c0ab24454b8e0758095102a2002970c75b11fd4ace36f92b2a51700f49458096a0fb05ac83e40b18872) (ReplayFast.packedGroup 6 0x464c1a8870e85cf0e5c144407d85ce299c484807d06be090a03ec9ab05ce299c484893b13e2022c011801100fa32da49dc08b29a524261738a671356022c48483b704e524264d5802300220ea60f894de85cf26ac17389f10752008c00881f12279216649d80e312ed0ea617389f1135644f41738011004601f60f68859075201f242cc07b15050ea6045808d0aea033a03ecac3150601f4559860715bd0b9e56d89ab011609cc4d582e712120ea4431884b10b12b9e36385f10e052166045885904e128360fc821a92130c74192831f15c6289c3e287c327462b0ca7b8ade87530dec3cb808b04e60ea43878365119a289a1d4c08b0f2e09cc1b38a2705c20ea242cc1bb10b20d9c3e18a2715be0b84a77485983762b8c3878365144e0b8436982a885cf1e5c5738a0d1212459c481885907460b9c4bb819f15861f6c1b594fe85cf0dec19182e693571e5c211808f15b6193c3ae912b148e53e456f94e90f861f3c5338ae715860deca7f897706462834481890910b2459c173d3a90752045417389ab031e24ea506c71b06f602349d88779141a196414654ff811e44ac523871b06f606640c6893b13560b9c28e877b121253ee8b383aca9f3023c211864f0eba44ac523875b29f6299ca7f8977033e0664a7c54ff811e022c19194ff1ec6051474254ff822a26ac0ca818f29f153ee211864f0fa653eaa7ec1a929f7068ca7ccac329ef131449d54f585d21b1c1928719075253ce4328740a9e30d5438754ef8d9a0aa2a76c2f129d71b9415854e98fa20bec47f54e782ba2c0aa72c6d90e154ec632f87a90e364ec2a71c39f0f2553861cb831a956701f456f86df167101f625c84c5156624ec03e8b1aa9bf022c89e827113e153761cb867a8e1f1c3c4bb54db80460044a6cd2b30cd607ba529c08f06ae44aa50cc0810ef1092651b8a19066e294a122c83b21c60924122840f0016048aa6bc96308b520b604b882d0395253e4a785f113012c0e3af850c95f72bec58154d58dd644baa69c35b04e553460cf8464a99f16249755293901200c494954cd8dbe53328adc2e522b6086aa66c2f70e21532e17b86df0561207e21a881ea2fb45f44c054c9857e211414154c7906a086a462c8c50c85531621085710a15530e3b38652922b057448a54c1835e4402a5fc3c5078e51621f1c0ff07c6466aa5ec7c311fd45d617d87cb22e952ee3c381830a8952e61018230a96f057ca55420f8446173c10754b58eca1b0aa57c4d3087e52baa59c55d291152c6031802ca95f158c2a254ad8286026a9b5d36b1015511e21c9446a957012413280a0a9530bf4117549580a25254485466980c6225433488cf081e198aa53c057242d473e8e784f6a94b107401654a38ab2121465654a18dbe26ba927d24f00d9527e11d80dd001952763d58c92a5e300d497848d190862342a4dc05f07dd52662bf85d4a92f10bc0278459292b4d2c037525d92164d2c0f94fcd84a63f3287ac05121ea497490b5493860e0504091417381aa05cc09642af85e60abaa48c221036607a2a47c4f7291b444404c54698c4251a2a45c5af0b4e1b0aa44d3c908fd19a62248895111a233c44385270a4a058c24e80b907e609dc2de8668a90f065405c540f8a9e503aa42c27d284941ae216842b20d5520e203843d080536be39e86151b5d4cd622780630ba20fba8dec037111e2234448886b10ea1fdc99a83cea197067c974430f811e138c18791bc910b10d4865461f8c2a187c44254818c464e548f08424a83b502ca0e52c78b56215613490fa903f015c8728875258e43c2208c0870c360964183841110aa207c88381230016185a886c043221a21c488385470b2e06bc12a861b2202185c32282a5060a1cc41ba547f806e0f329f2c55f08ad432e43a90e500ae432c056849d27c948260279208a8fb01441ec520d826a4832a3dc3cd28f3228c279463f90e2151c31f547781fa12aaa3ac5ab0cad49ae27b926b114951ce06c84789143228443683caa8e31d7432b546f89a615949a452f980ca4be2a36c039012a243c485546ba3221feaa34c7770cc5519e349845e88bb157c22e54658e0232c2a31c44b0bb5518626984450a7d517e09e9190987330fc2618c38a8bb027c13952a583823e9262fc89308ad2e263fe92a4961b2e2458680e518bd24464888094a40f0efc0a1928898bf038c62f4b21809e47ca586cb2116192c9e1e29206900f013c21791dd100e50aa590cb2101d22c9aa2dc06308920fb2920c4472481516607b91a0a37b46f40985457809e10bc9b7d36f00d9515600792faa8a7013c4cac031132951461ec944fa68a11621ccc131073204b2a26c02703dd512e21a90ca97132c345b780e7171151262178456a88f05ac8ee544582860252a21c25d0135510628086e30ed150fe29a83a10f2550f60af80a08ddf1bbc17780f1057d50ee25588e098230ce419f832d18a92d866088c1316ba0c7c5b04c1398220c8c1948c12a807500c5f585e517cd50e6027924f00dd2f1e0b58307178d50de215855308ad50d62e586790512018c25583f298232d7c6088335183550ce1538d56a843095c89f8fbea7db0a7c14e9420996f32dc89f8ea704b23a7a65bccb71d6947ae9f68eaa98531d5c8f54c2582ba0dca60cd4331852306418f8c24a86750cc60d832b182550ce19283371821)))) (q (q (ReplayFast.packedGroup 6 0xa8c14f8130814b0294a8a824f007a025c4018d77220e20bc12782970532099c3b38d611aaa092c0e586130b12193a69ec4812295029605291c91a794d263738496a3930314a9791c9269154bea978d88a543138c950552fa692162401e95150ece05744cd8d9908561d9c1e7886d1122115c2a594c3083e14328e4c589007a0f3c43991ad2a5d35de6bb8143239154bea978096aa730f34a9bc96308bd472624491c8aa6b10ac9e35533883e1952a98c88f281d4d269a48297053200f432886132a5e025c401910704963582a97cd7704ae3582a96c14325d554ae21693a8aa531b941595527a7920252a92c40707dd548e04b842d1009548600b802b03d1547e1558014aa3b1aa435b85b6aa370fcc201550f8eba4e629b2c6fb26c954362c9950ea9eb1d9c0ae899a911322244465203886e480aa77c6e10b6d53b62449408a9b700f46b7890aa9770f3ca34c96325752b0e0218ac29b5f098c6d7539788724e5a939c03724e5491602092448ce745fc33943a98d9e0ea29c2c7b129e9304e21b946898233044609507d89a241f2599c0311665437613090dca57b022495e5231885a4e124d5c44b24610b8e17189aaa927133ca495491a1d6536aa22c56d29752b9e3d68ae6a8470104a2251fd886a47f29fcc26327f1508618e942099b70b3466d541580864992937c03524c90196032926ea447010491153d585c653ba9b0c0472921489621a93d4a437111ca0a51f98ae6508a8e6c1792449458609d921a9193178c4644d83a3f20f3a0c4c44d03120e7c05c4d7386be53b26b6c7cf108129d607b919a8b4b18a42d248fd8dfa29d2416c6db22c1093620b8652814b00f41df808505360a6412680a5049e025c68a87fb009e1f82052c24d014a00f41df95150ece345402788fd273636aa126c0a5105a35b41338d611b4235542c9824c9adb0294a8a8767052e0a649b085890ca64e6c309841f1ada36ac6b9950c9adb188c6d5841f014a54543b3882d019a35b26b9c03d107e441c436880307a2360c9e04d6d9ae635b49c8888f0ffa21ac9e0920f1b0704d48e6482d807a0efc042829b053220b4127809710061fec88387e100ae360c88e8dab1ac20a5c14c95198c42092a416c82d26c302949a4d5151a271d9c32b48fd887623f4689482d8b1216ac6aa8d61049b00f414c829504a620b2092d0e10249047e6b78458814b54541268d831aee029401e8d471ac2023c26c825725ce047a906c2b3002935d61e284249ae313645934d6f92c60f3a689c08505360a643f2880b21e1047e04b8dab10061884883811e849b35dc01e83bf010a0a6c14c80570fc21feca22411f852e0a6412b824a814b029409e8d76814f10bc2af8988814b0efc042829b052e0a649b093c1009e200c3fd87ff0ffa441c871919110da223c08f8123014e029420784cb049a35c49068d6f0ace344c0668d6d241e4f9423d93491ae9545e12785890ca954569068d90aa2713640a8850c8c33122430c51c9807a0a6c14a91c9278154463568946aa1f0f3c4b1939091fb09f46b0452791fa149aa86c27d0499542e434922aaa131ba42d8536185360a6401e9361278129b65368674aa0f15fc2fc90c8aa0b152c22b550389a6159c2855501807a53fe21793c6a41b00f414d829508fe123490652e5807a4b9423f541d8d1e5072a7ec68f08b1072e14c82950076072a906c145239347243ff4897a41e48349e047ed885e0efc042829b0532013c01b84590fda225aa15c051285553e6214947ca9ef053c1858177025553c60bc84df029e04b2452c8a5235a11faa6fc6230cf1534e9268489103a21b490754d18602251a9f3c88f276310bc9e953a9807a4f1a9d1c43d07d94dc62228424a6b34f9c9a7532b90d221cc87287f9215d4b0e27e8424a57710ac2a78456a53711ec8a550db835e164c86d51b3878e46ca93ac45715b72b6c447522781d22c8a908c037278d2bfe1348654902f102c22b400795fe1fe440b8006a3271b74385516d903e1fca8b1c42d0d0a116289ec42926b143fe33c8677074218ac29a8790996f01443be4c5f89ea10ac8878c5e95c7156423f8145090a4dc256fc217006a525a56dc86b24212b0e87f83ce956710e40564a9da5761942541d32b10e5299e027920a94a711b42544a47899a4c32513c68f121527c61ab929a8cfb111422585d48cef19f420b8676935753bc8b6931e92ef021c183862124e921661e28067244d1df621892c28ce71e4c538839506e519b6336867308491c3e36787190c6e1d021d4c33b0c7a1d02121c6c90bde062e1768702812703f40c5407d81261df2029c70f084619440298a671356014c53394e90485014e387807d004600440298adf25660ea2387c70f15be25dc533805380fa014c56d470f80fa4acc51389f10e1e21041b588588e1f01f495984230116008c0088419011a193c13881ef29b61c3c24d822b29a2033a4f8d2b30846022c011801104e609b40f782ff11fe193a4bbc07d0846022c4f894fd15be53a417d89470dba25dc327827292ef2a74513836101d225da4f8c07d256626aea7e8ade80a71eec029493b91aa1a5a1a8c2e50be21b343dd937680fb26ac03e8a4706a2294c04594f104e50d4603e8a471356023c04589f106a2458c8958a6715c60cec7538909a27e3f9a1a8c07d148e26ac01180110752) (q (ReplayFast.packedGroup 6 0x4a22a67c6572a76533c28641f7837e07daa41c86b01ca0f32733c7c30a7d35d6a418d750805398e21f85632bc1397e7338e5f0aae398a3b9c7730259048e94d850e8017048c005824aac4f155c4a65111807a0524888873b23613516096813102ee0c5445986270c9d350e6a18d450d854d562149354abab107c2874f41885a3d02900c58924014c4601e93108af71884aea41f783ee15ec4195625a4ce47f2a67c135299d3dd62b18f74ac47136c2a4553787f20fb2782d537079d3bfe77f82531e0958863b38654ac3f22349f2561d91224f92b0dc3950cf55866259944a8c1f1bec37b860eabab00f4aea5617853a0a840f45615a5323ebab09d0e90cba4892b08c1312c1f036436141c9842e0722b06c8ff128e1b742875581ab02242ab05c7cf256558269b591caa5534aa422c4f6f829204f47b756079a7a42c2b02c4e5084946f68de890aac07165c4635545911e1172424d54508b911562ab8454874b21241d256018b9649049fb867514da12ac35c8790a3070dcc8c1836cabff10e442955fd82c64ed2afdc5472bad57e637489aeabef09dc90155f58d1a444a91fd23f2465347e6908d1f05b957ce97c84a707e557c62ae84f4abdf15c428655ed8286410aaf5c1431fc1493e027924eabd3133427952a9a552223aaf3c353026142be3fa8809215d579624480a6abc70a7414f836cabc3134c44255df8d225762988c097085e015c3fd894d229621d4988426384b6098c782557b8d0655ea892c55f22494b762c492dcabbb0f8447055db8dee1be43ee55d9885e4ce285ec43b009e1fec3ff90e50fee02b487890bd00d9535e8d69428a4571564a6b922aabaf18543428642abab10ecae9c27d217f42fc04b55d1a54204ca9e2d3c508b13e7601e8f9cab9f22cc8d287daab9334f472d52878b12231a6d7c1491b5d42f6078838904fe42f2122c307027a091494355c18ffa21ac44b5303858a043a055c03d0a12143423d81350155198e37886f30cc5055e26c81570a19450e2b78464a013158c98148899112024480495c91f26450cae055cd826e0252ae4d0092022222401e95c1049e1224a76886f10e620543fc80c11c7e042447b8ae300e204dc80d82111eb603b4aca50099112402489c928aa0135724444803d077e5704127825b018238bc08494ed09122b8c804886f10e63ee409b88150ff23d2c0389595042203b600980ecab971a448a0540b8d0a10b4a055565aaca2532a91c6852a45572644495bb2515571e09b95a5250d26ae0c089aaab8b0c1c12255c38ace4662ae0d28b111156fe2158553129955aeab587feab7b10a44a655bb84b63edaadcc1512a8156de1db814f035556d61c7834d116556ce0a884d924b556c61b181aaaaeb55d403651dfa142477c7b955af88623552ad6c5ef176156ae37085b8ab5300f4a0e5143a2863efa30fc15d0a21187630e861ea273098489c55a784b63ed25c4c03d29b6242c2c4888f171207b2922c4cf2489222605e88891d59569621b8d5481d7042409d80eaab47159c26988ec8e0f1b0c2d68706ab4311340c080b8ab3f19c43054889817a2222acec42d278d566e23d947e89eb48cc45184f4ab332234a0744f5899e123409d84f4a89f46842a452758ab2120402193c508a947fe9a2877c95b71bf437c854291133ad40608e09006e2224216842908563adc7558eb103022b6c75795830d1e1a447598eb90b9626aa56dce09006e565c75c86912a99222675a80c11c12222493a8eb0911300dc44493c71d5d22260c0844d160e159c269849d0a8a1dd456d8eb70d0a513c0b48eab237609dc22c888923fd513e342944e95b7565c75c86910abe2b6c22a55978302219aaa6c55f2a991c1e16e81eb0e0e182a93ac55324e956560ba93d0a8232244a085593a4e20acc3728510ab230e441dd558faa8a50da463c3cf118e1912ac6c49f14fd562e1ca8792ab1301449055587a78e3ffa395c72b063156162e983f2ab0712042ac9538ab03223c435947f11221fdc4468875085205a425b942aaaff00dcabec429278d48be0da8586905f0224417446988d248ba999c4d3266555ee30a8642aaf31e243975577804e07c2abac0df0fc14a7e2bc929f0b89148629088809177232c45d88c8aae711ecab8c86b28fd55be1b281eeaadb12bc470531b85a64c6aab5c86d29d955a619b82e281ab03540165567853a0a840f75565885210ac80055638c3618547e0422d80821224116556180864f1aaafc29d05421abc35f85b103dd258e485896328295576113822105b9556eaa28458aab3442c214940aaaaf01041e74411899e050420855558d1e1a148155553aa8a5042aa8c9632821553e1cb828aaa9b1224a9c554b804e07a2aa4c2872375551e020941caa8b223caa1c86b29d94a36224928c83d7088c0f5554189b204ba6aac0871aa901660468059008e36ca97fc1e725fd4ac600992b0aa7f0a7415081f0a223444404d553d8df21bf40c08548aa77107c329528d8df61bf403183f2a4b705d40974fc7891a496a22ec42d0d1611727cec143251902ae04d80ab07993e167e38f9d04ae3e12733c54f0aba399a7e3c25d04a63f1aa97c03d26734ce422c4ac38b2606bc56155158df60fca97ec1af25f94c36327841f0a1147262198168a37b10a46bbc051237935562688852905f1334310930c8397) (ReplayFast.packedGroup 6 0x3432685c7bb0f4a342ab53c7a10f32328a685c7b11a155a963cc87a319395a8e16786c109555a8617c9590a3070b0c1d8839723055a7e1308f86a4db00f493683d0ad3b153427a525182d649448709326a47b11fc0a2923cad375704857487f80a232dc43f87f923e55736266855327d1493609b8910a3ff47fc22b51a7807249348d395cc964322443fb8b20a927154c22b934523f94b7e3ad92de913b524c44e5699806655d2b4bd53b0a195a5644480cea6e3137c04783c526e15a4e135943c800f1214003568f807a0efc04184cf2d1d5a364048877111e5a32b48c32b05c55a3e42987fb25115a36b09940cad1705e49e84187830e151290fc56d243d5a1e4349232ad0b09acb3fc75d2735054e0a994aa8b07081c2c185d8ace317c498f55698f6255a245dc6f30af222ea67dc6c10d5e1242608c489090a40d25bdcbbd17721e8c5d44b6196c230445bd8b6d06422dba5bdc333064e2dea5b9d67116e5327e64f967f19361ea467d4fb184ba094c7d8567f8f4e1efc6544c9f8f761ee43d08c9eacef3afc09d8e84ace30c9c19f8b80acab18942c3530385ae4c0aaebc25b0af5468e26992532346219a97dc04725f601fa299c5330a5a10929c4c75b27354a2609f8094956711d407d80da9087013c55948218dba251a005c8211086002a8e5c03b2bb104669c494f8800b1ff4b2a800502314376347803b04c2437420693389037018c22483ee8243206c09051b982b24ba259bcb371af936c621791ca9af3137c14f82a32ced347e22591b8966f369cb3f8b371a2e347cb468dad1af216ac9638d272516093c87d4d799a2e00dc14f8d1f08a61abc16682c1053a08dc20387111b464a2434993ef1a4e36c42c483cf10e646b404b824f2d0e35e43ae83b706dd347e22986bf0d5e0b34160822f1a2e5a14b468d1f0b6e101cb454d1f9b5a111c31180370b9619d468f92b50d5e0b043c189471b62567c2af8589079e21cc43691ad112259c4a2495d71a4d5a3601b86af0d8210b434593c71b62364c3ad85732b1e366c26984970a115a2e38893ef1b455a16ac48d84aceb1d9c30f5671ace6025a688c2171a2d2cdeb3f8da7059a0b0459b85dd046e34449448d571a2e2b7caebc0bd1a7d4a26150829d009209a40f44d118082349c68892991a7e364caec824f2d0e59d46bc4d11877e0a7c94c8d932b664a246a44b37966e575c6d64b37acfe369c35782c10d820b3cb3896851a22122424b810f02122cdab44c2cd05960a2268fc4470c460b3416586c1059e50d2688c623059a0b2c16082cf1a3e34448fb80bd05115a166c2967f2b02345ab38c03d2d0a59c49458da30b560a7412780150422345ca4a8d84ad0f095c6b15671ad0a00f431186af0d820a74223928b049e368c2d585cb2ce24ebc00a83ef07e6126c58d8489092e339459b84c52a715a1601e80912ce6012c99c842f0852361469f94b1811a0a8415183c52961072e0a881caad03188c9ca567facfe5a02b41c6af0d82125ab40c0c11a7d59fe6d380c72cfe349cb4096732d0600f404b8803220e4c446ab8d631b0a4b1488e8dacad0700f4b409673012e1ffc43683cf1b46164c6ab5681818e099cb3a8d272532364ab3fc0c71ac635e46938257251559f614f82a3029a04aab3dc03302125092a19d4331af159e60638d26acef05e40995675853e0a743b3815d06e959ce6ab82531ac54f5e01e92eb012e04d49eb5671859a0b2c36082cf0b964c84a1a566f88164f2a8f4c2670b5647a2132ca2d063e293a022c0450d7e1abc150829d04ca07c40f4822b0b6159b619b832518b559ae0458045247159a612b857aa6634cc43fd56678976115ab32c2172389244601c8910a4730a8415183c524712e465c8832b16f5598e13e8d62acc309ac05041cb89b2072aa49d0e32925597e2d492c0acbb1d34b2dc7df0fb61c243c382dcacb349dc28745818b02175ab2bc6e90d85575e216955aa67b4cf4aeb5329a65205a2a17c589285d506e2d4941aa67f185499f552384c2548a99fc685267d4bf613b92fcacab096c04b5531a7ba54c2ac9c2f52b25265602881091329594e44788910ffa21ac3fb921328fe0394a15565184b6548ab27c58926195936028964a9f073e0c65b564ba3e64d2c8b156498eb6195ab23c2512c8d43d601a90f4ac8f0c1ca8c50f5842e43d2b21c2ed0435510e0a2921d247b48f44005411827a00eca214f8390f2504274bc03b26712ec65d88f831d2d2ec6130964296eb2ec45ac81c516e959164ed81c513e503de07b84aeac8709547515519835e54627c1c25b1f055906b20825d04ae3e0ab20cf9704a63f1291ed10f24795436021950ca817502c88554ef8792107432994ef0ca158fe216842b1dd958f615a836c9ec704dc7b1563b8d2611528a7c6ad229d58e64248feaac6f00f4435962eaad755ac04a5635826604b40a78314ac671d9c0ab4c138d0e304ab18cb95173a12e45cb54b58ebe055a3a9c7532969455e3589156a7934f2404b4e63a806334c66685e917d1092e207824a912f398c2b187fb10d2225aaf3c0152562579a0bbc177061656e29d1c05f07ee4e8ab17c3cf0b12195a66fcce10f5a337ab16c42908ad58ae06c8130ac53036424b4205840a082416e5625ac4a53b277fc10909122ca277dceff04ae097477d55e18eb615cc9865289826e))) (q (ReplayFast.packedGroup 6 0x3324b3b503b827a05247bb4d03860e3202680cec1028a410a667c5ab0c213336666903b1fcd333639d873920c5302e5df87b917592ede183825716bd2ed642c85d696af2edc5da8b570bca2d625dac5f117692ede5ad8bb90bce2eda46bc8d7199e17ac6664c098b12302c6044cc9828604e48c04cc5999233142f28cc6981717bc2f589d09813275457a85ed15c12f9e6048c0b1a065c146804be589e213bc54d4ba397462f942f38cc497cb2f945d1c5df0bda2f9a5a3c38f06292d165a28b471746148c5d74b478a3a146c5d24b45968e2d1428c8b4aa68b3fe43428feea53f0f848d0524d8cba4a7a075c033090a03aa8d3c14516653fa64858fe3a68a512a7efc4d1234d3c26325876e9d4f18ac2124e31807624c23acc04329fd18663ac86191fc638c444787fd018e11fc7534e319c623c243ac80cd1fc218649d88fe29c6303043acc7591fbe3f8475386192e4d1d663ac80cb1fc11d6671880bd1e121864a2b8fe28c333f7430c8ea7018e38c430c8ea7017a5c8a30cc7590c323f7eb718fdc8c3302447f080cf1fba5c84b4a924d1fbe3fa430c8fe49fd30f1404685672d025bccb1c8fe8adc738c406297228eb303347ee8fe1249a563ca7684891fca21b447b89890182134c2b38891026e157c784940d1e9a3fac0bc96f30eb25b8a926c453085a10a4215842f1fd23f7c7f28f09078a0234b4088889027204c926572795c63f8ab92d71b241d4b2e02b92170d124b2ab91ca671e11225e2698896ae43562471856e3adc63f9ab8fca6d27314b6e01b92db223d4ab602b843525595c7638590eb0db2193ab8dc42f10d221b4872887511225c66993944b0a36115ab8bc1d70e8901f603e83acae2b140424957138d9217ac3815711913223f4254847302655c3e392878cacdf1204b3793c6ade7134c3ad946f0a1a11ecb79482f877e20bab86c6211e05440e046844f22051b36366931f262b4c54474570b9f1a5c2680c82171c715c1e2cb859120c131ce639831f193914c62988898ac0b1af435b84e491430bec38841c9806a072227dc481114213eab01c0432c05161635486b70b7106e601581b90d7a1adc2c29604ae0b179c6034cff878a5c12604d70719fe30142f08c0899ff17bc2f48cfeae0f17c42f285eb18055c1621e8424ae0717f48c5469b8cb61a6a1f4c8fd005a0fa407f84aeae03197c34dc7790d365bfe46a8906adfb3fac7be83071fb55bee16882c3045d5be60b59438adef09f46284165809e10bc22c816527395bd6993880d2c595bce09a88f6a6df05f40c1955ca4cf19ec33a820b0bb13fee933920e9c87390c7fd52cba68a5032870d2cb21c2511a984c0d3099e00cc984523b821e06aa913c1af247544c6028936ea04f22147e1c41f103d3c6e2b18eb9887e1192721cfc31c863ae45338f1aa03f1b8c897501580da57043fa4eb99f86390cb79901f091204240629015111253b443991ad017a3ae489894232b1e3d7c7f590270ace58ca898c0d3008204dc898920e961f2c3c0729226961f2c3c0738b709f873f0c0608f1a9f87031c75c80cd202a5bd47af842f2de6407c244928b131223dc2a581431f8658cc7f55569885e010404a88f72ad22442b7ac0c72d823ae2b79d6f32dea032c80a56f58ab248cc4368891017a512478d56f3a5323ae2ab4d6e10ff5434614390d0a05f11c423781309f873f0c8175137a7f61fd4435926e9f87096c7e148658f6a0c941d388650e1d448e2f781c52ad11d1e0fc91368e8b0bcca75469f8e8a1a7c3a34c5d8de60b940fd9122875f0a7417982dc87571f0c8bf42b9875e0ae41d5433f98ba0c9c1a0833f17093176b798b6d068a3172b79c32f065a2de262ac341065e3152b78c44308c95bbe06791458ae2119289dd1452275342e190833b06663172600d6a71802342c65256e38d0a3fa291dc3c100a248eaa10c0632b412426a108908ad4f1dd4b5356a58f4a5a92ad7c3c12b5d35c60478d70a7eb1a3c9fa538586f64e1295ec3c125795af62b396e2acab169cb2a55a38306568aa9ec44d2a792b9e1768ae6a60b03f4b5e40fb81f64c126f7cb371bdd02be21a80aea86b111ca1a5235811248d20ffd2f903fd445e04191168cd310dc3345319883e4c62b76c72508495bae3fd93c0a61312148e8930901d547462ac91d0add31dfc33a5457806615640849456adcf1fcc8f956e580624d549094543a34a150ab71c4d327595b8643a9618aaeb223c446889110d61fdca3f83cf00de06fcaba56df8a363f92b6ec0570f06112c956c67b0cea09dc2de92aca92710bca4956db886201448ffc55323fd5b663fe93e6adaf1fec3ff887510da48942ef83ceadab00f499d565f8b46597a451c3cf114613dab69c03126a959560da85d12ca95b4622c934b24295b3e0189338a4c700dc3fb886d24c64fea9b7c42926dd001e01985590212001ab66c2690ca15b2e5368288ad93172c97396c78cea29b48f056c58aea4faab61c4170c9d5b0609b9178ad7f0fd49f553f787d64fdc93b56bd8a6249dab5dc2c305115ae67fb8ff50d1a3feab5bd0e92d6b4674a2556b3828a4a5aaabc86b2aad5ac63ba8524ad5f3d3c7f9816b1e1555beab781eca2d71b848b585b8ad5b12bc59556ab8912121476256a99a163004686cd0b1a195a9eb548c011a165a9ab54c7a10f521e6c6534d0d8f6a) (q (ReplayFast.packedGroup 6 0x11605f8d570d7e0b3420c81cb008e48e42c094630089072e68b83f71b162cdc0e58d850892111c69f8dad009e13a20e5cd1707ee362c59b80510b66366c0e5844f1b5a1a147c141cb9a2e01442d98d9b07a6106420980bf1aae0b341678d3f00d236cc0248d27047243840e58d488b670fdc6c58b37089a112c69f8dad09d31a14b31939c808b10641fb8d8b166e18bc05f8d57053e011cbad923909d216046bc844b1ac6598c6a48dad0d0a312c62983072eca18646d1822b2ae6162402294da8b03106405f8d57008e48e46c284131b6601341e083f71b162cdc317975b1a7e02146cd8d630c3616046d18a27272e223c6a493dd0396364a2c0c3f71b1602fc6ab822b1afa0a84023829d03d2093c59b862f2eb634fc988967889d30fdc6c58b370c5e5d6cb4443f787ee033468b43f79afa03145338d3e8473364c94c8d7c81870b3416082372abd02fe061823907ee02fc0dd93bf166d0fde06380c3817e093c0dd8d17006a030c6c58b370c5e35f41df88890b2e442c69f886d010a10bc448975708ae116446388830f6613a4721826f27da364a0e4c0971a4d0326b5396a91955030e06480c31b46345c0e48d8507ee5a8ca2d92411b5a02fc1278c212ec50fde0e48d85087a03241fb41c9819207246cd843f07ef15ac23241c990fe345a064c0c31b46345c05f824f0d5e0b0436082cf07ea36146be91a100a2032430089470aea07243be8d9b2d060fdc6c9848122965dba1fbc43f09a6399c80441c98d5e0b044a38035017e093c43b887510d648a48858d931b4e4b84947841f0c46445c6108d2681930b3c36080c31b460fd48d0846305820b3cb419766818706ec35f86af0bba16dc06185931af9030e6b180c31b4e344416681bb058208bc60285dd1a2e02fc12781c9105620ec064826d07ee193c30986230b02490c6d6865d18050fde60286af05821d741b1870d1c862f7c3dd8c0681930a745eb80bf037609aca1940c39a220b340dd82c1045e301405f862f0d1e362c0658270817f06ec35f86af059a0b0405f8da30462030c6d385b30b220324688976d179d032605f8da30186369c2c881bb0d5e1afc2d982cd17a603245e88d270bb209841fb8c2e97a702fc6d180c31b4e16440dd86af0d7e16cc6c5868f2eda310a5e8c6af058202fc0dd82cd04621afc06185b31b461c445f340c3818618bc59b8239819a362a061c1bb0186349cb398d63035e0b0416680bf0462368c688930f17a60b343288bcf0c4616042ef8bd0818718bc59b80cb1b1502fe0dd8c170c5e2cdc6c580bf2ce65dba05fc0bf1a4e00ec60b862f166e362c11c80c31a7e5d8c6d680970882188c88e87fb103e361211cc0bf1a4e00ec60b862f166e362c6b18d17047236b486f80c51a7d08e687d92dd1af902fe60b862f166e362c16682cb059e022c0648d1721f202fc61082890882188c87d92b50cf219ec03493f327d6279c3e282391b6543e660b862f166e362c0648d17273630866d68d63017e34fcb31804f087643e260bcda703761afc35785b91afa358c60b87e71a4d305e2cb8255053a305c14f8c210c360954b01832b0c320564886576f8196349abb6c2551ac55dae35f86af053a16c400a4d2f9a5e096c6b4552580c61124a925769889a159c0c09198a1bf4b1486f927caecf043c470421d8d8e08743cc883911e2062abb2cdad0b7e3612b31cdad2cc634fabb1cd3f1afa349c2bd8d62aae7011cab35287966e55cc9438d7caec306ec137575fa1be509abaed75b0c5e2cdc6c5575b911235f2ab9c0492acd059669f8d171afa10bc6bc8d491a1e0a4c0b284591b26223cab996bcaeb35a8c1f954db9a4e36146c594db1af95d5e30d8d62aa9b157c7214747806e013c217863908b24e74b689497111a07e417590e52a9a1d1ab33c04f085e442c1e7863908b24e74b689495111a07e417590e504365536056883119fb0e240788850823b20f40d79323001a047430b43d7809e10bc3fa8877111e4854b3383d699cf0104aa64ce199fa339c2788ce0aeab14dc8f04cfdaeaa33f43d08cf4aeab1e643d68cf6aea738e40a28e08aea32e745a885f117350f467d9825b1d5106c601e81b107a15d3e09b8f5697070f1c286849897032e0c5d58b8117512e0e5c18bbf0f662ee25c1c7b917055d3639791b2ae97194c2dc5749abaa530aba3ceaf1f1a094c7dc5745872a1e42ba1c72721f95d06743813b1d894836023920cae7f10bc927573d82763a0a673ccf909da339ab9dc42f2a8d5ce62228400ada310bcb68573791123fdaa52c42329495cd6210841b00595cce26c84d501b54836110920cae63382475982171d293dde7bb81451d261c04748572f827604dc773572d807a560a08bc385022d5cae4b68975097e260ab94c97900a600b2b93c96712d200b2b7fc6372dfe1a5ab91c3071f71087617681f904395c862f8818a998b1ebc3ce8bc0974f2eac5d385ef16a5235e46b8cc4ae0b050c30c4f779eee1c047bd4e8f9d1e3f92ac2cfeb1fca155c7f0424584ae09125b3c27d16cd25ce4b9898097871e8c5e14c0b97562eb43cc8bae9777019c223958497071ebc5dd4b818f5a302a5bfcb7f170612fc5c0497392d612fc4b956e392d6260425a896eacef3a4476081411dc148360d981eca303106c2854f638dbe4834a654cc9999246040a28f62a303) (ReplayFast.packedGroup 6 0xba412188f122ce59c46269129219a2f22b38c37d0759209666b9671104a31ba894c9f12e92336419e8ba0904b330cb838c95198612fc65986eb24e20c7425c8cb9031e06642369129104a266c24a567199ae330c64a87bd2dd212e465c84c5166259c45f78b1b80ee2c6ab38ccd72ce23352b74ccd7192a330cb7487bd11e2459c15c56e9866a0cdc5d096e919b1272628389c8add312fc65984b90a0e1b8cb745359885a4d62ba7c3672e2d5d261aa8126855f075c1575707898a2cc2b79c5eb038e0b8ab74c49508da32e2b54c5f12d2f070417151998f76335261ac0e919652b5617483ad15aa5c4a53ac1fb043d20963718ba10746152c5e481ab06fe29d465c851b01ea12e466b899117e21e5c15c886310be212c412816f022a32141ab8353186a31bc14a90c31996449c2fa8bef18ba334253ac6e314ea44a4236844523321252b44c4d30a1920164028098968b06740c98b44ad0f4be41f94e8d9e9a3a326cdc11509de366c42d882302973d340a540a9822a02a2b41c91b098225b2b3ec4c1123559e607480e5124d25e64a8895d038a25e2b39c043278959ae178835b0775599e33a820b0cf5598e2c185d9079200b2b01c6230ce957fe83197071f4116863a4864e8b3b167435085a096bb0cac5ae559b8c46113c9ff91b323da440aaafd397220554ce240947aaa33099c32b4ffb9ff647f29e4c42f2791539e6798cf50f623262a6dc39b06353d367a6813729b63892581c57316054d7e9af92dea9b7509c7af81371ea552c60d4850ca94b069403f53f7885e4f127afc13701823bdc7a781430c32255c09b80392b1e12249fb974f014e3d747af875f28ef0edc90f535fa8364d7aa33c68b1c85518e3fe888f286d50ceb8d9414a84f04dc7a680cd1c493d3609b8f4d009e482c7a743eb8dfa1bec1f54f4d9e9a04dc7a98137018a3bdaa0bc43d07ea11927a6cf4d12af04dc4ab53e1a69254ca7a6c13727c23d740a1813700723d347a793f7885a1224ac793c51eae1a14a7a8f5aa7c304dc9f0928b1e9d4f8609b8143049e4f8431194c31e994f867a5825b1eb54efe3238424a75b1d9cba4539789aa108420a965ea66b134c2b291a30a114c3e270948aa5c30bc417c81eea5bb186c12a8640a55f00dc08f5287883a0f241e384130b5a17dcb7486c2a4c71b8c24852358e921d548d951db8936296a871c7510ec646ca004c037001103be06984cf091a48cc434886f21c6205488780eea2bb1c7c8ae516d85a20b0c11b48a38ca6194439885891145458601e87672986193c12792dc8a7314e4a3b438583fa198446f40a9870a02a40b7882910b544de311971c902f134ca7344f390de21b48878891102e13ca88bc54f099a4d4a886c47b2d7943e626f812ca1df00dc7e1c05100de179ca7c4075807e034c03a4c5f8a9e133462f4893a21e224c95d4f83889621a47e18d84848f1854217825b04fa42fc00180012ebe091a7b1c05f07f201fa733c407266936b63c18fe49b4f11cc29b84e49b474c9c4068a269b371c6408b4d9385f20804117412582d6511c26881249b170154a234121a88e05ac26880d3024220226c2c86910da2214448854b2c5920668b08819244535e636180d92ba1358e25083f29aaf10fc26d84249a9311cca454d3f8aca5bca693c04f24c6202ca134d1780ce174c1f74d118b124a3a687c5cb27ed331e2ac89309957155c0a1891098a7013cb254c43903e5a1a617c217226d3086130911e982f01448b6806e980f1574a334c05807a04fc26793ca9807101ca2d4bfb810a57fa5efc29506fe43bc5614bd78f864e625e9c2e927492f4617d870c979f0e548f04ac38da60cdc15442f785ee3d8a4c8c6dd29a1231e1b4916891070e8c3ec96a91fd520ee36f92ae824f049c189482b8dbe0bdc15a40ff81fe505a360cbf317e21b643ed435986b2476a35fd70f22fe194a2d9c2512a3116063b3969689d3004c09643f7881e15349f042a1885e10b473f42938a02124211cc0890c4210cc44541cb84a615ea0e4c27d0076094c85f416584a62b0a08ecd352cd6377208dc4cd0a9e49aa061c0d301d502fe027899080eb021412a81af246a04743f28809107e02b408d8616808b0fdc6c58b370c5e0114bad8d3e808b0fdc6c581c91b0a10a403a8d17166e02fc6ab8d0f052601140248d271afa02bead480ae808b072416682cf00ea028c03483f71b16345c6c28051008a2cdc31780bf1aae343c14982a1054652946be80c3006e17740578d2702ca358c342861b1b5a207c3f9886927f60f3cb3382110c6e4a1a057c037262202bc43596668393072c0e48d3e83970fdcbae41c983920fdc03a9280839307246d183c500ea345c02283f71b162cdc05f8d57059a0b2c04580491b6652c40268d3f085e0a240b286850d2236b472185cb0cf219dc3c1841f1b36072c40490e510d6223422b92bb0a96364c9d6959b1af9072e1fb8d8b085e01d40e58d1682cb0fdc6c58d3f085e01d468b8b3708b222340b290e51b36072ea2380ad1a92058cb3e41c987ee362c59b862f0bba02fc6ab82c1059a01d411b976b049e1a3c68b8bfb1af901d61fb8d8b166e02fc6ab81c91b461a3c6be80470c5e1afc357858f0b62557c56e8053198e01d46d941c9817e355c02382a1053a08acab981e90b1235f41278041079e21cc8d680c70391))))) (q (q (q (ReplayFast.packedGroup 6 0x1b841f3842507df01148f643e787de02941d585ef1792011c2d583e7088e1e1e94183f1a6062caa1f7c0a508860b8c02380490b4e16ac32385d92932599c22080ce814b0eac2f7844317921d3c3ad82e3008e012400b80110b56191c2c483ef014a1094232867509aa011461b948a814b011c05290671c9e21fc82540a5882a109c023804903760fc405295c11c7a1e1c7978de5215d1e1e20a802f161e014465a901487e3384c774887f1da50fbe2f7844317921d3c3ad8047009200bc00785ab037616241f783f1088e105421e86fd008a522c236850b026a1e1c61f8ec71e5237347278dd120e242f49094c3f879e21b444892eb1cf63ba4779855528911e1e7998e5d14ce415a336c66d0f0e31043d08c3e961f109c99445ef8eb616ac323971d0b56169c0ef875b1792005c0088647258617bc587850109fa1d3c7318c3d8df6004c2d385ab187611e4022948a98770f9c9db84ae961f19f48758e628bdf159c280850508862f243b381e7008e01242d5864d0bde44ac61d8b61032a069c5878e7b1dd23a445e38ea4961f3d345878b9298773f947b28f211d82438472345ef8026141427e876725e5110e5e480170022191c2f796f108864b0a2f7c75b0b5643ac5e4874f0ece011c0ef8049005e004c3708589188a109c227844d089252640228e63187644bc28085ef2c62311c7698ee9093e30f2623d5951e9931163ad85ab21d62f243a7804703be012400b8011001e169c32386e1084a0114acd8b1b23da0fb437d8e63186d30ee2d58047082a109c024802f0026162461b948b08f2127461e8c3b1fd654b48394c3d9da6384c9948ec69877109c61d906720ae32ac81b4c3b879e21b4448842725d604d4af59505240930de6908dd31bda380c69d8e011bce594c22e4bc98dc2191c2d58011008e011400785a71aea105458d91ed0df6546a3c3c7a70f723122336cc45188e1e8c61e45d788c2033a204c443089210021d5c75b0b56191cb8e42e3808a0b8c38e86f903ce011c0ef8049002e00bc00885a70b56191c32686e10b12522c33683ab0bae132c58d84e108de10248f08bcf23da29c4161876d23121e1c1b648a380923aa240cc0491d5d1e1e0cf86b583322382204c7310eba1d6c3e381611992434c5b08fe5047e3d8481a8ebb1c8a438408d8f1d018a3f8211fccc9077e4bac75f8e851d4210244518087103248fc922848d047e146c61b45d7884a2c9c220840087571c7437c804900261ad48bf93870f2a4a143ae875b0f8e57442eb816119922d845ab903707563b02336c6f92e86355cb9c842487571d6c3ae871d0df201240099387250a574466492ea85c701141d5871d0df2079c0ef85a70b56191c32686e105c6522a1d5c71d0b4e191c37083ab0f161e0c0228bc88757191c00b80110e3a1be402381df0092003c2d385ab0dc219b435a8e6307560a3c16581892916355c06746b58f864624161828e8cdb1be400b80110d6a19f4ba1842487571e1c3e3875b0eba191c00b80110a661c7402485ab0b120eacae781e70092004c3268b6102c2137c0bc9634875740dc82192e51d810b8e38e86f90092004c0dd82e3075645fc9c38795250a1e5c3ae875b0f8e57442eb81611992398c64a42e3808e012400b801103762f4c61d8c4d0f2e1d743ad87850f8e1f0c336866f11661094270816119922e745b08b712ea20b8a336c1bb1cc6321433684e102c2434c6648c95973a2d841718b70990b19e4637c44f019d313638e800f17920e8486880ce9877005c008844108ca10943e291e1186b0b442ec8a6c97a70044007844707da11cc9734bc9a732005c00886f90f1e5d0c9c94b319bea34e494c8dce96371bf43908d48962f16ec94181ee95ab2fac5f084bf17c5175e16887850bad22f60298a890bd62a3243ec43310f90aee2bc88bd0d4a0aec46f474385ca1d0c1544a158e3a1b643e1876a8d47255cb9e8eae8bdf141c92f42af8f660aba1d4c1c30c7a1b3c2f7824311de23a445a88b10b361a8c1d448838e461dc2428cb170982131461d40d5942a1ec4509405b811e016c06a418789be11340c3484b8dce44ba36bc0f106fe214215cc6d703fa4932157c4eb0d3d0aa63da83a6832320940cf8190846b4c7c4789167119906461578cd7192a0ba415c8cd90d8e1ec40c88c6f19aa220c1a78c8506f64ddc2ee85f10bd617945f78ccb19a20bcc0ee94b88323335c41282af17420ae466c8cd5192a1ec436382e903222f241bf8bd306a2218c5f7884b11d60aa4b89931f0376038c66585dd0bca2cc466882fd1636080c2bf95070bb22b5411a4191986a4c1465c84bd03212b5622393de8323064459842b997420abc4128cd7192a0ba466a87bb15aa313465982b918de4c7c07188f11662459c0c893a517910ae63dd82e906ce49c47f58b310ada0ae443188eb097a5c4c65c8ccb24ee0b1c9924c4d81d231bc1b3861895ab17ac56a86e119952b562ee85f10bd617945f78ccb19a2076c3269220855f209464a8cd7055e33648948ba115aa140465986cb19aa0c8c64289f1189a0cd4637974f17de0df417487bb2e4253ec4784ad5855e33641918c8513e231341be8723063a46648f78cd515aa332a8f7c64d23dd44a60cf8824a19b02dc14442af863a1ec419b832518de321486682af17dd433618e90cd19961ba40f182b6a19b) (ReplayFast.packedGroup 6 0x1b0440c9043028614aa40cc6c1084e1d7403e8049005e16ac3988589028a20644219299206e419c587905708c2118c6e782e38022191c00b8425084e1d243ae80a505c6079c024864d29161384239912b02c22d145b04843828a4bac6e948198d82029402485ab0b1213ec59892e51ba62292360c4270e921d740528049002e00442d586470e62162469c8ee11a763b1c760948b091a051c1f384cd1dd2355c27d4427814a012401785ab0e62109c3608d391dc234ec7638ef3091a2b5477488a509f51b0621380a5009200bc00985ab0b12206459886c1026a05148308df9079e255c4348871025a05e4872816302ea42ac4218f388d8301f42d584270092029440c8b31008e005c00886470e62162497590611ba641cc23f86c11002102488784250e3e46c4a4584db20cd206621380a5008e005c01780110b56191c32687310b1239847278e69079e0514246886f15aa443c73292d1087e13ea360c5ab1b9e37446e6802f03761cc47948095100242f4887907123621b04833452ba5d64182213c0a5002e004427d807d08c216243238427008a109440c92eb1856509c6cb8870884f14ac27d8e431032228c03e80a5002e00bc00886470e6211842128b250996371c2138ada964b005c0088647084a2c940228870964b029440c8957002e00443238425099613ec2958e43114600bc3988ff115b749ac2a88ff2914702940ef80170022191c21f842509be255c45180451149228e37d86f715b606345ab481989f614ac0528049002e00443238589008a206421f88a5084a2b6c69b8d3109be058c9228d229033228c05288191c8601240178731091a3ac456ac4cd0aa251ea452c0170022191c5e9445588561152438c721261d19f6215963a8bdf1a4c721452b80fa011c2d5840708c601f227dc07d008e16ac2034427828a371a03ec1df002e004400785a70b56191c03e84fb084e15b42f782c1059a4624731867d225a109429583ec8bdf077c03e84fb084e15b42d5864715aa30f2213c1df09f62c8c03e80a50092004c213875d0e921f3c022948b087a067cba8443d826a332427092f2884f2c9403e854b014a01240178731084e011421e8ec31dae17bc76c4427964a01f42a580a5005e1cc42138871087a372461b8dc4887b077c27d82e30b4e16ac323843d1876175461e4871a0a630dc82a4427964a13ec05282e3008e077c01785ab0c8e16241e7804510e221a44678875185630f42de8c13114a2f2461d84271cb651f483b4c138b7a2c9427d80a50b4e16ac2ea843d1fa6425c84f8c13213930f6b8e8e62987711045e44c2b8b124b925e4d667225a19d2592c07d014a2c940ef807d09f6003c02480470c5e2cdc22980a50e921f3c7318bc9019e521c249841518792f262d385ab2772082c452912c964b114c2bb45ef899a54ca27dc07d0a960294024802f0b561cc42c484fb0bde2c3c83090ab079e10aca1645ef8c5e13ec59b80a5009200bc00985ab0b122f2227dc07d0092005c00885ab0c8e1cc42c485ef164a13ec69c8d3b1db62f4e6ab843f0e3e522a27dc54b0ad6415c0a284fa964b17bc03e80a50b5615ac84c45ef80fa152c0528047009200bc2d587310b122f4c6158b25187637d4855843d10fe420a21ec011001e191c67f843d0bdd30ee2a58bd325ca419c61bc4cd028a49aa5e9cee11d8e3ba42668b29891a51e4911407d814a011c024802f0b5606ec2c4807d16522f4a615d09920ae42840a2848d099a0f9a5e9cb251d662f4cb788465084e30dc8308df71be630ac79c4c37a5ca3fd2615d32b079d2f4e84c92e520ad2ca603e80a5009200bc00985ab0b1218bc59b8b2917931b045e48bd31d8e56747784bd395c62f268308ee125d604d4966895696531cc458790611dc242ac21583cf25d621b40a188912086115c3ae855721612c3e5878ec71dd21234911854f09e52c3e9728b0f20cd2c967308e1325ca393a591c6fb0dee398a452c0110c8e2c9ca0088a48d830b8c3238ad50d812c56877890a961f051408d48a58022191c5e98b270e42522a360c44b0ce90fc645284f887cf4f3491143ab8fa22f4203ec0a505c6079c02385ab0c8e1934370849307561bdc388971d29d21b0416382c10eba1d24a45807d07ce3f8458783f1090a414a1f8c48107e12c3e6158c67066632321f8ceff1cb50f9e00b8011002611946ab8415087a12bc23c407d8c9a191c02381e705c6029424983ab29d21b842d5871105be5c743cb86c10eba0f9c03e8489014a012424981e70c9a30ac6338c8d16520ccc07188f71d7d01f62468caf195a32cc64686890a9e0e0403e43e787ce124ca5143e79c9a40d40848b1516460ccc59243ab814a124c0f381df009216ac3178e6307e20f9c59b83ab091212147628ad520be154c2158c6901d2244256ac6fb002e00442d385ab0c8e19f4212871f0f0f136ca4545ef96360fb2221c4dd29150f9e249844307cd0eae1d58be088872b5424483aa87cf124c8298ad5090a0eae65785f1196102960ef8bc90756029473186fb0b4e1b842d5804523da00443238017084a19f461d83e687e3119421e844129310f9e0ef8bc90756029473186fb0bde011c00885a70b56191c370804523da0f9c593878687cf0fc42ec40a588862f240238049014a3c6c06743d790d60f5a052c0a50df6005c00885a70c8e)) (q (ReplayFast.packedGroup 6 0xa467e8cff045e37141a4841b06c204c4133824f078a3fb47d98f4f035e3b147618ff912b2348c78549598866188402b827d2492280c08a89589d8b0e4410082890182364a761c41d082619e42fc864e9b8b1074329422f99fe0be467e822f077630f66c08ec095ab10743018650845f10741e48025003e104c16a82cb07220e541c9838f23c6438c05c822f187a08aca748029083604cc0678dc5033a332456a972a9b8b390c0d08cc912fe262c3d08982845f0b2c16a90e31c860be416883951b8a08bc063826c9b8b107432885ab0c06371411780c71d49393e0e38f8699ff33fc4ec8e4f1c8627443d094e913a9370e59b8dc299ff33fc72786f9072a0eec760cd7d21c533fe72182fb13aa27443dc8cfe9c9f393c7214e65897a247a727c9d713a21ecc67f4e458f621edc5674d2d81ce2712691c01f0826064c05c4cff8352272a67ecc351fe92d061628b40996b14bc2544c358bba1074b8e8e431c9e35f42ee8cb51cca0f241e28c351a7635248718e451966462c6048cff14d132ce57685eb15b130d62ee8e431c9e1a1c7fc8c350d263fbc65a8e6507920f1467e82c505f217646598aec986b10741e48413078a30d267ecd7d1c86106c01483bb0196438c67e8ea91bda0d241b08d230ae234b2727ce430bba32d473283c9078a2bac8c585d9059a0b141688e4f181233fc53783bb21c63a460d48dec9ccb3b147618ec11c86177465a8ec51d8617a42de841d082639942f28d7d1d2229cc5708a6d0cf20be41dd820119fa076c1184e659c863b14761870115e932d620e841327fe39922f4ccb50bd22bd2761c5dd1c9e3b0c17d8a6f0bce26f2762c5dd083a5c747624ef18bbe178c4e84ec599fe3b062f085df15e933fe1d18e431d8233fa761c2ff1c9d33fe2ee83c715ea34ec5708d490c9a35f46c08cfe9d831c047214ebf8df23a9e38e91b295870b8456144eb89d625d2752d6411d513a861e28dc10b7e376a06ac0d514093a461e28ff90b7e3fb2742c6db0b6d39961e283c90baa37046e98ddb0b7e1a1c5754e5d905a07a22f4c5e913a1396e8388fcb04fa3ca2727c41d23121c34726c6db0c9d391e16086af0e19391620e83c9004a104c8f1871d22ed380e6a48afd15ea1e945374df99c8645a4a658df78e3a35226fac9d1038a28b26f9c2511be618044f34df3883a0f1c3288dc50e3a463269dcd3b15f22bd43d88a6e9bdb37b45678ad30f5a2b2a6f6cded15f21ee45804ded8f661ebc57a4de595022a4c3d98a8a9ba31c746e6cd4915fa1e9457a4dc7944a1eac51a4dc5940227e43d089fa9a9335243d487bb160936f66de87a90f6a2c226decafd0f3e2be26abc6011515352653d87a114e534ee69c8a770f5a29ca69cc7bb0f6a2c0269bc7bb159d34b609889569a47348c3d687b5130606845394d23930e2c040d087bb14ed348620d8029026a34849799035027e3d82690c41b005204d40a4813d25e63d9a67fd4ef0e3a522a67ec41d21c6194a66cc7892915335e49784c5151d334654d846314f925a64ba846312d114ae20d852a9997439443a9612931f00c44c74cb58bca179c4ea4cb38be2273a658c2030bb532be37281ee995721a4872931c992b027c646ca3912ca229419497171439321650e832b1471319e56e89cd0be22b82626cc4d06420c944ff4c4d93c60cbc53b4c499892278c1938a1c98930c8418f89da988b31144ed8a33065e286a622cc4513be0d0452a4c45864e0cac4ff4c4194e624b425e8a60987f1bec16a82d90df2429a61ec41d0b565b3261dccfd1062086a61bc92312aa038c4ed4c2b878a0ff2609ca7714660c7c52a4c05a1ce447a5e9ca81096613045dbca7f297e24ba077c13901dd2e4625d84b912892e1654d8b31155103be02080ee96630f1c1e284c5097224cca2c8a96964b1b842d84b1b89023012587cadb157a12dc4a24adb896a130c49a4ad588360f1c24984970dc657ba452c96514720cc453b48a3889a023426e8ea683c3014401b923310d221cc87288750ff243a4993922500de01b41c480f103f6041ca6441d183a20784016487b80be54da264c87b099121c6745813b1dad210e5c8831f066e2e1240cc2cf0582043a3e8c08f09b24b9a360c4cf027647422ebc86d112258b2295c029025a0d5409944fb892611e2230c77f0e5d10f631184410cf50e660f38398884f16ac75942e3806e52ea0f3c2a301b2522a0efc2c505664d82052c4ab26e2468203ec1e7033a109c0f387d105c614ac3ae80a503be012403e86fb1a6e34b40a38b5680fb109c0f387d10c8e01f40228011002e13ec23084251636118c3a4948b08de08fe0d188e083cf16243268647014a01f417180450022005c27d8461084a2c6c2658463084e1d243ae81e7009200bc39895db29162294438846f02c244ac5b08ebb047e3f92171c5ab008e01f417180c5080d10265b0861885c710f420484270eba01f40238049019e175c2ba8619029201146c088a505c63fca21ed2990813109c3ae807d014a011c0248017002216ac323864d087a37146e3903502861b04204842510e244ac7e48161176e3d9a360c0a5084e1d7421e9035028637143a48dc72916011c03e8049002e004432380cf0bae355c23182e320bd10f62c492eb014a011421387490eba012400981431b7a10f4a45452b884e1d7405285ab0b12) (q (ReplayFast.packedGroup 6 0x25b420d83c7078a583416391a1096e25c261bce4308360f1c4c3850f0f62260c61ac6dd092d03560d480d4976312dc55d474595962bd425f8aa481ab067406a434d8f462bd206ac0d50166106c1e3834d0ede1fbc285434d9c8637b44aa81a3069a2b2c55284c112850d36014841b032604b47218ded05f60354059841d08260d3406591752b2219ec64640d58166390c20d80d506b60d841b181a3035237b428689550e8a451cb3c8aac92ab106c36e8b82869b106c28688b7130e1ecc4ba40d5833a30d41478cfd0166390c20d802901aa0d34098895712aa22dc0d4850b1762264461b40d5851e33f40598e4312ae27fc3d980d4986b0a3c059835f12ae390c9598c3499fb02cc67f819d12fe27e4147841b07920f1c0148cfd069a04c41e888b71baa375c3a94cfd851e106c0148cfd032604b267fc31d083600a41b0834906c625fc0988a4f15f2064c0d489ad1b362b2a67ec97f083652c445b4caf8056005c3708cae976327bc3dc89fa940b2ec45024c958722586a646cc8d0d221a0c82d4c8da0b21a2c83a4c67838e3e924f9c63713e530f6073896c986b27fc4fd87ad13f130260d1807e851f005c1474ad58a6a29c2502cec91f9a3e92501cadd0c7a2be24accc0918cd255e1e88ff6916f255cba047ef8dc6125a3cec79d0fde2b5c3cc8ad28fdf1e8c3d78b088f3b2c04582879d159d1d16b418974851f067405040d5835227ba05cc1151ec102ce20e87450c9e1d146c08d7d051e02cc1088e43083a0f240158017004a104c8f190e3017229a453787ef1f0e07bc8b4871d256603523f7c1bb038a37e450e422fac8a07040e18a28817335f46c090e31fba104c1e4841d004a478c3a2822f07760e541c780b8845f00ac00b82f125c208bc7c340b99fba107420d801f082600a41dd9591072619ec05c813319fd1d166c08d7d186a3fd472185ab1f0e1d14871864d1fba37cc7d947459c860a3c61a8ff50e5e1d140d48de48e8b30d47fa8e430c023a42397ca5b0c0234ea147cc351c860e8c1478ff50e8a1cba3b9c60115251cbe147872e8e8b34ec3008a930f6a2a2a2fecd571a75167686a837086271edc3de8b008573391458087bd15a50a3e61a8ff51c860a3c15c829d0dca36048d9871d0746373215ccc3d1afa3f74059821102f610741e48025082636047c391e3045d0a4e25a8ab0845f3fc4249822e851f02cc108841d07920f1c01284130dee1b6447f92b3058205ec87191e309223f747f88f87045f12141538a2082f700ac00b85ab03dd02ce0bd80b30db21bdc20e83c9078e009420988ff2566210416082ff123e478c4dc84911a5902ce147817b016633f4721841d07920f1c1e28293045e34141cf86510c164e64ba782b90f7a1eec565852f157612d41328aa485730f1c57a8a2f0f7e2b3c15c826515510ae607380e9128a066c4c1422f9c860a3c1178dcc85270a3c1178e431b9a05ec67e83c70df21c746be918c851f08bc4de817b1c8629bc14782231a910a3e117817b137a29bc0598e43073e4e64147822314e50a3e1e387b914ca14bc53084b514ba0996371829282f708bc67e8e4304ca08bc721828f137902ce1178e43016626f40bd828f93ae1ed44e8417b9c8608bc05989bd02f61bdc36c89d10f5227646be8ea682f726f44ea87bb13a103566a48a6e816708bc67e8e4301660ae4502828f02f60352147ce430626285c37c841d0826438c165828f142219e43dd85fd14250c4e3d48a10857302cc1178e4305720c4c70186f71d810c4e37c8ec0857308bc67e8e43003e104c761817b024e02e415c831316021ef43d28ad3287e2c22189ce431c8a1ec43cf943f16090ae67218a7714e61e643d78a7b287e2992059c22f19fa390c05982659a7605ee20e86030c9d049e7fc8f0b04fa3eca059ce4319fa08bc059817b024e22cc06396fa824f02cc7218cfd045e05ec00b812704ca063405042658e8a390c20e83c9004a104c3268fdd192a35f46c091e31fe20ae43df82648573106c014809f032a35144ba81411e9d088e17f88fe824f1d140938fdd082600a420d8133083a32541118fb31e9e17f418386791496280c527865d1ff1088e7d98f4f060e29443dd8a4e824f049c7ee8c4914720ccc50d417b84da3a9456a8dc513c627ec3a287a514024694093c9df18923f72059ccfd083a0f142d58229016646940bd81270ca210f412780c51fda3ecc7548f0b1ff210cc31080392ba5049e2d5822902f6088c115841b003e104c01480cf0172049c3b9831282f71074015801704d205ec57f40b399fa08a42d5822f186a390c015801712b202cc134817baa5207c2059c9590452088c11585ab037618bc20e84130ca25c5c0bd80c50166287453482b90b3a17f42ff88b714e611943f7819f191a4f52059c41d0456106c2098029016604cc69086790bfa17fc23296ef033e33244c187bb12fd34867ee8cff9f663c2c7fc8f4f04fa0c1c50140b3883a16ac328824f044608ac1e4802508260f140b18cff0cf235f47f68d811f663aa47858e331ff2478c690827d252602ca15cca6f143a281453482b914d533fe1e48413078a176c2ff932f21b211920bdc01f0826370c06780b91b0205ea4acc5ab0e5f1074327422f99fa107420d83c719fe0be4117895907760b541658395071e1cbc8c6864e92b308bc6e282671f0e) (ReplayFast.packedGroup 6 0x140455482231c86066c06a8a730d1a140455481350166106c014872f026204dc0728944826f1b9414e813507920f1c17a89af056a1d4ca558d51026e34c2397c6e50e460d4c3b5463d878e498c059876f033604d420e801708261cbc187863d06ce028445b472f955202cc0cd87690dca088a31ecaa9044703a4517419b81aa390c4b8819b0e5e088c69d85050c7a1a366a48ace8c7b390c06a897103361cbc1118d3b0a0a1ef43dd8aca8bfb34ec721436f87925422111c63d0e5e066c4b880b31c86088c2828a15057334bc3df87a915ad088e11182b90e5e03540598e43079200ac00b92b303de1dcc36d87b50bf9088e721872f0422088c1b7463d8c7a1cbc721897119fa0ae43b987b501aa02cc1e4802b002e55bc36d85fd8bfa16c231ec72f1c8633f41b7c2b90ee61ed465a43138056005c72e81f085730ae441582b90e5e066c4b880b31c860dbc3d883131c8614141b4868c86df0ae4397819b12e202cc721863d06de1414346c6e522e6272a31ec15f06ca28144fd436f9c8602cc7fb8b010e7225c47cb8c3d13f609547e242b992e202cc39b868d1afa3fdc15c8b010c7a30f44fd42b98d1a1cdc2c48d7d12e2066c721872f0572140c37680d501660f241e387b10f4a28cc584914914aa0c7c69c8c8d06dd34e67cb81c71a7227fa6bec68d0e5e066c4b88e430a0a34de6a48d37159535263df87bd15e934e60ad8274999b2a6c56784c3096a24e4a5f8ab09397272c56b87a5159d272e3de87ab16091a363468ccd044725c40cd85050e5e390c11189ca9a5f2bf43d58aca939727443df89ca99fb1bdc0cd83c9078e1d4c16088fe999b1a3436c89710336141439b85890e5e02cc7218ccd0d76356c3b5836b045d333636c86f707920f1c3a991b3142a1c8c6e381c51f2e0c7c52287ab14ad1a3639b8ccd14662a4c346849b13ad1a3639782e10166390c0e28fa50d1a3e442fd8af915de1a0c89a468d9c861a3457c4ccd8e6e1cbc0cd89711c8633343da8a2d066e07140ae8f96999b1cbc72187b51a911cde397819b12e202cc72187370792141466695ab158a1ef45704ccd98ce2b143df8adc8e6f1cbc721873715ca1ed456e47379c8602cc2da80d50e5e319c69c85fc8e5f03540598e4307921cdc66685b90b6a1b843974ccd81aa29a439b819b12e203540598e4314de333453b8d3b0c6e3e9469789bd038a070c50e8cfd13c534be06a91da999b0f241e3850514ca1e9c3dc8a7b14e61be450a875302be0dac6ea8d2f13c51cde4b8802b002e1cdc6668d7d06d20dac0f84ccd999a35f606a87371c8634ec6cd92b31af9366e015801729b133360cd897101aa02cc721850514ca29bc3d387b914f628545394737833625c406a80b31c861cdc66685050dc21dac532871d1a8b29ec3d38a6e999b03540598e430e5e29dc7fb8739079240dc2d886db0e0229ca39bc9710e6e0dac06a80b31c8629bc39796b88e6f25c40cd80d50166278c0af8956833725c406a80b31c8600ac00b819b0e6e29dc3b7836906d633340f481f10dc220b43b48df714dd333606a873714ee02cc3b7836b13c60da450e916b1c9e29a239bc0d50166390c6cd8ccd0b6a29a4aff87371fed333672180b31b36351466680d51b9a319c5348dd1137a07140e18dc49ba3181c52d4dcd9c861cc406a8d3a9b8b278c1b28a1c9b37390c39880d51a761cc495980d514de02ccb5c8d7d9c8600ac00b872f14b6355e30381ee833728040cd4d49996a27426a2cfa50e6e3e8265ac49b151528a61e383c51969280672180b3228d066e4b880d50166390c0158017145235143b7836906d6066c0f886e11ba21da20cdc0b30ede0dac7218d49140a27ec3de87a513de28049d586e313d6130c0cd89229a9302cc0ac876e9a8b28a44b883131c8534b637485b89a473ecc12a8f86991b02cc61ec09f04e10c4e189819f15a528a64b88a29187a1dcc6468cfd86ca532a646c773191a28cc0598c6715ca275c0e28fa119fa26442428aac9a4322e434188c899fb0f1c67e8cff8dba124267ec94901ce2ab2633c3c918cd1dce05983c919fa1b6c3b985b099fb00ac00b92b303de323624d8a92987b28a405989ff187a32345728af90c723fda646c02b002e20b495981e8987b02cc1e4882b187a319e36d85b8987b28a457289ff1c9e28ca514c9710166390c1e3876f0db20da41b58c3d19fa319c6468a29158a35b449e849901ce2a7a646c36906d600ac00b86d919fa07c464689db02b22812646c7a906d20dac01580170db233f40f88e4f13f1319e4b880b30ede0da41b5802b002e1b6467e81f10ed21c745008a35191a2ba431c8c6699fb0f242d885b90c065482646c6d901661da438e8afc987b1b6405987690e3a390c3df87ab15f925c606a80b31c8625944b88c8d130630f43db87ab130e262c36c871d0ed130f66468983187a4acc4ae4c3d92ea32344c18971078e33f448d8cff130e1b6424c8c3c99ff0a94646898312e203544b280b31c860f241e387310f3e33344c5837122921b7461e4cfd991a260c06a89651c8635b44c387b512fd32364b880d512ca02cc72187b10f7a1e944c3897513164eac371896d0986246c0d2897492e303544b28e43186e25c44c187bd12ea14044b684c3034a246a4b8c0d512ca390c4b889750f7e25fa4b8c0d512ca30dc6b6891b0a02)))) (q (q (ReplayFast.packedGroup 6 0x249e1bd886491d7146c560421f85da087a32ec65d15e1229632d8a0e90b70cdc1928a1a857b0b9442d8863109a0af4528821f843e45c4573484d85ca213215ec2e5057a07ec15483251495216e475883515ce087c0fd8aec909b0dec19282a8908f177405c879707920f1460685f50cb22a14b7f8778905b0dec19283a690470f24742438b87165c0240bc41f27050c261678308847b020c11e47658a961d923f8c4bf1661168631385a08f6f057458147af8aca205a11cc3c104711e7e19d8c548f3b1ea4686473382764c2236fc03d079d083e180913280cf019c10743ab8db20eaa29cc4730a711b5e2238d1681731cc405c463d806242f22fed5db2cb50e4e21a96dc86fb111cb0043138072571a184c2c72be508f621491f4845f15948d141f98076548a0e3c3c9078a5c0a0d3c07907fd068652889fb142608f4184414b897a250a071c22f139a26e40e389b6817304dc05c8e4301c629943d98a6e81c702e409b80e303f20a5453d8a2914c2069452e84b7125902e607180b9034207e40d392b3022f045c493895d01ca288208bc0d512da039c48d40b981c60a5420d83c708260f1405c82d305960e541c9838f06fa0ec456b8a57136a151436f84b1146a2b0419596de822b0f1c67f40b981c602e41478e43022e107432981152275045e4f787b313f102e607182fb07760d84b3589551c86045c3d980b912fd045e61e8974822b4acc18940e39c86038c3d78295026e17f453d8a65022a29c42978a61097a069449641159c86038c3d781370bfa29940ca81370bfa390c07187af14ca067c014841b026604dc4cc8a390e3225944528117022a216c411814b09ce13c42498a5c8bfb3a4472144ef835206744ba449b83b616d2071c295026e29cc582839501c60bc4b3583bb051e0d744c1802908360d1c0988a510352064c567850d136213bc24d40e3826e29cc51785fd128a038c0ce89828bfb04dc0d18a72893704547464295826e390c3ba82950f3a126c3cc81a914e5166e4c180e312890c264fd8a2f0056005c4ea81e90611140e261894889371dd47218295026e29dc0d4879c86fb107420d82d5071e5d3214ace4303f20a54556879b15490a5624480b2844707e453e41378746390c09b8d3a8337452452a4137826e390c11187b7152618040cd4223826e390c57287b715f207e455686d51526066c24d85dd0bf6275c9598aef05ca07ec5198579038a086c4198d21106107e61e38c34826f390c3db81f9026e088c1be85031c861ed41e483c51b7a2a9456e8a291a0a1b445458abb15d6126c37a84671de215e44e892b3145a0a540e28ac3108e21343f888b50e66166a281ce430f6a1b6ca688dbd154a250c5148bb083f3088c72181f90a0636f472187b5287e2a2c209819b0bf643fa281c7b71c8507e672181f90f6d0df61e386dd0a0630dc24841f98446390c3da83c9078e36f450889ad14520df455d86f501ea17f456e882d0db62744a68914905ca07e44a18a4f052e0c9436b91508bfb390c3da8a8b0936274495982e503f228b40e28bde8a070f1c2818cfe84470e8c2fe419b878a118c1fe4137826e4acc72187b10166066c11184891551088e1e386eb0931066e09a841b078e088a09bc1351c860e8c09b89cb1a7504de72187b5092602e206ad6791442038c49940b9954a03a451640b3833604d409b89a1132602cc4e580b9092618f205cce43016602e40cd89930f3e2b5205cc19b026e264c06a8a1d01c603a4496899114b902ce4d080d51c8602e405987658572351239bcf4d1d7604e474340b38166264c09b819b026a106c2858a251322038c49c40b9816604dc36c89930dee066c09a80d508360f241e38d6d0a020654b0682c123661d4c39181350052106c0968b0d0e6e02e450d80e3125502ce09b86d9033604d4059841d08261dbc3b4830f0ec930f651280e9153526864d08137033604d4059841b0db21c7475f876914030b04b0649a1826e066c09a841b134226442878a010336264c56ac1371342264451980e9155926864c9819b1342066c09a81371402272e20d83c7186a143a4d0c94901c628ca3dbc7b715f21efc56947b78f6a1edc5654993a56604da4b8c3c7092d04de72180d5026e34ea397c41b005204c456a812c8d1b04d420d83c7116e088e472850e826f066c09a80b31c86106c01482230d1a0a74372872f02623afc4b887a51396295c4c988b7026e14044a584c3155d264e14e86e51d7e04d400b80a106ce02e40ca89b492e30a743728ebf033604d406a80b31c86005c53d87a314ca25c405083670ede26bc280892d098629724b8c0d51c860a743728ebf14f61e8c5328029033604d420d80b30e5e04c41e383c5116e04dc2808567125a297425484b714c11dce37183c709211a3606a868d143a1dcc2498a5d098612d449694bf14c11dce72180d5033601144b88a7b0f462994280877292e31c7437c91b30dc61dce0748a5c8d1b390c1e387a50f761fbc0cd80b30d1a1dbc31e819b026a106c0148765026253c453847659fe204ec7a7468d833604d420d850b0d1a04d420d80290c7a436409690d30e6e02e450d80e9147d02e619180b88e6f264c07489a08d1b106c09a850b07920f1c01487650c7a1be486c91490ea604b46a789ad022a293a31ecaaf01d228d2111c19b01aa390c539868d0c7a) (q (ReplayFast.packedGroup 6 0x390c08a87db0fba1b6454a83812bb6104c23283c9078e011491a874d0d861c54391874b1476233450f94a11909045611180811502296c54587bf1c8610741e483c7046a2a4c3ef81c70c5e193c30186db138245241728a3b064a20b443088b1055e1a7c53e84e70229071e11180811502296c54587bf1c8608d43ef8a9307920f1c0e386030db616c463389c1229217742fa81bb05ca28ec543882d03f6531c43141c7846a011411180811502296c54587bf1c861f7c54995db082611945428637038e27042f682a8838f08d45498a8b0c6e011411180811502296c3df8e430fbe576c2098465038e2a1c2ef82a987920f1c1e28889202240a48028f170e0a1b0ca498781204508d6022822314b602045408a8b0f7e390c3e18a8f2bb60f241e38ebf0e9a1b942f08a1f046a0aa2111c08115020bbc1118a8b008a1f1c75f8e430db21ee454742ef952602e411187cb01022a040d18cd68553469451d422381022a0407e8a7f09760d3a040c08104462a3c19e82a905d20bbc52d834f834624ba154cc0d151e2a2c54a87a11c860aa41e483c707461f641aa88e711e222e48b3834f063a0d4451d829f0e460e1450f86e50d860b54459438586a228ec391831d152a10740158017003e104c014833506665c9c4f3850513e247bc33d8a07150a264c1c28a8686a30c7c1908a1f2e9e279a1a7c3810f420e9a19eca8b0102088c54782a911921e5c3e287cd1526296c36382e90e0623c48b3802b002e007c014819f032a5c9c4ce833d27490aa61e483c50bba17948c58a868447088c54a87c901723434549422381020bfc1118a930f9e23fa111c081038e2a2c543865b0a961cc405c879b0e2e180c3ea8a8514b618dc36785df07024e9c4818907115622c446a90c70e821cfc34a8043067a59ba040ca8b0a960f144e0834f151e088c54980b90f2e1f543e48a5b152a0b9438b838101022ec44f98a870cb6179c0fd869b274e4244b168905120e223c41a88d510d6086c885869681030d3c5478223152602e43ea8a5b0f922a541c0871713822a2c172879706a20aa442f808113661de4503865b108e2a1a1a8ca8b1382088c549834f151e02e43ea8a5b0f922a5438b83810e0a0d4450f87090bba1e5c2a5841d0056005c00f841300520f1418e833b067a532c56a89e72e4e078c04f8a850c1a18dc423867b140e197c1c58ef52b7a42521a8c0b90f2e0f1c36983370e86139c248848d14f9088e1a78a8f1ada24bc111960b01ce287a1a7c9c115161bfc1a88611150a0d3c54983a91193390c3dd8c0c87532a2c3cb87c504862a545d888e711922a1a1a7ca85151617c420e873101721eb457386370c9e23c48b38d170f9a296c89183a9109a287c4f38a3b069e469268bca8b152a2ec44f98a870cb642da1a8c3511516390c05c87a115262a54441c6e10c1f011475f4351981a1e5c4e082ed151617c41e483c7008a0d4454986e10f8a2a541c0835511e2459c1d3860f246a1b0c3a5831d0dc2345c50f8ae11106279c1908a3a8c1f2a2c20e84130df64ffc3078e010cb62a1a68bc31d0dc20c7c1998a3b13ce193444143558e061b2c1328a7c86a30e8c3cb86ff15160f240158017078e007c014873115ce26c43ec88f122ce213451d87292292272c3738a1f14fa0cdc1a896a901d20dfc4f39727133a0d549d04c0d8352296a5dbc4b509862eda2f0c5dd07920f1435786e10bc23032686c6d919ff3afc67ec2c1297917fe1e483c50bfd32d614e8cb38dca1b0a658c33313bd323638e86d924fd321607e87731269286653084b314b9233618f88cd1fc23f9c42f868514311d967a983071f6d12fe69b8a6514e61ee453742b98eca0ae453242938fe22e14a5f84bf052531566a68d9f2d3a365a61eccc912d90d361a687a70f422b3a1a6c34d159509961e38264986b1b8c61a4c378dc63afa61ac3c70a0e1262609ca2d038227e2606c3c9078e284c4ac86fb17621b848aa4bdf8f421ee456b4bb187920f144f985d48cbb198432e8afc8cc3197c3308aea9663095c30c4b0d85b20b3491a44b9958e12e455b48c99172196c4644b0395ea12d455d4af9955a18dc5524ae183c6278a4f7c9ef130d2b5620e864f264a194a561c8891e312a5e0fd964286932224754430f883a106c1e483c7082600a4098830f069226c43614a258d0a3ada510c03d2615284e2f489cf15d617c4576485b90b6304a507ca03038a28b431b8a329407275c31b89d093e7107400b8025003e104c01483c52cce598c33a45e1a31617824f7c02b002e007c01497290c6e25fa4f1c3c91a59272e1e483c7053a595a4dbc9e3066e276a42dc85b190926c637b86f90fb126b657a814b82962aea411c8230bc22bd24d0cae1127a12f455a45e190462bac2f08adc904732cc2ef85e515c1180e301882292ab2554787499981de3d4a4c9c3c9078a32c24aac27d1f6d17fe10185ff0bb124e616382d7046d1fc65c287f10986130456747f192721fc44a24935932624d44aa89329327264c4aa84bb1535264e55884c1152d264607e8975932225d455884c51579264649c8945097224d207ec41b078e104c1e284a9234203f42a24975897a12ec5674955896e12cc49c4137826e02e453b429581720a545844823883a0f2441186db03b6194c2d8492d925627fc4f989f89257280c31d863915c9) (ReplayFast.packedGroup 6 0x1a5a191c6010c9d0a5614a841b0052031c1db819d032604b46648c3d2cfa13ba15cc0d50836142414a841b0052032c0d183b7033a064c0968cc9187a246c2608968834f0f241e288232316256206ac0d5034e020423182b90dc60a4e1e383c505262e143f88acf0966516455e42b981aa069c0408463078e0f1415c83a91d7e0b3c8d0832307f620644ba4323878e0f1416791a1083a106c0128d7500f225d215cc0d5034e020423182b90f8e0bde07e81a312e90ae606a81a70102118c721834d0c1e0ae406a81a70102118c72184bf0dc606748c042b981aa069c04084631c8612fc3b981a30fe1071e1e48b24834f53a436c8cff034e390c06a82db0571069e0d386f70ef1069e06a83530f9e1e5c0d38a15069e46dc38a81c70c32106c014874302621b64209846508a610746428bf10bba17ec33a826f06ce10c4191865b05ed179650c8a64864729ec1918a56886329bc1918a4e86cf29ac1918a4a85ef40740a08f5c84df262c4b0897f06ce25ea0e3c6d901aa0d4c3e7841308ca4eec1a7841b034e285407e853f0b621d0c13781c705ed09be0d38731077a00ac00b83c503de09bc071879b1f023f9c7cc8fe51f36022430d8431090213342a69366869f1b640d380d506a61f3c20984650b621d0c37b80170e9605ec1a782c10e22181cab385e504de038c3cd8d588bcb1b641a987cf08360f1c34f43878c0202021b3c3870d350d4e0d38a151c860d9c16d80d4834f03540d382db88c602020d3c1a70e3a0b6c67e817a85b70b6c72181a70df2035420e841b079200942098029097e011461b91e321c6032c0ce8193025a1d1466489690f72260a16dc1a70e3a1be41a783c9078e1f1c3ad875522921dcc16d879b0912179437f8a5c85b71d6c0d386f90f861d7491a87731b7612045c241a7834e1d2416d804502f50b6e20981a70eb6106c1e383a901fa1dcc29f8045246a0b6c0d1943a851f01ec11b41a79c860d341b38e4281ab035414786d3034e0ae472141a7851e0354040869700f2069c3ad8c84834f020406a828f0da60ea434b807b034e005c36c85b12ace05ec3a583528b630f2430085b0834f0a3c06a86d307521d0c39781a729961864862879a8e870a7c391817a8e5f1b4c14795db0ef11b4e0ce81a686cf53a415c41a7851e0f1c0d387ef23010d6616482d50775069e04083c5034e0a3c06a8c8486a701e4642428f8102106c01483c5051e1b94132960b06a60d9c1ac819f05660b241a787230e9604c41ff80c7091230f21acc28f2c160d4c1b395291c860a3cb0580d505e2380a1a9c08101aa0a3c0cf80290d2a005c132917b01421b9420d8e031c860d4c15982c9069e1c8c3a58131187a332448d84c313050d4e1478029033e45ec06a8e031c860a7420d83c9078e0d4c3af874d026215b462a428f833e020434a9715022d06861e283fd07fe01ec305417b8dee1b648d940d5834206a40d090d90f8a03540bd86f90e3a0d3c014828f063a1e6c3b790d30a0a446a147c1a10f8a1c7406a86f9069e0a3c1ac872f0da50d660cf81a0851f06843e28e4302f61c74a208a291fce3f843488aa5142a1a4458141a18e86005c06a86f90e3a0d3c01585e10102068430281f100f605ec30c96952df602840a6828f06b21e6e6248a391962286a3a1c081034201ec06a817b002e5a540ac80a0834334340d0879b1c86035437c871d069e05eca90876901c60f241e38045186e1d0a3cdc6f90ef30f241e38771808a1d320d0c60f0dc603541e283c902f628542f086f90e3a0d3ca9087690c1634148d281a08ed30f24ad547438ea633342af855b1f5d1b4ea6d836c84df0daca2e40d582f61b4c04f96950da605ec137871d139203543e187c50e860202369c26f01aa1f0c3e28081078a1b4c37183ff0e8701e43f846ff8dfe25741918a1a8dff0cd418f89608da71f140bd871d08360f1c3b8869f892e142a137c0d50f861f1437c808107920f1c1e2874d0ebe0ffc03c8cfb091224cc55484c5153503560bd871d0836035436c8a151d7e1da41b58a0081ab390c0bd86f90e3a0d3c040869f00f201ec137836306d612fc369944101a909be38e876b195e09ba0bdc081078a05ec03d83fe8da725fc4c187bb12c905ee04083c502f630dc16782c123361a54a5e8cfb0a0225d234fc0810d2f0f141ff4695878a069a0bdc081078a069c441817a8c1b37d456e417b8df205ec20e83c9004a104c30680452539183637c871d069e038c2f280d512f1179637c841b00520dac04f819f02c206340ce8c8d026612fc14f92351c8505ee37c871d069e17840bd862f0e6210741e480250826179491a91e31c863e2c7c6848d246615742794603ac2a3a622f2cb371abd178661580808b6b106c20987810a7d14762d585a0854b147453b82a51439147628e8a33066627fa28ec33b136d0dbe2da836f2a41068614981a085d30ba4580434d869a2c145ef8afc875312fc3ee8e42874f0e9456b88eb13690e961d289a90a3226921d2c51d0a462ac21c5c41b082603f429f43858c22264c304435594062732112c2250c210d460d48136869f0f241e38cb4867b01dca5442ef878e491a174caf50c7627ea152c2a5068226da111c41b04450aa636382e9262a1c0a11ac3a52185088e3738b82838f0d94a2e41158dc23afa040c0811502088c52d8a8b0f7e))) (q (ReplayFast.packedGroup 6 0x17ec23186971bde01ac8d9837b0e2a0e3415d84a90a2615943bd8491120a271452e8aa1106a0b9453a42bb81aa02e409b81f50f920af416d80810bf6118c34b806b06f60e342ee879714c2271c15d8ab685b70b6c06a80b9026e07d43e4841b0826058c24e85490a96066c15e841d0296193c1e280810d2e22242fd806b0cea0dec291908b216a428c79f8661271e58b21bdc2bd0bba035405c81370f2e29ec4ec8af106fe0aee0fd93b282cf0dec0b3816d81aa02e409b81f50f92152c0cd841d0296193c1e383c5090205b425485690aca2224842909b1e763f8cb16416d890e11f4240819b03ea0af42ee814b01aa02e409b879715762afc55a8ac10de21c5c040873f0bf623ec55b865b0575059e1bd847b02c6066c15e80d5017204dc0fa8705083a052c32789b10f2e106c1e483c700520f1404087db0a1217ec8a48133090237f46fd8f7923661e0425490ad14c2271c55b816702da31721bdc48108ce11ec0b1819b057a035405c813703ea1c1420e814b0c9e26c4209837b0f9202042fd835308c619d46f791b30e2a12dc2438943123e24fc4a5893d070f196c6d588ba86f712740cd80d5083a052c327841b08260f142848541210a127c85642ef89662b2a0cdc19b06aa0f141e3945905de0d440a58a9f156a12cc5624355857a035405c813703ea1c144b8435186a60202177c0d509122be20cdc0d5078e0f1415e80b9026e07d40cd91a10e0a26c416791b309521e042b687da83370d540fa82bd0296066c1bd82ef03f60e1c31b835115b10e1e0fa82bd06a22baa1bdc14b017229bc31b8a6885df066c1aa80d5017204dc15e81f50e0a052c1e483c7070e0e041bd82ef0c6e2ba48a48a4886ab052c06a8354870f052c0cd8295057a035405c813703ea1c142ee89b102961e5c20e83c708260f1402291b30e2a0e1c56e8ab5097612dc0408ac5153e0f2c2fd84630f9212444368ad90cea2ba42b288910d3622bc22b4387857a177406a80b9026e1e5c218419b8296035405c8137057a07d438285dd0f2e29dc4eb8ae5070e066c218c59722b5066e1e483c707020dec0cd8b08870f03544eb81f5057a07ec57783518bf60202177c3c9078e0e041bd8afd2292293a0fac14b01aa02e409b80810fbe1f641a98a291342035405c81370fb2052c04087df14520d4c17781f5052a18dc55d84bd15e907d615e814b0c1616f404080d5017204dc3ef87d914520d4c2a58351008207d4b16888f10d62c3c1e641f58102035405c81370fbe1f64514835303ea10740a5864f11123cd4587926924490d4606a841d0296193c1e2900485df035405c81370fb202043ef8a2906a60d4215ec5e1004a107420d8081043f03346ba418b806e5b420a5c4ef0316087c1c380d5017204dc04087df15ea0d4c514814a8317062c27780d5017204dc20982ef057a07d43009142857b0f240c586e7078e087c8a484ef0bba035405c8137078a020434a83ff0c0a18042fb806b0fbe28a42328503057a10c44ea450381723102232c0d506a1087e27780d5017204dc1c387d8831713bc0c5838703eb035405c81370102118c3ef418b81aa02e409b89b109de0f241e380810c0a18042fb87df0fb20d4c5148cef03ea1ba44e591490e2a087c232818b14e6275457a8945157a294457682e501e60a5c426837b03f644820c5cae10c5e13bc06a80810c0a177405c81370f2e062c4de89bb064a0aa20c5c6c715c218bc0f186e901aa13bc2ee80b9026e1e5c0c588e911621d0418e82b6843f035405c813709de020430087d903ea0f241e386e922921f7c10f839b833e0dca19dc9d1152e2baa10fc3c901aa02e409b84ef010218043ec83c703ea1ba48a4821f083a194c4d889cb0f020f143bf88af0fbe28a41a9854b0b123f847f3845705d2223c4358adb0795087e05c80d5189a28e452a833b13bd07d606a8081017204dc27786010fbe1f642fb850303ea14ac8d241f581aa02e409b89b109de020430286010fbe1f641a98a290606140c1cd829f0052177400f83c50a6a0ffc080806b05ba26b40fa8489155a2aa410f89c48a570e6c394841d08261e5433c819501aa02e4295819f06ed14ae29594e08a07035404080b9026e13bc30087df0c1e14f434f85031fc11a7e30780d5017204dc27780810c021f7c28180d5017204dc27786010fbe152c3ec85891fce1a7c06a80b9026e0f148b184572c5a10ac6d690408a7b183c06a8081017204dc27786010fbe152c3ec89b10b120f1c1e2862f0a7a3f8459b918d0f021dfc45784570d3f555c447460f8172035442d453d81aa13bc04080b9026e18043ef8503833e0dc2277c0810bc213bc06a80b9026e107420d83c7004a0f142318d750fbe01e436d8711058e468449a44ef878e4d22276c41b09d902e606a81a90172106c0ce84ed8a1a124a275c36128b912fe1e383c50a7a12a2218ce65138d0d4655f8b01097a25221a7caf9153d0a564a18637127902e61a8829501aa12fc1a78431017112fe1a8808105260d4e231869486a3035414a87cb01722ab41a881a306a5119606a834f869e2c02218c7cd0fe10fee100867886cf0d9c556898709da2b4a1b3cbe509d625b21a9c94909822b4a14ac1a905290d3e2818aac857302042318696852b020415c869505290d364c1891b098625b214ac0d50836142415c80d5052a) (q (ReplayFast.packedGroup 6 0x2047fb41c7822a093c09b80811fee086c02281c68437093c040802b002e54fc0f882bd0c3209647d941c7810202cc1e483c71b023e1c3a6825f0c3107062de8822826f10743284115849e10740e38653038e04dc108824f010202cc00b83c70e9204542f496170b56374ca45411586a20204059875d0e92093c20e83c7082653bc1aa918d022a0b249ff8ddb1aba53ac0e08c130cb628d20e3c1370422093c040801706de071c15295210b5a0ae410d82bd05d20d0404080b307361f7a174c08101660f241e39149068e1f6215ec24f010202cc1e48017078e1d341b48dd7014234c412d8d6a85730ae412781370422071c2de8081016610741e483c708262bd415e81150cea2c1432d8ddb0e9a40e215ec08105790ae61278081063a086c15c82bd85d23fda15cc24f063a086c57a81370422071c2de8081083a104c08a8675160a196c1bd90748437093c09b821106de0a942d695210376071c15e81fb010202cc3cb82ed043620c441c88b911e21c0c35086cb0d8e171415c811505de2a9432d8aae85df49c4132899085730f1c24b8aac854b093c15e81370ed216144f182b9063a0a945a38c4485730d2c17782b88697093c04082e9254a28ba177c08101661e5cb548a330c763fda15cc08101661e5c57a96971459071e1e480170d5e585c2dc4137849e02e4040841d0792005c1778137038e0ae43578dcf2e961814b0b42b985de02e404082b90c0a3fd215cc137038e0bbc05c808101661e5c1e489d113ae275431d82b91fce0d742dc89e30dce26e44e286cd01ce03a438c891f12a226ec1a9834b0fbd0d764e881c713ae18ec15c8fe70102375c12780b30f2e005ca9089cb0e2a0aa44de834186ba02844ab42b9810227440e389d70c76375c127836f017202cc1e483c706820cbc4dc89bb0dd2278c8a49287057227620e3c24f0b7a02e404080b3083a0f2400b83c70826071c3b486052c2e274408a867513b2196c6ed90750e9a40e41bdc2591f9d04de177824f01720204059841d0ca604dc3028dcf1ba648d209bc41d049e194c1a88017026e585c1aa413793a216f404080b3083a104c08a92350cea04dc4ec43558102356c1288d6886a30204059875d1b6e36e491a42ef849e0af4172c5dd010202cc20e83c9078e104c2f4865329de1b843ae81dd05ca4ffc4f992350f8e45243cd8db685cb02040598b0d0bba02e4750923505820a3a15ec5dd049e02e420e841b004a0dbc15dc07b1ae90a5e0408ff4852b0664286414b8cba284432e88a5142d02e605c8a7d052a02e453e8bd3151602040598797083a104c3ea87c90f9e296c54a8a9307021c5c14b912713820aec54386750cb6179c34d93a708a6241c0a5893a857717d45d84297810202cc3e78a930f922a5438b87d514b60e04545841d0826193c5428637052e41bc15d8847140e19ec32f907485772a545458081083a104c54386750573196c83a4297951617742ef8bb1150d0a565db8a8e83eb020405983c70dc612643a591b281730f1c05c849683370a544a440b98dce1b7405c4167a09a127c834414b81024d1209bc65b1bb502e624980810172052c0d38dd3026d052e05c84930c121bec09bc08101662a14545863715261b8c3a580d5808a46ca05cc493010202cc20e928f078e0f148268a8f150a2a2c2f5906f070a08bc254958d20d102060a580b900f6020205cc2b90296035405c813701021f7c30382bc8297052c06a80b9026e0f241e383c5057a07d4382829702ce1f6c8a482bb28b20d542f282e503362aec55f8ab5124e29020cdc0d5017204dc15e81f50e0a26c40cd829702ce020415d8079008a46cc38a83c5078e51641aa86970bca114c1e487db229217743cb82ef0d3a234c46d88b122ce0d442598481090e1cfc5694351955a213451f42ef85de2a9215dc0b901aa04dc0b387db057a07d438289b1078e0f1402291b30f0212a41aa893482cf0af406a80b9026e07d438283c702ce05b62b9849082cf0d4406a80b9026e07d43e48297057a10740a5841302ce250c4978949129624f449985fb0e2e1b4423e8675070e24fa0b3c0d5017204dc0fa87c90a96059c0cd82bd0bba10740a5864f0f2e104c1e2816d155a2a9452e8aaf0e2e0e040408cd10bf6222433a8aa10cb61a6c7a296f5212905b625b816c852f059c1e2898d052e14c44e38355138a02041a984b7123d0a5e06a89d7029627343678167131a02e44de89d1057a04dc0fa87050f2e0f241e380810fb617ec8a484bf139e26ec4e386f30af20a5c38c83250e1e23ec35284670719059e15e80d5017204dc0fa8705078e059c1bd82bb071b125c4e2437b82ce02e41aa8a5c85770b941c680f506f60f2406a80b9026e0af40fa8705078e0aec3ed9149010217ec0cd89b10f2e01148d9871508620a5c232832509de20b436794f289df0dfc0a580d5017204dc3cb8c5d15b111961bf80d5017204dc3cb8c5d15dd10c61bf80f5083a052c06a864f017204dc3cb8a451496146c6ff8c5c871b0af406a80b9026e07d41e383c506f612a41e4870505761f6c8a4814b1576298455f89c7156a29041bf82e510c90dee05c80d5026e0aec3ed8163057a07d438289b108360f1c20983c50a820b6e3c091a1059e46ca15dc16703360af406a80b9026e07d438285dd083a052c32789b10f2e0f1c1e287c90102) (ReplayFast.packedGroup 6 0x1f0c3e7838b01fa02c42fd867500520b2c1668dd91b92052c1d380b7052100a600080b9016217ec2ee808101661f3c3e180fd07161d0c37b879708360f241e38029078a05ec3a681f50e2a1d2c49a807907fe114c0c783a70266417c7b48fe50282066413740b1810202cc00087cf0f8603f436c86f701621c4449a82c103e902c605c841d0836009403c8d74803f2b2c56986371589000605c841d078a000405d80b1003e118c32785f707f9007e05d801f01021f7c05940b18176007c04080b30fbe02c405c8353127e2bb400f80bb010202cc3ec8a29097a2ada05dc01f000202c41a880bb14d6038c14e829f14560c7c52540e3816202ec0718ac70002020405987550836104c91a8ebf0dfa43cc5788ab70a32372a071c0b101762bb40008081016618bc05c846304ca370c55092350dfa12d455b40bb80020204059875b0c5e02e437d92351b86118c1a0401f80020204059801f0fa61d6c05d86fb01c502ee04080b3003e1f1c0588af100021d6c3e980bb01c70d0491a40bb8102106c20986fd21e6372c0c983a4803f000405c841d01c6194c32780bb01ce045400f82ef1425007e071841d00020204059864f0176039c37c83c9002e009400f8029078a1754b31877f059a46cc152819d0346045a08ac0e3083a000404080b30c9e02ec07387cd0df2106c1e483c51b9e04542ea877f23660a942849061033a0d9a08ac001017602c45778a2b022a0d0c0ce897a822b02c4576808101661e5c00080e3017628ac98f88e911622bbc3e68ac715d6107432780e70ca618bc157903715420d8411140e7800218bc05880b9010202cc3cb83c9078e17742d485f722922bb45778a2b14961c6419586cc81c7000404080b30fae02ec0cf824281770bc420e865306b62b52000c0b10172000407380bb0c0a17fc57589f515b218e410d40bb81ce000405880b90056005c07185f715d627d410d863b15de1da40f4917b0002038c05880e7017217dc4fa8aeb043618ec577802b002e1da40f48aed01760d4c132893f09862a82071c00101c624b410d40e381023fdc00080e726ca005c01581ed010202cc1e483c701c60a743728d730e9a0ac405d82f504ca097c49189eb098627ea071c001002e00ac0f680e3038d039e00082bb06de069c14b40018172039c37d800108c602040598045052607d43ef84eb09d9039e05c800108c602c45768ac7078e0f1425c84c528b224fa000c0b9078a0ffc1748001013e02041278ea9026a02e403c8081078a02643fd87fd10ea223c7f680b108520f545c884568003086c00080b900f2020405983c7078a045c0d0849709261b8c37393330952066c25e89a1157618dc55f4001810200047f740bb853a0204059834b0fbd000605c83c507fe000405d80b10102039c2a581150852115c4468875244a3c2a08ac081078a3fb2000c081078a3fb412780b1085200041ec88791122115c2a580e680030004214808101ce152c4988ea881cf0f1c472829281630b9408a841d0ca6039c20e81150c9e078c96780e7083a045432781e3026e272c38a86e903820a7404080b3002e0c741ad83652cc20c3c3468115016202040598797130625941548986826f107432782c922a50456073829d0b7a020405982e503821d7491a82c91ba653ac2d581372e9e182a073c2bd010202cc073819f033a1f7a073c2bd033e0af461a82e5010202cc3ae87550eb6045417b809f13b627ac073819912450bde20d83c9078e00a40b0819d031a0ea48a4813285cb02040588ff6838307042ee80b905ca17a4177c07b23c90af605880811fee090e1e38243022e125c152c41d0dc61b9c3274243810202cc05c835300f2090c3a487551032068caed91b2848702e41a980810166068c3ef41a18b3628ba058c1a10c5e04541e480b113f22b8451682430b721b9c55280e701d2250c0cc897e848716f431781a101622bd408a89f915c2090c2f48a2d010202cc3cb931f11de20dc0dd833a848702e4302849a8163068405c83c50162181403d8402816306842de80b1110602e4040841d082619d49a2846305ee0ea2058c1a10c5e16f405c8081016610741e48413048616e44f186a70d5e1b9c15293450cea19e43c1827705260d4c3e68a2906060af417780810166106c01480c70ae606540cf812d116e02c2177c69701710af600f8029260e02dc08042a58172118c14942438bd2068405c8081016610742098243008a4d149ff9287052d090e05c80810166118c3ef83b7010202cc05c84630fbe068c05c84630102106c01480cb03260674096873704460d320d0c5bd057a090c05c81a1125a18bc05c80810166106c01484630fbe13ac0658193025a1cdc4f7424385de0af40e0862f022a16f404080b30f2e2bd456e89f90af21b241a3860b13a2373c152824311de22d42cf81bb0c1a35cc1a5c6e51d7e0ea21a3c6c9010202cc3cb974f145a4c7c47788b52ec2167a177c0b901020bbc32c8d81268a01141a342bb8172107420d802505750bbe2de80450172068405c82ef068f118c0fa829285db00c460b42bd85da0af21a0ccfb05250bbe040841d08264ffc6ed42ed810202cc1e483c71b021dc215ec5bd05790ba60408fee857b020405982a505730edc3ef42a58172118c0d041c781023e1a08ac24f022a04dc0e3892b0435097e0408d228437)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x156471840018002074202dc00100b50ea600088a2874f00049df43a5800245721cdc00125850816000820481ff000407f43938002440a1c6c00107d10e2e00092f487130004299438780025a021c2c0012cbd0e0600092fe80b3000402c437b80024b021b7c00129010d9e0008db286cb000438f436180024e521aec00121ed0d6e00090ce86ab00042124353800242e2016c00100590d4629d80b0869f1a44673434d8ece0d1a1a5c90f25110d1e2148347049e452c4a693d708f6152cb274347ac6e223cb16854b299d0d0e1339474868309f4310887c86770104abe432384a248b2187c26d0ca10bde08b8e42844700048819397044509e6214956080ab015494a425985ea186c12c805708520f04485939d111e223413c890d264621d4320864322264894a25858b0b2a237c39a846885eb4c74406916285df1d6c72142e99f06442a103c20707990b9644782db913e1b0215ed19111190aee311839285631cec2ae91cf28910abe9ec92ba85531cb418c42a5899a153c27b423988ee522a0e2c0010c46440c227808b2d0207149cb85c70c9e4a3cb8f96028017002c11c429d8d221ce4462890a8537014426988670aca0a6c92940f5806a01441e0888d0296223407a88750de653e214dc163093a02b48ce816885330f5c8854283806a55d210ac251034d03d6042803500a210a41e0888f111a224487288750fee43a499394f902d201bc0fe838901ea085415f8857104e23042e2857d11024f74267816e80e3223444888750fee3f0a00fd3f51b460e2408c85c100a24e2c48588910fee22543f586f3003e0a0c10c884500e21bbc2f94297872a1f1c9cc429584fa59ea149c11903fa5254b6882eb18750a463c18bc884df00dc0358453111e22344358875079e53e41ff920084cb00cc0bd425f8852047c9e2890b237a0464a4a85790daa22440fd87f710660baca15424389a64dd210fc24f043d088e136937c843f4e24721421b80a210a41e0890b292a047c44782110b124e02109c0330ab20424898420d879e081e665886883eb4d2c95d41c7829247c20e2c0010c46113c046955f25390706027842f010a00d4a4b96d108b24e741098215111e2234486883d21ca02b407883890fc60afc4228283035e095430d86170c86190438c86cf0b1a232c1e1800d08d64c8a0d3c27d2ebe48b20d0c6ad09c9066e3a4929082f7013c217888d112243943fb90f1015a4fec90a827b04f203c48c2416d90fe3b620b3d1a50fb9052e14c829b0fc104de10185f92259045e3ad94cf049e02ac9eb841f1a21045604784e3238503f6239847525ce2ed2073c6e723ad038ea44840b27c503567f988891e2502ee24284891fe102e600093172d0229c2059c001040e083401640b180024784b768790810310a4a28402ba7de44b47314029893e1492012c78323d5007e3478da31fd2506407a83892991005e81082171f1d000601480170d8a02e4000801f0c5e16c41e38497002e009457286d51559009600b86d10055007e04080b3000200943e4801f1fe6005c36280d4804b007c01480170d8a000437b80b9010202cc1e383c5004a118c6e183fd236618042d090690aca12448318483155a00ae3678a9e804b007c01480170d8a000405c8081016610743ed838b05f641a41918710803f00a40158025083a193c1e28081209a144c00b83c70952127c00f8abe804b02e4000841d08360094300821e8057005c36280010dee02046e191b30a2602e405983c50056127c1fe904d0c021682015c017000202e41e383c5005212a41fe8abf0c02007e3678ab4802f000405c8081016610741e38413078a00a400b84630f920ff430085fb0c9e19d401585130952007c8269075093e2aec55b865b1581007e01580810166000400b841d0f92104c05c83c508c60ff42fd86750a960ef400f849f209e4114342891715fa147c9ac402b810202cc000801701720f1423183fd0e0a0f1c0b6802b0002005c05c83c508c60ff4300802906a602c40cd84b7069d02c6015849d010202cc0008017083a1f2420980b9078a118c1fe85fb0cea00a4300864f0a96106c826906920ea416421985490296197422b80b7111a2cd4795402b8002005c20e80b9078a118c1fe80290c02193c10d801f810202cc00b83c5078e007c2b684a8803f000405c83c5002e118c1fe86010052039a00bc0bb0052000405c80810166107408a86010e0a193c07e80d5002e00ac071906901ce00a400f83c70966239457c80b081c7107400080b9022a00a4300864f0102106c1e280e3093e413400f84bb0a9a066c14a904681c702040598001022a1c1437b80b90c0203f406a801723661c542fd85dd00521e5c55d8abf15622ad455b854d0c6e15e439f859910ba23ea00bc0bb0102005c1e2829d1b7e559c6e48d5b093e038a06ac0fd00021bdc04080b30b6a035207ec0010dee020405983c7078a12a416d80fc822b02e420e841b004a0f1410f83fc8177000405c83c500f6181c201402b8052000437b80b9010202cc20e802b002e0f1430087050c9e07bc8d985b501763e947cf8fa3093e039e55d8abf0c6e2ad205dc0810166000437b8705236616d405c8601078e038c24b80ba81c7288c55a81c5138d02ee20e80290c9e02041e280b1141e059a058cac509662a7a014c00101720204059841d0826) (ReplayFast.packedGroup 6 0x69a06fc0df05d20f647fb85331f250f6601f838b006601c621480711f1a3e1c7c78d77257501c66178adf1fe23fcc03892ba85d3037c17480c71c7d0ba601f838b018e38cc71594331c75037e03a805701be0a6e9058ff681bf01d402b8085007e10a41e0838b037e405c7f88f8d05065c6c22b947f01be14c20dfc06b01e901d60638e3901ea38fa01fc075007e121a03ac03f1a8e01d40df829b0376352c01983d91eba041ca5b862f0852092c43f8f56853706fc01f8f47018e389443f8f5705363d7417a8f4a85370ba47a740dfadc2037c3f9942a837f00fc243803f1eb601d402881070116056c9748f47037e3d5ca7a83870c323d7410a8f4a837f21fc03ac53d007f114c03a80c7007e18bc25c8051017a482c78541bd9e0622247d940878d0a4cf203ac05701a600fc043842908a60f0414d803300ea10746bf93451af63fe422c949507b2223c00681bd037e4cfa20ec41d053501d614d805701a6041c01f862f085201d4a5b8619049604e402a848fa4163fca03ac29b00ae00fc21483c1083a01d47c3441d80ae482a14dc0d3020e0f4c063803f1c66345468c83c91c5652dc30c8e2f0272096417a80550d22390471d8e43045e5af2125c15b01165af4225829b074a266a0e2d50d0b260a9ca608fc081cb3bf4a868f18807f071407281c5020e031c1258619007e161420e80bd1e1510760ad8429237a35dc349962d1c86152c3af83b70fb61f7c415859c807f092c30c81c501a6021c02b80c7078210747d98e331f0e4bc401f87f4883b031c020841d1c7e123c7c9441d820e031ca7a841d10d221cc436971b10ea1fe44488b151c75092e0e280c7063a02f42b28e1d1e06092c77e4565838a041c0ad80c7011615f47d98e2f1efe14ce01b8c2e838b041c0ad80c725d238fcac48ff681cb2cdc0438453038a18640728569020e056c06383c10ece09ac05e8e1d1e2a35047858efd00a24d7c9cd8e431e320a0c22e40e581a6041c06380870a6638fc7df8f931fee06bc0729273221a408a299c05701a6041c0ad80c7166e021c045842907821d9cb4994f504d600bc29985651fe63e3c0d792592c5d14ce02b80d3010e0f0494a880921ca223429980e51f6600fc7c34569ae6e3c5a0e2c569063a021c0e2858b0496163605e8efc8b17031c2c2c0bd1c3914ce71e8d1b2c5a4d7c2ab8e42838b041c0ad80c7166e10a41e08f031f6638bc7bf8fbf1ace3ef402881c526be0a0c29945698272034c02a8057020e056c0638087011610a41e085690afb0c742be8e3f04963e4a2bec3070272034c02a805701460c742be824b1f1e266c1c3912b051a2d9c7ca457d9c5638ec12881a7070e39022b4c15b018e022c2b2cb371f6638bc7bf8fbf1ace3ef47dd8283070e4d7c299c45928ce3f021ecd38d07b1092e019805101a6021c1e081af0fd2186488383070a6609441254107820e0b6c7f84007828e001a29ec0c71c4914ee17286188a3f1a3c344902c891f4d3410b92271f7d0b6e06382db1c4a515c243c0bd1ded0b960ac966085b710a415ec2e527a5086e16d93e6807f00fc9ab41f7857a4aea083c33b020e18bc22988891e22121c80e851f01763e0ca04414b8d0a4aa2083c33b2036052c19d853b017a3d5478882690092021c01b80d3043601441e080e5202e3ee429e901d271a332c98e94850fe621a4404810700de51fc1e7800d091e07da29ec6231f062a7229dc33b018e38e20a5d589029514ce09c80d3010e06bc18387e5103a4862298c03700a20f04a3f852b001a06bc7dc40e581a600dc02a971b02d651fc072973e8a5721dcb0c405580ae01520a5c0c70295147e19d8519ab1e405a0a5c4291c4a38fc7158e390086052c27a9233091a02f42ae8869278a38747218ccb2d0a3902277c42923fd0a6601b82991f1d0f26a05910b1c825c6c1748e3a81eb02f407a414b8c3203bc71240f5885203d4785957f2ac2386a07ac429078202140a584ef1c6603d498e827d0c4220249ee83c9107a3e1c7f98f4f248605340bc824f15a243e207ac0f51ff113beabf84ef0a0732ac91944ef9c8248cc7c1971b1c75052e7d98e2f00ae021421483c1006e48cc2468869278a052c6b28ccb03c113ae2758f8689db132c1aa44eb9c664d347fb44c5a82a5c6c02b938b282a405c7c1901c8523112c14840f58cb203d495d94490aba3fcc15d8e4281eb021407a8f86897f112c24c83d70eda171c99044b38c5e114c44484b2897338744448e328933112c24c44b789ba0d5225acf0b28163bf2149c03700a210a422c939d278a0a4c44696e12de910ce2198ff089674f4c788449b806e525a24cc4dd0c560d52248c88920c5121e17a8fb88907099ca38446b90fe405a111c44f0c460e4c9ff822288d3385470283c5811a0e1a111c22328360f12233c623251d01d603a8fb288cb188c0e2844f27fd10ce30a84290d0a458c44a88cf0cc6502c01b87ed07b10836021820d086310a4021811e884b2344901441d8ece09acb49802f2c5d106e447888d107a439430b9327060a57f2209c2890ced0fa62cb811e87b3015c8b18685111a4e748728293264d0f5e225836507a909be44887f700a200dc95b826e87ab112c9ff90fd06a90f260439336878f10bc8da43c58ece193a1a0c05706810f0e2a98930877b112c214809712621fec2a5902683a3)) (q (ReplayFast.packedGroup 6 0x4ce4447886b282a281215fd4712e360a6e2c486de81eb02b414d82531c5e0a74060842900763c4478594150b2621b4975811f112204fc34992bb1dee03d4721429d81823c6214dc03b012e1ffc43694151c6609e60608f0a84df112c81342198f7a318a103c4d328de4a3c23d84171b0a0f32068c0d127a107ee085914c83e710a43fd87ff10ea1fdc436947d03e650ac90786df03f60bac2bc86d51065070e26c87b6815b007c05681c31d2a09bc10382791d5d081e00f8e711d2a0864021829b034f007c21494931d62081c721868b27ca3adc4468623034d081e00f946f057611ec1038eb68537007c74a8219085210c4b39858908f657846738e4284df02b40e1801f018256247044241ab1e3ac210cc01f08a63ad44449559221639c4512971b1f063ac20e1c0ad085200f410c824103863bf41378299aad20d34b8241c3848208647c880ad007a10a40e1826fa78e3e320e1c01f068e0d340e1875b0c323e54721868b04c3050c11e4241843202b42298f9311123bf489c9310843302b41308219007a10a41378241007a10a49e3913d1c710866056826105324c4412e8619007a10a49e3834d04310a6613080ad007a10a413780c105274f1c788427b89023c42137c429068e1d9c3ad86191c860974132c55f1299098605687e7003e114c2b4913b26210156069805484b3222473e424b8c460c3a120d3c70433007cba3420da9ea18620fcc083148e56620e2c0c11df902b600f8ea91f0e02b47198105227902b60568ff9003e3aa421481c51fe2156424541c5838a3fcc00f8ea91f0e07e47fb803b018253d47858ea525b25a320e2c01f1d523e1c01d8105038906fe09390f0815b007c2148087015a3e1c7fa81bf1fe2070c7fb80c1041906fe7c3803b0ab206fa106c03b04c244f499d81c50d2238ecacb8e4283fb007c89d913c815b02b478541c588520f0a0e1c62f166e088a0dfc1051261046624e96b0815b02b400f8087037e3e1c7fb94930076188c7f98119077906fe043969f29263e1c7f9803b0779069e225805721ca21d4878932704ee058c33c83db23f505be3be8eea8233093ca618ea4815b02b47f841118076025c082c2531f6503963118d1e815b2b8c04340a1a46e347a043c01f1d5101be1db826c807f1364925401f818e02f400f803f02aa021c974806f015a13641e08e1d1e323c2c77e80511e06022496f828308ba390a043c0bd08a602b42b4801f01ca52dc30c803f02aa0124050824f00de558c14e8e4309b23c64043857326d9039603780ad017a12d478c406f818e007c01f80ad01160f4c05e8e1d00de21fc78940df85ca065427440ad818e0f4c00f803f01be03940aa92e900ae021426c92df1c8602b408890250d160412088c15529ea0202082c3c11f1e38ec7f98283121502b607280a3003e00fc26c808b08a60f4c289855708a20d54309962d00ae021421483c1111e22348728875015a1484a2540e5818e007c01f815501be136496f838b00ae10a40728105091e38ea082c01f02aa136496f8e430aae58b2072c057111a439443a80ad21e248940b182770b7a04bc538867681bf031c02b80e5003e00fc06f94b70c32041468c8d151c6638bc17a82591c821a4472191cd020f563c71d4105803e52dc30c803f02aa0124050824f09b20414ab1829d1c8615cc285850d0dc658a49794105803e52dc02b84290496482c43f8ff281bf015c06f80e59fee482c71f40df80ae039406f920b2c963fe2072ce2b079238ca06fc3d3007e007c045806f10fe0a647f94081ad16159c0bc93b501f6150a037d68b06c2159c0bc80fb14f101b62488f3a803f01b4083801f00de0534974901a80db18bc229806d1112007c78880c700da007c03780410852551c02b8085020e06ec1e083d31c7210cc80e90191b22365414986911c8609bc8e68457202e5c6ca0483cf0c6214ac44085170a2a5ad4056406d9fe2007e063806d003e01bc16d80bd029a4ba4795957f1c4101b603782db029a4ba400f842927b6515c728401f88520b6c06f8111017a007caa38f0a803f289c44887f7111e1a3c21483c1010a015c9ce8fe90dea551c7d98e331af600cc00f806d293e020206fc06f017a037c785957f1c39037e0dd93b1111e21ac9198e331afe35ec1328fb281b3036409940818066015c042842907821164a0c8081292a5b44446889104f607f410c810521ca1fdc15f80ad104e05bc62f911704825a6200fc68f023200cca4a93410bc63c0c6b0801e80df01bc05e8f1100de037c06380bd037e163401f8f0b1e2e3874072838b034d06fe214862f2a8e13aa06fc0c701bd03d68e68f1281bf037c01f80bd00de06fc07a8f16837f114c3178f0b2ab248cca05869110da2b0c7218891239a4aec06a41a7a5e21fdc44892bb1e25037e037858c800f001c30c4075898a3fc2038cf9307163e3a037c07100de01d4a2b8c53203901d601f807100de1964a2b8d951b223e340e086911c864734235407180de01c40638e2a80e301c40638e3280e3031c1e4406f81be01bc03a938d205a00fc0a680df00de01d4019807102f243e40098ad105ca093c30c81a70d1243d48de8f86834f3e540e28ff880eb01bc06f8057018e4e2c720406f80ea037c02b829b037e40747f88f8d041a00dc02b808508520f04141845919961fcc7dc806f0386) (q (ReplayFast.packedGroup 6 0x9e40bbd17900e100360bb800d08a63fdc2b495432d1906b60bb807115c6406a0bbc177001a01c40d68143040e1864a7a8ff3292609e2103c071026a3d3426c92df02860d34b1c41ad82ee003403881c3007202543fd90e50359070e038823d068e1a2c177417782ee00340388143028a070c7f8800d000640642d5861904ce51c40fec8491c85070e03892cb028a0304788417780e205dc01c80950ff6439400681ad9f664c7413c417780e202ec47b4113828a01c207ac1452bd9003607a8ff701ea05dc00640f581ea044c816949329da3e0c811411388a615a407ac00d01ea01c400185ab069a044c988824f21f62cc47e0411380e20d1c3ad80030852390c14e85ab21f6093c132400d83fa084c038803d000603d4115804701060f042d581c300ae55a49888135049e4ac40f681ad001a439443a87e121d24c9c912827702c6044c2de937d24f604b4a6f8f5c801b01c4ab48057007a020c1e08869111a483cb16800d0a5503d607a8ff701ea081c0bbcff901823c2c0388429007205dc30c814312220254002c54b0ff61ff413780051fe505dea7a94931fe503d6103823b04c240a4103823b04c201c4ab4902d01ea050c7f340f59b5201c4ab4813500ae2cdc00180471e9a13640bb81732aba03843498e4301ea47e4811847b2e490386038803d0106000c21483c112164f145c4888f01c24d8a130c29900e108ee10384530ad208ec0608f14847701c41a3875b069a1864721869304c1081e10381fd83fa3fe411d8ff084bf095c402423b80e210a40a2847f12221fec2a5854f04de3fca103c1fd040e084e03892992035081e0388213040e4a6480e421380e24a6480c420786763ee4038803d040e1a4cb6b8e4328520aec1278257202e0afc30c420780e255a401e8057010610a41e0890b28325b549e2888f04760036070800c83fb09e40e1c0c100e202b694c8f10810f1d9ca8c40758f124232038c01f00e2021c03a842929263ac422584d30ace03d4442961f1c8501c600f845300e218bc1a48e7080e3021c03a807108a6007c0e18b37000606ec6958e711d520e4c95f803709ae1354759825f29161a4c2338e4280e3021c229801f038601d41e98207042602b40fe838729ea0304ad1838b1ce639bc4e98e6b00e20c1c2448a3c8427007cac782f4840f007c03a80871c1611a4ac78e1080e3081c1c394f50ace01c406095a3045e39cc73589d3057a0c1c2af8a42815b030473c4087803e3abc05693b1111e21aca768086815b007c109801f085202b42ac8457111e21aca7682f583fa382a109c2131d5d0ba60608e08857b030474042598a9e57a2103c0c11cdd070e12c8ec8815b39dc0608e0e80eb007c75b8075015a007c0e18e7105ea3a7a056c0c1003e070cb268e0880eb02b403a82bd061e0ba404280030b56007c21483c1010e3a7c98e862104fa202440590e5110220f443c888d2896512422e85151c863ac4b248207049e4952187c075003e0ba47578ea90a063a7a15ec075003e39c49658eb280eb01d4028801f24163aa20d3c013289905be31384b682d3189491740ad803e3ada03ac0c1003e3822012c0b32cc5000e0128003003e3a52012c07500d6114c00f9281015a01d497887f711220c3c03583d308a6177421493d30fe621d465b81a702d21274a3e85bd269a085c0288003003e08cc067802502de2c1c771402588a6177420289bf004a0af2187c693228100963118453019e113c0128674857b3bbc1c38ee6834f02b403a92f108521fcc43a8169093a1fdc44890f50006007c73f8cb727a63bb45838ee480eb01d418781a70852000c00f834129263ac41c582bd1d050c3e05681a70852156422b888d10ea000c00f830f0683000c00f8e710182007c0018e0883fb030473a41a78006007c0d38e0b003e069c00181fd0682385c02b80ad282a0ef427788690a9609bc7084341800602b400f85bf0d120d0470341fd834e02b4001801f00ea383c31781fd08d238442a98e0b077b175ca0a41fd834e02b4001801f1c2e543470541a780ea07f40d38003003e3aba0d3c003015a0ef402181a712c50ef60018086861f529c75b42e9803e39c20fec003003e07f216dc30713b907f60608e70838b1a2475b41c3803e3ad207ac8670486058c24e96b5264d01d600180ad003e3ad43478a270b22223c48692dd1d3d000e03a80a30006114c035801f019d020640f96e680eb02b400191a7000602b49c680751f2a020407a8efd078a3e3207ac1fd0005020600180752db63e3a038d4f502a20202002c429101221dc4479718800701d405684290386015c9659493000618bc7ca807110263d1a001c1c3292601d4056801f085203d489d8f931f1e1a3c5139339100a223c0018135000a106c7a341c380ea071471540f59efe01d61e98075015a10a410b92f10fe649743fb889108ae114c03585dd080a21d40b4947d0b7a1774119940317461b6c5f884bb162101d657182e902863d3405682db0d261a240e18e430c320c3c03a80f4861f15ccb1942e9815a0b6c3498689038600ec1e980950ffe1ff4436888f282a3fc47218ff9286e1d6c99a8ff285b702b4214803b12164ce4447825310d650547d941c3815a437416d869305d23d340a18fe72036070c72142e98076437404a87ff10da50547fb42db885202b401d801f1216) (ReplayFast.packedGroup 6 0x3aa425c83870ace09b49c4954d13d912e67fa8ea51fe607842f791cb1f2e3d2425c8fa6883705f403241d18db61c42056c4e9015a3c4494c8f0a815b02b4274829b08360742275cf59204204fca3593c288374474a809019007a3e34217859324ca047c43685ef1122106ca1b901683a313a47f881d1020a3e1a0e8c1d11f0d02b627484fd09d602b427744eb89d600f47a6956a89d73a9427544b9827a12e227ec29b09d213bc056842f223a140ca8084fd28521ff4447851327ca42c2289c03d0bde5762281d1cd2a0213f4217894d0aa6405a27ecfb11f1913be2748ea51e1613ae7f896d9012e026401d81491f2d13a67548e951ce21d64757434b84a23a7a14dc34b00823aac7f6862322c2010414d84c59f623e2214dd4290ffe21b4136829b21f512e6217855723224d3a25bc24f29863ec21a5c34b00823ff20e8c42f03a112d6896867689670b1c255434b80823ffc02084b31f123aac1c5803b1e1a3d441a593b0896712440208f890082122c01d8cc70082094c7da449180823aaa247c14103ed10a60698428891710ac2178f2c890f079c01f446b8aa213347e34259911e227c12c44699fde3ab47db84691ea5107609e841c88d300f41224433aa3a03ec3c88bc88863017406b802c88532274360403f82a200fa20ec5931441106e3ae9476882f099ca8f440586ca45a21edc65726fa4d1a1ecc47309c90f563d28bbc87a713641c9434782a213641a3864e824b0c1c0698124879b050474540518efe1f5a020c05100810f262e38264878b12648c690fa87871ee45c743bd856e1bac3b0850e86bb10045ed405180a2000c3118ead01160d8480680c710fe38da1a6c26b29850d1e3b0874f2c1e4bca1a0c03929590c3e20a8bcf0cf50c2e2c4846684270e4c26b84670b4e16bcacd41e184da4e22028c0031fde000c02880c11e1e0784b12900c83c3000c02880c11e1e0104311844b29ea0d7426985671fc23d4c442813d2dd501460018e3700a2482c7f7416d91fe0b0c9cc40eb8ece3f8206ec18311d90106001900b00063fbcb5980030082402a040c49907a9010618580810006084c0758fef258e02143118659000612340208d8d1b123e2c71b81e12466310c0d7886910e6112c93990e510ea1fe48069327061e037490a40eb8c46000c706816d1d16034c9288ed9089603ac40f880e82db000c706838b02d9084e0638212861f13349e5851b28950c2e1098003017a3c3a040c0810006402a076d1a5265d02060018fef061e38dc01b900f01da30bc7c5830b0102012497482e5029a26647f0433b84a63eda187c30b018e0202076c00301da11fc3ff87f7061e4da471b430f80060304787430b80064a647f742f589964fa2176d5c91c950afea8e82ec837313940dc84770059020631180ed00ae084c22082bf01023822177c36b2b610bb6b0284e50d5a16da15fc0cd04250af6b028354857701e4470429d871202c214cc71d0f8a1db2137c7c527310996b65867884c303ec8f041a186ca06843b6423d83de160c5f3423b96b22d542f58b5a816b44b405a86788423084471b418588ee036a00dc38b0f220614868801b0255084e0018eac8423403c10b8f8a840f0b0416682372c2d070e1c983a90f0d06f643f8eb082ef00dc54183ce81db000c0768f0f019639c2076c0c501d9044e24683e681f70b448968a6c81db000c070c0bd1d5901c628f9028803f15dc0d5400d84ce43ea002cb311c5d000e00280712da6000a002c01f00e2000c002800d07a2447a006c071000600c49aa800c815f188c9c4806d889e5b1c1c9400d800601c49099705000601c488f824f242604d4002800d085201b43fb889108ae152c2c08ff680db4da40014005ab12000e07084530006028c00f8005019d000e002800308a612e2001c071001a0d3400280030c3239040a181c28007003403883470eb618bc59b834d000a000c22983d31a36387430c8e43011a0e4c95f838709b213f42008e2f1c76389489585571a05003600680ed00da3fc403880fb000606ec2148d952036364405740fb81f601c4ac081bd2ad2000c80e81430d1618642418e4281f701c4ac081bd0006007cab497050c4655a409a826724f64df432b82ed0422579c494406d80e201b4076c0ed000a38e2076c005067638ca036c14501d900360068ff100e2051407680e1001b0034036970500e10036038842927821ff444784b300e24f04002800303760cec0068e3880db01c40368ff1028a01c403696e501c101b6036862f00e210a4229803d11120a4a036c0fb00da044c7f8406d81f604d459b80710006114c19d806d04ce05dcac081bd0cae4df43ae81f31e22365c7a695e702e6496c18581ea83e7390c3499018837b01c400185890b561b7c434887310ea1fe4877901882ef001400f975281f705dc07080edadca01c2070c0051c65003659981f2800b00343178071003e114c1e98005037a038401c81451e9a050c7f8861929263fcca78817912ae03ecaec91fb268903860de8057000a04d40068003008e01c40418429078200f4ad49311049e096c7de822b1e9a038431c86330dbe21a4437886d21ca21d4429881511224c9ca2584cb2c5a12240b184bb01da04b20dec279001a18bc03884532516096c0de4005801a081c03895690852114c01c946d122202540029344840f)))) (q (q (ReplayFast.packedGroup 6 0x188c10484470c460bb405280af01164b9c0498233057e193c9be8365034213943aa847308de0adc5dd8265001e06e404f83e5002e2d445ea80e917c1003e00784b7880e474a104d2b50b9612441048264802f5c2c10b8f59002e140c78a41b9888e06e2248c4470b96580c1f987271b4d0466a4b8f10814b02bc3178b37088e188c9ff808b25ce138427184df0126029408c8589231a08cc17684910dc21b9c329824f096e131c7f8840717da13c45f0449185da02bc04592e7088e188c9ff862f166e0464950857f01164b9c26f84470c461384132837f85ae12ac5dd4119815e18bc59b80a5088e188c9ff808b25ce137c049864f26fa093c17681b725421d5437186e52d9208cc08c84c706fe17bc5fa80e917b10dfe81b814720c1046625b8593022740640a38618814b111c31193ff015e022c97384e109c6137c265862f166e024c05286512a7616248c686e10e624a842bf867904ee399c08c8113096e349c78840a5888e188c9ff80af01164b9c27084df0c5e2cdc049824f05da12442c4837f23ca02942e892a10dd212dc04f84c7054e2d32263c2171fe912de0048217096d0296223826505ae02945dd44b780120cecb85449185da02bc223862327fe022c97384df0c5e2cdc049864f036e4a843aa86e52d9208cc04f8b750bde07cc7fa85ef06773c542749020836f111c2e88587036e0992176c0bd015d0a9622393ff09c61db495088f50ba2161c4598679004e02dc09541198c464ffc3178b3709c24a848c6857f0cf209dc08c842f009e43c4404880b113e1fdc8849067054a418208ccf251e4e224c15241138e62044a057c0af0231088e1d0939882333e2c05780411ffa02bc7568093019e0464057809304460cec01d82ed012e1ffc436830b8616402a111c5cb088e02340318223070e5d621bfc4470c464ffc2d485a306df4a84973430ba4523fba10fc7d11ea504660578ead012602bc19d8e37012602bc108803b24f2025a082c063254502be02081051f12041474a81051f0e024c08c80cf0c5e2cdc0468387251a111c31191610496162436f8873235a50a41278653015e17448f14105812601040828e350126087c0828e08843f04643178b370126087c08280931c66046404981050fa238943118e3d0b264bac09e91610c31041608c862f166e024c082821f8446033a082c1051d520c2c082811901265cc4759926f10da224433e8593043e0022185c517020a046404683871d610c060849452820b024c08280ce85ef188c9ff835506de506c233410582320dfc21582f70922041410b803526720c0418585ee892318bc59b82231fe90bde31184b7085625342a5855705ed0dfe08c808d070e18bc59b82231fe602341c3902121b63eea180d2a723cd046608c8f8d02322b8c74a4165890254e208cc093060238e408c816508560c0401d85532e8e24c219ec42b0a4e115a0b2c119060212440b2804f067a2b7c88487f321ca36c413b901701ca17ba19ecff120324ad413b833c82cb05941bf440d8abe3cf20b2c21702320c047dc81651fe10dfe248811906020dfc80b83010922553422387832c06172c80c437f86fe3c44a10827702e23ee21bfd0ab256a09dc0b88fd8867b36c46938c0486032b8c08c4171807606bc129911f1262103440141199d5e05c4266854f0856147c248851700c6111c04992bb111a221c18085cb0232580a180d2bb11221fdcb9891c482e3156424885170a3e024c01a8063088e05c4b988eb11d52172c4d592292b0612041f98e4310de13cc24e889b0f5a131a0b8c4910a2e14543178b370a3e024c01a928d00c6028c22380410cb23acc95a85cb050a0a1cb0183f31d62060418487890a5e1284983918d067a2f145ff860b17fa0bec180857917ba2c4c2e1837f01e222fc4148170867b0cf46c981ab026a59bc75445158a3e148428a92ba823304641f94525893a1492290c51f1d620e2c3998e82881b103492b451f8126382228bc093019d145644887f72cc9124624880411ffd1246248929900823fb20fac04f03e9140e0b5854f26a113f6141845689d30efc027808505064aea0fac1f52211024e0608092897310ac08f441d808651a493242dbab1e4002153c2a70c310a6e05d8cac8127031c04941b9837213942398bba815b426485491112141024e04980ad05363fbc27e8eac85370a6c05687d1012644747f78ead1f163f8412e841d1e663dcc09e94110ff6464485083872b46274c13682db1fad10762c9825d2149078679990a11ee605ac8ef40ad81260a6c0568ead0c0644748079415201621cc8d68fb704a64872056cfef01270a6c88e805f015a078420e94f5012612e478a85ef1e1600f477e8f132aa2499225cce7b1cda39d473c8e810086164c6b7867c883b078414d80ad0fa2447425c8f151e163bec30c8efd083a3bda25cce7103c30a6c056911d00be078404984b909d213f6311916089df00f421785ef0a26545c08f44e99fea3e1c2f78105239512e675484e901271d9c0ae94f50fa2119c2b983b7165e1f6c3ef85b717e21e1490d80930355078614d80ad03c210bc3e8911d097213a42778f911f6250a43fe888f2b7e13f41c385672b46274c13689dd13da157cb7e44fda7ca42ca277c5ef281a223c3fe8f4d278113a6759842f0bde1164447886b282a339c74e44b99d4a) (q (ReplayFast.packedGroup 6 0x12f448c411f880e0fb208cc143028e3b9a004c00918321e7c632832718fd032606492eb20da573483240c99dde3b2c77382e31c3102beb5380c918021e743d68ca8814b41949758ee6802f3c7c78e92e51ce500261d18d0b1831001e00380411ffa02bc0458623088e4b9c004838709aa005c2e5960314da029417b4017815e002404592e709ae188c6b8801704d6057c3b396210127024c18d809305860e3c8a9837681270dd41b982f122a5005e00380931c6e00243118d71000e3f8408c80090c4602bc176808b25ce35c415480071fc2001c057800901260844119808b070e056c5a78017043d046609c8f52802f0c1c78381211fa90026057808b25ce111c04986230012172cb018a6d002e09acb4290fb036e5d5414e85a903ea136c9208495103218044704017815e002404592e7002e124403181b8802f111c31185cb14da022c97384df09c2005c052c2cf059a50d2004c093000e002471b403381b600b2004c00700123e2a007c2511f6d002600382ed012608447f780351e1e4fec3fa886b2466402a003c04100123e240048093008238d400380af001e002402080330c5e2cdc232803501160e1c24590011ea23c340b58109249d00ce0208009000e02bc007808b070e18bc59b8465091640040aa862f166e361c7868fed010a013c1df935f1c86155c27e400f801201047c480af000e003c311834c801f002404980411c6a010405780070012022c1c38035001e00cc8018217091640047a896f91e1900ce0208009015e022c0038387001e00d426c81552006085c8008f0d27f61fdc96f88910cfa390a007c033042e0e4c00383d30552024c1198009008218647a8800f1f6900ce02080092005003e183835c801302bc0458007070e18bc59b8623088e4b9c26a8009036e4ffc1c28466801302bc003862301160e1c0048f91001e09acb42943d2c4217bc01785891f1e12e47c3400f8126002471580af0116188c0038d7105da00241c386191f1e3bf47a381251efd002605780070c460d34057808b25ce188c0038d710126002405e82a9070e38ec30c8e3d1c4a38bc70e81af04a238cc21586190086164ca0a9101023e21a42f79191080e1d6c6414009815e001c311834d05da003c057808b0c46001c6b88387042e00d430c80091e165abc21794388013085c01a8c2f0b263c0c1288008801f02bc00382ed0c4635c404583871e2a3d64810804f26d6511a003c62f166e02bc0498041001e001c13580a51f5238b401981191f2243ec0fa85891f5652ec7cf4119ad0a3eb4603888f10d648cc7cf40a5815e001cb42826b0c5e2cdc04592e7014a07d40db40a585da003c7c880af000e5a147c685ef014a21b44488c0708b210bc78040a5a4663e1a00dc7630ca9001e003800f012638aa00bc017014a06e200bc08b25ce018c00d8490800f003c0038f8c801f02bc0498041001e5a1400b838b023205647298e591c52157427a8e4882b30464057862f166e003c135801703ea0e2cb428093008208cc2008fff017a05640b282170bde2b7c5a8813b1df1046608c80931c72024c057862f166e003c135801703ea04641c5968505da0b940178e3d0bde0824713821b1c3d08262c9811f1e0a10bc2ae8e22823318bc59b800f002e02bc135811903eb188c045844b06aa136c9ff83c4823302bc0079685023207cc0fa82ed1fe200d46178593081a3c120fac1f32162339c8304119806a02bc00b838b001e5a1408c8165042e17bca4b8f0b006a560a0b2cff51c8657c47ac4119812602bc00780170c46022c225835509b61264135862f166e4a34a9285d10d861d8c3294017815e003cb42826b0126010408c8e5f002e394c72a84cd21f64e6c72485890e622ca200bc093015e003c08c968501164b9c0db8016823302bc007968504d6010401a811902ca4204843842b0aae43eca17904682cb04640578041017a082208cc0af001e5a1404592e7036e024c0b281f32e1202f401a811882cb02bc007968501164b9c0db80bd02ca3fcc78581f51fe90966246825882cb00d4721855d02ca1a4c19d41b7888e188c2e596c6801f003c0db8041012638d20dbc00f00823ffc057862f166e0a1c311808b08960d5426d84cb09320e2c176800f00820a6c9ff918d0c9e12fc3aa86191e1a06dc7a8429b85da003c0208f0d006a400c6178fec850f0bb40078041050e3ffa12cc25925750a1e0208209841240042748fec84133c8c1578f2c836f390c0a082b0801f024c0db838b001e186471c8e25085238ba0dbc09305da06dc00786191c72389470e848f1c7506e604592e7088e188c10441b785da02bc3178b37036e029604592e709c2138c22386230b964ffcb63918d014a193a0dbc00f0126005e00b8e3883434694a6e8314814b1d540db92a0813f0b142e882648037022c97384e109c64a342238623256a172c8c6828726fa193cb018315013e029400d40e989260a6a052c08b25ce027c311864d0eaa0a9200bce331c7a107471d400f814a0bb400780af01164b9c26584470c5e2cdc0498623055203a41048233080e005cb8e8beb17d22f6c2f781f32dfa15743d08be307122fba074c4470c464ffc04592e709b6126407287830cea599c2e882890d860e443aa8e4d0fb1005eb8582171eb21864721814105623c52007c2ed014a02bc04592e7088e) (ReplayFast.packedGroup 6 0x3e60d087290622599c8ab40f5867631f4631832b194502b615880f8803f02b400f8199000e4dfc07a804700ee01e4ab38351199221040d1810d2a52005412782ec81eb4dfc223862327fe02b400f8199000e595406783fb0346063c45991bb04ee0a1446184e917e633240aa84070489036607a8d00815b007c0039655088e188c9ff81a326fe1d543a489af015a011c02f807700f2559c0f7949b23a61b0c01180fc815b4dfc3a48755088e188c9ff80072caa033c02c81a5031e023403191bb0d862fc43ee8b270ce211cc1f9401f81b2007c0b0808f033e06349bf80070c4602b4023805f018204a4089822726fa54a40f88027097d04a602f8007008e0584047844700fe1014249800702c2023c2238623034e2164b8e95dd04c902b6223862327fe036400f818d02c204d49bf8007019e041403184b9050a22cc0568939075e044c1ed80132aed044e047862302520d4a056c447011e10140038059088e188c9ff87312caa00540d3824f2ba204cc1c586d909965b1c08f83e127de2bdc056861881b3007c0b0808f033e06340ce937f000e595431195db0eaa1d248e68113008e017c06080d900f648e48e992a111fa12fa06cd655088e188cab992a10d86068406c4113833e0674aed818d02c2001cb2a8623019e12e4ae78d7900b318bc59b8dc31a6a4a646f4401f82624dfc223800700b2007c113807b02260adc1dd4113800e089ca9481f30c32044c8ec40f581ea051c7704113866a044a0f9c007008e111ca4d805f0c46194400391d322b207cc8958ab306a645f445e96fd12bd07ce00381cd23a6023c1c5838c803f4dfc098805922b2111c00386230c5e033c8b6893917f2018c459801f1992123c07782af05e6084200fd16d11662fe492d817509be007a056c46b015a082404c88010ffa443c44784f703e6117a19ac5ef18d60cd464842ed83ea2e6c5cc8b9d0bd611aa02cc13126fe001cb2a84470c461d543a482ed008e017c113807b044254a4a4d91d309e23324559805909d632341d587cf0cf646540d544eb8c46111c3a48007008e068402f91d304421d543cb93ff2caa259c91c83530d8612946da8b6109d50166113844727fe016425c86c3094a435a278c447011e48e427842eda6fe1e5c22386230262001cb2a862f019e45b449c806311660bb4664848f01de0abc17982f916c20bfc20384eb96e22e6c5b18b992de62e72247c08d091e0d4a176c4f102ea0a8c0954131a6fe0bb4a7282ed26fe13ac2238623026254a48b482c505861c74279867a8263001c275804726fe55cc1a88cc902620052176c00726fe13ac023957306a2111c3aa82ed107654a48bd82c50586030410d8913051206ac14c932e85db001c2759573088e188c9bf87552caa011c1a8801503de093c01181b3164e020426582ed191a1c4433d82c309e7030414442ed9992055417680c109123daa1a8d655088e023c2788405011e111c31181a725e621641b281a102560ac41a890cd0cf513c631193ff0eaa1d2495081a12c2109160fa824489d7033c046937f088e188c1b284eb191a0eac36c867b0eda02dc3e781aa89d7111c31180072caa4ffc25c88b309d233240aa8407011a111c1b28623164e3324003806327fe595431791d301de11cc27286c32b4214dc3aa8277048a2e6c5d087a1173913a60ba925b0256138439082a31966069a094c129164d04c6127813088cb15742ab8edf1e6e42ac289905e866311946418c57066231b2263c7b90f7e329a25fc44710b204cc8d281a10cf60c4414444bd999204c60aa838481db111c096813110b2465407644b9888e0ac4aa4441d9992107424ad1a529ba274a248cef321622b8c854448f830a0e4a246d4e7091a33e43dd8c9c843331d410c8c70891b1ed43d987ad193511ae83996071de511965cf8b7d06562dc222cc4071fc23f942a98b9681df2cdc6e18d531fc203bc6f444299992107630c840d90862db45bc832516dd0fee067818f2a910f4e54c8acd098624da10ecb53175a2eac5d78ba7043a2daa1e6caf7066d0f166058cc517862efa1cec4dd2af10e3e37e95148713111c9468c3e870b40647598d3d1fe90d7602f844727fe09941f081fa866f0cdc6398c88866f0d7419b832b18f50d7662c832518c10cfe65f8cad09862cb2122c2451fd50c9e1938c7c848b3df47ed8e6920e63bcc01b82448667599c144867a86430ccc1908c5a815b3b6c0569056867759b463b831f19150bde3ef877f252104feb3b903b1eca04fc82142ed82aa0bb476d88f720ad0bb617688f720ce317c83042ed9dd2317c77042bfa0323acc7fa84eb1e29075e0eb865085370a6c7f042af92720abc11b42b7876656441ca932e85630e841ce867a828305047f542afa1ae0fea0a0c2af02823b9a157c149027a3dea152c7df17023fac4218b7716de2de49c28b6c853b3b7484f92e520b90a6e7b783cd1dad0a1e950812c84a3253c4be41f783ee317c2468f60847701f48bb8365004607a210fc33f16ca2d745af421b8f0615b43ee421196c23fac20381f484133ba4770846b1d8d07d65cd8b870f762e720dcc19d033e327c65e41b7993e341c67987a5193105060a08e9282ab055411d41659fca3fac2ab815f975205665d587a1175d05560aa85f12b5905565dc85ed176504965858b4309862d22090c98112de))) (q (ReplayFast.packedGroup 6 0x89ca9f831d2caa01ec8e986570ec61d4436184a503fe0de465d8c69191e0b8411a8c2c828f30e458c413389260afc05d9260823b001c00d8079002e011c24984830aee099c0f68023002a2374156844700be0e3ca9f96550c46195497387510d8611cc15d83ec81bb4fbc15f4079800e595400d85af008e051c00b82672cfe010431782a50e1a054c03c83b101ba04cc59b811d1b8637a46a98df10ab62c6a099c44700be0e3c31181a301fa5574593817d0042019206ec267088e017c1c780470c46585c07e8b27092606a40c98021260233642a24079800e011c223805f071e037403c80450442111c02f838f0182188c07e8b27004208e43a8948b094208ec0fd8535066501e6133967f0c46585c07e8b270042124c980948b0ea21e2403c40dd800e011c223805f071e59542d7814704ce031c12281cf03ba59fc2c486230c5e194c3a881330042108453180dd06360db414e807700f6063459b806503fd0916133967f0c46585c07e8b27004607a4249865314c60da407c897282a7005c00d8153000e111c06083b104ce188c122865282a7001c00b82672cfe15dc0a941d594c6390a0a9c0170c46001c13386530ea259fc00d8af70b5e0a9438680470182031cb2a81470b12390c53181b725ce04cc3ba8a71099607541b6813502a50a968758285844e0aac1da810d0605087e1db821e83e733cc0f98cf4843f390c08fc4930176337c6714059891a390a00dc007002e099c31186510036001c00b821f00b2047a11dc2b10f16152208fc11f019d087e8dc8006823f4a340e140fd89b6110a064c8dd0cd6005200ec7b3098d006e00380172372006c003801704ce59fc223862300b2007432a875106be5d140648014803b001c00b80590036099cb3f9655088e188c2d7823b0ea201f41af974527fe04b40f486750d86007401180fd023d032617c80c88037001c00b82672cfe15dc00d415382a63fbcb57833d1fe5054e9758fc71d5d006e003801704ce188c00d865080a3188c59383930116033a00dc017000e46e4003801704ce006c10f967f0b12014200dc007002e099cb2a8623011e054c973838909c2138c02c92a12916006a10fc007002e099c3118651000e005c133967f088e188c11d875100fa081c9ff821f29164b9c2398c03000e01f417280ce848b543c199423b800e005c11cc2672735087ea488a628423084410f8bb90f7a2e3210fc7bf078508465d58ba90f762e2a0fbc1b71c8506160c28f4d10e1061607c855d0aae459474640f9ae5e03be7a68e92819345b449c823721ae080433f40ad95ee1232028c0c9116e5cbc74692e51d25005e0038623002e09a404592e725d2053405e8447009218bc02880ef0b5e0e243298365291611dc42c846f08e6066486588e1191a19ec14482c30e21014600b8855000d007e6138c15063e307200bc017000e007c2d788a1000e007c07c80170c46111c64a80c1015a33240d4819d00a22d041dd82c1030a188c2238c950b5e59541448081061e4b9a028c007003e03e400b8623088e32540d181a90b5e45bc0608193015a33240ce83b900a20884147804512ce087a028c05f008e188c03f8185247201449b0820906b901460e9864d00a204ca0c2c49312e504ce223805f071e011c91c802d04724b9a056c0470b5e59540a3401781f2017c0038047003e16bcb2a801710760accafc82c70926051c0b08cc9015a03b64c0896b09862462056c381030a4b9a03cc9a31c85005e22380f900be0e3c003801f0b5e5954311801703322fc403b8079034a063c36b91d3015a03b402282090476042c143953b11da125410840ed808e16bcb2a84470c4618bc32681471992125415240ad84361f74b5187850215005e07c80c1000e011c00f85af2caa005c0fb8007088e017c1c78623048a011409980ed044e01ec1ad949b23a6087c23a80ad11fa2acca4584df062204ba076c007008e111c3118209047654ec076841c848b001c0238244802f001c07c8047003e16bcb2a801703ef051c0b0401781f2030402f8007003e0a140998045002e01ec893835b23a6086c47e41338926023c66480bb12d5005e00393610926111c02f838f008e16bc2c496550c4601fc10481e904ca008c1f081330e920f5c278831919922d847f08fe5002e07dcac790348267111c311953b01da11e424a8132850b03e40038047003e09162d79655088e188c32681470839087e223805f071e011c03f91d3039e03fcaae4211879a18620a3c44700be0e3c0479239028d0326064829c81f3007c22380072caa188c9ff80590b5e03e40a381608413004caa5413388c2522a096d16d05f20aba07cc133000e007c067808d00c6016407c812d04120e02096c007003e04cc067805901f233243118447092a018c04693ff025a08441d383652916101c23983ec842306a400385af2a76087c1088feb17a22e02108c1a911e61162096c007003e04cc067805901f2188c2238495081103e604684470c464ffc2d79655254205d492d83a702e604b48d280f90026009c122883b22de0842122c1e905fe0be4108c0af0fb2390a099c623088e001cb2a801f0b5e4ffc3178589049e04cc0a381e503a6033c0468063005a082655984b683e71e6467b4147811e0dba099cb371b8634d496d8d1c826347647f04129834e04aa089c1191fd5) (q (ReplayFast.packedGroup 6 0x424c79890510a263b520e1c049002e001c02082271b0e070a155c0070b5e169c024844b002e010431183550932136c15580fc844f001c2d785a700920c94080c6230116020206bc227044255749b7805d0216128c06b8100864b010400b80070092112c31193ff01fa0d5415890eb133d02d60b080b519922df45cf8325170d0cbe311832f0c9d0cc60c0944e865f001c2d785a700920cbc046862301010cbe0038623065e2bfc067432f800e01242258623019e022c1aa8c3f01f902d675e903d253240ca024c6230092193a012d455034e07bc01281b304c901861688395072212d2024c049000e4e6c03081db016a005c1fe801700820cbc5918de6865f0ee41d98007008e068c9f840b5802e0ff405a4213ae6a11e205ac041002e001c9cd82690092093c133861903c6162405987db234a0cc409a830c8167152c1784061a736188c03091e50c9d0186311864f00c2001c00b939b04d2012402086230b12169c2d781e50802033c046844f04260e4c9ff8bc903d61c9c95084e508ee1f2c73180b300550186030937e80cb0b1c25784fa80c3001c9cd8269019e113c003939b04d2019400380491362005c3118bc90efe522c9cd81e503a609a423b80cf2e6a018405a4311808e00ac0d282c527e1006e83d8ed32106422400d904a861f011c11381cf08625572186ceab25d63fb2181cffd0aae400217bc8dd07fa19ac5f992fa8557350c6998dc11bbe13bc6f340498092031c1554245834e0912176c2ed05e33ff475595651fd904ee7a68ecf02763a22176c4652b0a3b3483c9045222241da171c2d90c310aae02480c105550b8602393f100fe0bc48ea42d99d56095c7da42ab8082005c31182aa8577005c1fe42b788ee1b0a158d07f1daa414484984ef1e610ab65e48677089e0a22155cffd1d56400c7f684ef1e190a968438ed525ca4142137c47501fd012602482a50c4609bc32742a5800e0a160ad92e884df001c00b80490082033c2d785a70726361c8f642458256332211dced10aae3b320f6ced3210642248259111207d0126024937e80db05840d54049800e07b4974819d000e07b486582690092010400b8589046a01b4200824514e208ec29d4245904a0914b52949c848b330c6608799197d08ee57b8cc119020cbc6164235a0fe421c72c905105c6423a0fdcd331b82377c6f0801b1bc507b600b8623019e023422780fb01622f220f5d07b1cae420c84482e3209501b6003862300da09a4329406d802e457c311806d019d03fe07f84b0801323745e8800883073f8475e903d1fca40cc00dc03d2975005e003801700360114064c4470b96580c38e862314da4ffc2d5965501920c243c181eb0c164acc36c94551ac61b0a064c4470c46172c536960327fe16ac95a9655273209bc5eb87c72b3e0bdc11481eb094a5a1a00dc0170c46001c2d5864e802f011431184470192006c02f838f002e060c3a78761000e595436184a109a60e1c01093010a0208ec2a0850717761d6ca48876701161f4408581930c32298c077c0ef0241060e0228017000e03241c380230042006c3e896550c4653d4ad189d3073a134c2b385091336568c223805f071e011c0cc818d083647ecaae81fb01ce07ba064c045088e006c02f838f000e005cb2a86230192060c3b0874f23c647b4361802300be011c0ce81a90a1611b48bd83ed00f607bc32681e88307005c064818303af0674a5841838c46005c00384d7088e060c00d4153823a054a064c4470036017c1c7801703da1d8400396550e9e1b0c06481d70fa21d6c2108023004202343119491046a07542828501034a11e4122807b117a022c721900f1d663d7c8be424580be011c22381ef00fe54a41f08237858a099211ac017000e006c023875b292218643e8912b0ec21084010808d00be111c311864d03aa141428081a516c211e40ee81df00fe0f8413241ed802e07b400384672712078c2c48623088e03243e881d7092a10842b992df0a1204d423d861904920cdc045876503fe49b42a98eb083ff154c7f941fba9aa14220f6c6230c9e001c2d781d70e16267c72141d7800e006c223805f071e005c311965523c62c9c26b818380be0e3c0bec4d52916193a0a9c1531fde3e74756415388be223c3fe8ce702a63aa2077c13901dd054e39b8098823b15542af900c8193001c00b862304ce530a03cd2e12b460eea028cc950665006e003805121f609a400b84670c461f44317801b05820b3459b8d351c8e08dc3278deb1e9a01e427f815480f3001c13480648037014487d80170c46006c03c87610c9d01e60038269002e595403c401b85aa006a03cd1ed00cb0e4c0674051800e16bc00b965500ca0b5416591ed00a1019600385af002e595400d83ef00a1006e223862305b24a341449412802f001c00d8047002e099c03c953f0906111c02f838f2caa047424980c9050a075c03284470f16060c0a986c30942588a0a9c6230ea20c341ce4065808e099ca9f920d088e017c1c7810b05ba05f4253806507da01ec958411d82a60474003801b008e111c02f838f00f2005c133920d044e54fc1d8848315ee15dc59e810b051e124c19f4153800e005c03c84830aee054a0ebc2ad0ec61bb20a9c007002e01e42418af7023a001c03c81530c46075a0a9c01b000e005c1338079008e111c02f838f023a) (ReplayFast.packedGroup 6 0x4d408d8ecd208a4a6483b411b9ffe046c82492991da1046e08d8eaa80cb005c00d80070c460a440968065026e031c0c1d2e9080224e486581992d5904de8938065800e005c00d862f008202d4024807d0c9a1d74032813707fa06e209bc041002e400a032c0170c46006c3178041016a01243e18bc9082a001c3a486f729160a4432687550eba1d6c41d820900ca1c42096c623002e006c3178041016a012432680070e921d7409681dd026e023422788f527fe22cc1588401003d04de00b812d026e001c0ee862300360a443178041016a012432685890e921d743ad81fb0306449c067822103ce106415887850fba19dc1cb819f16c1079e3118264825b005c1fe8041002e18bc05a80490e62006c3ad80070c460a442c4875d0306009403e864d0372010400b862f016a0124398801b0eb6188c14885890eba060c012864d025a0b4489682e318662f342f38c30825b193441d88b3003d009683d908920963b4c84184cd007a153c0a4926a8037001c00d802502030674974407985f20a3a012c0170c5e010405a804900f200940468387046a006c22783ab0c46030409640798c5e010400b80b5009200943b3801b000e04041c38011004601e41c3862f0082005c05a80490ece19341fe82e313c904063178041002e02d402480250ece006c0f38b410e9e5d141d586230ca2093c08081ed231e46bc33b82d323161af425883fd00ee06a459541ed87560ff415441019c862d042008bf9005604020f3c62f0082005c05a8049004a1d3c00d97450ece01845a08260837300ac16281b8804b009406080070c5e010400b80b50092009404681ed044e079a0f6c0250182005c3178041016a0124012823503cf006c22783ab0c4604b6200900300eb04b49f74025803618bc0208017016a012400381ed019e011c03a81e700ea112c0238623192a43ecb358025004607ba03ac0470896188c2d385af0c9a2f2411393ff0f12008c8bb835f00ea07a2113c6230b4e16bc04041ed8c5e010400b80b50092001c00d80cf008e089c0f681e784420be40f382672d4246bc1ca82ed0ced079e31181e724f60d7c64a83ba83db089c0038041002e18bc05a80490036033c7218047075643ec1278267168207b45f3823d0bb21adc8b442278082001c00b862f016a012400d80cf0b1201840fd822705f20b943a883ba844f18bc0208017016a012400d80610b1207ec3268007019e0ff40f8c1a305c106e60d992c88037001c0dc801b10a906e60dc862f0082005c05a8049000e07c43b3838705c60234113949107fa296454687bb151107c60f880c103e206e4225862f0082005c05a8049000e188c11d8221055a099c13282eda3160aee35586b70ed90ab600d90fa8477001c3178041002e02d4024801b0372112c0f8823b008e43ec1278227004a006453183fd294900961338623080a009211dc623231245641618417191a0cca0f8c041002e10040679003000e18bc0208017016a012400d81b903e2112c31193ff27de235c49c916d0406462c1d786bd0d561adc3b6826726fa4ebc22595a10ce20cc20f8d18922b21b6420b83a90ed9079e93d862303e2160c13241b98c46001c00d96cd0036005c02090fb049e0ab47214101a0f642248258ed30916589a00dc62f0082005c05a80070c46169c2d7801b089602040468101026e19e410082648203001c3178041002e02d4024807d0c9a188c2d385af0036020401181e911ba112c5e48789011a0e2c080858903721db4171856714c6089a0dcc8dd0ece0da4152813b22f9006e00b801b026e001c0ee862f008202d402481b9046a193406381e704761d3c6c382e5057601ec00f42bb94e20e5c33b401f85c6007c30c41f7904a0aec0db41e78082005c31780b50092001c0dc80c7003616243b3875103f60b940f394f703ed079e2c481fb03ce07da172c62327320ac420c8bc885630c3ca4542ad86060bc200dc01707fa006a130d12d082508ee72182e305d907de09d830c8037006c3118007002e18bc02080b50092193415681b90b5e400c0ef802a8037188c00b862f008202d402482ad037216243b380c703ee0b44015801a83ef010400b862f016a01240dc80c7000e188c15687670b124e6400d81fb062208ec0fb41b9802e18bc02080b5009208d40dc916d026e4e648c386768373188c00380170c5e010405a8049055a08d415881b8846b188c227839304c22f220dcc4010b1206e4538871d27320e848bb82d12b7200ac8448fd11e5e40fc5e38f6c8373100406792e92196056c412823503720aee64f87ab19210ac63118007002e18bc02080b5009201f415684010b121d9c17281eb00560b449cc8c6f17910ab68c4915f058a0b0c9cc82ac84770a9411d82ab208a4b9483b42ab8aba155c84040b5966e3772024c0170c46012422580b505561e0c64a8bc926ba23cc19942ab8c46193c19780c1065e02d4024844b0c46031c1558c3f0032001c2d785a7008e005c311807501af0ff460440758896088409b918f00ea19fc3c580d6855300ac80140b58092112c00b8623016a1e0c5e4864e816b0cbc06080b481af035c36141219992048205ac2bb0169070e0b0840c816b188c024800703860cbc020801715fe0bdc15880b5152229643d88a8c816b188c32a826707162bfc225838706aa0aa405a4227a0fe))))) (q (q (q (ReplayFast.packedGroup 6 0x45eca74800722fe2bdc05c824502bd02e68bd800722fe19348bb866d04121c8409580b919922dcc0b240e980f206a4067811b00f62bdc074411b801201e40d48267076a45ec06791e92312064c0ce95b5041204ac57b813280f3001c004917f00f2033c0238009000e1b6408d85ab045600541338f0910761db40f7872100460d5408cc11908a1046ea728008823321047b1410d8ece44ac45982d5068d040698188c281ff053cb1540e78ece1d3c89588b302a2136416a839881cb324466987a519a9037e10c8321064d02e60d48193033a04bc14d8b7b02b21ee43d38bc080f32bdc2bb81b680bb15742ab905e80672ee41ea8b8c8013001c00485ab28ea09a412796c3019e00cc02dc05d0006016a02ecfed1d563c34803857b1f69016e7f78ead1f6e404c2bd8f0e80670fe402f887b008e08ac03f8ccf021a5444860400980120a14019800900b60d640eb8059883e135c0be40339c8600240038059015e267c37c878d0d721aa435b837b08a2001c05786bf2e1e193c0e981e50f261e3435c9285074256e4169899f019e017c019405980b243ac17b80ce80b3001c02e80ce80130024080800900b2016c0d4819d167a001cac58e43078a04c400180b905c60bc2004c05900b6001c03c92e92196031c13486bf0ca6053432b8627063216bc200800901bd035e3439012815b17bc345902a80f3016400380790f265c3c3c682c30d521c9c386800708a2390c4cf835480f3039c067805921d60bda02cc05b000e016497482690d7e194c0ce814d0cae1cac2d780e70013002430c405980b6016406780ad2d862d04003828d00be2cf4ac580d7235e01e4169949b07da4ae486440d78352067403581bb15ee087408981a9023d02b602d8059015a2d040038b3d03b64a0c57b85770c32067408f811901ad02b6067800700b6016459e824d0cae169c2d7805f071e562c0c981a9033a2d04941949b07e601ec47e8287015a050406bcb57092102b61e2829b1d1e04fc2ab869303e5016600380cf00b2017687596c30cd62374023805f03de16ec385871307e61ab4259405b84ce039402d805d2986057435995d480bb46e413386570b1218bc06781fb035a363a02dc0e52372099c32b85af000e016ca61815d2baa1afc21192d723260ff402e83b1019e0c3c0f8405d84ce195c1fe800729320ddc05781dd1cc6424c85990a929263d0a02dce43015a0ec413391b901ca033c02e955d008e195c0e7805b03ba16bc5e883b1000e562c32b819d06ea0c6c35c9247035203fa02ec0ad076a46e407280cf0762017402380d681ff18bc5c0813b030a33840d6900a815b099c00386570b5e03fc161870d1c8602bc339819f015903fe13391b901ca033c32b8589000e18bc3c980ff015e0a940d6829c81ff099c32b85af0e1503968dc8267049a03941f5838f00be101a072c2670cae16bca9d80e529860574aea842325ae189c286847101fe0ed41d881972c6a4be418d838106e903fe1bb838100be033a073c0af1c85039613386570b5e03945e88af70aee087a072c2670cae16bc385805995ee15dc02c40df83ee390a05cc2ab20ee154483c40b78e56125205ac4152d8d01c6aaa80708167053406f402b8bba00aa03ac01304dd019612e834a80c31bf40734049888a0c22020c4db260100be42780b8804b169c0b4401f8b1e1d1a00dc5592cdd005eba28050800f010400b800700364b1c00f82e31fda4a2c755401f8036001c006c5ab0019005695988ff0452005200dc041002e400c0038041002e006c31780b500921d6c00f83ab0fa601d41fe80250c465b3406780470f8e019445e88d70442463c37d858300a203941c6819d1b6a10548008b4502e604ea012c041002e01d41fe801b0c5e02d4024801f0f8e0eac3a4875d0eb61cc400386230c9a01f4148806117921064012802f037241ec825908304b2422203ac0c1002e006c3178041016a012400f87c70c46113c0038bc92d9a0eac3ad840100ea412c84192991da5019600380470082005c31780b50092007c1d5917b047900be31780b51b0e0ac2012c07d0c9a1624067840103d6060c0dc401f803602dc10d8041002e18bc05a804900361d74311800700ca5b3417180b30082005c31780b50092006c3ad8623000e0194b66875d0e62186401280b7003e011c01795db0fba1e14aae83fd117a235c2c1918b0cde016c15e40b7805e18bc0208017016a012400d87551671007e017862f0082005c05a801b0092046c10d8017080200bc311916d0c5e010405a801b016e113c15782fd05e601243ae800700ca5b343a481a102361d6c3988619003e07640e6802505c6100404688d723161af407f840101662caa08dd16d12721f0c17f8a3121ae080433b402f8236006c017821a823718bc0208017016a0124003801b00ca188cb66802f0eba1d6c3988619004a0ff49f740b78c46001c03296cd019d00be032862f0082005c05a804900361d7400386230f8600bc02380b7089e19d42c1883b03dd02de0038065005e011c3178041002e02d4024801b0f861d54a66871103de0b141618583082500be3178041002e02d4024801b0f861f3c311800700ca5b343ae875b0e62033c22788f52cce19d499788b30b06176430c883b034e07bc0178393080202dc0c3816119922df45b8831f170d02deb0280b70256) (ReplayFast.packedGroup 6 0x16f413b83f30cce1274207939e80bb00243cb800700ba002400787770aae1a2c012806b19ee33541ff80630892521c13b80bd1d5205c47d9405d8f26538c0bf91bb007f000c7f6402580ba009401f800880bb01ac012800f0d1600243cb8007017a3aa401b8455111e21aca3f83cf0b12017403cd70f22fe193a02ec6d50d163aa422a8895119e34a469285570eee33dc66a83ff080e018c224847d0bba521c30e95f6807f02f41744025801e2124004800f0eee10dc2ab868b004a00fc02dc0c11c6500fe018845b2a4e223c44a87fd114e025c30c8033868a0ce43e04025801e21247c3800f0d1618bc59b877700121e5c0038267004a057404394c30d7e36049d685a70b5e189c5de86c308e2311a012c00f0d16155c3bb8797000e15dc02e8cf7074645fc9de848c801f001c8098009001e10ac2ab80071ff200940038619129a095c7e04025817a3ada007c009000e02f40078ff91d6e3f040128f9504a656fa012c0070ece1e5c1a180ad2aa5003e0048007001e02f475b803d2a6a4072007c0071ff10026012900d006600fc0128797008a3fbc7878009077e3e2c021805b018e01ec71b8619009e3c3c042843712aa3edc00781af0c420c8c924883f02c605ac3f280d11ea5016e1df900b099a3c3c0428437018e38dc02789551f6e43c4310932c807f00943cb804500123e2c7568f0f00663fbc01dc1cb1f6d00ce0128007202500963cb80070c5e2cdc0048033004a00ec063807b1fca40947c78f131c76013c10a8fba8077001c3cb862f166e00240129025085a1a2c7f98f8f24ea405a012c7970c5e2cdc0048033004a01ec0ad805b0eee1a2c2158557000e186401f8f0b1dfa0efc22a888f107a3c0c04486212c8e16cc9a98ef7060a132c01d95b9077a0a9ca1f8c78807f1e5c3178b37001200cc012805b00fe01ec30c80c70d1610ac2ab845b111a43940498079007e38ba049ce2b009e43c413e8f7e80ff1e5c3178b37001200cc012807b0c32016c3458f8700f23eca03dc15b0ece09ac1a6953b0cae189c28680b30125009602d80251e163c44345940f111a20bc78140798c4209f42128322804b1e5c3178b37001200cc02d80790d1610ac2ab800700f6116c447883d004a186401f8323018e38ba01fc42b08b60efc042803e804b1ddc34585570f2e001c13586bf004901ee345842b1fe2503c44690e5018e38cc02781be80f33e347c383bf010a1a2ca9886211efd016e01987970c5e2cdc0048007018e3fe478c8f9500b63902019c7970c5e2cdc0048007006640947f98f8f1e263ac40e58fba80bb33dcac58c988067001c3cb862f166e002402e807900662124754403b99ee45fca89403380f6001c3cb862f166e002402e80790eee1a2c215855700663c2c22d888f0ffa50a41298f02806700ec34580332792549c1278fb1026a4eb423d80a71f6501ee00387970c5e2cdc004805d00f221247c340799f2a3c647fc8eb700f23ec4adf40798ece0574053916108f6575202ec7970c5e2cdc004800700ba01e48128f8f1e26010c3458af31d624f241298fba80f31e5c3178b370012017403c807b0d160efc7388f112e1a07e203dc07b00ba010c3cb862f166e002403c87770d16155c1df800700fe3abc042868b2a62188474f407f8856549c9e48135049e3ec4339802480f71e5c3178b370012017403c868b08563e349158e9480f3001c7ca8f19000e010c039d4ff2039016e042842b0aae016a02ecff300ba001c3cb862f166e00247fc868b20d6116c44787fd112a233c7c38007024e480c31081111d45016e1df8457007f013c14140338c4209f496288d10ccd00962bb8cf680130024721401590a2051a004c01523720024974800702b6453c0ce8269219645fc06f86f70db2009496a4015802a390a012c5ab21d5005600480790ec21d9c067800722fe0054012822b00f601dc03980ad006656d40d4819d03260d648d7954115f60b4c02d803f06a65ccc06d84710a1500fe328866d25aa4de4236803e80b7001c8bf8afb2a8219341ad866d156600fa019c007015a0392012c079002a00243b08767019e001c01285ab199e182c1fc8033049e016a019c1df0ca218942ed402580f2005400487610ece1d3c0678047000e45fc01995b5035206740c981a316820d648bd9541162e00948f686c30a1611b4056803f0cda19345f3861900fe157c0f08eda80ff2ea4643832918e100fe08e8ceb179633dc59f8ba9190e148c079871b065a02a2019c079002a001c004917f01be0694003800922fe01e400a80df0ece02e4019824f0c9618640038079001202b40ca8767019e011c02d805f00fe054c04795b9073604341ef922e8067001c8bf80df0a0a02b40198767256200fc89580d681bf327c0db80df0f7a1eac68440df836e327c65287a3194102e603c801500121d9c003917f01ce02e428281952a8202b401980ad01af18640a98339065a31f2056c0ad01ae403a05cc00900f2039c2d3864d0c8e00543b3874f019e011c003917f15f6327c0db866d2b0a037ca9482c9090e478c48984510356017c283807f07ba238200ac0090ece033c41d80150456456200ac6f7019e011c0048007017216ac00a81ef0c96008c0da8119253902e63b0870a80f301e40d18193033a06a400495b501d2453ca7480b9235e0b4c931943a8173)) (q (ReplayFast.packedGroup 6 0x10bc4ab933881c3576cb2e40db82f256da06bc27d1d3d0176063807701820174721856d01a253d43ad95131fc2001c809895508d103467f780d12015025e1fc887b012e526a068d2991d5902a63ed87df21a6533407a4097894e12842e485cf1b6a066c2fe405d80ee390c756805d028a402c0a187af1fc1017603b8e431d5a404402e80970f5e030478790130876185489f80391f6e255485f4097a022402c04b80a9201612140608f0f202610ec30a8fef09260344b478f5281a3053c146895516d102a62229011202618546c780451fc244fc39e8039090a0d0405488031002403c2a3910f07f221ec32284f92936129c2c484cb0b9e511416e87090449025e8058fef252e3ff202ecead2022017488e900f25da3fba02ec0972016219c0b18ead202203047878ffd045e47e489f805c812f47347a98ead2022133c04b911d201e3fbc06880d7227e1cc4a3b4097a39a3d4c2678ead012e0edc90f8731090a0fc204bc0c11e1e3ff421a83c1239a3d4c80880971fc1035e240858f07cd03462c78a2080ef031c01a800700ee034472180451d5a3aa475b8eb11a5658fc1df80d71d5e4d7c09a815d02a2186474184d101a625dc74f40d79d623aa4a768869105e3a7a068c077006a001c7568ea91d663ac40e2955280ef030403b40798006561a03bc03500f201dc72185730eb6544c0688ff32d5e3f7c7a740d1800e0344215809881a315cc08b842f1e8102662b9811680ef01e401a800700ee40947f9952b202d01e606080351c86001c7f79013201a01e480585730eb6544c7a9809909a2402c2b9875b2a26534c7a9406f80de1f7a039c03d00e63c6205cc37106e6099c15a40999e1e05ac7a9405da662026201ac03500ba4044ac78ff68137017472180350136404475a8ff70aa610ac4c495bf08f647e4484409b80ba404401a901b0a9e13349f48eb4810709f47dc405d806a0174041809b017207fc05e80cf9c6610ac7858b2108ad02e6ac78082813b515c785409b818e0172041cfef018e020c71b409788223eda035cff12b52406202ec05d00d60d24067406b80ba00d4035842b019e222471981ff0062255c498405d806a01ac02e8e430136025c04995531d51024e3478092813700d4721805d00d6025c0018eaa812f01dc1db875f0112016c8fc809b018211ec0ae91ab10f653341bb824f229633740ff80971fe9026e001958f1fd901deac7923d1fe101ae02e8e43006a01ac7568e37006201dc805875f0ae647e423d81571ea63d3408480d325c5020e4448a671e1d01ae02e8e43006a01ac7564077899a3ab42a693e880d70edc7f788891e1e01ac3af857302ba47e402d87db0dba01dc04d824f184a020c1bb409b811247e47f788f9201e44bc43d4089882a1eda03bd1f908f63fec7fe406b9fde2224787900b2b76120426683bf285206c43fd880117f6443c31a83f680bb390c01a809b00ba3fbc7548e33227e01aa02ec0c11d5244fc7f780031fda017430c8f0b01123d3c0ff80971fea44741fc9345186609d404e8076812f1a3c01c93c880bb3aa402e8619012e3fc202ecead227e186480584cd0a9a0172054c6811b5d026e01a958f006a5a544448f0f1d5a44fca1487fb013623e4807911d2026575c7db407780ee01fa04dc87523fa3ff204bd13f099a153c02e40939d6644745124025824e0092044d45f0ff64fe203bc1510ae6564c0c7807727a209cc1044083a50a4474a66407f84563d8a03acb4702cd01a616782cd00d20d9a035d463223d01760a4948d038d016e2b9875f0571009e0138074806b403401a902320420354b9d8ff2806b40348118035017a3c4c7f98d9d1b32177402d90252816458c0638e3b006e05ec7dd405b9fe6000c800911d00b900d680690231d6200d4789842f1fe6016c02eca671c75016e01e8003200244740a59024806b028c06a402984fa303a012c28d181d003e0018eab1d2e3e22005c44900c61ddc2158557111a016c334888704ee16f48dd852907e50026004900d000e00247f9884920490026012800901c2009400387970012003c3bb805d00d63fbc03f803d077e00a40058fe080533ff43bb8797000e1d9c0ae8029099613442878f5314a656cc98b803480533edc7fe84370eee4af4454811d005101fe049844900c6001c3b3815d00fe3d4c26c95b3254605ccaa7965904160fca03fcfb70c421d9c01e83bf086e1344ad2807f10d23e2c133962e80f33edc03c8fee80bb009400480e10012003c012805d00d6025c0448fe1077e1ddc3cb8007007a002e7db8ffd010610dc046862104ae002c0a8959502ea56cc0138075262e050c04d8ba5169646fc3fd400b84ae18847a9876509a204f4005409781c20224049c08308923f841df8437011a3edc310825728521fec4298d5509963d4c1aa95b30c4e0c541cb810481131e5c00380bd0ece057475680ad06863edc7c58253086e01fc265812280ff094c3108083077e535c4454079905e542a035c05d001200940078fb700d6030471b406ba01620bc434830a80bb00947f7405b8892018c3458557086e1ddc44a888d0cd2233c44385bd24060fcc2078524806b127c6784025801e2124012805b00110096012800f0d16155c21b877700121e5c003806b006a017422a888f112a21ac46783cf0b1201e467b8cd507fe018c2248669290e) (q (ReplayFast.packedGroup 6 0x4aba038c01b1c8600c422980071092407200dc0730062006c22980070092484428c4049885a10ac812401b88a601cc0038031006e006c03c8eae803701cc00d875d076e15b4024844d006202ec47b86a3279e01fc10787de803718642298073000e00c401b8071003601e6ace8eb680e318640188eaf017633b2024c0730062114c0038029006e01c4149803729fe020c02440738062114cb4a401b8292006a038c0731d6d01ae342940680cb056c4cd96bd0ace134c045844b21e60e94033822e80bb299c01840578c2a1a142169163112a233c331888d21ca00dca0e940b009e126c0c587ed273a477407882eb00c9012602790f126e6013c01b942521e21304ab88808806300c4719403f80d638ba018c0571e1600fc2298049006202747f8805d1f0e033ca5b80071b020114033c08b06c218a4223815b2d7a159c4cd9319074a1284121405d88a6001c7fb8659011636046bf8d7b008a070403b869109a60d84721815b0ace494c31484a1263101260248057817a00c2024cf0b024e59ea018c45300ba001c7fb8ea9007e02747f880311e16255c88f87fd111e572ca1b8e432b2e3fca018c453000e3fdc7548d7f1af6019c7c3803100e21a4472191cd1e9e01243478ff48093159c2699253094201142d2804910121ff402b80db242500c6754803101cd019e22980070cb2070403c807080bb00fc02e844900c63fe42168ea9013a3fc422980671fee021c7fa84070d124e44b67881b28b6223c44a85bd0ffa233c90981351f66188412b86650c3209dc3b391bb290e14e428640878126019c7fb809d1fe216ac07180870c31038e6c0809d1fe200fc02e80671fee3ecc7fc842d1d5200c40228257223e4ce449887fb0d16152c0ff8e4328421d6c9af82772a2604d4ae28f4e81273e1c7d9805d1ff210b47548031007e094c88f8931100607fc88392fd2841019e7fc8ea9006259447d9405d81c63c2c7fc8ea901263fdc02e81bb1e163aa404e8ff11afe35ec2ee85ab0c7a447c12796491c86019c7d940e39e163fe475480e19f0e437c7d940cf9fe607fc06740db827a1862068c15d2a0501e632c81c118421a443fd8e4321ca01e2033c42f0062157c9f280d1126101262d285cb09a6159c22390f32b4601242178db123ba09dc0b191f700ce47ec31584a10e0d0346129817a80f310bc6d8807923b9030624f84c8815b10b43459526814f05e4adc409d813a38ca050c4e70ab23824720842d2ea6244204ec09d017a2b8c754405d9fea01747d9400b9d6e002c758409b89ce1a8a04ad31b0892018c946808d05160b141058094812f0b0c05c409587e623f4102407f8ada036a03cc27702c6028203bc4530d2200d2038c4530d22026a014c42f005101ae31081c880cb283413f828121d9017693e880d2721015e0ae84d31336159c22590f30ea5011e30c913f1f3900eeaec9339005310b478c4025977623f442c400f801e01ac003805d0f2e0024060844500ae031c26994f50ace18640388025008e00a4056868b10f601fc7fc849d0206157c1164029851a00ec0148eb71ce23a7c2af96f6805301e4014403b851a00ea014cff91f82095c89240258f2e09b401280ad0d160fe475b8f850abe30b2012c26d051a18640128e951d6e39c474f806500510096012807900ed00961368ea5004901e6ae0954480ef3fe47c2912480e318647f790131e1e3ab4b348fb680af031c035805d000e034402b8ea910923ada02bc0d100d60174060800700e2034402b805d01820344b968f110176029a038c68b00e5015e0718ff08077049c2af8c50801f01ac003805d0012003c06380c100063fb478690071d5610bc34594b31ffe53d430c96691f69003e0078fef1ffa01ac0608007202625547878057086a031c75690f11012202c3fe887928524f0490b824f028a050c807947501d6402a007c06b000e0174007803b00061a2c803400f80d6017400480c10076000c7f68f0d085e01c406394f51d561314007407180063e2402180c11e1a10bc03c403b9fde031c756806b1f16030478780070076404a035c0c700d601740388eb51fee57942b4407180d601c403b40939ff2091c7d9407780ba1a4413c8ea907a20f1a038c06b069e0172035c0c71d5a4044add8fef25163ab202ec0c700b9017e1db861880bb390c02e806b0c5e2cdc0038077018201c402f809305423aa475981c52ab5024e04994f509a634fc96f86191e163fe47fa81351f6610bc344825e812701cc21680932722223c3fe886b0176483c23f8ff081273fd49d4901880e701cc7fc407180063c347558fed085e00f469f807880bf017c222838f0ada025a035c05d00ee390c0358ff70006401422280c11e2e10bc75a80391b5215b4022848925164a649e288f72036050c7a684d31fce4734146913b288a036c0388067021501ae02e80770182000c0358e711d56024c217955b1d5101ae72180c101e601ac7858f1900721224342842d278901ae07980e900be11141c7856d008a01ac1fc887b2936129c25085cf0b9236d42fe80e10e6244fc8d4928b100657ec7fc406b807210bc2b69555012a576457193cf227e01ac8fc91ab00b503ce07480c1239a447404a8f0b1e2a3d349764095885e00e47a680950ffe1ff4436888f29da53f47fa40e980063fb4ad3928a81c712142ac80e281cf) (ReplayFast.packedGroup 6 0x110431180bf047210ca075c6e10afe16da074c52d0a6e2382073c40d1fd5038e2d4915f046e251a06bc0070882188c33a864f0fb61f5c2fb82fb03a1030e2d5864d259e2d82060c26d273502fe5e480fb273102661fa837c8113001c233875b0ade14342888b2f08de125a035cf75203e01ea02ec44107ea343a027ce2f25de38f201fc3bf1c72120471d93131c7100ce704923d1c75007e27084e329164df2001c06b14ce00cc001923d0112007c0668e3a806f003c0604003806600fc2a680a30006032c01b84e70cb25aac249828d01ae313c08481a5163900fe00180cb003e3ac201bc003019638240668003806e00d401f802925d2432c0a68199009e00cc00f843b01461964146800321e22024408805d0a9a042458f405d8186017201fc0a3007d00d60078030806701ac5338033006a38e2019c03314ce01aa019c0890ae200d403580a3006600dc24488f722963d34b198004811300d4060806b8cb2028c0198035024e10ec04c8e32806f038c065803680b715d41db95db27da02243db805b1852450c20f85fb0c0248bc8f64049860238ca01bc03700ce01240144037814600da00fc0a3003e00de0488032803f02fc00f9299006d007e03580bf0ad6028c01f8037006a007ca0b93fd241638e444b8e3481c702fc5338037017e00d471f95d71c5d01ae01a80c1017d012603595d7009102fe0518037006a02fa03cc43f00f1031e35c80c6816b107c05a40e189c203fa043c0872c05036e2709472804f008401340d5887a001a069d3eb000d033e8828006818f1ac408a4047810e4aaa00fc0bf037610ec063856b003e38f480c8da51b42134cb4d401f94ce38e400f8e3f29ea00147ce8618803f1854023858f0d02057400f40c7817e03065338030817f38cc21d8659024e026201bc035006d02cea21908e814302847c640ad817e38ca050cff12032482471c409da47a422204cc109131d024e7098ee91da632dc24281090a9a0302045d5c110ed00fe019803f009e482c070403f806600d4715843b007d021e22080068107282450584bb124901fe2b794b480f7158cb4440798ac63dd41d2968880ef01dc70440559fe63d3ca1880551fd901de0de8eaa8007000c4aa407380061a62038c0030ac101ae001901080cf000c7f740658006404a030c0032015017e001900c80bb000c7b8405780063d4a024c0031f6d010e0018ffc807b000c787403b893e32e201ac0cd001d00ce01980cb006a39c421d8e09009e47cc3f990e501ae43c201bce0914ce3aa201ac0cd006700a400189551e1e10ec019804f2c1100ce00180c71c6d00c60018e368053000c756401f9eea266c23d87310c7e0f2a00dd317062e570a005c75b0ae61422001c00308a6003a004c44b2641000e01880090016006c00194b71c56010c0148e251c5e13643db8e43003e38fc2cb861b04aa1a446c1401f89b202ccb194003801200c4083801f000500a60148033001238ec21580310016006ca5b8e2b008600d471f807707d100d6005801b296e01ea019c0290036134c0188009001652dc715804329ea1edc05e96bd1c7e390c70e847b0d224fda014c009001602f470e842f0c3204e400f8e3f000638ec03b941e8007002471f800b017a387421780031c6a006c68d8031008a5af4033847b00d6390200fc0090016006c0ad8d1b0062114c022800725d23904715950d1c7a4d7c0fe401b801238e40188453003e22240048e1d085e006a00fc0091c72002422980071c8210b400dd3db0061002e01884532d2a002c0048e090012114c0038e41085a00c401e801b1c760264721845d0aae1a2c3bb80ad112a253478288a7049e1624019805c8037134c69f85670075002e0048e3908a6001c0504009806200240058e43069e114c533856880171e5c22980310012006c00f803502b6022c02284d32d7a1ebc4cd80650eae1d2c005844506aa4d6c24b401f88a600c400496948017114c4448003200a3c3402b900680130024018802908a6001cac790251e260a547dd4009817a00a400d80310016114c00f80091c85007e2298007009215cc3ad951301323ac4738801f1d05002e01480310016000c16d400b88a6001c01480310016563c812400b88a6001c0148049003600c401b8e430d161174957888f001616243fe94292846093c02ecd130c3100de2298007009202641204029806e00c400d84d308a6001c0ad96bd017a4b7c23d80291c8651fc436961c806f006c2298007006253d430c8037240e3ada01bc01b0062017401b403bab8255147214037a9ea186401b8a6708a6001c7388f031a7e095c721868b00750176216801b29ea186426980030062114c0228b072ed254f402e8eab05b234fca33952e80bb134c226808d06aa18940b78007284212841cf92d70f1e471c145946f04161b74030860b2a49007e01b944701a605ac4048d8b2906201a00dc01f003602f402e8f10803f017c0188073006e007c9e3405f806201cc01b80712422114c444840b085e15a413d85592b0651ec34887310e7a390c02f921e80e3114c444803700e101ce00d8453000e00c401b80bd00e300a49e3401f88a610bc21580d48037006c721803108a6007c757922910da22449d892311ce23adc0038888803f006c7218031006e114c94c8d911b2a01c4444901b1e221a4421795df003e)))) (q (q (ReplayFast.packedGroup 6 0x33a43d48ce4801700fc00386232d8a002c00a8601010a193a00ac03f0c4600cc87d864f0eba09b4051803f0c46001c220800509ce15d40059417002a00cc32782970eba1dfc03a8047113203dcb88806c808f002c01f800701461104311800509ce124c2ba80cd282e00cc87d85a50c9e1d543ae824f002a1dfc9ff88e110321b0c06d80bb00ee18648a58054806700142738493007e001c2ba80cd0016505c01280a30c461104b6285f704c9009616b93032ad9002e01f86230146002c3278073007e001c311800b0c9e1d543ae96c5019a100c00284e70146020c00396c5019a100c311864f0eaa1d243ae90fb049e15d422093ff2caa009433c8265058a06cc1008bbb06fe0acc0f7847300224b9a012c4030926174c1f088e10332206446186c301b612f2011c0072d8a15d404387dd07c208fa005c03f000e5b1406684030aea0014273849301461624011877f004a1f0c36d871127360b1c16082c5049e002c2db86bd0956486c02680331a7a02b2019c0332e6205dc754400b8c46001c22093ff2caa074c0f2948b00160994010801907c2084a012c0a3007e001c2ba96c5019a008c201800509ce124c012939b2cfe1d54041967f27361dfc311800708824ffc03e8207003e01d40b080470cf2099416281b325a5011e14b83e111c257e420440258efe001c2ba84410c4619343ef83b70326068c0ce88e111fa46940958cc901da0f641aa40238c46001c22080d700e6005602887dc800b00fc0038623000a00540118099019a011a011c023000a009404f402d89263a6cb558e0f042e2fda00ac023000a124c01f80070aea5b14066802d00de1d74042824b007e001c3118441014619342fb974704ca4c0c00a406f800e15d4b6286232736193c300806e805b008c01f8007019a5b140518403005a1d743aa8082805b00fc01180a3273600b4136409f81423aba016c0070c46193cb6280cd080615d422083b70fbe1b6c2db809f0e21008e002803f000e188c0518023004a00b404c80479fe238e49fe920a805b028c01f8005004600940168623000e11049ff9137016a02a405b80d3033e03049f788d722da080c9cc8046818319348bb86bb06ca007c6648966816f0014051803f004600940169137016a02a48a78493000e1104311840306fe02dc13283e10182453c0638cc902aa24e446184632875031e220808f06ca45a40d0846311c2230c0c78128816f188c0038441014616248bb85af0d760d94063871d02c23324028917d014902d68308a671cc102a601f80050926028c0118025226e00b43a880070882188c13390fb017e01f49ff87630b4e081c361801f016a02a42c480b701f202eca3240a981520f84010842108f102d600384410c4619d4536950e815300fc13390fb000e110431180a306aa02d4239847707ca0e0400b80a906da030623186b4816f3abc9758ff0815329c4a7080d4805b06ec311800708824ffc9cd864f04ce16ac2d785a703ca078c0e981db21d602241aa802d01a606a40cf8195016e4a8415180a8816f02dc664840d2ea2410a054d2a1053e04aa016c02d080502260478161016e33244c2897d12be26044ad82510f5a5a42016c3550016138c396872702c2332402880af01cd009601f80cd000d008e24980070882188c2ba96c5019a008c2d2851d0b5600343278755010a00940168354810b1f0c2fd80868047001c06696c50aea124c201965500461d543a4875d000e03342ba84410c4601cc01292e7005b023c0b08cc912e500969ff802502c200b2039c755000e110431187c30e220354b3396ba805b06849ff802519922dfc0428618804b4a8427082cf103250ea011d6550926001c22086232736193c06b82670b5e07940f181d3234a1dfc005808f02c233244c2895f12b625ac1958c1080174ffc1aa802504ca0f940168367056d001601f80070882188c0519145001601c4002807301821d3c13690fb0bee008c04340738c46001c0388441019a451420180730ec2020e00384410c4609b487d80eb0b6e099435e837e80e7001c31180710181011e14480d4804729b43c84005807e001c22080cd228a15c431193ff008a390c002819d00b2011c2d580110046298c9598d5680b3188c003844127fe44dc0418a6300b20d52002c03f000e110431180ff019a01c400286191c8601148a2857127fe028c039874f002e020c0648a6700a9020e311800708824ffc20191372caa298c8f1407380b257ba002ce091c763894002907c80e315c4b3a876702ba57bc32784d52691002e01f800708824514066862301fe15c49ff862f0006028c04484670eb64e240ae819d0332063406b80b704da1f7c3bf87850b5616bc0f1871108060b0416282df00b2522c144800b25ce11b404187970c3202a4124833700e60e0c46d88d922ce22b41d6807114be146c4cb403f807e032c01b4085ae463d52027c61b04b640c2024c86704860634035403f806e0334027803f12ae0122027cea9007f299c0838e3f020e042401b803f1c5e096c0278e35112e0212027ce2f04b6013c042cd3d1c7100fe0428e3b087200fcb128e34807f38bc30d804f2ea600fa027c5712d7e013a084ce09020f033401bc03700cd007e047801f074d040e081847b09820f4a07fc08f09b20d5207ac67507c25182079c62321f60dac32740f1800e) (q (ReplayFast.packedGroup 6 0x4ffc00b80f914c60d54074975501fa4c0c461970b167500662c48011007e001400380cd0ad63ae4201800b07164e6c8f28019003e03e42ad848c803f08447214019849e004401f8005000e03342b58eb90806002c1c580b5002e332407c88b704ce1c04852802c802f08440524011800a00fc31180070ad63ae40668403002a1e2422093ff01460d840388021002243ec327826d0ec2595400b818d0a0e47ec02083e10d860b341324017807e188c00383610ad6002c03591fb03260752008c03f0c46001c0028361019a15ac75c8403001600440ce81d4802300fc0038623000a0d8400880190ad63ae4066840300165a2403587610c9a47ec90d85b7040e064c02c8e42802b15ac220867501ea0f8424988e1031e238a005c00700921e0c2498022800b00fc31180a3001600540028017003e05b4327401f800e188c04c844101c5005e00384410c46035404396670bea193cb5d88fe800b00fc0038015019a002c3118099000a139c22080a3002e007c06981a90a96067c0d28195004a43ec327824f0e6200ac0a280768057139c4b383550996523c036402581a629c40038623013211049ff85ab0b52168c0258025005619349cc8299058658f2015ca710056478466d82c3254202e4664402b86aa04bc4cf80f8804b162424993ff12ce04941aa806925425abc05d926d00ed007e005801714e200fc0038015019a188c04c800509ce124c051801f0056001c2208623004a066413288e127e65c44019c0f302c100ae051803f000a002c00a8017033e007e00386230132139c2498441003e0a5cba28c950d7202c4254808f2dc603e445b848115562a8c3d68aa6803f001c06686230132124c2208463004a09949f9864f2732088c16982c32475005e01f80070c4611040518051007e005c0198054802f002c01f80070c46005404c80170c9e001427380a301aa1104b33802b229e12a487d84930066034c0d28195003d00ce01f8007002e43ec00a8623049e002c04c8005007e001c220862308c64ab406f80b31da9007e00f8113032203943d487a11925007e01f80070882188c00f81248057001c311864f21f60334006919505120b4c16196fb021e184423182ee802f005401f80870016001c3118099000a139c22085ab0bee034c0ca819f034a005c136939b229e45dc254872106ca1c8c0978120802f00fc00a80870bee034c0cf81a9000e16a42d586230882599c06a80a3002e460c144401f97424ab45ca81f50a46423a00bc64d05ce025c144401580160014273803f000e11043119137002a005c87d864f049e007c9cc82d1058629b42ec82bb04ce08c4066840300560e1200fc03f000e188c00284e7001644dc00a80170c9e43ec22080a301aa599c93382bb04ce465c06684030056024c956809c802f001c2208623086603c45e480fb017e06ec058939b03c6076c0444015807e002c89b800509ce124c0038623019a005400f864f27320b4c161810f002e03cc8a78032802f00fc311800708820054005801f0c9e4e6453685d105a60334161810f22da0b2c14b82230e3a29c489b800509ce4ffc05181ab0a96118c9f7801701b21d8c36180e1057d007e00a803f000e03340059137000a139c249862308824ffc037939b0e3a4e6411182970dc20b4c16582c314da45b408785d101d61b0c03e801f009a231c023404d8356152c231809b009901be00a803f000e03340059137000a139c24984410c4647940418075010a05840478355016213840374085807e0014273800b002a001c06691e5226e020c03a84930882188c133951d0f220b4c1618a6d021e17442db86ad0065020e32680070882188cba28c952a3a02c4b3581bb04ce022203ad13700ea09b43268a710c46001c22093ff037659542d781e301120d5405882cb254210a203ac64d14e2099c1b8951d0dd20ad4161879080df0b4c161810f0067067ca1d4015801600cc00284e700de453c01f801521f6188c00384412cce035406691370926028c136828905a60b0c8b684ab021e54a4a2a88e108c60fb2037c033007e035400a90fb13e2188c00384410cea1744b3380cd001644dc00284e727fe028c13387630ea208cc8ca828905a60b2c16186c3021e0384177846301b9005e273849301da13b40374015806600fc3118007088219d4b3380d5019a002c89b800509ce4ffc051864d01d601f4103801f002e05840288014802f00cc01f800b000a001c220862301461d44041801700e9020e01f8623000e11049ff80330cea03ac32680cd00fa081c3a8948b2cce03540059137000a139c24980a306d20a2416982c322da043c023c1e9019e11cc02340758c46001c22093ff0cea03ac32680cd00fa081c00f966701aa44dc00a406f89ce4fa4036c4932d562e4a00ac4e70926465414482d3058645b408781ab0a96118c02680f9116e120400a94651eee2c6c213404d89ce124c076975106aa0bd42134033807e188c00384410cea17440059137000a139c051939b006601341364055833e034a026c03f000e188c32784410cea1744051800509ce002c89b80330b6e1ba4356966701aa124c173805105120dc416982c309564e8c0878047833e2382019c0070c46193c9cd84412cce03549ff81bb0b5e078c0ed826701120b9c028828906aa02bc16592a10226070c7f54015992e) (ReplayFast.packedGroup 6 0xc4c012929b26f5000e00680370196000a00bc00d0036093c00b8571009e1d9cb3a84d527c1006e026928b0041005e0158618800b00b4018400180020014008c019009a4a64010400380960082000c00500060014000800d000a005c01b40018022000400287af227e18647ce8018802f004400084d325be1d6ca37856d087e06740c687df23561502008c0050065000600280010065002e0658020800300140008003804200140264001800600d421f856709a600040c781990a8257bc80f94c4800300d4002801d0096000c000843f0122159c269800b0a8214fc0c681932bde531438e86e30ed60c740088ac9128212ec55c4011802201140118016802327b44a989e10f7e467a005c035000a0074025800300020244005807b20120574425827300a627dc31b89fc801700d4002801d0096000c00080910ace002c0ae818d0a0e09cca5789e912422854081400b80d600d2001c035087e134c1aa800b0c52159c01c8003008a006a001c035001600442b396bf003a0244002815d000600f2008c039006a10fc2698355001618a40008005005e01e409a801925ee004201cc035087e002c2b38005279e47ec0c68f7508f60094a028018805f159c0ae80d100360b3c8cd400b8ace00d4000843f09a6002c1aa80390c5a1aac017876b02ba01aa01cc43f0d520d94017d12f201100760008005006d006e269843f21e6006a000c0050002005a00dcf7508da4c62000c0050002006c01f803480370e1c00f4001a9ea00d421f8659007e05bc1068001005e006c0bc94ae8003390c12b80a7006a10fc2698659007e0d540208307027a00040ce95ef0c962d7a000c5670002307c60d87bf184500060538035087e05bc2b384d300160d54002828d29ea024413686490c963ae401c930d00f60f8c0c6846d295e2acc3c790bb00020b4c161833723364a7c410801d282e2f9c72d8c4a80830014012403fa9ea159c002808f1c86186401f8025060e24745218041033a28da020c7bf149900fe4d3884f295d00d60068005818a001402d86f900b2011c020844d011a00d403181890f1e1ae435486b700120dec01f4035801200d402084d30ace2c1c24e80650086019c04591c880b75da40044059808e010416586bb0f1e5da402c4047818a011c02d8009225e46ac37184d30ada075c3ef404780ce011c444405b8ada06049a18059818a0022020c0c5008100b6062802c809f15c448a403989a6158c055402b802e095c026802080470084015824f0ae200dc30c8271004a186c066802d223e200c3fd87ff0a8e21b401c8e43004600641df804f0e6255ec00f96bf00ab2654008404f82ba15c403d861f002a56bcad2801100ba007a011ce43223e200c2a3861b004657d400c403980b6008c88a8018805715c4062951300421cc401580370c3201fc72186830072013a015c02b018a007a015c5712a264dec3718151018a110407f8619005647041ab902e80a302f4026c0cb0019012e12d8016809322240064047a8de0022020c007007f222403340038006098a01ec00319b900de0018f168067000c788402d80063872015c0031a8100960018ef68047000c78a4021800639c200fc0031e3100660018f0a802f000c781401580063c4a008c0031e190036001803c8013000c004400b86aa205c29f84dd0e4a0d52004c03d00c200140a2890100cd001605e8028800700dc00480cd000a000c5338e40801300140018ff8800b00fc00380cb007e001c2208623014600142b58eb9001600342fd86010012193c11b88fe801b001c75c91370f0601cc06b400b807e001c002856b1d720e2c22086230146002c008800d0332067400a849302c203cc2fb808701d207541aa4015800e06742b5862303aa0d82006c0a3007e00140058011000e15aca0b8eb90882188c0068c950326068c00a849311c2005c2e693f321f6193c1b183bb229e12b200bc03f000e15ac470849d282e0e2c2208623010e19e4074827706aa03b4b5b813a802b01ac8fd400d814600fc002800b0022001c2b59417019a0e2c2208623002a193c00b84930032332407c800d0ec6037c531804b004601a498183c90101006601f800501460044003856b003d005e003856b0716188c1b0807100d6298c8fd8feb031e03ba00ac007019a15ac75c84410c4617dc043867914da0054249802326060a2200ac0070ad63ae42fb80870c460d84038802f2d12298c0618fea8023001c31184410f06014410d400b807e00141c58011002e00cc01f80070c46005c32790fb0022124c002856b1d72033420180150716002c0d1836301d2332407692e6801700fc00b80110926001431180070ad63ae40668403002a002c1c580190046040404d821102aa0082011c1ab22322382010cef3253241ca00cc03f002e43ec0088005000e03342b58eb90806002c1c5801f1992099c04f40178022124c002803f0c46001c2b58eb9019a100c00a800b002e06640ce80e903aa4b9a00bc0110926001401f8623000e15ac75c80cd080600543c480a300160e2c22093ff002e068c07488e125ce12841f080ed07a619e413280f9231e0b342ad89c329165c2a00bc005007e001c2b58eb9019a100c005838b002e026c00f40178022001401f8623000e15ac75c80cd080600543c4800b003245dc32695e30b12124c3c5838b0882))) (q (ReplayFast.packedGroup 2 0x17c942802725be390c3bb80430002017c1ff803a802f00140334003812a000a00ac10500050046ad98002801b5654001400b8892000a002c0c50007000c008803280070064006800b002e00dc0018015003e0014048803c800b00342b880cd2d7e01540024015802e00dc00685710002005400183bf0c2a) (q (ReplayFast.packedGroup 1 0x3c004801700a200a400096c100ad000600c800b002a000400b8049000e0114008800d072e004c001401989b2005c024800700ca0004008800d02a2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38112 : (runProg 6 (evenMask 217) (s38112,get4 s38112 0) p38112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h80 h85 h88 h98 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R (R Z7655 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4368,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1867 u98 98),Z5400,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2687,Z6696,Z2687,Z2687⟩⟩,⟨⟨Z194,Z3661,Z7782,Z194⟩,⟨Z1168,(R Z4564 u36 36),Z1168,Z1168⟩,⟨(R u44 Z2128 44),(R Z5665 u36 36),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2860,Z6900,Z2860,Z2860⟩⟩,⟨⟨Z560,Z3881,Z560,Z560⟩,⟨(R u91 Z1430 91),Z4724,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z5854,Z2367,Z2367⟩,⟨(R u44 Z3069 44),Z7094,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 Z759 80),Z4178,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1560 27),Z5131,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),(R (R (R Z6456 u24 24) u88 88) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3240,(R Z7490 u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3449,(R (R Z7678 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1018,Z4436,Z1018,Z1018⟩,⟨(R u101 Z1902 101),Z5448,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2716 37),Z6745,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z298 u102 102),Z3745,Z7808,(R Z298 u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4604,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,(R Z5747 u120 120),Z2207,Z2207⟩,⟨(R u57 Z2916 57),(R Z6960 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z640,Z4062,Z640,Z640⟩,⟨Z1502,Z4980,Z1502,Z1502⟩,⟨Z2395,Z6016,Z2395,Z2395⟩,⟨(R u121 Z3137 121),Z7124,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4220,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1598 91),(R Z5156 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2567,(R (R Z6477 u24 24) u88 88),Z2567,Z2567⟩,⟨Z3269,(R Z7525 u98 98),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3524,Z7703,(R u10 (R u1 Z44 1) 10)⟩,⟨Z1055,Z4484,Z1055,Z1055⟩,⟨(R u101 Z1987 101),Z5493,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2776 u38 38),(R (R Z6827 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3792,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1378 91),Z4648,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),(R Z5772 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2944 121),Z6988,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z681,(R Z4106 u120 120),Z681,Z681⟩,⟨Z1518,Z5039,Z1518,Z1518⟩,⟨Z2430,(R (R Z6124 u24 24) u88 88),Z2430,Z2430⟩,⟨Z3180,Z7165,Z3180,Z3180⟩⟩,⟨⟨Z894,(R Z4276 u36 36),Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5191,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2604,(R Z6536 u98 98),Z2604,Z2604⟩,⟨Z3288,(R (R (R Z7576 u24 24) u85 85) u88 88),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R Z7755 u98 98),(R u65 Z126 65)⟩,⟨Z1114,Z4524,Z1114,Z1114⟩,⟨(R u72 Z2044 72),Z5601,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2824,Z6870,Z2824,Z2824⟩⟩,⟨⟨(R u10 Z466 10),Z3837,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u27 Z1395 27),Z4684,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),Z5799,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z7023,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4144,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1540,Z5091,Z1540,Z1540⟩,⟨(R Z2459 u16 16),(R (R (R Z6401 u24 24) u85 85) u88 88),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3201,(R Z7343 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z926,Z4326,Z926,Z926⟩,⟨Z1799,(R Z5373 u36 36),Z1799,Z1799⟩,⟨Z2649,Z6580,Z2649,Z2649⟩,⟨Z3317,(R (R Z7635 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R (R Z7659 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z4390,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1878 37),(R Z5408 u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2694 u120 120),(R (R Z6719 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3668,Z7787,(R u37 (R u1 Z213 1) 37)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z4574 u36 36) u120 120),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z5691,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨Z2865,Z6923,Z2865,Z2865⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3886,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1470,Z4732,Z1470,Z1470⟩,⟨(R Z2376 u102 102),(R Z5870 u120 120),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3096,(R (R Z7107 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z770,Z4186,Z770,Z770⟩,⟨(R u27 Z1570 27),Z5139,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,(R (R Z6461 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3251,(R (R Z7503 u24 24) u88 88),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z7682 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1030,Z4448,Z1030,Z1030⟩,⟨(R u37 Z1959 37),Z5462,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2738 101),Z6770,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z320,Z3752,Z7814,Z320⟩,⟨Z1329,Z4612,Z1329,Z1329⟩,⟨(R Z2217 u108 108),Z5751,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2931 121),(R (R (R Z6972 u24 24) u88 88) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z651,Z4074,Z651,Z651⟩,⟨Z1506,(R Z5012 u36 36),Z1506,Z1506⟩,⟨Z2407,(R (R Z6055 u24 24) u88 88),Z2407,Z2407⟩,⟨(R u121 Z3144 121),(R Z7133 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4228,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1629 u16 16),(R Z5174 u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2578,(R (R Z6484 u24 24) u88 88),Z2578,Z2578⟩,⟨Z3273,Z7533,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R Z7736 u98 98),(R u65 Z67 65)⟩,⟨Z1066,Z4492,Z1066,Z1066⟩,⟨(R u101 Z1997 101),Z5507,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2786,(R Z6839 u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z392 72),Z3816,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1382 91),(R Z4658 u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5776 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2948 57),(R Z6998 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z691,Z4116,Z691,Z691⟩,⟨Z1528,Z5070,Z1528,Z1528⟩,⟨Z2434,(R (R Z6246 u24 24) u88 88),Z2434,Z2434⟩,⟨Z3186,(R Z7310 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z906,Z4286,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5276 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2623,(R Z6550 u98 98),Z2623,Z2623⟩,⟨Z3296,(R (R Z7591 u85 85) u98 98),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z7760 u98 98),Z139⟩,⟨Z1140,Z4532,Z1140,Z1140⟩,⟨(R u57 Z2076 57),(R Z5610 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2831,Z6880,Z2831,Z2831⟩⟩,⟨⟨(R u10 Z478 10),Z3859,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1401 27),Z4692,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z5815,Z2332,Z2332⟩,⟨(R u121 Z2981 121),Z7027,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z738,(R Z4152 u36 36),Z738,Z738⟩,⟨Z1545,Z5106,Z1545,Z1545⟩,⟨Z2469,(R (R Z6410 u85 85) u98 98),Z2469,Z2469⟩,⟨Z3205,(R Z7357 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z930,Z4334,Z930,Z930⟩,⟨Z1811,(R (R Z5378 u36 36) u120 120),Z1811,Z1811⟩,⟨Z2656,Z6606,Z2656,Z2656⟩,⟨Z3325,(R (R Z7641 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R (R Z7664 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z989,(R Z4408 u120 120),Z989,Z989⟩,⟨(R (R u37 Z1888 37) u38 38),Z5431,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2699 u120 120),Z6726,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z247,Z3691,Z7792,Z247⟩,⟨(R Z1199 u88 88),(R Z4582 u36 36),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5713 u36 36) u120 120),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2873,Z6928,Z2873,Z2873⟩⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,⟨Z1489,(R Z4942 u36 36),Z1489,Z1489⟩,⟨(R Z2381 u102 102),Z5954,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3102 u108 108),(R (R Z7112 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z810 80),Z4202,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1584 91),Z5146,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,(R (R Z6469 u24 24) u88 88),Z2554,Z2554⟩,⟨Z3260,(R (R Z7508 u24 24) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,(R (R Z7687 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z4462,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1969 37),(R Z5468 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2754,(R (R Z6818 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z324 u8 8),Z3776,Z7839,(R Z324 u8 8)⟩,⟨Z1355,Z4624,Z1355,Z1355⟩,⟨Z2222,(R Z5758 u36 36),Z2222,Z2222⟩,⟨(R u121 Z2935 121),(R (R Z6977 u24 24) u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z669,Z4086,Z669,Z669⟩,⟨Z1510,(R Z5020 u36 36),Z1510,Z1510⟩,⟨Z2415,(R Z6064 u98 98),Z2415,Z2415⟩,⟨Z3158,Z7144,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z842 1),Z4244,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u80 Z1635 80),(R Z5179 u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2588 u98 98),(R (R Z6490 u24 24) u88 88),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3277,(R (R (R Z7567 u24 24) u85 85) u88 88),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7740 u98 98),(R u1 Z92 1)⟩,⟨Z1100,Z4504,Z1100,Z1100⟩,⟨Z2009,(R Z5568 u120 120),Z2009,Z2009⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6845 u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,⟨(R u91 Z1387 91),Z4666,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2291 37),(R Z5782 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2952 57),Z7004,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4128,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1532,(R Z5078 u36 36),Z1532,Z1532⟩,⟨Z2438,(R Z6256 u98 98),Z2438,Z2438⟩,⟨Z3193,(R (R Z7334 u24 24) u88 88),Z3193,Z3193⟩⟩,⟨⟨Z914,(R Z4300 u120 120),Z914,Z914⟩,⟨(R Z1737 u38 38),Z5322,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2632,(R Z6555 u98 98),Z2632,Z2632⟩,⟨Z3303,(R Z7601 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3639,(R Z7764 u98 98),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4542,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5634 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2850,(R (R Z6889 u24 24) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),Z3864,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),Z4708,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,(R Z5834 u120 120),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7032,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4160,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1549,(R Z5117 u36 36),Z1549,Z1549⟩,⟨(R u80 Z2476 80),(R Z6429 u85 85),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3209,Z7372,Z3209,Z3209⟩⟩,⟨⟨Z934,Z4346,Z934,Z934⟩,⟨Z1815,Z5382,Z1815,Z1815⟩,⟨Z2665,Z6626,Z2665,Z2665⟩,⟨Z3341,(R (R (R Z7646 u24 24) u88 88) u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R (R Z7674 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1009,Z4422,Z1009,Z1009⟩,⟨(R u101 Z1897 101),Z5441,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 Z2708 37),Z6730,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3726,Z7804,(R (R Z271 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4594,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5734 u120 120),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R Z2883 u24 24),Z6951,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z628,Z4050,Z628,Z628⟩,⟨(R Z1498 u85 85),Z4959,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2388,(R (R Z5983 u24 24) u88 88),Z2388,Z2388⟩,⟨(R u57 Z3112 57),(R (R Z7116 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4212,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1591 91),(R Z5151 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,(R (R Z6473 u24 24) u88 88),Z2562,Z2562⟩,⟨Z3265,Z7513,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3515,(R Z7695 u98 98),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1041 u88 88),Z4472,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1973 37),Z5474,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2766,(R (R Z6823 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨Z352,Z3784,Z352,Z352⟩,⟨(R u27 Z1363 27),(R Z4634 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2229 44),(R Z5767 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2940 121),(R (R Z6981 u24 24) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4096,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1514,Z5026,Z1514,Z1514⟩,⟨Z2421,Z6086,Z2421,Z2421⟩,⟨Z3173,Z7159,Z3173,Z3173⟩⟩,⟨⟨(R Z878 u85 85),Z4264,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u80 Z1651 80),(R Z5187 u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2592 u98 98),(R Z6496 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3281,(R (R (R Z7572 u24 24) u85 85) u88 88),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R Z7745 u98 98),(R u65 Z115 65)⟩,⟨Z1104,(R Z4514 u36 36),Z1104,Z1104⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z5591,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2806,Z6855,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z3831,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),Z4676,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R Z5788 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z7011,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4136,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1536,(R Z5084 u120 120),Z1536,Z1536⟩,⟨(R u44 Z2446 44),Z6358,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3197,(R (R Z7339 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z921,Z4312,Z921,Z921⟩,⟨(R Z1788 u36 36),(R Z5348 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,(R Z6562 u98 98),Z2644,Z2644⟩,⟨(R Z3312 u120 120),(R Z7618 u85 85),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3645,Z7771,(R u72 Z185 72)⟩,⟨Z1160,Z4550,Z1160,Z1160⟩,⟨Z2112,(R Z5649 u120 120),Z2112,Z2112⟩,⟨(R Z2855 u120 120),Z6896,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3875,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R Z4716 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2354 u38 38),Z5850,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7059,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4168,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1553,Z5125,Z1553,Z1553⟩,⟨(R u57 Z2490 57),(R (R Z6450 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,Z7385,Z3233,Z3233⟩⟩,⟨⟨(R u27 Z941 27),(R Z4356 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1854,Z5390,Z1854,Z1854⟩,⟨Z2677,Z6660,Z2677,Z2677⟩,⟨Z3359,(R (R (R Z7650 u24 24) u88 88) u98 98),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R (R Z7656 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z4376,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5403,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2688,Z6700,Z2688,Z2688⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3663,Z7783,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1170 u24 24),(R Z4566 u36 36),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2129 44),(R Z5670 u36 36),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2861,(R (R Z6920 u24 24) u88 88),Z2861,Z2861⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨Z1446,Z4726,Z1446,Z1446⟩,⟨Z2368,(R Z5857 u120 120),Z2368,Z2368⟩,⟨Z3074,(R (R (R Z7095 u24 24) u85 85) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u80 Z760 80),Z4180,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u27 Z1564 27),Z5135,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),(R (R Z6457 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3245,(R (R Z7491 u85 85) u98 98),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R (R Z7679 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z1019,Z4440,Z1019,Z1019⟩,⟨(R u101 Z1903 101),(R Z5450 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2729 101),Z6747,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3746,Z7809,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4606 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2209,(R Z5748 u120 120),Z2209,Z2209⟩,⟨(R u57 Z2923 57),(R (R Z6961 u85 85) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z643,Z4064,Z643,Z643⟩,⟨Z1503,(R Z4981 u36 36),Z1503,Z1503⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨(R u121 Z3138 121),(R Z7128 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4222,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1606,Z5165,Z1606,Z1606⟩,⟨Z2568,(R (R Z6478 u24 24) u88 88),Z2568,Z2568⟩,⟨Z3270,(R Z7526 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7719,(R u1 Z45 1)⟩,⟨Z1057,Z4486,Z1057,Z1057⟩,⟨(R u101 Z1988 101),(R Z5495 u120 120),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2777 u38 38),(R (R Z6828 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z386 72),Z3799,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1379 91),Z4650,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),(R Z5773 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2945 121),(R Z6993 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4108 u120 120),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1519,Z5064,Z1519,Z1519⟩,⟨Z2431,Z6134,Z2431,Z2431⟩,⟨Z3181,Z7169,Z3181,Z3181⟩⟩,⟨⟨Z896,Z4278,Z896,Z896⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5192,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2615,(R Z6538 u98 98),Z2615,Z2615⟩,⟨Z3291,(R (R (R Z7577 u24 24) u85 85) u88 88),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,(R Z7756 u98 98),(R u65 Z127 65)⟩,⟨Z1115,Z4526,Z1115,Z1115⟩,⟨(R u72 Z2055 72),(R Z5604 u120 120),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2827,Z6873,Z2827,Z2827⟩⟩,⟨⟨(R u10 Z471 10),Z3839,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u27 Z1398 27),Z4686,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z5800,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z7024,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,⟨Z1541,(R Z5092 u36 36),Z1541,Z1541⟩,⟨Z2463,(R (R (R Z6402 u24 24) u85 85) u88 88),Z2463,Z2463⟩,⟨Z3202,Z7347,Z3202,Z3202⟩⟩,⟨⟨Z927,Z4328,Z927,Z927⟩,⟨Z1800,(R Z5375 u36 36),Z1800,Z1800⟩,⟨Z2651,Z6584,Z2651,Z2651⟩,⟨Z3319,(R (R Z7637 u24 24) u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,(R (R Z7661 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z4394,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z5409,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2695 u120 120),(R Z6721 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3670,Z7788,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z4576 u36 36) u120 120),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2134,(R Z5703 u120 120),Z2134,Z2134⟩,⟨Z2867,Z6924,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z596 80),Z3891,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1476,Z4904,Z1476,Z1476⟩,⟨(R Z2377 u102 102),(R Z5871 u120 120),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3099 u108 108),(R (R (R Z7108 u24 24) u88 88) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z776,Z4188,Z776,Z776⟩,⟨(R u27 Z1571 27),Z5141,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2547,(R (R Z6462 u24 24) u88 88),Z2547,Z2547⟩,⟨Z3257,(R (R Z7504 u24 24) u88 88),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R (R Z7683 u24 24) u88 88),(R u65 Z33 65)⟩,⟨Z1031,Z4452,Z1031,Z1031⟩,⟨(R u37 Z1960 37),(R Z5464 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2740 101),(R (R Z6794 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3756,Z7833,(R Z321 u8 8)⟩,⟨Z1344,Z4614,Z1344,Z1344⟩,⟨(R Z2219 u108 108),Z5752,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z6973 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z665,Z4076,Z665,Z665⟩,⟨Z1507,(R Z5013 u36 36),Z1507,Z1507⟩,⟨Z2409,(R (R Z6056 u24 24) u88 88),Z2409,Z2409⟩,⟨(R u121 Z3149 121),(R Z7134 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4230,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5175,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨Z2580,(R (R Z6485 u24 24) u88 88),Z2580,Z2580⟩,⟨Z3274,Z7534,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3566,(R Z7737 u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1067,Z4496,Z1067,Z1067⟩,⟨(R u101 Z1998 101),(R Z5528 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2788,(R Z6840 u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3818,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1383 91),(R Z4660 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R Z5778 u36 36),Z2276,Z2276⟩,⟨(R u57 Z2949 57),(R Z7000 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4120,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1529,Z5072,Z1529,Z1529⟩,⟨Z2435,(R (R Z6247 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3187,(R (R (R Z7320 u24 24) u85 85) u88 88),Z3187,Z3187⟩⟩,⟨⟨Z908,Z4288,Z908,Z908⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5294 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2626,(R Z6552 u98 98),Z2626,Z2626⟩,⟨Z3297,(R (R Z7593 u85 85) u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7761 u98 98),Z141⟩,⟨Z1141,Z4536,Z1141,Z1141⟩,⟨(R u57 Z2083 57),(R (R Z5613 u36 36) u120 120),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2843,Z6885,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z481 10),Z3860,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1402 27),(R Z4696 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R Z5819 u120 120),Z2341,Z2341⟩,⟨(R u121 Z2982 121),Z7028,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z739,Z4154,Z739,Z739⟩,⟨Z1546,Z5108,Z1546,Z1546⟩,⟨(R u80 Z2470 80),(R (R Z6412 u85 85) u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3206,(R Z7358 u98 98),Z3206,Z3206⟩⟩,⟨⟨Z931,Z4336,Z931,Z931⟩,⟨Z1812,(R Z5379 u36 36),Z1812,Z1812⟩,⟨Z2658,Z6614,Z2658,Z2658⟩,⟨Z3326,(R (R Z7642 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R (R Z7665 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z992,Z4412,Z992,Z992⟩,⟨(R u101 Z1894 101),Z5432,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2700,Z6727,Z2700,Z2700⟩⟩,⟨⟨(R Z268 u8 8),Z3692,Z7793,(R Z268 u8 8)⟩,⟨Z1254,(R Z4584 u36 36),Z1254,Z1254⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5714 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2876,Z6931,Z2876,Z2876⟩⟩,⟨⟨Z619,Z3927,Z619,Z619⟩,⟨(R Z1494 u85 85),Z4945,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,(R Z5977 u85 85),Z2382,Z2382⟩,⟨(R Z3103 u108 108),(R (R Z7113 u24 24) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4204,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1585 91),(R Z5148 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2557,(R (R Z6470 u24 24) u88 88),Z2557,Z2557⟩,⟨Z3262,(R (R Z7509 u24 24) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3509,(R Z7688 u98 98),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1038 u88 88),Z4464,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1970 37),(R (R Z5469 u36 36) u120 120),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2757,(R (R (R Z6819 u24 24) u88 88) u98 98),Z2757,Z2757⟩⟩,⟨⟨Z326,Z3778,Z7845,Z326⟩,⟨(R Z1356 u74 74),Z4626,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2224 44),(R Z5760 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2937 121),(R (R Z6978 u24 24) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z670,Z4088,Z670,Z670⟩,⟨Z1511,Z5021,Z1511,Z1511⟩,⟨Z2416,Z6068,Z2416,Z2416⟩,⟨Z3160,Z7148,Z3160,Z3160⟩⟩,⟨⟨(R u65 Z859 65),Z4246,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1642 80),Z5180,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2589,(R (R Z6491 u24 24) u88 88),Z2589,Z2589⟩,⟨Z3278,(R (R (R (R Z7568 u24 24) u85 85) u88 88) u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,(R Z7742 u98 98),(R u1 Z99 1)⟩,⟨Z1101,Z4506,Z1101,Z1101⟩,⟨Z2011,(R Z5577 u120 120),Z2011,Z2011⟩,⟨(R (R Z2803 u102 102) u120 120),Z6850,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3827,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1388 91),Z4668,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R Z5783 u36 36) u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),Z7005,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,⟨Z1533,Z5081,Z1533,Z1533⟩,⟨(R u44 Z2440 44),Z6262,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3194,(R (R Z7335 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z916,Z4302,Z916,Z916⟩,⟨Z1765,(R Z5323 u120 120),Z1765,Z1765⟩,⟨Z2639,(R Z6556 u98 98),Z2639,Z2639⟩,⟨Z3306,(R Z7606 u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3641,(R Z7765 u98 98),(R u72 Z173 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4544,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5636,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2852,Z6890,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z522 27),Z3866,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R Z4710 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),(R Z5847 u120 120),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7033,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4162,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1550,Z5120,Z1550,Z1550⟩,⟨(R u80 Z2477 80),(R Z6433 u85 85),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3210,Z7373,Z3210,Z3210⟩⟩,⟨⟨Z935,Z4348,Z935,Z935⟩,⟨Z1817,Z5383,Z1817,Z1817⟩,⟨(R Z2673 u36 36),Z6657,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3351,(R (R (R Z7647 u24 24) u88 88) u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R (R Z7675 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R Z1011 u24 24),Z4424,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1898 101),Z5443,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2710 37),Z6734,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z272 u38 38),Z3729,Z7805,(R Z272 u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4596,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5735,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2884 u24 24),Z6953,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z634,Z4052,Z634,Z634⟩,⟨(R Z1499 u85 85),Z4963,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2389,(R (R Z5984 u24 24) u88 88),Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R (R Z7117 u24 24) u88 88),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z816 80),(R Z4214 u36 36),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1592 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2563,(R (R Z6474 u24 24) u88 88),Z2563,Z2563⟩,⟨Z3266,Z7516,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z7696 u98 98),(R u1 Z41 1)⟩,⟨Z1043,(R Z4476 u36 36),Z1043,Z1043⟩,⟨(R u37 Z1974 37),Z5478,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2768,(R (R Z6824 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z380 72),Z3786,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1368 27),(R Z4636 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2230 44),(R Z5768 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2941 121),(R Z6982 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4098,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1515,Z5029,Z1515,Z1515⟩,⟨Z2424,Z6088,Z2424,Z2424⟩,⟨Z3174,Z7160,Z3174,Z3174⟩⟩,⟨⟨Z883,Z4268,Z883,Z883⟩,⟨(R Z1654 u88 88),(R Z5188 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2593 u98 98),Z6510,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3282,(R (R (R Z7573 u24 24) u85 85) u88 88),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R Z7746 u98 98),(R u65 Z116 65)⟩,⟨Z1105,(R Z4516 u36 36),Z1105,Z1105⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5594 u120 120),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2811,Z6857,Z2811,Z2811⟩⟩,⟨⟨(R Z455 u74 74),Z3832,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1392 91),(R Z4678 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),Z5789,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z7012,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4138,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1537,Z5085,Z1537,Z1537⟩,⟨(R u44 Z2447 44),(R Z6362 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3198,(R (R Z7340 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z922,Z4320,Z922,Z922⟩,⟨Z1791,(R Z5353 u36 36),Z1791,Z1791⟩,⟨Z2646,(R Z6564 u98 98),Z2646,Z2646⟩,⟨(R Z3314 u120 120),(R Z7629 u85 85),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3647,Z7772,(R u72 Z186 72)⟩,⟨Z1162,Z4552,Z1162,Z1162⟩,⟨Z2117,Z5656,Z2117,Z2117⟩,⟨(R Z2856 u120 120),Z6897,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z4718 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),Z5851,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7082 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4172,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1554 27),Z5127,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2497 57),(R (R (R Z6453 u24 24) u88 88) u98 98),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3234,Z7387,Z3234,Z3234⟩⟩,⟨⟨(R u27 Z945 27),Z4360,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1863,Z5394,Z1863,Z1863⟩,⟨Z2681,Z6661,Z2681,Z2681⟩,⟨Z3372,(R (R (R Z7651 u24 24) u88 88) u98 98),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R (R Z7657 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u91 Z973 91),Z4380,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1869 u108 108),(R Z5404 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2689,Z6713,Z2689,Z2689⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3665,Z7784,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,(R Z4568 u36 36),Z1193,Z1193⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5671 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2862,Z6921,Z2862,Z2862⟩⟩,⟨⟨(R u10 Z567 10),Z3883,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1447,Z4728,Z1447,Z1447⟩,⟨Z2371,(R Z5863 u120 120),Z2371,Z2371⟩,⟨Z3089,(R Z7096 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z764,Z4182,Z764,Z764⟩,⟨(R u27 Z1565 27),Z5136,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),(R (R Z6458 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3246,(R Z7499 u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R (R Z7680 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1025,Z4444,Z1025,Z1025⟩,⟨(R (R u101 Z1904 101) u102 102),Z5452,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2732 101),(R (R Z6767 u24 24) u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z317,Z3749,Z7810,Z317⟩,⟨Z1307,(R Z4608 u120 120),Z1307,Z1307⟩,⟨Z2211,(R Z5749 u120 120),Z2211,Z2211⟩,⟨(R u57 Z2929 57),(R Z6967 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z644,Z4066,Z644,Z644⟩,⟨Z1504,(R Z5002 u36 36),Z1504,Z1504⟩,⟨Z2403,(R (R Z6053 u24 24) u88 88),Z2403,Z2403⟩,⟨(R u121 Z3142 121),(R Z7131 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4224,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5171,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2571,(R (R Z6479 u24 24) u88 88),Z2571,Z2571⟩,⟨Z3271,(R Z7528 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R Z7733 u98 98),(R u65 Z62 65)⟩,⟨Z1063,Z4488,Z1063,Z1063⟩,⟨(R u101 Z1995 101),(R Z5503 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2778 u38 38),(R Z6829 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3811,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1380 91),Z4652,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),(R Z5774 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2946,(R Z6995 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z689 10),Z4112,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1520,Z5065,Z1520,Z1520⟩,⟨Z2432,Z6136,Z2432,Z2432⟩,⟨Z3182,Z7170,Z3182,Z3182⟩⟩,⟨⟨Z898,Z4280,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5201,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2616,(R Z6546 u98 98),Z2616,Z2616⟩,⟨Z3293,(R (R Z7578 u85 85) u98 98),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R Z7758 u98 98),(R u65 Z129 65)⟩,⟨Z1138,Z4528,Z1138,Z1138⟩,⟨(R (R Z2058 u102 102) u120 120),Z5606,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨Z2829,Z6874,Z2829,Z2829⟩⟩,⟨⟨(R u10 Z472 10),Z3854,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1399 27),Z4688,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,(R Z5811 u120 120),Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z7025,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z735,Z4148,Z735,Z735⟩,⟨Z1543,Z5100,Z1543,Z1543⟩,⟨Z2464,(R (R (R Z6403 u24 24) u85 85) u88 88),Z2464,Z2464⟩,⟨Z3203,Z7349,Z3203,Z3203⟩⟩,⟨⟨Z928,(R Z4330 u36 36),Z928,Z928⟩,⟨Z1801,(R Z5376 u36 36),Z1801,Z1801⟩,⟨Z2652,Z6587,Z2652,Z2652⟩,⟨Z3321,(R (R Z7638 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,(R (R Z7662 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u91 Z982 91),Z4398,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),(R Z5412 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2696 u120 120),Z6723,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3689,Z7789,(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4578 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u10 Z2135 10),(R Z5708 u36 36),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z2870,Z6926,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z608 80),Z3899,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1477,Z4910,Z1477,Z1477⟩,⟨(R Z2379 u102 102),Z5872,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3100,(R (R Z7109 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4192,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1572 27),(R Z5144 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2548,(R (R Z6463 u24 24) u88 88),Z2548,Z2548⟩,⟨Z3258,(R (R Z7506 u24 24) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R (R Z7685 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1035,(R Z4456 u120 120),Z1035,Z1035⟩,⟨(R u37 Z1961 37),(R Z5466 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2748 u85 85),Z6797,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z322 u8 8),Z3762,Z7834,(R Z322 u8 8)⟩,⟨Z1351,Z4616,Z1351,Z1351⟩,⟨(R Z2220 u108 108),(R Z5754 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z6974 u24 24) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z666,Z4080,Z666,Z666⟩,⟨Z1508,(R Z5014 u36 36),Z1508,Z1508⟩,⟨Z2411,Z6060,Z2411,Z2411⟩,⟨(R u121 Z3150 121),Z7140,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z830,(R Z4240 u120 120),Z830,Z830⟩,⟨(R (R Z1631 u16 16) u24 24),Z5176,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2582,(R (R Z6486 u24 24) u88 88),Z2582,Z2582⟩,⟨Z3275,Z7538,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z88,Z3568,(R Z7738 u98 98),Z88⟩,⟨Z1068,(R Z4498 u120 120),Z1068,Z1068⟩,⟨(R u101 Z1999 101),(R Z5550 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2797,(R Z6842 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3823,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1384 91),Z4662,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R (R Z5779 u36 36) u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),Z7001,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4122,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1530,Z5075,Z1530,Z1530⟩,⟨(R u44 Z2436 44),(R (R Z6248 u24 24) u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3188,(R (R Z7332 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z910,Z4292,Z910,Z910⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5317 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2627,(R Z6553 u98 98),Z2627,Z2627⟩,⟨Z3300,(R (R Z7594 u85 85) u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3635,(R Z7762 u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4538 u120 120),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R Z5615 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,Z6887,Z2847,Z2847⟩⟩,⟨⟨(R u10 Z483 10),Z3861,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u27 Z1403 27),Z4700,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z5820,Z2342,Z2342⟩,⟨Z2998,Z7029,Z2998,Z2998⟩⟩,⟨⟨Z740,Z4156,Z740,Z740⟩,⟨Z1547,Z5115,Z1547,Z1547⟩,⟨(R u80 Z2471 80),(R Z6417 u85 85),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3207,Z7366,Z3207,Z3207⟩⟩,⟨⟨Z932,Z4342,Z932,Z932⟩,⟨Z1813,(R Z5380 u36 36),Z1813,Z1813⟩,⟨Z2660,Z6616,Z2660,Z2660⟩,⟨Z3327,(R (R (R Z7643 u24 24) u88 88) u98 98),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z7666 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z1003,Z4416,Z1003,Z1003⟩,⟨(R u101 Z1895 101),(R Z5433 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2703 37),Z6728,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3694,Z7794,(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4588 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5716 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2880,(R (R Z6947 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z621,Z3931,Z621,Z621⟩,⟨(R Z1495 u85 85),(R Z4956 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2383,(R (R Z5981 u24 24) u88 88),Z2383,Z2383⟩,⟨Z3105,(R (R Z7114 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4206,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u91 Z1586 91),(R Z5149 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,(R (R Z6471 u24 24) u88 88),Z2558,Z2558⟩,⟨Z3263,(R (R Z7510 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,(R Z7691 u98 98),(R u1 Z38 1)⟩,⟨Z1039,Z4468,Z1039,Z1039⟩,⟨(R u37 Z1971 37),(R Z5472 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2758,(R (R Z6820 u24 24) u88 88),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z332 72),Z3780,Z7846,(R u72 Z332 72)⟩,⟨(R Z1357 u74 74),Z4628,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2226 44),(R Z5761 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2938 121),(R (R Z6979 u24 24) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,⟨Z1512,Z5022,Z1512,Z1512⟩,⟨Z2418,Z6070,Z2418,Z2418⟩,⟨Z3167,Z7149,Z3167,Z3167⟩⟩,⟨⟨(R u65 Z866 65),Z4252,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1644 80),(R Z5183 u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2590 u98 98),(R (R Z6492 u24 24) u88 88),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3279,(R (R (R Z7569 u24 24) u85 85) u88 88),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z7743 u98 98),(R u1 Z100 1)⟩,⟨Z1102,Z4508,Z1102,Z1102⟩,⟨(R (R Z2032 u36 36) u38 38),Z5587,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2804 u102 102),Z6851,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),Z3829,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),Z4670,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R (R Z5785 u36 36) u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2954 57),Z7008,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z706,Z4132,Z706,Z706⟩,⟨Z1534,Z5082,Z1534,Z1534⟩,⟨(R u44 Z2441 44),(R (R Z6353 u24 24) u88 88),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3195,(R (R Z7337 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z918,Z4304,Z918,Z918⟩,⟨(R Z1786 u36 36),(R Z5342 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2641,(R Z6558 u98 98),Z2641,Z2641⟩,⟨Z3309,(R Z7607 u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z177,Z3642,(R Z7766 u98 98),Z177⟩,⟨(R Z1147 u88 88),Z4546,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2106 121),(R Z5647 u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2853 u120 120),(R Z6891 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3868,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R Z4712 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2351 u38 38),(R Z5848 u120 120),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7034,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4164,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1551,(R Z5123 u120 120),Z1551,Z1551⟩,⟨(R u80 Z2481 80),(R Z6445 u85 85),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩,⟨⟨Z936,Z4352,Z936,Z936⟩,⟨Z1850,(R Z5386 u120 120),Z1850,Z1850⟩,⟨Z2675,Z6658,Z2675,Z2675⟩,⟨Z3352,(R (R (R Z7648 u24 24) u88 88) u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R (R Z7676 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z1013,Z4428,Z1013,Z1013⟩,⟨(R u101 Z1899 101),(R Z5444 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2712 37),(R (R Z6736 u24 24) u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3742,Z7806,(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4598,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z5736,Z2170,Z2170⟩,⟨(R Z2885 u24 24),Z6958,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z637,Z4054,Z637,Z637⟩,⟨Z1500,Z4970,Z1500,Z1500⟩,⟨Z2392,Z5998,Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R Z7118 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4216 u36 36),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1596 91),(R Z5154 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2564,(R (R Z6475 u24 24) u88 88),Z2564,Z2564⟩,⟨Z3267,Z7520,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7699,(R u1 Z42 1)⟩,⟨Z1044,Z4478,Z1044,Z1044⟩,⟨(R u101 Z1985 101),(R Z5490 u120 120),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2771,(R (R Z6825 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3787,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1371 27),Z4640,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2233 44),(R (R Z5770 u36 36) u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2942 121),Z6983,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,⟨Z1516,Z5033,Z1516,Z1516⟩,⟨Z2427,(R (R Z6121 u24 24) u88 88),Z2427,Z2427⟩,⟨Z3178,Z7162,Z3178,Z3178⟩⟩,⟨⟨Z884,Z4272,Z884,Z884⟩,⟨Z1659,(R Z5189 u120 120),Z1659,Z1659⟩,⟨Z2594,Z6512,Z2594,Z2594⟩,⟨Z3283,(R (R (R Z7574 u24 24) u85 85) u88 88),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7747 u98 98),(R u65 Z117 65)⟩,⟨Z1112,Z4520,Z1112,Z1112⟩,⟨(R (R Z2036 u8 8) u36 36),Z5596,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2813,Z6859,Z2813,Z2813⟩⟩,⟨⟨(R u10 Z460 10),Z3833,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1393 91),(R Z4680 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),Z5793,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),Z7015,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4140,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1538,Z5089,Z1538,Z1538⟩,⟨Z2449,(R Z6364 u98 98),Z2449,Z2449⟩,⟨Z3199,(R (R Z7341 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z924,Z4322,Z924,Z924⟩,⟨Z1796,Z5366,Z1796,Z1796⟩,⟨Z2647,Z6570,Z2647,Z2647⟩,⟨(R Z3315 u120 120),(R (R (R Z7633 u24 24) u88 88) u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z187,Z3649,Z7774,Z187⟩,⟨Z1164,(R Z4556 u36 36),Z1164,Z1164⟩,⟨(R u44 Z2119 44),(R Z5659 u120 120),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2857 u120 120),Z6898,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3879,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R Z4720 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2358,Z5852,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7083 u24 24) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4174 u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1558 27),(R Z5128 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),(R (R (R Z6454 u24 24) u88 88) u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3236,Z7394,Z3236,Z3236⟩⟩,⟨⟨(R u27 Z954 27),Z4362,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5397,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2682,Z6662,Z2682,Z2682⟩,⟨Z3373,(R (R Z7652 u24 24) u88 88),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R (R Z7658 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),(R Z4384 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5405,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2693,(R Z6718 u85 85),Z2693,Z2693⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3666,Z7786,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1194,(R Z4572 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2131 44),(R Z5689 u120 120),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2864,(R Z6922 u98 98),Z2864,Z2864⟩⟩,⟨⟨(R u10 Z579 10),Z3884,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1455,Z4730,Z1455,Z1455⟩,⟨Z2374,(R Z5869 u120 120),Z2374,Z2374⟩,⟨Z3093,(R Z7099 u85 85),Z3093,Z3093⟩⟩,⟨⟨Z765,Z4184,Z765,Z765⟩,⟨(R u27 Z1566 27),(R Z5138 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,(R (R Z6460 u24 24) u88 88),Z2537,Z2537⟩,⟨Z3247,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,(R (R Z7681 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1029,Z4446,Z1029,Z1029⟩,⟨Z1958,(R Z5454 u36 36),Z1958,Z1958⟩,⟨(R u101 Z2734 101),(R Z6769 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z318,Z3750,Z7811,Z318⟩,⟨(R u10 Z1324 10),Z4610,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨(R u121 Z2930 121),(R (R Z6971 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z647,Z4072,Z647,Z647⟩,⟨Z1505,Z5003,Z1505,Z1505⟩,⟨Z2406,(R (R Z6054 u24 24) u88 88),Z2406,Z2406⟩,⟨(R u121 Z3143 121),(R Z7132 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4226,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1628 u24 24),Z5172,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2574,(R (R Z6482 u24 24) u88 88),Z2574,Z2574⟩,⟨Z3272,(R Z7530 u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R Z7735 u98 98),(R u65 Z64 65)⟩,⟨Z1065,Z4490,Z1065,Z1065⟩,⟨(R u101 Z1996 101),(R Z5505 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2784,Z6835,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3813,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1381 91),Z4656,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5775 u36 36) u120 120),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2947 57),(R Z6997 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z690 10),Z4114,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1527,Z5066,Z1527,Z1527⟩,⟨Z2433,(R (R Z6245 u24 24) u88 88),Z2433,Z2433⟩,⟨Z3184,(R (R Z7308 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨Z901,Z4284,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5248 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,(R Z6548 u98 98),Z2621,Z2621⟩,⟨Z3294,(R Z7586 u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7759 u98 98),(R u65 Z130 65)⟩,⟨Z1139,Z4530,Z1139,Z1139⟩,⟨(R u57 Z2067 57),(R Z5608 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,Z6877,Z2830,Z2830⟩⟩,⟨⟨(R u10 Z475 10),Z3858,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1400 27),Z4690,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z5814,Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z7026,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z737,(R Z4150 u36 36),Z737,Z737⟩,⟨Z1544,Z5103,Z1544,Z1544⟩,⟨(R u80 Z2465 80),(R (R (R Z6404 u24 24) u85 85) u88 88),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3204,(R Z7356 u98 98),Z3204,Z3204⟩⟩,⟨⟨Z929,(R Z4332 u36 36),Z929,Z929⟩,⟨Z1808,(R Z5377 u36 36),Z1808,Z1808⟩,⟨Z2654,Z6588,Z2654,Z2654⟩,⟨Z3322,(R (R Z7640 u24 24) u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R (R Z7663 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z985,Z4404,Z985,Z985⟩,⟨(R u37 Z1885 37),(R Z5427 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2698 u120 120),Z6725,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3690,Z7790,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4580 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u10 Z2137 10),(R Z5710 u36 36),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z2871,Z6927,Z2871,Z2871⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3903,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1483,(R Z4911 u36 36),Z1483,Z1483⟩,⟨(R Z2380 u102 102),(R (R Z5907 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3101 u108 108),(R (R Z7110 u24 24) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4198,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1580 91),Z5145,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,(R (R Z6464 u24 24) u88 88),Z2553,Z2553⟩,⟨Z3259,(R (R Z7507 u24 24) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R (R Z7686 u24 24) u88 88),Z35⟩,⟨(R Z1036 u88 88),Z4460,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1962 37),(R Z5467 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2753,(R (R (R Z6806 u24 24) u85 85) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R Z323 u8 8),Z3763,Z7836,(R Z323 u8 8)⟩,⟨(R Z1354 u74 74),Z4620,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2221 u108 108),(R (R Z5757 u36 36) u120 120),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2934 121),(R (R Z6976 u24 24) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,(R Z4084 u36 36),Z668,Z668⟩,⟨Z1509,(R Z5018 u36 36),Z1509,Z1509⟩,⟨Z2414,(R Z6062 u98 98),Z2414,Z2414⟩,⟨Z3155,Z7141,Z3155,Z3155⟩⟩,⟨⟨(R u1 Z836 1),Z4242,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1632 u16 16) u24 24),Z5177,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2585,(R (R Z6489 u24 24) u88 88),Z2585,Z2585⟩,⟨Z3276,Z7540,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R Z7739 u98 98),(R u1 Z89 1)⟩,⟨Z1095,(R Z4500 u120 120),Z1095,Z1095⟩,⟨(R u101 Z2000 101),Z5552,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6844 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3824,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1385 91),Z4664,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2285 37),(R Z5780 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2951 57),Z7003,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4126,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1531,Z5076,Z1531,Z1531⟩,⟨Z2437,(R Z6254 u98 98),Z2437,Z2437⟩,⟨Z3192,(R (R (R Z7333 u24 24) u88 88) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z913,Z4296,Z913,Z913⟩,⟨(R (R Z1735 u36 36) u38 38),Z5321,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2630,(R Z6554 u98 98),Z2630,Z2630⟩,⟨Z3302,(R (R Z7595 u85 85) u98 98),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3637,(R Z7763 u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4540 u120 120),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),(R Z5616 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2849,(R Z6888 u85 85),Z2849,Z2849⟩⟩,⟨⟨(R u10 Z484 10),Z3862,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1404 27),Z4704,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,Z5829,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7030,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4158,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1548,Z5116,Z1548,Z1548⟩,⟨Z2475,(R Z6425 u85 85),Z2475,Z2475⟩,⟨Z3208,Z7371,Z3208,Z3208⟩⟩,⟨⟨Z933,Z4344,Z933,Z933⟩,⟨Z1814,(R Z5381 u36 36),Z1814,Z1814⟩,⟨Z2662,Z6618,Z2662,Z2662⟩,⟨Z3339,(R (R (R Z7644 u24 24) u88 88) u98 98),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R (R Z7673 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1005,Z4420,Z1005,Z1005⟩,⟨(R u101 Z1896 101),Z5437,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2706 37),Z6729,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3696,Z7803,(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4592,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5722,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R Z2881 u24 24),(R Z6949 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z622,(R Z3958 u120 120),Z622,Z622⟩,⟨Z1496,Z4957,Z1496,Z1496⟩,⟨Z2386,(R (R Z5982 u24 24) u88 88),Z2386,Z2386⟩,⟨(R u57 Z3106 57),(R (R Z7115 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z813 80),Z4210,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1590 91),(R Z5150 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,(R (R Z6472 u24 24) u88 88),Z2560,Z2560⟩,⟨Z3264,(R Z7512 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R Z7693 u98 98),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z4470,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1972 37),Z5473,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2764,(R (R Z6821 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z334 72),Z3783,Z7849,(R u72 Z334 72)⟩,⟨(R Z1358 u74 74),Z4632,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2227 44),(R Z5765 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2939 121),(R (R Z6980 u24 24) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4094,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1513,(R Z5025 u120 120),Z1513,Z1513⟩,⟨Z2420,Z6080,Z2420,Z2420⟩,⟨Z3172,Z7158,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z872 65),Z4256,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u80 Z1648 80),Z5184,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2591 u98 98),(R Z6494 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3280,(R (R (R Z7570 u24 24) u85 85) u88 88),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R Z7744 u98 98),(R u1 Z101 1)⟩,⟨Z1103,Z4512,Z1103,Z1103⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5588 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6852,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),Z4672,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),(R Z5787 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2955 57),Z7010,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,⟨Z1535,Z5083,Z1535,Z1535⟩,⟨Z2443,(R (R Z6354 u24 24) u88 88),Z2443,Z2443⟩,⟨Z3196,(R (R Z7338 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z920,Z4308,Z920,Z920⟩,⟨(R Z1787 u36 36),Z5346,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2642,(R Z6560 u98 98),Z2642,Z2642⟩,⟨(R Z3311 u120 120),(R Z7608 u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3644,Z7770,(R u72 Z184 72)⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨(R u121 Z2109 121),(R Z5648 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2854 u120 120),Z6895,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3874,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),(R Z4714 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),(R Z5849 u120 120),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7056 u24 24) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4166,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1552,Z5124,Z1552,Z1552⟩,⟨(R Z2482 u108 108),(R (R Z6449 u24 24) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3219,Z7384,Z3219,Z3219⟩⟩,⟨⟨(R u27 Z938 27),(R Z4354 u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1851,Z5387,Z1851,Z1851⟩,⟨Z2676,Z6659,Z2676,Z2676⟩,⟨Z3353,(R (R (R Z7649 u24 24) u88 88) u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R (R Z7677 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R Z1014 u24 24),(R Z4432 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1901 101),Z5447,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2714 37),(R Z6738 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3743,Z7807,(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4600,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2175 44),Z5737,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2915 57),(R (R (R Z6959 u24 24) u85 85) u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z639,Z4060,Z639,Z639⟩,⟨Z1501,Z4972,Z1501,Z1501⟩,⟨Z2394,Z6014,Z2394,Z2394⟩,⟨(R u121 Z3136 121),Z7122,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4218,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u91 Z1597 91),(R Z5155 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2565,(R (R Z6476 u24 24) u88 88),Z2565,Z2565⟩,⟨Z3268,(R Z7522 u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3521,Z7701,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1051,Z4480,Z1051,Z1051⟩,⟨(R u101 Z1986 101),Z5491,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2774 u38 38),(R (R Z6826 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u72 Z383 72),Z3791,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1377 27),Z4644,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),(R Z5771 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2943 121),Z6986,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z680,Z4104,Z680,Z680⟩,⟨Z1517,(R Z5038 u120 120),Z1517,Z1517⟩,⟨Z2429,(R (R Z6122 u24 24) u88 88),Z2429,Z2429⟩,⟨Z3179,Z7164,Z3179,Z3179⟩⟩,⟨⟨Z887,(R Z4274 u36 36),Z887,Z887⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5190,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2600,(R Z6534 u98 98),Z2600,Z2600⟩,⟨Z3284,(R (R (R Z7575 u24 24) u85 85) u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R Z7754 u98 98),(R u65 Z118 65)⟩,⟨Z1113,Z4522,Z1113,Z1113⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5599,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2815,Z6869,Z2815,Z2815⟩⟩,⟨⟨(R u10 Z463 10),Z3835,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1394,Z4682,Z1394,Z1394⟩,⟨(R u101 Z2317 101),(R Z5798 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z7022,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,Z4142,Z717,Z717⟩,⟨Z1539,Z5090,Z1539,Z1539⟩,⟨(R u44 Z2452 44),Z6370,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3200,(R (R Z7342 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z925,Z4324,Z925,Z925⟩,⟨Z1797,Z5367,Z1797,Z1797⟩,⟨Z2648,Z6572,Z2648,Z2648⟩,⟨(R Z3316 u120 120),(R (R Z7634 u24 24) u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z191,Z3651,Z7775,Z191⟩,⟨Z1167,(R Z4560 u36 36),Z1167,Z1167⟩,⟨Z2122,Z5661,Z2122,Z2122⟩,⟨Z2858,Z6899,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z558 91),Z3880,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),Z4722,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2365,(R Z5853 u120 120),Z2365,Z2365⟩,⟨Z3052,Z7084,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z758 80),(R Z4176 u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1559 27),Z5129,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),(R (R (R Z6455 u24 24) u88 88) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3239,(R (R (R Z7489 u24 24) u85 85) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z964 91),Z4364,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5398,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2683,Z6677,Z2683,Z2683⟩,⟨Z3375,(R (R Z7654 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38112 ok38112)
