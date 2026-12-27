import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s28780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021519816441908) (lf 57349) (lf 57349)) (node (lf 4362477615) (lf 1062947928685772826) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675162) (lf 8117450182627737239578) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 11879440525) (lf 1008911879848329240) (lf 11879440525) (lf 11879440525)) (node (lf 12416524441) (lf 129754385449040) (lf 12416524441) (lf 12416524441)) (node (lf 134705812644037) (lf 107763951239216) (lf 134705812644037) (lf 134705812644037)) (lf 1157564759124410560)) (node (node (lf 1810589) (lf 900814494748737576) (lf 1810589) (lf 1810589)) (node (lf 581699) (lf 127552744914956) (lf 581699) (lf 581699)) (node (lf 1126030764565946594) (lf 8707863098672456384560) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227975)) (node (node (lf 11342766215) (lf 1008923977160769600) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 130851414065166) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 1071986461069115472) (lf 2007219) (lf 2007219)) (lf 1026927927625547800))) (node (node (node (lf 1597587) (lf 1144021520621748288) (lf 1597587) (lf 1597587)) (node (lf 1532083) (lf 16577495108) (lf 1532083) (lf 1532083)) (node (lf 9298167940976408625308) (lf 8560289133987883630618) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17249050861)) (node (node (lf 14295474323) (lf 6862963500321660567580) (lf 14295474323) (lf 14295474323)) (node (lf 16980074669) (lf 1112519964743286878) (lf 16980074669) (lf 16980074669)) (node (lf 108203214782563847118798886) (lf 140750642741316) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211535)) (node (node (lf 855771350710796430) (lf 9298113868637915480104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 8707745985290935238668) (lf 1630279) (lf 1630279)) (node (lf 1067481769849749676) (lf 1062957271447371844) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162463)) (node (node (lf 128104447402149) (lf 1008923978502946900) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430134419) (lf 891790796914212878) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8781713156148537688168) (lf 8389566565) (lf 8389566565)) (lf 878300893987373086))) (node (node (node (lf 13355901063) (lf 1144030866671910996) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 135801497845808) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194654) (lf 7305703376888051138596) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358756543)) (node (node (lf 14429659287) (lf 123158725361692) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671294636188) (lf 8559928838321111941132) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 66527500755045) (lf 129757136912476) (lf 66527500755045) (lf 66527500755045)) (lf 3408169)) (node (node (lf 15235063971) (lf 123158725492780) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325892) (lf 8191345237617185357836) (lf 127556839325892) (lf 127556839325892)) (node (lf 1144045712696787118) (lf 9445795923012080205892) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3391859)) (node (node (lf 26941055082509) (lf 9298276032309361573990) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151175) (lf 9445777878926756741134) (lf 5839151175) (lf 5839151175)) (lf 9298276040562678857908) (lf 1035935127954047016))) (node (node (node (lf 1155085) (lf 1135032463510175844) (lf 1155085) (lf 1155085)) (node (lf 4362543157) (lf 1153029268759904324) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 8707755005684329529380) (lf 1876069) (lf 1876069)) (lf 8658083905)) (node (node (lf 8043492070650799079562) (lf 9298275991627431346204) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 6493992581253686394892) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899561) (lf 891809488611885104) (lf 136904835899561) (lf 136904835899561)) (lf 3473723)) (node (node (lf 125905692565667) (lf 8486529189186280128556) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794187) (lf 8559982882616152113166) (lf 1794187) (lf 1794187)) (node (lf 8657936433) (lf 8707908146763358076998) (lf 8657936433) (lf 8657936433)) (lf 3539325)) (node (node (lf 11142328850567662002214) (lf 1044933529236733964) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1549304248285167640) (lf 10335420442) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 9445854497302812360888) (lf 878300895061114926)))) (node (node (node (node (lf 286727) (lf 1026927929907249210) (lf 286727) (lf 286727)) (node (lf 4362477609) (lf 1112485875990003748) (lf 4362477609) (lf 4362477609)) (node (lf 1567320846287716436) (lf 9445615755937240875034) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 14020102025499227619436)) (node (node (lf 1204243) (lf 1117015863091724312) (lf 1204243) (lf 1204243)) (node (lf 1414197357364863026) (lf 140754065293392) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 134706081079461) (lf 122057602613296) (lf 134706081079461) (lf 134706081079461)) (lf 3162371)) (node (node (lf 6375596059) (lf 7822203205952626606120) (lf 6375596059) (lf 6375596059)) (node (lf 1859779) (lf 7231916387398939181068) (lf 1859779) (lf 1859779)) (node (lf 8389501029) (lf 9445777897618454413360) (lf 8389501029) (lf 8389501029)) (lf 3178833)) (node (node (lf 11745419399) (lf 123159531028564) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 792711605111881742) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 8781650099156684619868) (lf 2056419) (lf 2056419)) (lf 1144021517937393688))) (node (node (node (lf 4630618117) (lf 125357748936804) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460663054386) (lf 2023504) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12913148743045081579550) (lf 8781713113267584204826) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 16980549853)) (node (node (lf 14295670937) (lf 8486276978811053899804) (lf 14295670937) (lf 14295670937)) (node (lf 12953428125) (lf 1153057310131617900) (lf 12953428125) (lf 12953428125)) (node (lf 131407277777063) (lf 127556637229126) (lf 131407277777063) (lf 131407277777063)) (lf 3424531)) (node (node (lf 999903581552427150) (lf 1135030262674980904) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98531217821735768159698950) (lf 8117459182130410602508) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8560280149878373056580) (lf 1957999) (lf 1957999)) (lf 3342687)) (node (node (lf 101716705222821) (lf 9298194957620464107604) (lf 101716705222821) (lf 101716705222821)) (node (lf 5704933445) (lf 8781541969884674048014) (lf 5704933445) (lf 5704933445)) (lf 7852564533) (lf 1135014319085289502))) (node (node (node (lf 13490135175) (lf 1117010368419266646) (lf 13490135175) (lf 13490135175)) (node (lf 2023609) (lf 1112519961656279088) (lf 2023609) (lf 2023609)) (node (lf 141302345490653) (lf 8560081973902582349860) (lf 141302345490653) (lf 141302345490653)) (lf 140203773386943)) (node (node (lf 14429642887) (lf 1135017067730141212) (lf 14429642887) (lf 14429642887)) (node (lf 4228341807) (lf 6051225687487578062860) (lf 4228341807) (lf 4228341807)) (node (lf 66527500754985) (lf 130856782774366) (lf 66527500754985) (lf 66527500754985)) (lf 3359023)) (node (node (lf 29140078338083) (lf 1008922876306948140) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695949) (lf 9445723834631716569100) (lf 1695949) (lf 1695949)) (node (lf 8657952877) (lf 1062958370958999622) (lf 8657952877) (lf 8657952877)) (lf 3408249)) (node (node (lf 11879686309) (lf 1112473779751305228) (lf 11879686309) (lf 11879686309)) (node (lf 122609976533143) (lf 90170288537626) (lf 122609976533143) (lf 122609976533143)) (lf 974935) (lf 878297596391964716))) (node (node (node (lf 9887652997285959254020) (lf 1144040762276560998) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362543145) (lf 990900781685899334) (lf 4362543145) (lf 4362543145)) (node (lf 59930162274341) (lf 999889283538616356) (lf 59930162274341) (lf 59930162274341)) (lf 8658034753)) (node (node (lf 1946378253) (lf 1008911880250982430) (lf 1946378253) (lf 1946378253)) (node (lf 1581121) (lf 8117306059743079727116) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 8707755012281399296048) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408193)) (node (node (lf 125906229502117) (lf 1008911881324724270) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480325) (lf 7231862345302922264590) (lf 15906480325) (lf 15906480325)) (node (lf 7047094321) (lf 9445795924111591833670) (lf 7047094321) (lf 7047094321)) (lf 3441023)) (node (node (lf 131403384938639) (lf 1153019920293822476) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376104027) (lf 129752707727386) (lf 6376104027) (lf 6376104027)) (lf 2056315) (lf 1035935128356700206)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870336271843392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953460911) (lf 990890335318802468) (lf 12953460911) (lf 12953460911)) (node (lf 139103322218709) (lf 999883785980477466) (lf 139103322218709) (lf 139103322218709)) (lf 17249050875)) (node (node (lf 1728659) (lf 900812294920142876) (lf 1728659) (lf 1728659)) (node (lf 16845856923) (lf 1062970470351863900) (lf 16845856923) (lf 16845856923)) (node (lf 9003074085041039229092) (lf 140749300564016) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3383707)) (node (node (lf 52228882915343) (lf 9297996775047603634216) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459221259480481796) (lf 8191147079233580695564) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788191944845590572) (lf 8191246189211708604484) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342673)) (node (node (lf 1384489) (lf 126458871218278) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 8781442890692871716878) (lf 14966972559) (lf 14966972559)) (node (lf 1859763) (lf 8781713149551467921500) (lf 1859763) (lf 1859763)) (lf 878307490923020316))) (node (node (node (lf 4764852231) (lf 138551888470140) (lf 4764852231) (lf 4764852231)) (node (lf 12416622757) (lf 16577790056) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862871) (lf 108862657576996) (lf 140202833862871) (lf 140202833862871)) (lf 70927023726687)) (node (node (lf 116560313385106) (lf 9150368772665060474908) (lf 116560313385106) (lf 116560313385106)) (node (lf 16980025517) (lf 6051171644292049518604) (lf 16980025517) (lf 16980025517)) (node (lf 131407143297191) (lf 14764703824) (lf 131407143297191) (lf 131407143297191)) (lf 3178785)) (node (node (lf 4362313753) (lf 9150620980841263448104) (lf 4362313753) (lf 4362313753)) (node (lf 7896134315035445444742) (lf 8781541968785162420236) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 8560289157077627813956) (lf 7449927727) (lf 7449927727)) (lf 3359079)) (node (node (lf 128105521160357) (lf 1117015867252473942) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832804051) (lf 1062927584633421838) (lf 14832804051) (lf 14832804051)) (lf 16712114389) (lf 878304193193394216))) (node (node (node (lf 13490266265) (lf 126458871177318) (lf 13490266265) (lf 13490266265)) (node (lf 1564839) (lf 135802840023108) (lf 1564839) (lf 1564839)) (node (lf 17181712606) (lf 882795692287361060) (lf 17181712606) (lf 17181712606)) (lf 9445881518900173848766)) (node (node (lf 1515673) (lf 1026943870812586012) (lf 1515673) (lf 1515673)) (node (lf 8523341871) (lf 7305604284502109274124) (lf 8523341871) (lf 8523341871)) (node (lf 8121032745) (lf 140753327095916) (lf 8121032745) (lf 8121032745)) (lf 3391797)) (node (node (lf 55528894341157) (lf 9298113870836938735660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679499) (lf 9445732841830971326476) (lf 1679499) (lf 1679499)) (node (lf 7449944145) (lf 8560280150977884684358) (lf 7449944145) (lf 7449944145)) (lf 3539321)) (node (node (lf 130304007577741) (lf 16577036300) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108007568553853078) (lf 738675006653104154) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023639) (lf 954870334929666092))) (node (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 94300641436780481642561560) (lf 1112518863621029958) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 128108474425541) (lf 1153011673150914596) (lf 128108474425541) (lf 128108474425541)) (lf 141304358969569)) (node (node (lf 10537361549) (lf 9150539910550412492830) (lf 10537361549) (lf 10537361549)) (node (lf 17248559295) (lf 8781388846397831544844) (lf 17248559295) (lf 17248559295)) (node (lf 1117020815994978472) (lf 1044931877553176624) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178821)) (node (node (lf 1026919682631049378) (lf 1008911881727377460) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15906480269) (lf 8781388847497343172622) (lf 15906480269) (lf 15906480269)) (node (lf 958563) (lf 1062970465587003472) (lf 958563) (lf 958563)) (lf 878296495538143256)) (node (node (lf 1071953480082833550) (lf 1112518859862933518) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832853203) (lf 7305703371390492999706) (lf 14832853203) (lf 14832853203)) (lf 17114833147) (lf 878307492533633076)))) (node (node (node (node (lf 1204363) (lf 1026927930309902400) (lf 1204363) (lf 1204363)) (node (lf 434227) (lf 1112518861339328548) (lf 434227) (lf 434227)) (node (lf 8265136760400524181660) (lf 1153006175592775706) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719085)) (node (node (lf 10537345171) (lf 9150341751067296202780) (lf 10537345171) (lf 10537345171)) (node (lf 12953542813) (lf 1044957171353976926) (lf 12953542813) (lf 12953542813)) (node (lf 9003074085041038983332) (lf 122058944790596) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260685)) (node (node (lf 122606218076303) (lf 1035937876733116456) (lf 122606218076303) (lf 122606218076303)) (node (lf 954875284611965122) (lf 7305793435686459179020) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 139104127590573) (lf 9445624786226239815748) (lf 139104127590573) (lf 139104127590573)) (lf 3195229)) (node (node (lf 10920940896786378440740) (lf 1035953272043389028) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430150867) (lf 8560172033800502018062) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 8781695136252470034526) (lf 8389599349) (lf 8389599349)) (lf 123158389817372))) (node (node (node (lf 1630343) (lf 1026937276360065108) (lf 1630343) (lf 1630343)) (node (lf 16443154597) (lf 15973376110) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862815) (lf 127554355527716) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985951)) (node (node (lf 5838675991) (lf 9150422815860589019164) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671697354924) (lf 7305550241306580729868) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 9076870068535266164902) (lf 15972810832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173)) (node (node (lf 158333969596440) (lf 1008901985585709100) (lf 158333969596440) (lf 158333969596440)) (node (lf 128106595147973) (lf 1044912086343876620) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773452463) (lf 8707908145663846449220) (lf 140203773452463) (lf 140203773452463)) (lf 3309933)) (node (node (lf 15637815465) (lf 1135043460572610680) (lf 15637815465) (lf 15637815465)) (node (lf 16443482325) (lf 8707863079980758712334) (lf 16443482325) (lf 16443482325)) (lf 16980549813) (lf 954870334661230632))) (node (node (node (lf 221195) (lf 138553499082876) (lf 221195) (lf 221195)) (node (lf 2023591) (lf 1112516664463523908) (lf 2023591) (lf 2023591)) (node (lf 15772459235) (lf 8781532974780047196196) (lf 15772459235) (lf 15772459235)) (lf 8658083965)) (node (node (lf 85232590957989897477251082) (lf 9150611967044938924060) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575583) (lf 8707556834106585333772) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915977) (lf 8191237171017337569328) (lf 136904835915977) (lf 136904835915977)) (lf 3424567)) (node (node (lf 95119098552483) (lf 9150548925446248644652) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695883) (lf 8781713105571002810380) (lf 1695883) (lf 1695883)) (node (lf 8657936489) (lf 8560289158177139441734) (lf 8657936489) (lf 8657936489)) (lf 3391869)) (node (node (lf 15906218125) (lf 1112497969007476748) (lf 15906218125) (lf 15906218125)) (node (lf 8120885273) (lf 8781388854094412939290) (lf 8120885273) (lf 8120885273)) (lf 113643749955258445950943288) (lf 1035935128222482476))) (node (node (node (lf 9961593105864873598986) (lf 7822194189957278826520) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16711622837) (lf 135804450734160) (lf 16711622837) (lf 16711622837)) (node (lf 125909316706469) (lf 9445723847825856102436) (lf 125909316706469) (lf 125909316706469)) (lf 141304224751809)) (node (node (lf 121506572230797) (lf 1135030262003892254) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559281) (lf 108861046964236) (lf 17248559281) (lf 17248559281)) (node (lf 15906726115) (lf 8560280138883256778800) (lf 15906726115) (lf 15906726115)) (lf 3293509)) (node (node (lf 6912548903) (lf 9298194943326812946490) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 9530114062) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 1071978764487606352) (lf 2023669) (lf 2023669)) (lf 109964250251288)) (node (node (lf 35737416622125) (lf 882803943590625306) (lf 35737416622125) (lf 35737416622125)) (node (lf 16846151899) (lf 8560081968405024210970) (lf 16846151899) (lf 16846151899)) (lf 17114816731) (lf 1026927929504596020))))) (node (node (node (node (node (lf 155653) (lf 878307492936286266) (lf 155653) (lf 155653)) (node (lf 35737416605737) (lf 1071955127940530202) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810525) (lf 8191237158922709663770) (lf 1810525) (lf 1810525)) (lf 70926889492573)) (node (node (lf 1450127) (lf 123158725328920) (lf 1450127) (lf 1450127)) (node (lf 16711622825) (lf 135805524607056) (lf 16711622825) (lf 16711622825)) (node (lf 134705812644005) (lf 108863462883376) (lf 134705812644005) (lf 134705812644005)) (lf 1157564759124213952)) (node (node (lf 14832345229) (lf 7822194198753371848744) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 129751768203276) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 8781650074967428808752) (lf 1941613) (lf 1941613)) (lf 3342663)) (node (node (lf 15503532199) (lf 1117015865776078912) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 140747018862606) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1153051255569743952) (lf 2056439) (lf 2056439)) (lf 1035935126880305176))) (node (node (node (lf 1597603) (lf 116561655914580) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 13289021510) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 8707863086577828479002) (lf 1826911) (lf 1826911)) (lf 17249050845)) (node (node (lf 14295670931) (lf 900814493943431196) (lf 14295670931) (lf 14295670931)) (node (lf 12953493677) (lf 1071984266676387944) (lf 12953493677) (lf 12953493677)) (node (lf 131407277777123) (lf 13288210502) (lf 131407277777123) (lf 131407277777123)) (lf 3244303)) (node (node (lf 999886538786652302) (lf 9371900844932887904296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736550504854511682) (lf 8781532961585907662860) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135037413930401964) (lf 1071964470836330564) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3211615)) (node (node (lf 11879653543) (lf 1026943874570682452) (lf 11879653543) (lf 11879653543)) (node (lf 14698569875) (lf 8117459183229922230286) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 9445795942803289505896) (lf 8389566549) (lf 8389566549)) (lf 878307491057238046))) (node (node (node (lf 13356032135) (lf 123159665205334) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 1112510066051481648) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161129118) (lf 792723699739787300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824415)) (node (node (lf 10671546515) (lf 1026930676673052700) (lf 10671546515) (lf 10671546515)) (node (lf 4362592315) (lf 8707502790911056789516) (lf 4362592315) (lf 4362592315)) (node (lf 57731273498665) (lf 130856648556636) (lf 57731273498665) (lf 57731273498665)) (lf 3424553)) (node (node (lf 15235080355) (lf 1026930677746794540) (lf 15235080355) (lf 15235080355)) (node (lf 745551) (lf 8560280119092047478796) (lf 745551) (lf 745551)) (node (lf 1144045712428351662) (lf 990900775847329862) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3424627)) (node (node (lf 59926672416805) (lf 9372081023002843512934) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376054855) (lf 8781713106670514438158) (lf 6376054855) (lf 6376054855)) (lf 991351) (lf 1116999921246863400))) (node (node (node (lf 1206980094170578948) (lf 1144039662764933220) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 3825639465) (lf 1153057307447263300) (lf 3825639465) (lf 3825639465)) (node (lf 59930430971973) (lf 8781541981979301953572) (lf 59930430971973) (lf 59930430971973)) (lf 8658067577)) (node (node (lf 8043618171440365453450) (lf 9372062967922403770396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819226783) (lf 7231862344203410636812) (lf 12819226783) (lf 12819226783)) (node (lf 128108474212521) (lf 8117459201921619902512) (lf 128108474212521) (lf 128108474212521)) (lf 3522875)) (node (node (lf 125906229436579) (lf 9150611975841031946284) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925259) (lf 8707556835206096961550) (lf 1925259) (lf 1925259)) (node (lf 7315529777) (lf 8781695123058330501190) (lf 7315529777) (lf 7315529777)) (lf 3359103)) (node (node (lf 131403519221927) (lf 1112516660705427468) (lf 131403519221927) (lf 131403519221927)) (node (lf 189124053745688) (lf 120956614574106) (lf 189124053745688) (lf 189124053745688)) (lf 1153058410315284664) (lf 878307492130979886)))) (node (node (node (node (lf 548871) (lf 1035935129162006586) (lf 548871) (lf 548871)) (node (lf 11879702701) (lf 882803944261713956) (lf 11879702701) (lf 11879702701)) (node (lf 1567303803656110108) (lf 8707755000186771390490) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 14020102025499227619420)) (node (node (lf 10109185075051814371347) (lf 1008893188418813980) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 11585104751532957909018) (lf 999920075568562268) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497435301) (lf 127555160834096) (lf 130307497435301) (lf 130307497435301)) (lf 3195139)) (node (node (lf 2080563215) (lf 1008901985317273640) (lf 2080563215) (lf 2080563215)) (node (lf 1613893) (lf 7305703363693911605260) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 8781713125362212110384) (lf 7315693613) (lf 7315693613)) (lf 3211601)) (node (node (lf 15503581351) (lf 1026937276695609428) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 8117360104038119899150) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 8707908158857985982556) (lf 2056403) (lf 2056403)) (lf 711654512359882780))) (node (node (node (lf 4630814725) (lf 126457260564582) (lf 4630814725) (lf 4630814725)) (node (lf 11363716797751741530148) (lf 14765416540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12913288357382577569822) (lf 9445795899922336022554) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 16980484317)) (node (node (lf 14295670941) (lf 9150359765465805717532) (lf 14295670941) (lf 14295670941)) (node (lf 16980123821) (lf 1153052358504087662) (lf 16980123821) (lf 16980123821)) (node (lf 128108608413863) (lf 129755660517446) (lf 128108608413863) (lf 128108608413863)) (lf 3162395)) (node (node (lf 2080612377) (lf 1144037461929738280) (lf 2080612377) (lf 2080612377)) (node (lf 127008023060679) (lf 8191246158425383026700) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735147) (lf 8707854102468317904964) (lf 8523735147) (lf 8523735147)) (lf 3391845)) (node (node (lf 11879653541) (lf 9298276022413756923988) (lf 11879653541) (lf 11879653541)) (node (lf 6241820741) (lf 9445624756539425865742) (lf 6241820741) (lf 6241820741)) (lf 7852433461) (lf 878296496611885096))) (node (node (node (lf 1384601) (lf 1135024766928781398) (lf 1384601) (lf 1384601)) (node (lf 1564851) (lf 891820490371940420) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 8707655926492527198244) (lf 140752589668572) (lf 140752589668572)) (lf 9445881521099734106334)) (node (node (lf 7895918115861830975622) (lf 9150539909450900865052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 84671790792716) (lf 4228341791) (lf 4228341791)) (node (lf 8121032805) (lf 129757942218856) (lf 8121032805) (lf 8121032805)) (lf 3440943)) (node (node (lf 29140078370853) (lf 8412670155297269645356) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679555) (lf 8560289126291302236172) (lf 1679555) (lf 1679555)) (node (lf 7449976913) (lf 1071965570347958342) (lf 7449976913) (lf 7449976913)) (lf 3424633)) (node (node (lf 130304007577765) (lf 806234502648332300) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 6493992588950267789338) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2040055) (lf 878300894926897196))) (node (node (node (lf 11611119757) (lf 1135043458626453624) (lf 11611119757) (lf 11611119757)) (node (lf 8120705081) (lf 999907980940656710) (lf 8120705081) (lf 8120705081)) (node (lf 107598678076773038304280644) (lf 1044925280483409956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304359002361)) (node (node (lf 6241361947) (lf 123158725378078) (lf 6241361947) (lf 6241361947)) (node (lf 8657575985) (lf 8191093036038052151308) (lf 8657575985) (lf 8657575985)) (node (lf 1049465172316979368) (lf 8781541988576371720240) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440961)) (node (node (lf 810742502202319010) (lf 9150539919346505515054) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13758931085) (lf 7305649321597894688782) (lf 13758931085) (lf 13758931085)) (node (lf 8657707057) (lf 9445804931310846591046) (lf 8657707057) (lf 8657707057)) (lf 3473791)) (node (node (lf 131404458745999) (lf 1153057303689166860) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869851) (lf 130852219371546) (lf 6241869851) (lf 6241869851)) (lf 8523849851) (lf 1116999921649516590)))) (node (node (node (node (lf 1204359) (lf 963877535526600768) (lf 1204359) (lf 1204359)) (node (lf 12953460909) (lf 1112510065246175268) (lf 12953460909) (lf 12953460909)) (node (lf 123709890928797) (lf 1044919782925271066) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180253)) (node (node (lf 10403111059) (lf 1008898685977034780) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998078618) (lf 1112518865097424988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8707908163813707907236) (lf 108864805060676) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178765)) (node (node (lf 87421577519247) (lf 1008911880922071080) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910645915652) (lf 8560081960708442816524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639781) (lf 8560181070686570725444) (lf 139104127639781) (lf 139104127639781)) (lf 3211609)) (node (node (lf 57727649128485) (lf 136354475868280) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714383) (lf 7305793436785970806798) (lf 16040714383) (lf 16040714383)) (node (lf 1728691) (lf 9445795936206219739228) (lf 1728691) (lf 1728691)) (lf 109961632899100))) (node (node (node (lf 1171591) (lf 139651400097918) (lf 1171591) (lf 1171591)) (node (lf 1482917) (lf 15839158380) (lf 1482917) (lf 1482917)) (node (lf 123710025162911) (lf 11006509092) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634747966)) (node (node (lf 116560313417874) (lf 9297942725255005323292) (lf 116560313417874) (lf 116560313417874)) (node (lf 16980025501) (lf 78074720927756) (lf 16980025501) (lf 16980025501)) (node (lf 9076870068535266394310) (lf 14898937936) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553)) (node (node (lf 158331687895064) (lf 9298194933431208296488) (lf 158331687895064) (lf 158331687895064)) (node (lf 8486430125394151096454) (lf 9445624755439914237964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 8707863109667572662340) (lf 8523735087) (lf 8523735087)) (lf 3408231)) (node (node (lf 15637749925) (lf 9150621006130030886998) (lf 15637749925) (lf 15637749925)) (node (lf 14295916741) (lf 8560280120191559106574) (lf 14295916741) (lf 14295916741)) (lf 16712114357) (lf 878307491728326696))) (node (node (node (lf 109962438312070) (lf 136354475368568) (lf 109962438312070) (lf 109962438312070)) (node (lf 1564823) (lf 990899682174271556) (lf 1564823) (lf 1564823)) (node (lf 17181712604) (lf 8117450188125295378468) (lf 17181712604) (lf 17181712604)) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 1117015863360159772) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 693631313797922828) (lf 8523341855) (lf 8523341855)) (node (lf 136904835916005) (lf 7305793455477668479024) (lf 136904835916005) (lf 136904835916005)) (lf 3473717)) (node (node (lf 88255274378863047984037892) (lf 9371900847131911159852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695939) (lf 8707908114877520871436) (lf 1695939) (lf 1695939)) (node (lf 8657952849) (lf 8707854103567829532742) (lf 8657952849) (lf 8657952849)) (lf 3187075)) (node (node (lf 11611185293) (lf 1112485874379390988) (lf 11611185293) (lf 11611185293)) (node (lf 9076798001593970114710) (lf 8117306067439661121562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929) (lf 123156846174252))) (node (node (node (lf 9961448981879698046982) (lf 7822176175558769311768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953526453) (lf 1112519963132674118) (lf 12953526453) (lf 12953526453)) (node (lf 128108474425509) (lf 8191345250811324891172) (lf 128108474425509) (lf 128108474425509)) (lf 141304358969537)) (node (node (lf 1286299) (lf 9298113863140357341214) (lf 1286299) (lf 1286299)) (node (lf 141300197744817) (lf 9445471633052583362572) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 1062946276331094064) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 1026919682631073957) (lf 1135017069743407162) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1695823) (lf 96766553096206) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 1071977664975962192) (lf 1007715) (lf 1007715)) (lf 878300893584719896)) (node (node (lf 1071961176731410574) (lf 806234503587856410) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846135515) (lf 792718202181648410) (lf 16846135515) (lf 16846135515)) (lf 16980599019) (lf 109964250480692)))) (node (node (node (node (lf 1335435) (lf 1035935129564659776) (lf 1335435) (lf 1335435)) (node (lf 483379) (lf 12013928496) (lf 483379) (lf 483379)) (node (lf 9298167940976811344028) (lf 8560280126788628873242) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719069)) (node (node (lf 12147957907) (lf 9297915703657241051164) (lf 12147957907) (lf 12147957907)) (node (lf 12550840493) (lf 1112516666208354398) (lf 12550840493) (lf 12550840493)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 122608365592731) (lf 1117002670025932840) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026932878649893058) (lf 882782498147827724) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307497500845) (lf 990899676335702084) (lf 130307497500845) (lf 130307497500845)) (lf 3244381)) (node (node (lf 10920940896786848227366) (lf 1117018065336205412) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14698586323) (lf 8707745986390446866446) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 9445777922907221852254) (lf 8121131109) (lf 8121131109)) (lf 1116999920441557020))) (node (node (node (lf 10134610055) (lf 1035944475614822484) (lf 10134610055) (lf 10134610055)) (node (lf 417831) (lf 17181335680) (lf 417831) (lf 417831)) (node (lf 140202699579551) (lf 129753378816036) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985919)) (node (node (lf 10268893331) (lf 9297996768450533867548) (lf 10268893331) (lf 10268893331)) (node (lf 1135012671697354908) (lf 639588118269378572) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9076870067985174806694) (lf 17180917840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941)) (node (node (lf 1335331) (lf 7822257251347178405932) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1062926485121794060) (lf 13490512069) (lf 13490512069)) (node (lf 1144045712696983758) (lf 8781695121958818873412) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3285391)) (node (node (lf 15637881001) (lf 1144050659827368056) (lf 15637881001) (lf 15637881001)) (node (lf 16443416773) (lf 8781650056275731136526) (lf 16443416773) (lf 16443416773)) (lf 16443547861) (lf 963877533915988008))) (node (node (node (lf 1155211) (lf 139653010710654) (lf 1155211) (lf 1155211)) (node (lf 2023575) (lf 1112518863486812228) (lf 2023575) (lf 2023575)) (node (lf 15369789603) (lf 9445615761434799013924) (lf 15369789603) (lf 15369789603)) (lf 70927023841345)) (node (node (lf 85232590957989897410068490) (lf 9150620974244193681436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341567) (lf 8781343810401557757964) (lf 17114341567) (lf 17114341567)) (node (lf 136904835915945) (lf 8560172052492199690288) (lf 136904835915945) (lf 136904835915945)) (lf 3326265)) (node (node (lf 99517145063587) (lf 1117015864433901612) (lf 99517145063587) (lf 99517145063587)) (node (lf 1794243) (lf 9445795892225754628108) (lf 1794243) (lf 1794243)) (node (lf 7315726417) (lf 8707863110767084290118) (lf 7315726417) (lf 7315726417)) (lf 3416479)) (node (node (lf 1062946280693858444) (lf 135799081926668) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120868889) (lf 9445471640749164757018) (lf 8120868889) (lf 8120868889)) (lf 141303956283625) (lf 1116999921515298860))) (node (node (node (lf 11745353871) (lf 7895981166252251250712) (lf 11745353871) (lf 11745353871)) (node (lf 12953526441) (lf 122057803939920) (lf 12953526441) (lf 12953526441)) (node (lf 134706081112293) (lf 8707863092075386617892) (lf 134706081112293) (lf 134706081112293)) (lf 141304224555201)) (node (node (lf 14832345243) (lf 1144037461258649630) (lf 14832345243) (lf 14832345243)) (node (lf 141300197695665) (lf 9395896332) (lf 141300197695665) (lf 141300197695665)) (node (lf 16846266603) (lf 8707854091473201627184) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 6912598055) (lf 9298276008120105762874) (lf 6912598055) (lf 6912598055)) (node (lf 5436465167) (lf 120955809267726) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 1153043558988234832) (lf 2056437) (lf 2056437)) (lf 954870333587488792)) (node (node (lf 3288719405) (lf 98416626106394) (lf 3288719405) (lf 3288719405)) (node (lf 14967070875) (lf 8707655920994969059354) (lf 14967070875) (lf 14967070875)) (lf 17114816699) (lf 1035935128759353396))))) (node (node (node (node (node (lf 548869) (lf 109964250529850) (lf 548869) (lf 548869)) (node (lf 3288703017) (lf 12013830180) (lf 3288703017) (lf 3288703017)) (node (lf 68725718605853) (lf 8560172040397571784730) (lf 68725718605853) (lf 68725718605853)) (lf 68727329366109)) (node (node (lf 1450125) (lf 1008922874964770840) (lf 1450125) (lf 1450125)) (node (lf 16711622809) (lf 135805658841168) (lf 16711622809) (lf 16711622809)) (node (lf 128108474179749) (lf 11811815472) (lf 128108474179749) (lf 128108474179749)) (lf 1157564758855778496)) (node (node (lf 1302559) (lf 1008900885805629480) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 130851279847436) (lf 1630403) (lf 1630403)) (node (lf 7315742821) (lf 8707908134668730171440) (lf 7315742821) (lf 7315742821)) (lf 3162443)) (node (node (lf 11745419427) (lf 1135030264285593664) (lf 11745419427) (lf 11745419427)) (node (lf 6375989263) (lf 7231916388498450808846) (lf 6375989263) (lf 6375989263)) (node (lf 2023651) (lf 8560289170271767347292) (lf 2023651) (lf 2023651)) (lf 1116999920173121560))) (node (node (node (lf 873787397950750854) (lf 117661167542358) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1466515) (lf 16577511494) (lf 1466515) (lf 1466515)) (node (lf 69825364418591) (lf 8707908122574102265882) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069)) (node (node (lf 12147990681) (lf 1008900885000323100) (lf 12147990681) (lf 12147990681)) (node (lf 12953493661) (lf 1153049059969204328) (lf 12953493661) (lf 12953493661)) (node (lf 128108608643271) (lf 120959567364166) (lf 128108608643271) (lf 128108608643271)) (lf 3260687)) (node (node (lf 999903581552459926) (lf 1008923975550156840) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027664488512300269574) (lf 9445615748240659480588) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9298226494919463764140) (lf 1153029265336959044) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244383)) (node (node (lf 128104984289447) (lf 1117015867118256212) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043744303020015894674) (lf 8191246159524894654478) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 9445804952201567518828) (lf 8389566517) (lf 8389566517)) (lf 1026927928028200990))) (node (node (node (lf 1253511) (lf 1026938375871692886) (lf 1253511) (lf 1253511)) (node (lf 1515687) (lf 1112516663121346608) (lf 1515687) (lf 1515687)) (node (lf 9371954918370892693662) (lf 8117360116132747804708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140204578824383)) (node (node (lf 14429642899) (lf 1035937875927810076) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 8781289767206029213708) (lf 4362592303) (lf 4362592303)) (node (lf 8121032807) (lf 127558247841886) (lf 8121032807) (lf 8121032807)) (lf 3457321)) (node (node (lf 1017911383462019235) (lf 1135017068803883052) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876635) (lf 8707854071681992327180) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 999907975236288582) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3252619)) (node (node (lf 59926672416781) (lf 9372081032898448162936) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976631495) (lf 9445795893325266255886) (lf 122609976631495) (lf 122609976631495)) (lf 1040503) (lf 1135014319756378152))) (node (node (node (lf 1206988890263601156) (lf 1117019164512288870) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825639449) (lf 108863664291910) (lf 3825639449) (lf 3825639449)) (node (lf 59930430971941) (lf 9445624768634053771300) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590849)) (node (node (lf 8043618172539877081226) (lf 9372080982320913285148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 7305649320498383061004) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 8191246178216592326704) (lf 136904835670185) (lf 136904835670185)) (lf 3350935)) (node (node (lf 125905692598437) (lf 9372080991117006307372) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058124478226382986) (lf 90169483231246) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657903697) (lf 9445777909713082318918) (lf 8657903697) (lf 8657903697)) (lf 3383707)) (node (node (lf 131404458762415) (lf 1112518859728715788) (lf 131404458762415) (lf 131404458762415)) (node (lf 189124053729304) (lf 122056126218266) (lf 189124053729304) (lf 189124053729304)) (lf 1121531563521933496) (lf 109964250431534)))) (node (node (node (node (lf 286739) (lf 1116999922454822970) (lf 286739) (lf 286739)) (node (lf 106114751783081) (lf 891811143516471332) (lf 106114751783081) (lf 106114751783081)) (node (lf 1567320846287716380) (lf 8781541976481743814682) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 141304224768237)) (node (node (lf 1237139) (lf 6346436651858344083484) (lf 1237139) (lf 1237139)) (node (lf 12819325083) (lf 1044956071842349148) (lf 12819325083) (lf 12819325083)) (node (lf 134705543946405) (lf 129754184122416) (lf 134705543946405) (lf 134705543946405)) (lf 3252619)) (node (node (lf 4228112399) (lf 9297942731852075089960) (lf 4228112399) (lf 4228112399)) (node (lf 1459221260487139394) (lf 792710505600253964) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389500973) (lf 891820483728162884) (lf 8389500973) (lf 8389500973)) (lf 3244369)) (node (node (lf 15503515783) (lf 123159665246294) (lf 15503515783) (lf 15503515783)) (node (lf 13893165199) (lf 8560081961807954444302) (lf 13893165199) (lf 13893165199)) (node (lf 2056371) (lf 8781695135152958406748) (lf 2056371) (lf 2056371)) (lf 878288799225069596))) (node (node (node (lf 1105927) (lf 136352864755832) (lf 1105927) (lf 1105927)) (node (lf 12416622757) (lf 14899634270) (lf 12416622757) (lf 12416622757)) (node (lf 123710025195735) (lf 96768029491236) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513900345131228)) (node (node (lf 98966516727954) (lf 9297933718055750565916) (lf 98966516727954) (lf 98966516727954)) (node (lf 16980123805) (lf 1153057310265835630) (lf 16980123805) (lf 16980123805)) (node (lf 131407143526599) (lf 130855172161606) (lf 131407143526599) (lf 131407143526599)) (lf 3195163)) (node (node (lf 4362330141) (lf 8486529186987256873000) (lf 4362330141) (lf 4362330141)) (node (lf 127008023044231) (lf 8560181039900245147660) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960495) (lf 8781641078763290329156) (lf 7449960495) (lf 7449960495)) (lf 3457381)) (node (node (lf 128104984289445) (lf 9372062998708729348180) (lf 128104984289445) (lf 128104984289445)) (node (lf 7852433477) (lf 990869989521752078) (lf 7852433477) (lf 7852433477)) (lf 16980582645) (lf 878297596123529256))) (node (node (node (lf 1646745) (lf 1144031966183538774) (lf 1646745) (lf 1646745)) (node (lf 1466535) (lf 1112497972765573188) (lf 1466535) (lf 1466535)) (node (lf 15101313244) (lf 8781442902787499622436) (lf 15101313244) (lf 15101313244)) (lf 9445881521099734106302)) (node (node (lf 1253401) (lf 9298113862040845713436) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 6493947545257412608012) (lf 8523341883) (lf 8523341883)) (node (lf 7047258153) (lf 130857453863016) (lf 7047258153) (lf 7047258153)) (lf 3457327)) (node (node (lf 55528357437477) (lf 8486457131592242069548) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794253) (lf 8707863078881247084556) (lf 1794253) (lf 1794253)) (node (lf 7449976881) (lf 1153030364848586822) (lf 7449976881) (lf 7449976881)) (lf 3449251)) (node (node (lf 11879686285) (lf 1112479277309526028) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951382) (lf 7231862351899992031258) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089207) (lf 878307491996762156))) (node (node (node (lf 13758734477) (lf 1144050657881211000) (lf 13758734477) (lf 13758734477)) (node (lf 8120639529) (lf 1112511167039520838) (lf 8120639529) (lf 8120639529)) (node (lf 107598678076773038304280612) (lf 1062939679261327396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002337)) (node (node (lf 51129237069837) (lf 1026930676807270430) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568816) (lf 8560027917512914272268) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9150634525732254580904) (lf 990888681219424304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 1026915284316102818) (lf 9298276001523035996206) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906611405) (lf 8560027918612425900046) (lf 15906611405) (lf 15906611405)) (node (lf 13577380159482921549872) (lf 999920069864292432) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 3539327)) (node (node (lf 855780697969049742) (lf 12013649934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376087579) (lf 140747824168986) (lf 6376087579) (lf 6376087579)) (lf 8389615675) (lf 1135014320159031342)))) (node (node (node (node (lf 1335431) (lf 123158188351552) (lf 1335431) (lf 1335431)) (node (lf 12953460905) (lf 999897534573559844) (lf 12953460905) (lf 12953460905)) (node (lf 139103322218653) (lf 1062934181703188506) (lf 139103322218653) (lf 139103322218653)) (lf 16980599021)) (node (node (lf 14161207443) (lf 8412471988117571960860) (lf 14161207443) (lf 14161207443)) (node (lf 12953542837) (lf 1071977669606621276) (lf 12953542837) (lf 12953542837)) (node (lf 9003056068993060733092) (lf 13153992772) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195149)) (node (node (lf 122606218076311) (lf 123158725460008) (lf 122606218076311) (lf 122606218076311)) (node (lf 125907840344261) (lf 8707655913298387664908) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127639725) (lf 8707755023276515573828) (lf 139104127639725) (lf 139104127639725)) (lf 3227993)) (node (node (lf 57728185999397) (lf 138553499123836) (lf 57728185999397) (lf 57728185999397)) (node (lf 22549241934) (lf 882783597659455502) (lf 22549241934) (lf 22549241934)) (node (lf 9224480056518695862450) (lf 9445804943405474496604) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109964250284060))) (node (node (node (lf 1237127) (lf 123159530528852) (lf 1237127) (lf 1237127)) (node (lf 16443154597) (lf 16577822828) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862863) (lf 120957285662756) (lf 140202833862863) (lf 140202833862863)) (lf 115457138711704186634616894)) (node (node (lf 116560313417880) (lf 900822190524940316) (lf 116560313417880) (lf 116560313417880)) (node (lf 16979959965) (lf 6493893502061884063756) (lf 16979959965) (lf 16979959965)) (node (lf 9076870068535266394278) (lf 15570108496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089)) (node (node (lf 158333969612828) (lf 9372080988917983051816) (lf 158333969612828) (lf 158333969612828)) (node (lf 8486466154191170060422) (lf 990868890010124300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076833839) (lf 8781650085962545086532) (lf 61030076833839) (lf 61030076833839)) (lf 3424615)) (node (node (lf 12416589993) (lf 9372081014206750490710) (lf 12416589993) (lf 12416589993)) (node (lf 134705007206597) (lf 8707854072781503954958) (lf 134705007206597) (lf 134705007206597)) (lf 16980549861) (lf 109962438205480))) (node (node (node (lf 106507) (lf 136354475827320) (lf 106507) (lf 106507)) (node (lf 2023615) (lf 999906881429028932) (lf 2023615) (lf 2023615)) (node (lf 6913040483) (lf 8191237164420267802660) (lf 6913040483) (lf 6913040483)) (lf 2105473)) (node (node (lf 32437673631771) (lf 1144037461124431900) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575611) (lf 8191048000041778364428) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659657) (lf 882802289357127728) (lf 128108608659657) (lf 128108608659657)) (lf 3522869)) (node (node (lf 88255274414891845003001860) (lf 1008923975818592300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794255) (lf 8781695091172493295628) (lf 1794255) (lf 1794255)) (node (lf 8657952817) (lf 8781641079862801956934) (lf 8657952817) (lf 8657952817)) (lf 3219847)) (node (node (lf 15906218149) (lf 882803942651101196) (lf 15906218149) (lf 15906218149)) (node (lf 8120885333) (lf 8191093043734633545754) (lf 8120885333) (lf 8120885333)) (lf 8658034793) (lf 123158389948460))) (node (node (node (lf 9961593097067773902854) (lf 7895963151853741735960) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416622761) (lf 1153030368271532102) (lf 12416622761) (lf 12416622761)) (node (lf 130307497681093) (lf 8707854084876131860516) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929)) (node (node (lf 14832345243) (lf 9150548917749667250206) (lf 14832345243) (lf 14832345243)) (node (lf 12953526449) (lf 96766418878476) (lf 12953526449) (lf 12953526449)) (node (lf 7449976939) (lf 1071953475720052784) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 1368103) (lf 9150539925943575281722) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 107761669537806) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 1153042459476590672) (lf 1007667) (lf 1007667)) (lf 878304192119652376)) (node (node (lf 1450033) (lf 12013748250) (lf 1450033) (lf 1450033)) (node (lf 14832853147) (lf 8117360110635189665818) (lf 14832853147) (lf 14832853147)) (lf 16980599003) (lf 963877534721294388)))) (node (node (node (node (lf 1597579) (lf 1116999922857476160) (lf 1597579) (lf 1597579)) (node (lf 417811) (lf 16577331248) (lf 417811) (lf 417811)) (node (lf 9298167940976811278492) (lf 8707854079378573721626) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17249050869)) (node (node (lf 14295441555) (lf 9371702679952213475356) (lf 14295441555) (lf 14295441555)) (node (lf 16980074677) (lf 1112518865231642718) (lf 16980074677) (lf 16980074677)) (node (lf 61029942616135) (lf 129755526299716) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 122606218043535) (lf 1008922876038512680) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276696404162) (lf 8191237151226128269324) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1135037413930598604) (lf 999906875724660804) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277149)) (node (node (lf 97318121824421) (lf 1135032463845720164) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916691) (lf 8781532962685419290638) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 8781713150650979549278) (lf 8121131093) (lf 8121131093)) (lf 1135014318951071772))) (node (node (node (lf 11208351879) (lf 1135023663659057236) (lf 11208351879) (lf 11208351879)) (node (lf 516135) (lf 882803945067020336) (lf 516135) (lf 516135)) (node (lf 9371954918371161194702) (lf 130852890460196) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887647)) (node (node (lf 10671562903) (lf 9371783744745506291740) (lf 10671562903) (lf 10671562903)) (node (lf 1135012671697289372) (lf 8117206980551277395980) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1908841) (lf 122060555403356) (lf 1908841) (lf 1908841)) (lf 3309861)) (node (node (lf 6644080675) (lf 9297996777246626889772) (lf 6644080675) (lf 6644080675)) (node (lf 15638012103) (lf 1071933684510752780) (lf 15638012103) (lf 15638012103)) (node (lf 1144045712696983726) (lf 9445777908613570691140) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 1144052858850623612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1098999269653364932) (lf 8707908115977032499214) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547829) (lf 123158389915688))) (node (node (node (lf 1171595) (lf 1035953271707844708) (lf 1171595) (lf 1171595)) (node (lf 9076653869361316282518) (lf 1071964475467087940) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504007331) (lf 891802891542118436) (lf 15504007331) (lf 15504007331)) (lf 8658083961)) (node (node (lf 102815008792731) (lf 9298194926834138529820) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325103) (lf 9445426597056309575692) (lf 12819325103) (lf 12819325103)) (node (lf 128108608430249) (lf 8707746005082144538672) (lf 128108608430249) (lf 128108608430249)) (lf 3359035)) (node (node (lf 125905424130211) (lf 1135030262943416364) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925315) (lf 9445804899425009385484) (lf 1925315) (lf 1925315)) (node (lf 7315726385) (lf 8781650087062056714310) (lf 7315726385) (lf 7315726385)) (lf 3441021)) (node (node (lf 1433647) (lf 990890333708189708) (lf 1433647) (lf 1433647)) (node (lf 189124053745748) (lf 96767358402586) (lf 189124053745748) (lf 189124053745748)) (lf 141303956185273) (lf 1135014320024813612))) (node (node (node (lf 7600842271574514024582) (lf 1008900884731887640) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526425) (lf 135804584968272) (lf 12953526425) (lf 12953526425)) (node (lf 130307766132933) (lf 8781650068370359042084) (lf 130307766132933) (lf 130307766132933)) (lf 141303956119745)) (node (node (lf 1286285) (lf 9298194927933650157598) (lf 1286285) (lf 1286285)) (node (lf 1153027620231119024) (lf 120955675049996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040943843) (lf 8781641067768174051376) (lf 16040943843) (lf 16040943843)) (lf 3162439)) (node (node (lf 11342766243) (lf 9372080998813587701818) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 127552879132686) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1062977062656868432) (lf 2007267) (lf 2007267)) (lf 963877532842246168)) (node (node (lf 35737416622121) (lf 135800021450778) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569883) (lf 8781442897289941483546) (lf 14698569883) (lf 14698569883)) (lf 16846119099) (lf 1116999922052169780))))) (node (node (node (node (node (lf 155655) (lf 123158390063162) (lf 155655) (lf 155655)) (node (lf 4362477613) (lf 16577232932) (lf 4362477613) (lf 4362477613)) (node (lf 68725718556701) (lf 8707745992987516633114) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792889672658419804)) (node (node (lf 11812323468) (lf 1008923974476415000) (lf 11812323468) (lf 11812323468)) (node (lf 9150449853405299277976) (lf 140749501890640) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079493) (lf 120958090969136) (lf 134706081079493) (lf 134706081079493)) (lf 1157563659344150720)) (node (node (lf 2080595983) (lf 8412490009113151242280) (lf 2080595983) (lf 2080595983)) (node (lf 1728707) (lf 140746884644876) (lf 1728707) (lf 1728707)) (node (lf 8389501035) (lf 8781695110963702595632) (lf 8389501035) (lf 8389501035)) (lf 3195211)) (node (node (lf 15503515811) (lf 1144037463540351040) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 7305703364793423233038) (lf 7449731087) (lf 7449731087)) (node (lf 2023635) (lf 8707863122861712195676) (lf 2023635) (lf 2023635)) (lf 1135014318682636312))) (node (node (node (lf 2483134469) (lf 15034024131) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 1466448) (lf 1482805) (lf 1482805)) (node (lf 12913288357382577635406) (lf 8781695098869074690074) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 16980549869)) (node (node (lf 14295474329) (lf 8412490002516081475612) (lf 14295474329) (lf 14295474329)) (node (lf 16980123829) (lf 1112519965682810988) (lf 16980123829) (lf 16980123829)) (node (lf 131407277777095) (lf 122059079008326) (lf 131407277777095) (lf 131407277777095)) (lf 3326223)) (node (node (lf 999903581552459918) (lf 1117015864165466152) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12027736546106338197510) (lf 891789697402585100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413527748780) (lf 8191345268403510935620) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3318163)) (node (node (lf 15637749927) (lf 9150621005030519259220) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 8707754993589701623822) (lf 1744981) (lf 1744981)) (lf 7852564565) (lf 1116999920575774750))) (node (node (node (lf 11342651527) (lf 1035945575126450262) (lf 11342651527) (lf 11342651527)) (node (lf 1515671) (lf 1112518862144634928) (lf 1515671) (lf 1515671)) (node (lf 9371950412022486253726) (lf 8191147092427720228900) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140204578693311)) (node (node (lf 14429708439) (lf 1117002669220626460) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 9445372553860781031436) (lf 8523358271) (lf 8523358271)) (node (lf 7047274537) (lf 129757271130206) (lf 7047274537) (lf 7047274537)) (lf 3522857)) (node (node (lf 1351717) (lf 7896161321232462676012) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063621130) (lf 8781641047976964751372) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449976937) (lf 1044943972181082182) (lf 7449976937) (lf 7449976937)) (lf 3375481)) (node (node (lf 59926403915789) (lf 806229005090111500) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 9445804900524521013262) (lf 118211661586583) (lf 118211661586583)) (lf 974951) (lf 1144021519011135528))) (node (node (node (lf 1206988891270258698) (lf 1135033563021803622) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8120639541) (lf 135802974240838) (lf 8120639541) (lf 8120639541)) (node (lf 57731139018789) (lf 990882084149657636) (lf 57731139018789) (lf 57731139018789)) (lf 8658067521)) (node (node (lf 1286173) (lf 9297942726354516951070) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 738667310071709708) (lf 17114325151) (lf 17114325151)) (node (lf 1117020816129425608) (lf 8560181059691454447664) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375425)) (node (node (lf 125906229469349) (lf 9297996778346138517550) (lf 125906229469349) (lf 125906229469349)) (node (lf 14832738501) (lf 6493992582353198022670) (lf 14832738501) (lf 14832738501)) (node (lf 8657903665) (lf 8781713137456840015942) (lf 8657903665) (lf 8657903665)) (lf 3408255)) (node (node (lf 131403519221903) (lf 1112519959240359948) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794139) (lf 127553684439066) (lf 1794139) (lf 1794139)) (lf 1153058410315186360) (lf 1026927929101942830)))) (node (node (node (node (lf 548883) (lf 109964250579008) (lf 548883) (lf 548883)) (node (lf 11879702697) (lf 135800692539428) (lf 11879702697) (lf 11879702697)) (node (lf 1567320846287667228) (lf 990876586591518746) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304224768221)) (node (node (lf 1269907) (lf 6862945485923151052828) (lf 1269907) (lf 1269907)) (node (lf 16845889723) (lf 1112516666074136668) (lf 16845889723) (lf 16845889723)) (node (lf 9003074085041039229124) (lf 130853695766576) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567)) (node (node (lf 6375596047) (lf 7822257249148155150376) (lf 6375596047) (lf 6375596047)) (node (lf 1459212463387459588) (lf 8117360102938608271372) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68726792429613) (lf 8117459212916736180292) (lf 68726792429613) (lf 68726792429613)) (lf 3260753)) (node (node (lf 8486285992611741450374) (lf 1035945575461994582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 8707655914397899292686) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 9445777921807710224476) (lf 1859795) (lf 1859795)) (lf 878294296783290396))) (node (node (node (lf 1543626759) (lf 136352865214584) (lf 1543626759) (lf 1543626759)) (node (lf 1515701) (lf 15570722920) (lf 1515701) (lf 1515701)) (node (lf 140202833862875) (lf 107763145932836) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 116558702772370) (lf 9371720694350722990108) (lf 116558702772370) (lf 116558702772370)) (node (lf 12148121757) (lf 5682236762817187397644) (lf 12148121757) (lf 12148121757)) (node (lf 131407143526567) (lf 140750776959046) (lf 131407143526567) (lf 131407143526567)) (lf 3277083)) (node (node (lf 4362330137) (lf 9150611973642008690728) (lf 4362330137) (lf 4362330137)) (node (lf 8486466157489772093634) (lf 8707754992490189996044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523735143) (lf 9445723865418042146884) (lf 8523735143) (lf 8523735143)) (lf 3539301)) (node (node (lf 12416524453) (lf 9372081013107238862932) (lf 12416524453) (lf 12416524453)) (node (lf 121510330785989) (lf 1044913185855504398) (lf 121510330785989) (lf 121510330785989)) (lf 16712114405) (lf 878300894658461736))) (node (node (node (lf 1646761) (lf 125359359549540) (lf 1646761) (lf 1646761)) (node (lf 1466519) (lf 107764152664132) (lf 1466519) (lf 1466519)) (node (lf 140752589668572) (lf 7305793448880598712356) (lf 140752589668572) (lf 140752589668572)) (lf 9445881521099733975230)) (node (node (lf 1253527) (lf 1008923974744850460) (lf 1253527) (lf 1253527)) (node (lf 4228243487) (lf 7231817308207136849932) (lf 4228243487) (lf 4228243487)) (node (lf 66527500738601) (lf 130857722298476) (lf 66527500738601) (lf 66527500738601)) (lf 3375413)) (node (node (lf 55528894308389) (lf 9150539918246993887276) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925325) (lf 8781650055176219508748) (lf 1925325) (lf 1925325)) (node (lf 8657952873) (lf 8191345269503022563398) (lf 8657952873) (lf 8657952873)) (lf 3473785)) (node (node (lf 15906250925) (lf 12013633548) (lf 15906250925) (lf 15906250925)) (node (lf 1108003719927611542) (lf 7305649328194964455450) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655) (lf 109964250415148))) (node (node (node (lf 918828892453707914) (lf 1144052853146370172) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 1112516664597741638) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132963) (lf 1071946878650286116) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305)) (node (node (lf 6241361933) (lf 7896161313535881281566) (lf 6241361933) (lf 6241361933)) (node (lf 12953575601) (lf 8707601870102859120652) (lf 12953575601) (lf 12953575601)) (node (lf 1117020816129196200) (lf 999895880608383024) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3547567)) (node (node (lf 1026919682362613922) (lf 9372080992216517935150) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14832738445) (lf 8707601871202370748430) (lf 14832738445) (lf 14832738445)) (node (lf 13577380159482652917808) (lf 1044956066809086032) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 878294296514854936)) (node (node (lf 1071961176731410598) (lf 16577052686) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967087323) (lf 7231916395095520575514) (lf 14967087323) (lf 14967087323)) (lf 8523833403) (lf 1144021519413788718)))) (node (node (node (node (lf 1597575) (lf 123158390112320) (lf 1597575) (lf 1597575)) (node (lf 864788446912544936) (lf 1062947929356861476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298167940976811344076) (lf 1071941381092147226) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980599005)) (node (node (lf 14161240211) (lf 8486258964412544385052) (lf 14161240211) (lf 14161240211)) (node (lf 12953542829) (lf 1153042462899437660) (lf 12953542829) (lf 12953542829)) (node (lf 9003074083391570215076) (lf 120959433146436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244301)) (node (node (lf 105014032031887) (lf 1026930677478359080) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 8781442889593360089100) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127590605) (lf 8781541999571487998020) (lf 139104127590605) (lf 139104127590605)) (lf 3178845)) (node (node (lf 89464347826477860678582308) (lf 139653010751614) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5839167571) (lf 8117450176030667472910) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8707908159957497610334) (lf 2007157) (lf 2007157)) (lf 123155772432412))) (node (node (node (lf 1368199) (lf 123159530987604) (lf 1368199) (lf 1368199)) (node (lf 2007221) (lf 15972810803) (lf 2007221) (lf 2007221)) (node (lf 123710025097375) (lf 122056797306916) (lf 123710025097375) (lf 123710025097375)) (lf 141304358985967)) (node (node (lf 1237015) (lf 7822257242551085383708) (lf 1237015) (lf 1237015)) (node (lf 864793395117523100) (lf 7231763265011608305676) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 9076843046387410583718) (lf 15838576720) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326241)) (node (node (lf 158333969612824) (lf 900815594528817196) (lf 158333969612824) (lf 158333969612824)) (node (lf 8486466157489704943750) (lf 999876089399083020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203773485231) (lf 9445732872617296904260) (lf 140203773485231) (lf 140203773485231)) (lf 3195245)) (node (node (lf 128105521225897) (lf 1135032465456332900) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832804037) (lf 8781641049076476379150) (lf 14832804037) (lf 14832804037)) (lf 16980549845) (lf 109964250382376))) (node (node (node (lf 122891) (lf 138553498624124) (lf 122891) (lf 122891)) (node (lf 1368215) (lf 1044942877702815812) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 8707745998485074772004) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 8559982881516640485388) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659625) (lf 8117450194722365145136) (lf 128108608659625) (lf 128108608659625)) (lf 3359031)) (node (node (lf 88255274414894044026257412) (lf 8412679162496524402732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925327) (lf 9445777877827245113356) (lf 1925327) (lf 1925327)) (node (lf 7449747505) (lf 9445723866517553774662) (lf 7449747505) (lf 7449747505)) (lf 3375485)) (node (node (lf 130303739076749) (lf 891811141905858572) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167513) (lf 8707601877799440515098) (lf 5839167513) (lf 5839167513)) (lf 8121032761) (lf 1026927928967725100))) (node (node (node (lf 9961593105863866925062) (lf 9150341748868272947224) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416622745) (lf 1153057307581481030) (lf 12416622745) (lf 12416622745)) (node (lf 130307497681061) (lf 8781641061171104284708) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751841)) (node (node (lf 10537361549) (lf 1117015863494377502) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 107761535320076) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 8191345257408394657840) (lf 16040960235) (lf 16040960235)) (lf 3260741)) (node (node (lf 3154452519) (lf 9298113878533520130106) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 108861181181966) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 1062971565098647632) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 878307490654584856)) (node (node (lf 26941189365801) (lf 1112485875318915098) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967070931) (lf 8191147086930162090010) (lf 14967070931) (lf 14967070931)) (lf 17114816747) (lf 123158390014004)))) (node (node (node (node (lf 1335443) (lf 1135014321366990912) (lf 1335443) (lf 1335443)) (node (lf 1482931) (lf 13154803780) (lf 1482931) (lf 1482931)) (node (lf 9298154428528259072156) (lf 8781641055673546145818) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224653533)) (node (node (lf 12147990675) (lf 6420241642551826022428) (lf 12147990675) (lf 12147990675)) (node (lf 12550774941) (lf 1071978769118249054) (lf 12550774941) (lf 12550774941)) (node (lf 57731273252903) (lf 130855037943876) (lf 57731273252903) (lf 57731273252903)) (lf 3162383)) (node (node (lf 122608365592719) (lf 8486457129393218813992) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026937276964839618) (lf 8560172032700990390284) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1135037413930598572) (lf 1044942872669454404) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342685)) (node (node (lf 11342766245) (lf 1117019164847833190) (lf 11342766245) (lf 11342766245)) (node (lf 14698602707) (lf 9445615749340171108366) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 9445795937305731367006) (lf 8121131061) (lf 8121131061)) (lf 878294296917508126))) (node (node (node (lf 13355835527) (lf 1135023667417153620) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123072213014) (lf 1112497971423395888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265145767599913156766) (lf 7231916400593078714404) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358887615)) (node (node (lf 10268893319) (lf 1008911880116764700) (lf 10268893319) (lf 10268893319)) (node (lf 1135009372759752860) (lf 8190993956846249820172) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7047274597) (lf 127558113624156) (lf 7047274597) (lf 7047274597)) (lf 3375401)) (node (node (lf 11208532131) (lf 1008911881190506540) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 1152998479011381260) (lf 15638012101) (lf 15638012101)) (node (lf 1076488969238724782) (lf 8781713136357328388164) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3482023)) (node (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 8781695092272004923406) (lf 1761367) (lf 1761367)) (lf 16443416757) (lf 1026927928699289640))) (node (node (node (lf 1269899) (lf 1117018065000661092) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 1112519962998456388) (lf 1515577) (lf 1515577)) (node (lf 8634112179769926238370) (lf 8117459195324550135844) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808577)) (node (node (lf 6862900449933387776138) (lf 9371981903129110954012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 90169349013516) (lf 12819325087) (lf 12819325087)) (node (lf 136904835899593) (lf 8781532981377116962864) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 99517413499043) (lf 1144037462198173740) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925339) (lf 84671925010446) (lf 1925339) (lf 1925339)) (node (lf 8657936465) (lf 9445732873716808532038) (lf 8657936465) (lf 8657936465)) (lf 3473789)) (node (node (lf 61026184060943) (lf 999897532962947084) (lf 61026184060943) (lf 61026184060943)) (node (lf 189121772027928) (lf 107762474844186) (lf 189121772027928) (lf 189121772027928)) (lf 1153058410315284712) (lf 1144021519279570988))) (node (node (node (lf 1171597) (lf 9150359763266782461976) (lf 1171597) (lf 1171597)) (node (lf 16711688377) (lf 135805256138832) (lf 16711688377) (lf 16711688377)) (node (lf 130307766132901) (lf 8781713118765142343716) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124410592)) (node (node (lf 14832345229) (lf 9372080983420424912926) (lf 14832345229) (lf 14832345229)) (node (lf 565315) (lf 122055186694156) (lf 565315) (lf 565315)) (node (lf 16846282987) (lf 8560289146082511536176) (lf 16846282987) (lf 16846282987)) (lf 3211591)) (node (node (lf 11745435815) (lf 123158725656640) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 129751902421006) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1153049056546455632) (lf 2007251) (lf 2007251)) (lf 123158389784600)) (node (node (lf 3288719401) (lf 990890334647713818) (lf 3288719401) (lf 3288719401)) (node (lf 16846119067) (lf 882790194729222170) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026) (lf 1135014320561684532))))))
set_option maxRecDepth 524288 in
private def p28780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2634480109b7f0e0402b8dbe9c93172c724444580b6111272ec2d11cb9389e2e78e269cbf0e8472f4e058b9e38126f4c5cd1bd137ce02f8df29bbb172c6ee4dd98b9637626f2c5cb1bc922262e588889bb7173c6ed44b98b9e12e206fc05f01bd038e02f80e281cb017c0724337860a0cda197c305065d36de02e8db680fb017403e464b8b9a192a149c2210525194e2e686528c9b173432640e180be03821d2c307074901be02d806e8bcb172c2f245e18b9617822efc5cb0bbd0c6618183188ca3173432844b78b9e12da6d7c5cf1b5d12ee2e784ba8967173c2594dad8b9e36b225ac5cf09690cd6182833486630c14198445f8612117a18ec303063905161118144836f17440db43cb8ba20f2a1e9c5d107a50f362e883cc87a317441e8431f86060c7a6f7c4e11bdd17262e185c89b670c0c6d94ecf8962063a18fc367076a123418f4ecd87160d92741c3f31d05120623884810b291a3601481c708d21a32765c035006e0972730c3031cc13b262ea89929d8f06c412e411382260972741c3f10b2935e6014868c9a8b35141be837f1af11c6674187189d8b06ec12e46ad8eaa1ab2761c01f01613b062ed86869d7f06cc0b946958eaa1a5273cc30706c90c6e181831a8e77017c73c471d8e3a1cec37b4ebd8bf2193a75dc63f03d6150275cc58909fe12dc2a24eb78b2a3a6c18483649d6b089c05847358e9a1cd2759c3990b291d063a085769d6303c404780b29d5f00540b64ead802a05aa755c303067e3982754c02908c61a32753ce850e153a961d58e309d470ed41d78e9a9d430c0c18f4e378ba238da74cc3ef1d313a7e142825c9d3b1c4435bc6e50d6d38d62e88e349d3713fc27e85949d3303fc20e4e9782de08c412e4d459aba352c1c18d449abb0de41bb8d5c9d2b00841b24e938c7a1502748c3090b293a3e0fa80869d1b034412e469d8dca1a72745c2eb02693a2631b85409d0f04d435ac73b0d693a163aa87189d071d543598134879f17441e74e7f87de18f473f4e8187de39fe22484429cfb0c0c1b58485063539ee02f808f1be539e604783fb01c139de2e885cd088d39d62e885cd087939ce0d780529bff37fc05746af8e761aba30ec6110c3a1652738c03906760cca737c1ed0a8939b61a583511cd7089411180249cd3129c19c83329ccf18f433f4e658e221c7c1ca83430815398e0dd80d100a539861b383b706311ce60bc8da88e4f1c9c39c444586d601ba220c44506aa110272fc0c507991b5e2e682e10dad193e2e6864e9cbb17ac2e286590a6618ca72dc2ff00520e541878e598de61c2a72bc0291cab0194729c3951ca31a7437287109c9f09e405645e38b96178a272c5cb09c9179e2e585e69c9b07b40c5853a8e6f1d5439b4dc58b963712725c05b010d1ba637482289c930a146e24e4781de2fd2145c21b01aa0a2a722c21b05151d8e3b287629c8705bc0ed4e4180b601740434e3f8b960a0c2f04e3d87da044406b4e3b84a60bf2379c7550de538e635586929c630bfc6f0c0291c62018a272c4e51bc138de0638e3587320f3a719c2ff00ca38c61878e2f8d3a1b9437d4e2d8e021d143514e2b8e421d4c38446ed8dda1bbc3b046dd8eca1b72714c2e303d9389e0c184b69c4b11bc2ca4e23824e08a2701c5cb0506380a710c5cb1c05387e16c82fc90a70b9429f46d590a619a440a468f8d1e1b52114c219045138762e685f10c95386e709819a8d8b1cfc3624dfd887237f270cc2210bf60a4a70bcafd01d62b2a70ac6eb0e971d343a54e138d8a1cfc3a741278da21d22091c12304a6049a708c1331c1f1a543aa86b29c1b1a3c3764e0b85b60bf2704cc1b01d22d0a703c5cb0b6609e42f04e0588ae12da374c6e90da31d6c36846d78bf6193a348c6910dae08fa361c74d0d851cc63b287309c0716b42f0473d8e7e1cf22c6c58d04b93806254825c9bff0a940584dfd819609726fdc2210b9a17ec2ca4df9846605ba6fbcc2d191a071c57a41f3859217b414441f183e209440f94df5827e063a6f9c3f501c137c62e880c107320f326f7c5cb0b5e22226f6c5cb1bd9370611f8dc10dcd24962e589248933173c0c3845d0969124e249857d093137b614185b10bc937ae2dd848e9bd319d416d864e9bcf0bec179825c8deb1d1437a4de584fe179a199c3050665378e2e58de18506179a6efc57b0b160ef2366c73f0d9912e60c184b891130a0c2f24885910a22226eec2850bcd249614285e4910f249c49283d51239221644383d51109376e0c58457096937662d785de8d1b019434b868d0dea0c426ebc6991bab1cec38e4dd385fe11a401583109ba313dc6e78023028a12dc245853b063e14742fc85b7073616526e7c187030a14fa6e6c4f706c9372e01582ff0622055c37c86bd8e4e1af26e4c3f70b29371e1fd83648d77009c35d806580aa01926e2c5ad0bc501de02b807682a700ac0c9846702a5370e13e82fc8dfb1d4c37e4dc18eca1b5a6dfc03100ed36f6349869f8ea61a7a355c7530d551aee0a986970e8a1aea144c21b0511026604c80249b770e3c2a14db98b9e060c12e4db7872601f26dac15d004936ce1b5831a9b63173429c8daf831612ea498c4bf099a24c26d6c183096926ce25f845508d906de06083cc834b06dc0d2825c8b93171c2e489b29b5709841764da988aa12826d3c1590049) (q (ReplayFast.packedGroup 6 0x37b66f78ded063935e617f8d78a03b17bc722501b8b46101c30550198bd60ca280bc4f70a4540562f8864ea0270fa4206501187de0e3c1b2500f804e071c032500d8002018a35dc4650d75402e35c8dbe9b7718f46dd500981de401e7538394a00b0e9479750038d8a1b4a7d0cfa11d111c060cb870108d93f8e1f78fe2a0030d7c2904fff83ba36fa380c7010d813ff61af84189ff738541764ff988923ba27fbc0ff00dd3fd635c83948edb0eec3b64ff387f63fc60788e889fdf03bc0314ee9871e3ba27f6c5cb09d13fae23e8ef29fd31c2c1ca4ee789f613e41da83af0b293ad677387088d731a9c3884155820e01d2008c6b9002205540448eb49fcf187c20b4f6589163d927f2c6d90e193a9e7288062881f3a9c2074fe3872210fa7f0c3eb068d3f7e182845b08ae009419a83330712397a739c0d11ce53f76224841c9fb712ac12e4fd987120cca7ebc69f1f793f561fd81289fa705a405a4fd18de60c3a7e7c4f70a813f3608c873a9f97023412e4fc987563e9a7e3c3ab0e3b3e5438e830e9f8b0fe41fb8f9a9f8706140a24fc1805611a41894fbf87d63e527dec031070201d27ddcf950e2e1c6c35586f501ae000c1874fb98de60c427dbc10f1f6b0e1401883c31f6710a43948fb18d4e3d4a7d7c457030e05840a24f41867e3d027d6c63d0a753eae21483bf06613ea60ef80789f4f0c3c7d2c71d0d113e8e13385c29f430b7c0714f9f8e0a18227cec3ff07fa3e6e23a84870b293e663448f531f2f1a9c38f4f958756102a7c9c18708ba05127c8c33b1cc13e3e1f3868a9f1b0f0c4aa4f8b820a3a227c4c0c707a13b160d38ec49db70fac7b586ab1db53e1e2da84909f0b03a41f6810908521c8c39286ad0db2035c00383249f073cc40344f8181de3cea7bfc1e903d609727bec3b11e5d3dee1eb81329ef304747bbc11f04b924161d083ce83fb07f44824f7581ea3dce04780e29ee302447b7c3c507493db60b180249ed704241f680d69ed300ec01e825c9e970da47a54f679da63a82752c37f1d49044e08b81129ecb072c0b94f639e5e0d927b0c3b31da51abe1f581070d5e035a79dc3011e753d7e00a816e9ebb111c21f8f5b8c7a114a7a2c3051e893d660878f530d4b04cc35a86a49abb03d46ae4f5780a606ac0434f55808609727a9c385021e01d27a8c0310702041c0748dbd80ea36f40314f4f86da18941dc841e9e9b13dc6e3c05f1b8d3d2e2458f0c9e933cc40314ee588c23b92377c38b0ddd3d1e1b881d700dd3d1627b8ecc9e8707040324f1d8b663c727a0c36908fa0c6a79fc3c31e6d263e1e1849d131d3cf613d81bc9e770eac3a6415b82b6009279cc0ad0b7e02ba79bc37f093a0c8a79ac0290382119c799c0651e6338bc1884f2f89f613e42ca4f2d8c3e148a795c22b03ba126c29f4f298c021022793c3c306493c96741859509f60d92791c46106213c86181836906c93bae1bf8eea9e030da47804f1f89ee38c278ec2790bc53c6e04883a49e33007c0b64f17845638b46df4f15837e0192289c36908ea121c18b8e83083e144c1b24f1387fa1652788c7330e0211b2787c36d0a3a39e631286131d0639e42ca4f0d89ee072c2904f0b891639fa784c6190b293c1e1b68f058c3e1472781c36906763c06245831a9dff1a8434a80669dfb122c75046538be2194a77dc2e10bf6194a712c47b1c493be622b84b49def0d241ab85209deb0e641e64ef389ee1482344c3e9081505260a486889de31a740314eef9dde0c3a775c4671dd53bbe37e86f09ddb119c1884eeb8622127437886fd04553ba631e843c9dcf1a7c03a46af8d5e1a9403a4ee58c021442771c4a7065d371e1c78dc69dc30c6476fc5bb09213b766f883309db71c5c2054dd18282374276cc3bf064d3b5e01483ab061d3b5609f80248edb0ecc2ca46e38dc61db21a2c34508193b4e23c848d0b293b462d784d308ae124275dc33f06393aa635583eb1d52035a75cc3a708153aa6007868a9d4b12741154e89811e038273fc367076e3a82734c029061d38f61e187589c630e2c253853e9bc30e2c1984dd188e6128c22f4dab8dda182a6d4c38d007e01f26aec08f015d35160ef8dbe8e5b04443968765800e01d23adc01f01591bbe2538332836b00fc37741a3834606d412e475980620c923aac3551ba11d4e2c18eb88e9b01546f0474580aa3a923a1c2ff1d511d0602a8e308d1b0bfc346473f87263aea39cc4ff1d111cb602c8e3c8c6b171c39c45d98b8e36a2250c5c709410c3e17f830e86270bfc189430d85fe0c32188c2ff0621170e2e185d88c67171431a43298b8a18ca193c3010651036e02c80da81b3016406c432386020c8a115c301064d035e02c80d680f3015c03c4219843208aa039c05700e501d602b8074864b0c04192472b858636aa031c05500c5019e02a806680d3015403447219a8a0dd46ae46ef871639a2372c38f1cfd1b8e37786e28d8f1bbc36345778e9a15da11fc74d047d022e3a6808a84e31b9413846a78dca1a9a1a3c755068d00463aa80108d731d5435c47158e7e1cb2383c75b0e811c163ad87588e031d6c39546df8eb61b7a364c7650d911b6e3a287148db31d14380468b8ea61a2a344c7530d111aa63a987208aef1d0c2bb43478e0e0d1a345c705068d09c636d8270847f1b6411f408b8d52022a008c68b0021) (ReplayFast.packedGroup 6 0x45be0df916d875638ca7c5c0f31f1545a604780f322d145ae0479169846602ca789c3ff1e25459e08c8e7a8bab0ddc81543e58baa0f928b2c02302d5458e1c8807ca2c308b40b9515f88a210728aec5d1018e097206ec2b901ba0b028adc62120293fb62e78feca2b303a47a4515781de3d228aac3111cb24112856c0c521593f7e2c28fde8d5f03ac3574f8586fa3e12754c0591d51194670e8650a20f16848834fb187023ec2775c02b1dd53b6e0758edaa28f072c8a3412784ce049a06cc0eb01b1437e6ec90dea1ef198c87b4e3d870238f210ec02b1dd9022e10e808a82f712fc0bd44218702108286bc2cd21ad4076166901c8c6b130c31a51538722047c172807ca17b0dbc85e51518cee39228a7c36b1d41374627e8dd09cbf174472f514d86ae148a8a5c23302e5433e1b690cea28f0db40dc847f02e63c340b6813f0282147c30f914b002a451a8a5c33d09763c742745147a28e014a8a4c0bd0251451e72484f0a28b18ac899514387d210a28a0c6a9085544fe299842aa27b38ac21550ad81820f1c856485390a614ea6d6c45709ae36b289dc02922730dec8155137890a0c7273dc0f51cf544d619d831aa2670fd407d841e9db3126c76c843ea2630a142f1512f805240aa896c38906c93fa61bd8fe8a257026c012512981de1d12893c3651d230c1c748512583ae1492891c343072944862d885dea23f0c041f4837d0d1544761b48ea0a2371c341ca470f88160ddc6ea870ea2330e147d54efd86d23bf288bc33b06313ece087838507d23eca88ac08f01c9444e1d38e68a1e30e641e54543859a17bc14486e3065114f62a183570a79049e87881271f4544461b8806ea21f023c06f4ed5860a010c76a4f2786fa3c9a886c49506d21242328c6510dae0b6c15e510b8bda182a884c5a10bda1424304417b82f614c42ec51078a1e18222cdc59b099e441613685c29c9b0d8c1ac805d1c9a07c2881c23302e1440658381c719a143fe39e856ca1fb100c22650fb85ba07b287cc04b015943de2cc84d10b8543d60bb8196a1e7169411446ed8dda1822878c59f043143be33c827f1b8943b62ea8b52a1d7071c61950e9835605b2873c5ad0bbd43963b19018a1c717ac31950e185ba150286fc01b1e3a378c0b750dd86a2436e26c84d3063543660808452a1af17bc31950d588c23d2213cc5b304f1215e42b80d684f309e42f24f2b87023caa869c2b1083d08fe11f86cb03c1215e1a18074906b215c2038834a1a31884291478b81d2041c3c550cf8c56148a866c305060e41ea865c66b1b8943262d889249d4b00c47168ea4a18f094c1e647298d4e1ca2862c7590e11430e0778066a1833fcc69950bf845a06bc0b550bd820642da85dc0f900dd042e08583de9e87009c7a146298c52165285cc41d08320d94314861707623a4285bc1d300dd42d634a86ad00c6000c7b550b3828a0092858c0311d4942be1ae802482171b6c386402f805e042c03a50ad9e720ef405750ab802a126419950a980720cca853c457096503661f5810701b14296119816aa14703cc7e650a1833e04fc0b5509f811a033c058509d891211dc2ca5001869a400274ac05f07fe0a4474a475987021d6284dc48908ee3a0a84cc47f06e2075c7794f2b80621a7c37e8f2b00ed425e0b68173028208d42ca4fb19c7a00c47d88702a12b0fac07580d6a0830cfc18d4fab87d21aa434f8f53021e00b47d547598dfa1a7c018875900ea0efc820509385d604e2848c475090e3a0c20b508f88fe147a778c40d1de21c7a71cce3900c54236310851e9fcf0fbc2248fe6a07703bc7aad03b00cd01060208f54a1170dac18c508982320392843cec302e142164ad83db1291420e0a58c568e1f1c3c1ca4f158d2a3c52840d07900c53b361828ecca0ff03a4293507d807e0e341984ee387163b8a83dc0c1079d41e61bd8e529d2b3a54071507786ea0e5283ac0b120e7007c0b7507186ce3a82837c3810eb141b61bd8394a0d7040405a506988720b9c3284ff786de3fda7ecc3cf1fb20f32833c09d004941361e688849237413448d84c5123141960e59016a08b0ddc1ca4ec1894e14fc0f6803f079a0cda30dd045161502fe30d8ec0817702fc05d8024a0c70c44830ce590729417e0148064a0bb188c20d505b88d2119458f472d8d561a7c1c2872ca0b311bc7414f4980523d2282bc0c500492bb61af83550b9e17342a2469195da11a45a945758ec6171416890250aea1a42441c98d11060f644c950558d3e414e1bd8078a0a30d7c1a6851c9f47167c7d1504f8dba1d5a826c4d1098e267a719c0291c65412e1af83552093173c2e6853a9363010419949a58d3e36fa442c885209226c41eb89a4a0930f6c1ec89a09f9702d4057821f1f95411e7658052922f245c26684d11335245e48d84cb122d41161e18b10a08713d41bc868aa083041421f503f8eca035a81ec0ed07d6035a81dcdd7081540e61f48377068d40de1f580eb1f2940d67288526884300c4115441b88360d34210503381d20714033502d8d2a1a7c8168062a06300a47f7502f81a208bc056502d800201d2815c3ab072a396418745278052018a28fc51f069e149a814c4e10379409e2188de90b1606da2fac0251cd6061412e45f38be617d41b2502585a20ca2811c01502e1408619e80390ddd407e181836706c9))) (q (q (ReplayFast.packedGroup 6 0x40849168b6a8e871d0c3468b6d248a31aa937c21f044605aa239c08308e549b61888a078dea1c348364473940e06ac0df8503061647ec2308f4908e6039c9324473835606fc852802923f6118418886f50e1a1bec34e8223003e08cc8508f492062039c07480ad205e11cc067906d196228a45f0825d051a3dd2935c1e504b93fd61bd8e7b020a3fd47de4a07838e281c5b28c33227630d2728ce512061281e0e3810124d603a48758bc916ca281c5028f7507ea023c73d837b051a40bc0828ecb1cb60e541d3870923a202bc059869f0252013414e8fbd083e106c618834908660cc2935c50b1e9100ee188830f08c20e9c01d52699b7e14c4210403b839208cc08091e0802b475c00a803b1d2d488e0738fcca2d7087c9114473835a27bc4f68b5f16f647ec7ba847322d5499e83c8064a4cb08cc8fd90a5003e05046f580b288e70ec41dc847305221652931c6fd0d2549860e48173042e497e17c8f1c9beb00f46fa525da49235e292dc6771e39496617c8216a4af39ec5e45255838e30f24d8c4a71dc626c429d8853079a162c3275253892e13b2928c0390669493e02083c9066d49362e6853c88130fa4204524b88d2118c61c475b84661d6a924c46123f5491e254853c8eb71d6c852524586f6395a799c4611e65490e2e585cd0d0947ee0e4914a8df33b5412e440580aa1be437886fb0e4e1a2c34e8511080a01a2377c38b094e1bbc4d891fb0349490678980e4a47f1a8c36c8e3ca47b0eac6584fd18e160e9c7e846ef8716129c37784ef1362010c2ee825d23f7079431f853ca39f13c42778457092d46ae01f83309d1703a40848e8a9c5f00a420b841d074e039c717519387ea03ec20e4d698466464a624cd69191a46ac6b491cf23f6488434687430a9648f46249021189948f6346922d188147ee8e78d6923f6152c64792398ab640846454ea781d23a9a8fdd1ab239e35a401491fb072a396c38583a70d2a018c074916917b9473e6b48c849eef126c2764d699ad246ac0148f77239e48e46368f319e623d0a91dc10123a1473e6b48cb71ad23ddc2348c329eef46ac8e781c51eee35e291cc1c51af1479e07481329eef473c8d581c51c660eac1d3846308c235a465a81b31eee32c28e7cd69196d3dde119810123cd35a62b191ab1eee48748d5802900ca1a5438585571c660e9c91a90450756395c2b583751ad236446ce91cf1b4948c6080841a9ad335a48108d5a9eef46ac91a802924621c2c2ab90450ad63ddc37d869d00c6039c0748cc71f9a2fa27bbce690756333c51a8cc7146633047bb8cd0a46f0ddc72b4f7780520c4423086e5023a047c7638df9002a3dda6b4d0211aa6473c6b452358ac648ca918c6950de600a40318e69074e03a491851cf8202473a82ec10120b948ce2b48ccaa46345a45f4522d86ea395a8f9c08d23e538e60748e39245948be1848141004948b60748f6aa45716d424b522981d2302a39fc73f04b9489e29c843ca44b0704630522384e60972910c1c71859487e37a821ca43b070461d521ba09639da117c22f0169486629c84e8a42f377c1495215846202d2909cfe51e4d11062e885cd088148461d3841aa41f089410f80aca41b05fc0de520b820a39ea904c399036e02b2903c5bb0779481619884d5066d480e2a68cb8a40303f4119875b232d46861e188249eef46847bb51ffa08a33da8fed02b190d47ee1ba8c829f2b3e541a1902aa3f341846e951f782120fb421551f589620cda8f9c08f024947c67b78594a3df050422f4fdd87de3f728f6c449082d47ae39c8594a3d3190c2ff51e7a3c605ba8f2c36f01fe107a8f1c01f01654786059801f02e13dce0788f729e23115478884a08e0f1c1c3998634a3430404119830f06220e9c23091a101660a0483951ab80fe46aa4d0c3c3075626828dbc0d1236d3dde7bf8db71bea3dda8d5d1ab15f5477e6ea8fbea3bb0abc0b751db87560fac075871ca3b30ef40584093812600928ebc21f044605ba672c37506ee33928eac0032129474e015902aa3a3033c04680aea39f188c224841aa39b0344117906aa397000419251c98682014a8e3ce7b15b147160d7819f04b9470e0268f38a383374c8dfc6f50e1a41da8ded045162146ee1dc8594921703cc0714203878610a20fcc20303f2242a8dcc0bd04b946de11880aca36b033c04680caa36708cc84f51b1820210628d7c5630ab62c4c81091ad8a962c5a8d5c07f234946a62ad854b1a0d34262ad855f1a11469e1d3830c9fb70cf47318fdb066546968d28af485bb0b740f751a58ac62c0a8d1c01f02d54686119906a9b5307ac6d45187871a461a8cfce5f0049466e1f5919aa1a73ac4078836f07ea434c7fb519d84660ae28cdc0eb081537ce05e80931be542ee1b790baa33307ac08f8db6a32f074c8524ec783423b1a6fac4a91be910a608483ed0851465604780f1015d464e04780f3015945de02c9176a22b0fec88a51919ce609727bac3f51ee9463e02e80331cd5463610f822302e1462e1f580ed081946261a6835f0a45461e2e785d1007e0cda8c2c399077938be0348e2f061d460e0e791818c56147a8bfc5cf066d45f60e790ce9e4b0db4792517b81de1a228a6c349229945e61bb917787da1a2a8bac3eb07d23042891d123081945ce10f8221057d45c6112822101c5030e06180bd0159) (ReplayFast.packedGroup 6 0x41c074906d14671c2c816870893e728cc545907913e6019c07389fe94672a2c51981bf038e4b245024a01820a4af24f9ca01201e27cc0e492c8a57b03941fd8a2ca2e707342224a15942a3f5a1a3ce8506f6015c07583eb068e141c20651718d3e3f5e384906c951702149624a55839a3fda4fcd2c1143609341258241049e29544fc89cf13da03a45458fd5837e41e40334a8b81d24b245028027210128ae0809172942b1a7c355876493f3295496089f893ff092c1278221044a037c7ea917093f308844fc8f7513e927e651589ed257a27e44ff805f257e29a48368fb10e123f5c54549f986f641b4077870b0e121a5434f806300ce000401381bf1ea601d408289f9142a4456111821f091605c250ac22113e6445450a52bd86f608844e389d500be41b49458709005a1a7c7a9807513be041488a4a2b849a092c120824f139e27b489d8a2a94ab021450d49f9844208940828107021e27e495e8a549517088411289ff257a2a2a965c31108c205c2964c1ab24dd45ce3159172a58f0db47a252c5849a092c961c241049e273a8efd1df0d314b060418a1aa573079c1c984f70a7d03e607c92b8a57f0c1401c8e6a8e5700cc94546e984c21ba439552bd87f6039207dc0fb25714aee0ec9110a5730fd48b851ab815e09dc05950b3807e0e34182805d23560ccc72f84ab21654ade23d8f24a33f00fc1c6830500ba46ac855919e817f0f241e284a5095602fa95ac6b10265242e04782911215497617a85e2817f379c22480bf0b2a18e492e52b383924672958c5bd0b294a76242929ca55f040420f52ad804e40228d3c461234d28663798a18a14f394c033506388c2418a82cc47b20b112e625c90a7093205b2955c0e918014aa60e481ad04664a82953c09101654a961b48303020218ac73083b71cfe144c951c355083d4a86059801f21494a7e0d6848523f5448e0d6912286270c4c34b529d86ce0c6a94dc62b232538be1b68e2ea533187c28f51ed87de47b294bcafb225232c294ac08f12154a4e1368196a52302a40b9528f8e1641da946c05d0066287c945c3031cd545e61f6810901d201541c18e3900c6003c34986a922f214ac2154f2d86ae0d247965279985e071c57b490788ca241a3e5c7cb029e1f5a86ac0c107a11c9639187250d5a1b6486a80d6a4eb1bc410e49cf93a2273c12e52718b0a0512189c6f5062525861bc8377169d241e4b089070992258a3a6c0ef0e99449e30986250a2a449a929c0e901de2f8a8c9c0290de649c4188462987de0db422486289ca3394483b4e2f8c56464a314c61f1c5d185e30b8628a3c3172c2e785790b0a494a2c6ccab038e30c22c1c5830b1942561d88091015d28661198a18942303bc508429d853a49e493a4fe99faa038a0d4c2af016106760d4819d04b90a7614e9275086e12f423980291fd206fc18580e725151d96083876521292866188830f08c20e9c8f0429d88e610dc93a829d196e285e503821c853b11cc93a8029053a018c34a870b20da31b214ec47324ea039c07780e918ea2f5c6368a171cf63dd416f8a19011e40bc76581050522017c1bd8e5b20da0e9c38491d101661a7c094825d046e0a747de8e912266106c6308025069210cc0c38336a51706ac932528985320392938c4610a3d43560038f269e6717d40c4825c886f10dc9448f33248a32d2799d0d5251210dc014928b1e664a340dc81cf0a3e00a40328e330d261a7c37e924524e236fc21081dd0936085c87784e8a51b06e419e803909e2014c0e792851c92147a945c43700523ccc8c190d4a51310dc5be928916f22e0472b902106ea2dda944cb7906f2395a943c3751ca54a160e7908ca5030d7c20f4bbb86f22eea86ac43721aa49e62399245196d435621b8473177a11cc5d88e5706f20dd45e19021174d3fa603186951fd232da4f7c0e721a91d360748c1c886f27bc21b92790e9a32d293fc107212948f623091548e9b1d3489d8cbe8e9b00a493f9182886f06e40df802905fe10dc91e80e702021d347a48063074e118434986950a3e1a7c37e870b0c420ab4159821703ba36fc83692890162004c029833d24e148f617f9281250a4a1c91e874ca513392427884e9067a126c2109270a50f03bc6585285837e4604315836d22fa11bc23d9173231245341b1835d083e0ec45148f24a50300a48408029037e4a0407480ef17c6281c0478311061e11841d390010a3e038c803c29d016510de239802905fe10dc07381010e9a018c34a870b20da0eac6b8443788e632dc0148437210211cc0778cc0886f0dec014843701d2401a21bc37b20da11cc014870b0e121bcc34f830f074e47445f4808f1cf63dd40598105051a0a7403a8fbd0252106c21b8433195600b4941c33d06614a068c0927f88c249b24f7c9ef16f9448e23f91fa93df06fc2398b7f13de3d24891927d88c246024f7c1bf01d203bc5bd89ed13de2d7c8c0862b06da45f423d8f7d226549ee3068594a4f311cc66552778c560db429245878b0e0ef293ac47316fd448e01480630d2a1c2c34c8dd508c206fc5bf851f0c022dec8918b789faf04147eb5273821e3ef2938c3ab1a8549ae16d8540a4bb183c341474383c649aa239c0830e8606ac239925c98d703cc7444b6d8b9e172c277474388e61d0c3468c3308e600a403286950e161a342a5906d16e2)) (q (ReplayFast.packedGroup 6 0x3a96752851080d3071c034504f83d636da1ffc3ff07fa1202722c5ed0c12413c7224a4b899e053c525465385ca194a711c59f1c463e8a96ad0450d723d4a6fac33b0072014a348c65f0d2129ae1b38a6a834306846fa5221838a48828d4c563235134262b18d0888bf11dc22f4fa1811e3e8221ac2cd08693dc61fb8f70a4370e3c90d51b5806a46d2969c1cb211d43de13690f69deb031c77a4905818a2412540c1ef15011d561b48754a173040485c45138606144a84bd1d7212d4b462fb83649f77041c1d583eb1f754b3e0478fa10b0d403624281b3063a05cc05480529f573eac7d9869320194b3631b853a822304441f68fb4a597023c07892c987f604140704f17806218f41c785410a76077424d8f169d830dec760468b870a015c34f868b00163d4a7edc0391fb53aa60768387020e3aa43498fef0002000c35752c5874e3992961c1bf1cad4b0619d8039036612140298edda26a0c741a48edc9cfb0cfc73e4aab8e162aac38452b783ae3fda946c46f256d117e0a084ad08bd49a62a981e0a44b020462446ef86721bba90ec58f0921484e0eb8520a3bb214c0f65163837e38ca896c3570a393ea61c38fa89deb10cc77a5127838a489288ac1c5243938b6716906ea05b0714641500787d604447da4fe79bd616ec2c783bc9f3347740b64f9581060a72348c6571309118e58c8031156d01a601480688627118c3484069862601a2231c46308ce2bba798c3b721a53ca68bd80ef1f321c7c000869d1fdd242e1ff890a9dd344d419d80391fbe2a7a76fd213072929ae1db8a6b22653b061ca8fe51c793afe08783e908161c5c38f869f0d6e01e410081349d4714741d38f289d3b462420e4e9387f631aa729c38f0a7d28be27d83570072445c5178399066138de1fd805f060a44b2718c1d91fed2aae356869f0ec92a5e02d8ff701fe2a5a552c6a10dfe49a2511c05b21163a8c5114aa38c42405a54fd1351dbe445a54cc10108392a5e893841c952b0db47f34a8d8066458a393c18708ba12da288c1071f790d16033869b0d321c9c6ea83450a2129ae080808f200e3dd2534c083086d294e13f85af0cfa178a525c665024d28ee10c900303311c1e2e384550e0d161e04791b700be15e42c98ddf1d9635a405480cf04ba471409f816f004a16ec74845798af2161a2c9c5930b020ef251cca39130619844dd4a398cd219744c3445f89f2117a517cf9b226928b61f78ee91c6e1b92511c30306ce4042508cf5f00a510d62f78288885f10d42178364941b0db430f9016940703b403149f58b62178a4f9c1ef149d277627b8c9e807f00fc1c6833281af1ab406b49d78b02164c10f8225077a02ca4e3c38f1d2526860e581ad08fe05ca395c4f706da40422c8c083189107be4f981f503de1644624928c8d470174395462983aa0ae22c8c9f30d463a3a1b9c1f5049b01c404341ef849a07bc4f981f5049609042b585570ad20dcc17e8aab154a13dc7188a7506ea2834110821f08060db431589d713b90dce4f985690c420dcc1b6862909ee14742c8847d145d16464f981ef06e618a427b84030ad215ac2c88e31138e287a314c37301f627cc2ab824d13ea280c07480670d2a1c2c4d0862914b926862b485571e822a8a1b9c9f30ad2155c12689a10d3237541b98aa3152a28447a08a5c942303bc0148f9486e727cc2b481ef09ee28341b9837706ea150431e8a991c6229aa506ce531341282e023802493ab00cc6db49a1849a27d44d089f293973a7409a49a183ea019c7a180e714220754816424d849a092c35192c283df09344f981f5049607bc27b856b0ad226844e589dd0c4227545468a2d14a527564f98569145e09344f981f5049607bc27b856b0ad226844e589dd0c42433c0ea81ed07261a8c5118a2d13aa292c50589ef86ea277e7298f4293bb2a9454b8a610c5628b24e5c9a113e615ac12681f5049607bc27b86a30482088410f89cb05fa27a454b836d0c56275e28e89ef0575272e12689f303ea092c0f784f70ad615a44d0830b0b2207b41c989f50d46288c4e38a69245a27724e3c62109ee27d4351836d219e14740ea8461138e0dd472b89cb005645544ef863d08923f741548682938f1a8c4f989d7141a00a479845918b2216045528a8d0c420db4867851d03aa12524d0c9f30ad215ac12681f5049607bc27b81ed072627d43518593049e28e41ca870b0d2a3a1486189e913c218845168a2313aa275c4e383d313be275420185810b260ef422689a0938f428c81b89c6947327cc2b4856b03ea093412581ef13ea1a8c1ba8a390c4228bc126824b03de13dc0f68393145a288c4eb916d1495288e126824b0b26093c5114a39954a408453a4a2d86d211f428e4629a08a18a454f4a23894e3eb476049f58d4609341258241049e27d44e74a0586861c724fac9f303ea06fc81680e70446087c0e08a0513ea287c01485270d2e1bd49654a0186da040431583ef083d27d60ea911493db075423f8ebe8d472a2c4f98a230d4601fc4f646a386ea07d4126824b00e200c40f689f50d461a7c36c8709084241142ab849b0ad628b451c853d0c7a28ea4fac221044a3d4c03a8a0113e94af607e806ea05b092c1208221043e0adc15f862105f927e607e844493eb01d408389f493e7286c96089f913e52a2e02d92be93e727b41bd8a8b13e6) (ReplayFast.packedGroup 6 0x245a4d1c591010d266e2d98061009a225c1528277134608cc812899b1c12071c6f48962a04b018410a89629c130184152899b12c6087c1778a0b199537a6151821f05de282c61c9321263d268e0ad80ef1346071c1198c349347056c44b8cc08b67497c2d9804d04ee09e42f182f10ce6012c02281a309d525766248cdc91a3268c46848a5914a25742038948923b3c4c94a4893923a224a46cc1071465068e11b809b052a0a9c10f85cf22d6061c0d183630bfe3a44720893086c70d8c85741a386c20d6c012415b854a0a541538277043e409405492810b12056c0d1835b07e20fcc1f781b71bd2026c11b931711b20bc45058051009213a47f6802508ba4cca505c4f11b72139a46cd025034610ce1f7845083470a5494a82a7204a02a4152841f069616244db82770866112404d8233034639dc46c8e09008e01440be8a0b1fd24c6446f8f930b1e3f6246cc03311b201f2704c2a7054a409405489b7086609dc22481a31cee3c7420f834b02b6162481382ef22d624c4704502785463fdc04341a385b2068c0904e09809a13b24abd2791939236616b85f488670a9c81280a9054a056c2c489b72502114433a82f10cfa10b42e78fed00a2139a216c23701360a541538277043e4cd47ed90d52625056e04d815a8347020c17e415b84ee0a9c1529025015216240ad85d1219a0a547ba82a3136e068c216932921aa114401c82f10bea2362216c44908660bf416b88d8834709dc15382a5204a02a42c4815b0ba243341198e09052a3dd411b8279204e0a8c7fb90712502087c17c82ef010611448b59335085a24c42ff85951ee224b41a0895682b70a9c1529025015226dc14a815b0b9a4b5c1a691150106068c4df8446a22b09dc81280a905463fdc2e5825904aa173c83882fd0892445296bc277054e409405482a505463fdc0ad85cb04b2173c838841f07de068c88ac233037a24b45228c39153629fc52c89e31c23070491b41a385f211420adc295204a056c16d82a504ee19d417e808301be3c7410f81a31fd20a8c7fb80a920e20134990891712af30e45808891086e03a4602415b846e056a46ccff711b1056e15382a5204a02a42c49071136e4a0444b82a3052a09dc066821f26660c240ad8f751fee4c5c704933505b20b5c17882ef26320fbc022895692c744546fb49578612009403e845d066e24b458089571a62344c6028b9901d24b5a4abcc3912ae30947088d9692af4884234894b12c60f544ab53358612087c8b58ecb02860092704c17d22d60bbc0de458986a24cd20adc5890612163c84b8e0902b64cd61b0841ea6673a0c9895331833e4c82812c2a5054e02a420d4e0986960d440adc04702b5237e119814522552366043804500f9235e70488d701de2b5a46bc0eb1c11225e15182a70a3d0b2e1a5835d0a490a2e165828a912b14cc29888de8f2b1e4c3ca80248987225426188d8912b235c44a84c1112d235e26484cf11ad232629990249137226c02888c8a5df1424977856c911b012c446532f89be09e24cfc59d0b462382463c4d12209231646288c69337266c4614999933e2662951c3710a3926de1a492a2932b262420389949347268c20389b6a65b05042ca491d923a101c494532b86920d34221532985b204920c4c2d7031245aa8fac043071647d2993c9311fd14c96991932514d2347c6988ec11a254c9659c8b4b1d822cb2991c083158229a45cc5321827e05b298fca3122d54a061a7928091232244461814d11454c761a48332a63710dc64d4499a4a20cc41c58498a633111c22853178bc643bc33e841a896b3b5425a48999132134426288969133226426388daa00b148c8c49004937f0b644df48c5912213244625315883e114a989c3a50bfe16527f4c5cd05b645aa6c6c2d70b9e062c8b549bf81be04824cfc4bf0996267a497c461099624ba495c6571255266e44884cf118d26664cd84c51331130e46d84c31131037e7f480de9263061c6c6492f8f86133442f492d925a24c449789bea623101c41b4d8d831a44aa467c54b1b19222e44588cf084a23520c0c18119be152c66a41818ac61534691417d830205f2987cfe520dd40a614190288e5b041c39692b49f6b043c1f48fb4a61b13fc1b2530b8052447a984c0271ca94c1e0159138a27f043c1f4837b0d421c8c89f8078a60b44e4981c00125a9042e1d5810b0729447e0778a04a027447c283c50720253eae1c28faaa603214c80a52ff805203bc7e4434786f6041c3578075001e0d1c350417d82fa009297ec45b0049192e2fb864a940b0eac502902aa5cb0db41f7861f152a10741d392e480d311a40344dcd80ba0e4c6e6440f881e0e527fec34f1ff94bee2cf8fa324f73e7c3a4446f88de3cbc30c847b0a3d11be290852308f611bc93d52f99846043c5b1472587da04241be872504054bde22d814491ff10cc7c448e791ce14cc47f52f58b1e15f41de492f898e24ba979c10f020e3082496c4d1098a132c49652f189b6389a2b7c52f0add0cb672f8025065a03241e8456f865215bc977c73d0ed54bb60a78c38a5d703f495d4f6386063f147b14a1586f62852974cfbd25cf1ae483b52e581ce1d02971c1c71ca94b8627b838f1e414b7e2a0853b031612da96ec369222d4b6e7cd831aa5b303a4396869320fd384608480e91c2241fa96bc0311eb1)))) (q (q (q (ReplayFast.packedGroup 6 0x9dc0ad809b0152012c44885bd05460a9c10f82cd05de00dc02684ef16da45ac44a8ecb030e00941b183510632148c1444037852a0a9413b815b0136087c15382a30b7a2244023804b01520b3404189bf009a0bbc2de817d006e014444b845708b6063a0bec5bd05460a9414a82a71fd245ac2e885cf088205f4445891b15350b3617e8e41008a094412a889525ee0092023c04b008d01261fd9294808f011c054815b0b7a0a8c15282a704660b3402482d108a6114494089b70b120fbc80f849706120bc622d912a85a3462498a836d08a505f62e7858516da246c452817d09210b3615182a7054a056c2de8891015208cc166804708a50b369408e61219e0a268e78492834703bc70b418986060d2c291849682fb462494a88d702eb4a04867405185ae084417e40478152224415182950caa0be433a81a30512011c203804b00a2173c0ba890312a6253c49d894d21ee0b3429790e50e8d05d620382a3052a0a9c2868189148e03ac8c4929513ed014602581a30512011c203867505e21954054889105460a548b5817502fa14340c480eb00a2243c4ba90f704da134470d405185a216644d68051203a269c36f8d8d0ece39744b542d18bda1824722875d059a1d2c4d690f71245062610281fb1246243c4848d8d0a8614bc48f417d9206254c4a7893b21ee09b426885eb0b320b343a3874f0e921d8c36287050652066c2a6860880a30b34297901d0dc64062023c2f101520a9c028883d107e0624490809b02fa45ac2c2804711bd062615380a90caa0a24028829512ee19d44d7842d0d7e22444d582a312a20bc4102826d09a2066c0ba817922d6173c4d440518cea195444882a3052a0a9c0c4893d12f625f402882d1122101461538295031201444b941898cea0bc417c8891054e10d44e2818922d617441ea89b483130964153886f10e20a8c4b28277013624c40be8189138624d429e896f0a62081464744358512068c33a82f10caa0b342f784350e8e1b2419487670dbe03ac80e46c991220a9c299852f0d92230c4b68d8d13811b2615382770d92012c49946c9843e36346dc890c886b1b743b188e685130a9c14a82a50546224405486550cea1b2414488ab115a22bc2cc85ed059a10d43a3876306523974297889f1b1a22a221ac8ab118e2232144c435054e0a5415282a3112202a432a86750d921d5c47282890e8e228444d42898bde0b3436e876305120ca4459852f1b1a23723abc5ed0a1a18244cf8599119510d61538295054a0a8c44880a90caa19d4364875d0eae1d7c3a586dd0e7a10d40c8888f114217b487b82891162363444c889c914319540548891054a0a9c47088c31199227610290f70a1a236c471852f0ad9223e45590f7115910d63ab86dd054e0a5415282a3112202a432a86750d92012c21a46c9914222ec45e88b7117214342f5899f0c121d743a590f7111e014445a4435886a2272144c2c905110b4610284d104da230c3a3874f0d921b1416889671b1a25e4476c17903350b46102853302ee0b440f048e7854e0b342f7828b203a435c19480d308464ca44738d8d0a5e23f2461c59d118d10b62f786dd0ec60a2c80e90d711e6034c21193288347068c119867505e202a40ad85bd05460a9415392810892433c216858509223aac24b442d854e0a942c489b7250208cc04d815b0b7a09dc10f93351d0610b424841a38466026c33a82f105f202a4448815b0b7a09dc026804b008a39040d184ef12362a3c99a8897892a443418c4895a19a225a448c8910cfa3c72448c233013602a40ad932f0b7a172c15182a5052a0a9c13b821f083609e478e8def09a60be417886731c824cd448e88a51122229c57e88c303ba14f448081ff17ea33f4074889491871f3c0c48936914f2bf464381c1186922969758445092d228e16d864e83130b5c0c485f4912f0c0c184834b200a125a449c2db0ce60bf22d9c5f91b91056e05482a3054a0134119889300b601bc1a5815b009616cc2768f93008a44aa0adc893010a0a94476804d054e056c448c9951181056e13b815b05460a94449806f069a228c17e867d112e229414a929511da013418e82330096245c61c8891114e492c0758c24914f03ac60248a5854a23b402682a71185228e1788452912723b402682331146056c44b82a3054a0a9c13b821f0096224c468845311a20be4178867d122e282c5898b531872070c4a2894b080e229a449c2770466012c476804d063a228c0ad889705460a94153821f114a2b8c590905b1126114c178867d1415229644b82331146250c1894893914a053444949438096013444b89a324be13c2461c8c31316101c4ce48ed9bee026c451804d02b6225c15182a5052a38244a18b4500de48941a689bf176a4a5460e810711d9250e451815b12860be40428b490abe2cd24a1c2a302b601346fb89430466266a704c04d063a056c64b4df7809a0c74119815b112e325c6608469186937a66fb81c315bd266e64381c31869228e025804d0136266c2d9806102b60a8c152829504ee087c6f482ef1416245c70488d71145382604180de9bd3013418e82330136266c0ad889705460a9413b88a301de37a481291e1046e01841528295043e021c4d1805d1c124aaa812c23701360184152829504ee087c54788d700be3826887891d05b24cd26f4c04d0b66) (ReplayFast.packedGroup 6 0xd6c1a98fb116a22cfc4cdc45312d50a7e4e088b9053e2d244cd83ab060a2ccc18183070042114c4e18837104e2b741de80f323850a7e08088b913820a7c56e8309060e27ac4f4861706960d6c20f83a7060a2ccc4cd89c3967e41dc38587090de61a7c187851100562b1c57981d50b210a7e1848307117227044f589e90c2e0d6c1a5841d060a2ccc14f810508a22cfc4e292e9158d27064e089c3074e0d6c010929501e60a6c05949c3a2c6266a4e0c9c1138606fc4cd905f0d2a1c2c83b8c18938306fc4cd905f0d2e1bd488989e1138627040df899b20be1a54385835b0696164483b8a89150e22bc9578d7493c3266c4e180e91e75271608c829e93870c1453b8a75037e266c1ad834b06120c1c71983a71386355c30b92ae938745bc4cd49c1860a27045d58d4d037e49144cd49c1970606fc4cd905f0d261a7c0148f511f7a04145f6829f86b60a7a4bdc30311722c945318a61069603bc07489c11a5e3024748897b077244ca4e0c30311722c941ae834b06a6039c0748e95181126d626284c70f8526be26887c0935b060c25d48b9917232ea45dc7bf09a2217a45cc8b919220d2c45d49ab903a1ddc1ec8812932b173c12a82590b9a39ba45cc557132a158c0f78303135622e46a049ab860a32bc1ba8557132a158c0fa81ef06ba0d4c45c8c491b4a2f144d4c3951e561c224d3cf2b1fad26561ae83531329267e89c8b48933b4a1c293499b8606328245bc35d0696073c45b4995a0922ab24c8c30506060d024c5c825219a1de24becaa90c2d25ee1848303060e2984531861692f316d4247485790ae21241eb878490af0f541ed877c8013003400486ab0d3e215a4bbc39100ba0fe4986415b86d2056a0afc15f004925d61238e3a92df00e494148e18202238214fc02101c20a7c072496d88fe122c58f8461167225b4560896f168625ce1d58a07061925be1bd906d0e161c24379869f062200040aa807524162b5a4b6c47f13c611dc24489e108c2122c4b68b431d0601c402e8b3926462c4c4b7847f09162c7c038932313c611dc24489e108c225b45a18e830e161c2437986fd06220c34000897308fe2c4c59c855716a925ce019836d00ba2ce49638dcd165a0d041ba8e73064a17941ea882e92df41dc2ab8b2d258e2d524b6cb1f1672100c1d5830d0dee1bd46ea870d208a0e545a583430816039c7e688d692d743148364857820e215a4b3c565192125960c58e050a75258e1fb909c92bf0fe484e495392be19744ad495184a212dc429494d91860da418d45d986124bf22b9c039031a12da287c3391dc508ee22a87350aee08ec2ec44cf84d236ac49a446d829a143c2d084cf0b361d3c3a487150e0a11b42b9910692973854162494583a611124a1c7ed0cca1faa049d0bf003e46da01ac05f006a024a49ec39b07791b8e13e82d70dc60974060844692670cfc19d84b6841b0b5c10682fc843316940a58219200624ca49dc67d22611b2610c86c9136524de3688218926b199c10482ec858b0b14176493383ee43d2498c041066d248e7b4807c84cb0994879492184fe27d248fc0210159062e29d818b0a8124761b4848b0a41245648a84c7132124461b492da8e531c9c25b8309004914ae1f4837b00ae44fc81c852d0a5601e4394842a921f13dc29d490d817a4ca2484c3b107723ada481c1df193d24064808963160524064b18de891fb13dc1b6839320923a447418dcc91e7232c6e648e783aa147a0bac62b02e92396448928091c70fcc2f9841e82eb433c448817491c308cc8f188b491bf18543138efd09160ecc99688b491bb118494248db9bb24484838432f8ba2173c19748d5937626f43328986875f3a0c1d78e9b203d234e1238243025123363158174835306a405748cb87e20d841aa928c91873f1497048bd87de112451684169177073495e48b986ba0d2c0ec88b7915e148a45ac1d5220522ce07e90b691630d74184830706a6120c26a92cd0b29186630686191d2122be30a86271d2103de07b9172915b05dc0ff929291570dec8b8807491530dec89c839500023ad2452c3fb01c11c3e1f4870e9143016c1b58ee8913f00e419e8052913b0ffc7f8489b8ce6193206bc0d70d41225e048889691330f1419b4897820208cc1d880b2912b234c32f88d491230d7c7a78f7c911f1124972488d80b60cb2021c04309620cca445c3b7152921be19f929c83a307447fb483d89ee45f238ec02901da0fac38e48358c2a16523cbc4f7089a271c229466b8cd640522f0c27f0bc11d7e13f867d13e91d5e16d8ebc8dc70b8c8dc46df8b6244c2064c0c920ad1b4e05d80368d931c5436946c787323f62325c64b1c3a148a2f7c1d9020618ac74e4589846602c222dc37b06f22b12220c413077910d620883bc885b3cac3494407897a10da1b1c3e91de1089611283e914f50bc6363875122090b461338e22859b16443518a4e844b088411283e707d642244fd427783de289a0bec3391dc60d3c27f831906360e64240415b890e3d8a01bc233006d011e64081c515ed00de0be803705f2011c0ad85bd05460a9415380a920ba0a24166804504ed0b363cb8835114e1f4a144c30906ba062213bc15b0136009422d80a9006e16f4025804d112e011c44882a70cfe4c9c277417d82b616f415182a500b601bc022834b04660bc445240378466)) (q (ReplayFast.packedGroup 6 0x53c364414d8a9220cc2aa827f1126053407e87cc829b15542d3827f1126172c13b88b7042a09fc106801700a6020c49d8f1d1bba014410985af02e612f410c87cf053a1edc284814d15dd08663f387bf0fae1fe413182188b4f209c2aa827f0a92216c449827705b6172c1ae835b060e0d4c18285a71bca41ec2f184d90af6228c326843f0a7e02f43a145a78aaa09fc4fa80210b4e1fdc15280ae8b4f089c13045558b4e0aec3bb87f10b4a0a7c407899109ca137c25e84d90f66206440d8263029e05e428484550e02155478847779e3a169e4b5829e8a930a7c2a485a68e670f6c3c345a78cba19644354549853e15242d388b90eee3c7440187ff0b56379452987331061200e32c829e8e67139426c87328eef196441f4733853e196443087ff0f8a219c131814f0a5e18d449b87328b4f196442c454985760a7c32c881e85771ddc40182bb1062137c4c842bb90060a7c43082bb117220fc2d388311322139425e84d90f8a3c744338269041205e43ff8455029e065c38085490d7d22e601086df13ea104c72748038cce0a7a209c303060e104c4a1477791720a7a15dc66710b1035640180e706b60d2c18180d518020aec20f812b01521dda332c35b0042038c33280e0943f17342f889fb84ee3a424f0c5b706060c1c1de46618cc2216a4ebc83710aa0f6c1ea877f219a210a4e2c307060a293a0e1c1c312fb0214640497b8b7a125a2a4c7310a9218d24a1c5b1077924be18483030b5e125a106c29f060608342af8c94841b08342d448bb85ae49aa457c5090fad1f361a5821300dd1f2e3ee878d8cc61f6a332c4390dad16a61818c9c88d724bc45d423586120c0c0118493091e08d40b54431808e3272106c9fb0606083464d424b860630ba106c35d0696083428e8431138a0c1c235824b0b5225f4712424b8862271412582fc8b530d741a58523052e0d6c70585fe88d70d741a585230862008413e8273055202b2106c46b14ee10c42d4820d040a07fc02887c888d70aac218c5a908d608340c8829f06061e34218866512f617344b581ff0aaa22bc28c87e324322972332c5cb0606287c2358431053e0d741a586650a3910c64fd829f0606296452b88af086225aa3c6c5a908d6083410287cc8e5f1f2c0a5814d0ff116a618185a88ccb203c26f896a88d70c0c23585a9938a3202235c2eb053d10c61ae834b06120c0c291851d03aa27a2130c02101610836397820d0b5a172c1ae834b06120c0c183801d06a600846e28f1d1c92090473c91d8841b10c4397866513f6140c14f835d06960c24182878d041a36c429082b10cd2217c43287fd08aa09842d4846a841b0a7c106897a8f1b083414f897b0e5e278421889c5053e0c0c18385cd0be238941758a3c886308343d9872f053e10c44eb897a8863083439787b30cca0b9480a843113ae2072218c303060e205c218881307aa204421ac5b708691cbe10689e1053e2a1c106829f0f1a1eca332c20d053e19943d9872f0f1b199c3e2472f853e0834332878d0b961cba3c6c7b30cd21f0a332c20d13c20a7c33287e30f1a298c4a1478d853e19843f785cd0e5f09dc4574665841a0a7c181866514f625ec2e58a1e8ccb08344f089c5053e0c0c00b83530f1a298c481807d151e1994435865f10b241a44384665853e1cbc332865b20d221b2547c29f103e207432b882120d2205a543c96b14c70d741a584e10a39240e5ba89031901275e1418dc4841b008453189d7150e0a5c1ad82a901c607644e2830315ee08345ef478d86ba0d2c1a9853f09ae1472106c27b0606005c1a982fd041a03a416c878d00fa041c5ba4a8786ba0d2c29149d7855a18ac181897d13ae22ba531ca870f8e298c14f865d21de1f0a543ca6314f70c0c2e68a1f943e22ba53bc249048222ba531c9c514c60a7a53ac3d90edd298e3e286630cb21f0c3e3827f1125298653087c48e5f199442a446b88d61cbc347822894c3198c3e149e193f62782527c4310795282e43284cb10b926be4d7886493f70a7c4e283030ace159466a49f78b9a17c474849eb809a02c24a1c9430fc527a62d7849493c71fac33187ec93c30c0c64d49c592fa09dc45b49c390aa198c42c497d860628824bdc97b0cc219a4436497b9042197440e496b9172207c331881c917319a4333886a916b19a442a44c1821e36f2165c0ef20250a7e1828caf19760b2c4b58029004607bc1ba902b0982324472b81c1038a41dc3858e5b0d2a1bcc1d385270622039c230829f1b2622d463c429f853e0d6c1a58309060e107c8c0897c898325ac1658303060a020c21b84bd068222e44178375005241dc38587091cb61bcc37e83d506221304191496b86060b2c1ad83531a4a0dd41ca870b0e121a5434f897b01062e7c7d88fbd0a2234dc0828c0912d639ec229497b86060a7c011801700420c146488f4318b642944bd81b30682209c86c8794938309ec02848b9802e37746f18052859722e44e08add06062c9459f90770e161c24379869f0a222b1c2c889c316920eac16549c3860622e459289eb13d20a7c1ae835b06960c241838617020249dc8d3841e938322e44e18ac713823fd459f49c3938222e44f589e906ba0d6c1a5801d06a6459c22890b8938322e41818b2516920eac4e08ac705970a7c18183070b22114c41b83bd0b6e16ec16549c19172) (ReplayFast.packedGroup 6 0x54461c44c5915e1a1414f43298f860b443d742ed89e21f9c27342c5906e1efa141c309060e22da140c303060e481a13ac50d0fb509ae2cc826b24f6170a107c59904d6252c2e141f18b6a27da0bdc82703e20a0c417817b041e09ac1378267101e1de43f980a9006e208c06083d51049083e41788330cba0a7c236820f101e19ec41885990bd6170c3a487050c1214343e782a30e01083e41788330cba0a7c23682e90d0216743a487510da23834163865d05da081c3e782b10fe6167c114417b83e20a0c417846d0652195433686751062203c2cc826b0b861d243a886d11c1a083c0bd827505021fcc1328778841f07d410782c50fc911b61848305097a1314713882a82f707c40258283105e07c41948675101e09ac33688310b3219542b6882302f612f42e1874f0e7a166c414850908d9166e141882f03e20ca433688310b3219d4407826b0caa12f42e187511c1a1d243828309060e16ec6fd88050bda199430482070a061f3c449870082f720c42cc835d06960c2418183051c4e20ac26285c30e8e1d3c398871502f620a42dd8deb092a0594291417b860a0c24713882b0a1205ec4d987e5028e48322b6c77907b620ba236c309060a12f42738db10fce1f9429482010ad90ca614f8669101e085413d8e0a85070a0c419867102962324418428383e20a0c19488310cee3712194c1f1029a20ac2978601029619642f585b30cfa20a440785090b420b1c80c8f9f0ecd07c618287b703e220bc23688310296195433e8671101e20cc13482090bd60b1c19484c9103620ac29784c702f215bc80c8d6320ee1da43b5870b0d861cf437981971ba615b2194c1f1105e11b4418814b0cfa203c3388833058e17ac3db820904d2195449a86e70ec6397419487e50a5e1b04415446d83e220bc01091510cee22e492d80b083e31edc01185d309a207c4278882908da20c42cd829f0cd2203c15387f302de4bb22cdc6550cda166c41984c90e8e18d4415446d905213441ae834b0c02052c33190f70a1214743a88e0d0f2a19d44078a4b08da1b243f987cf053620123cac8330992206c415852f1b4107c60f8829f0296197441888330b5716d450f41f18f6e174c32a85ab101e19ec33a88311066166487b85eb0e8e1d243b187051cba07c43f2448f85a6109487141f185ae08444188023002e008430485030a1a31244d187cf00d607c43ca85bb2036208a0f8c3090606123c27781ed095207c22d5c6550f6e09b426882090b5620c43368833058e3fec2cec5c30b3a10d441145ab85d209b42e98309060e180487b87f70d021d243a886d11c1a1b2440285fb1bf61fe42dd87f30b56208a220c303060e16ec220493787aa0f6c4c548c98b5a27dc12090ca8faf0c2418287d6916f087c2dc8594916b1f344f087768fc30c2418288c906521f84294852f1b5e1fea457c8b5102d19863308816886b0c0c18384348dc316dc4fb44c986120c1440d84b285e314cc370419b84da05e426482f1033518d6398852f0c6922b618183070b7e0ef244dc509107d224e0b4880290e331245c840e386ba0d6c1a58309060e0d4c01080e31d2a0a5c3fb859490d30aa442d486180523e0a42dc35d0696148c11a4855936a26ba41bc5090f89206e1ae801d002e0d4c010830503161ca429d480386120c0c4bd47f986120c1c10f92b08fef172c2e686808fe3217c3c083d910891fa650584bf098a217a2d9c4e10b651f9e184830513591f5e0c184dd096d1dde4218777106d1e363e6877f8efe1e3442147cd86b60c1c1a9830507960f3c06384428f9716942cc87fc8f1b0f6442a477787ae1dfa15dc2bb0296207a2a4c14b0a9221c22d9c35d06960c2418185b30b5e0594291848e8eab1cbc45787dc8e5f143428588608e03052c32a882f0dd70b443f946e18a6221a2366c52f0fd108f613486cd0dd61b2411e880d0336384c87b46c984d21b2211ec269047a24d236ec81d10361b3e13690f702f2386a366c74b0d8643dc0cd817910c91b2616189348d8312f40a5865506120c146d784d30a5220a497783288ccb0b0c17645b386120c0c4f441ff849e07fa004c0e9001116ae2d582288b4f1344456457b839e43422aac5cd0b6512661b8912486fb00e424c420386fa080a272c02906210b261b48fea834307a40d040438716010a0a5c60102950a66825875485170dc454b426387023c5a12fc38b136108661f8915e807b0d3c5174015807a00520ffc247249d07ce19f900c82ef03ac7dd414f889228b20a6c309060a4bc20a5c29f029a270c14f86630aaa0a7c2a4814d029e0b6c0a589e302ee0bf4122827b03fe0c2418284bd136a12dc432417783ea0a7c0a6814b13c615240a7855506ba0d2c10982150f1a148c3e1850d02ee086440682c903e61b8465b86cd24d1052e2aa8211029a155414f8549029e0b6c17e82730ffa169418283091b62219413d8a6102f209f43c289b504be25d40108a3b02961f2c15482970f3620342f682650d9e1b7414587a700f626fa0ffc14d0aaa0a7c2a4814f05b60bf413987fd04fa1e1413d8a6104be07fc0bb819b0d821b44132421985b617ec14982990cc9053e331886c829b155413f854906ba0d4c0a6899109ca136426f8f1d0bc6165c2bd814f05b6226c028853e82a31cbc3df87af02a21eaa0a7c7c710d2218c400850904c6))) (q (q (ReplayFast.packedGroup 6 0xf2c22485911aa635c45da83ada61e41da11dc3ad07520eac16180770b6612f405c8241027a0aec32a884b108a21342e285eb02f6181c26c875d108e14bc11d45bf874e041416185b3048204f415d80770bb60d2c1ae80b90a3a1fdc1ad8309060e008434184171bf603941d58a91183a3a4431c81091b0d0b761d58397074e041416185b3048204f415d80770bb60d2c1ae80b90a3a1fdc1a982dd0ce205ec26c804d0a762a0474885e907ae0eb43b787830f121e04170c52f146e1c1a16ec3bf058609041a5835d017214741ad8353060a105c21f8d530786361a161c733048216cc09e82bb00ee176c3fb8303060e0d4c18282c307960f3c12780c71d2218e474083bd05ba11cc0428afd05c20eac44d42e1817204f440c8781025e1e9216ec0b904821d5418383050b6604f415d807705860f3c1ae85db0fee093c74883cb0c720d4c18180c71d020ef41a5851d134601ac8e842c584160b72161c2e1058602e409e850910310b0e17082c5048204f415d85b300ee176c05c8309060e16fc16382c30a12218c6fd8808858b02e412082c48b7f02e4170873d041216cc120813d057601dc2ed84bd0fee02e432a835d06060c1c1a9830504ee3a442f48509108a0f5c0bd884f10720c3426c8671077a1bd442e853b10c61124386856f0e420e52170c241027a01dc40f878710960f5c42c883f0262104c3ce40778172090409e82bb02f61a1c340804d138a1fc417085090b6602e4274849b02f6090409e82bb0d0e1a044e2804d00ee16fc2e490770e161bcc42b830e8b9305ec120813d05761a1c34089c5009a0d2c1ae80b90a3a16445d888571dde10822dfc5b300ee02e4274849b04820d2c1ae851d000200a40158549167622cc636454986ea080683b8fe5045501de0bd8241027a0aec3438681138a01341a5835d017214741828d490b222e9c1bd906d0e161c24379869f0a92215c1878e5b00022cbc03b8085040233a2170c241027a0aec340817b0d0e2714026878c853f35845de8d971d8235f20cccd771a923ec45d840b9861202e42dd8307053e37ec2d984bd048204f415d817b009a138c26f84d50d0e27141708549047a06643e14549827a26aa11ec20904790b86120878c853f16cc120813d05760a7c340414b8412204205cc241027a0aec3fb85b306120c1c0bd84e309be13543438681009a27142e485490b7a1fe46fd85e90c72052c37382e1103a1f0c3c28849101a219413480b904361b2416181791b810b8644985030b6609040bd84e3097a04f415d865505c209ac3d942e18b32224c28182410b6612f409e82bb0caa44143a4870521fa181a0a5c2410a920c242de835d02950886170822106ba008c00b8353004214fc0c78dfd1df5152601089eb02f509961ae83090546052e1198188827b090409e817b0cc20084132859306960d7412086610b7e16ec28e813d04ca15240a582a90c12085410892588c13008c154817101fa24043ea45bf8482198409e8549029616fc33f85cd06b60d2c1818307060a0ef420e80a704ee3a4431c83cb0efd16fe09e866104820d6c1a58303060e16c42b8ca990779152609e84a184822162247c307060a10ec1e5426586b60d2c113c0ab083a22b209ec66104820c1c182875f02f6013413288ad027a21ac3c383d9109627141e584490a9104f6330875f02f60994456840306060c141a0804f097a0c1c0a5867508920f2c09e886d0f86212411387670ed21c1439a848f0ae2168442f84d510ca14bc0bc84a0891f052c33a886d0bd61954305422782961954247413d8cc205ec183830504ca22b40a584490796013c026813d033329d43dd413d8b3219840bd8307060a0994456814b08920f2c33a8655080616fc113821f04820c0c1a0804f097a013413690f70e8e1d3c3a487310d8a1c14370846109aa04f41ec910b052a1dd209ec84d108e14bc0bc88ed03321284102813d1b95099612086610ebe05ec027804d0f2a052c3e586550cea099440087730f5e1ff42f588c707b21d1c3fa87631dea1f8416987a084cb0904330875f02f61e540a58675029619543e5804d0f3221b43c285eb04ca1a3c3b086090c161424201828110bd1e660a5865506060c141a084bd05a11e561818305068212f4026875f10d61e1c3ff83d9109627142a4865505a1123e72e848f0fd61e9c108807b0246021c15190ba8dc30d741ad8fed0dc11e36425886b07b21e1a3b8c6391c491d4644d88388e7b14243c04733809a05ea373c2410dce21aa2b6c6351995124e1819165092615b238ac85926221e62330c17b009a1982380c7d107b61dc2373c733107d1b8674882950bfd19860108dfe8c6b0c2418287e91c4e11aa20ac309060625e2159c81704121ef214fc4df02f5090612082b3082a18d4330829e8c6b1054159924306120c1c13b861c882b0ab40bd8021082a013431a85cb015a0a0c3078f1c8c6b0acc0bd804d04821e3220ac17b009a0acc12088b485670084159817b009a10d405742b3856618d420a817b009a00844f080b08cf70c0c1828341009e13a232ec309060648aa31ac17b0b6b00842c9c04d015909060bd8303060a16d4370824f048238d402690cb0b2610443bf45b582f601342e685f1050609822d9c99102f510f61ad83530c7210f22cec78f04121e4213ac27510d5166e12a82fc8adb) (ReplayFast.packedGroup 6 0xbec3ef824b0d7e097405b8574832f065c00e820d03360be4343419b80ee01340cb81f5136a070c281849b003a083432a82811126082c10986810fee0a1c4e2822103361f0c3e287b3041e1eb20cdc49b003a083432a82a510d61ffc2cf819a854b08f436e428182f61f6c3ee86cf0f55065e0e1850300ee0c241818021032e125c40185bb13d5065e4da81c30a0605ec24d8077003a08341818147027a1f6c3ee885b0f56062487b817904da1d3c36281970a9a092c4588180827b140c03b801d041a0d741818353112604f40c0904911620a0429f4295809e01da140c50300ee0074181804f1a3e124c2b1820b19b504c600e820d06060c1c2db81310779092e00e835d06060d4c8248a5e8387126c33d807682f701dc01181bf02f6090413a804f02da007418189570386092a13ac01d0b5109be13b819084d30074106830906060c1c52c8a570c3909061ae834b0a4105ee0df835d069605ec291821b02f5066600e820d06120c1c6fd82950d01064600e820d06120c0c1838a210c3905ee0df817b0332064401190a4833305ec18483030cba125c4018597033206fc00e830304ea420c3fe4199840a007410686550335062618483030b0249bc24b417b837e01dc00e835d06120c0c0bd8199048209a42c08a570312138c937426980ee013c0cc817b003a083432a87c304d2200c194426984821f14286801d0606296c0df823500ee083432a834b22ca22c43fc8d3f0bd214c413587ad0f660844152806f086109060df849b00ee00741ae830306a6105432e84e324de07c429d87c70a5e327a0ccc17b037e01dc00e820d06ba0d2c18185230332138c52b8a590c3106661ae834b037e148c09e849b003a08341ae830306a607c430c853b03321f1a10dc01d0c4208320bdc1bf02f60074106835d069643420bdc4bd037e01dc0278234829b03bc260414b85e21b343f7407780ee208c0a58827003a083432a835d06a619f43388677101e20cc41882c7029a37bc3db8209043620ac29d852f098e40643b5817b21fd086e26984c8829b00741068677106219c441985eb0cfa203c163835d06960c0c1a9851d1052142410d8d39048205343db82090d821f942a085331a7d0906419801d06ba0c0c1a9882b0a7614bc69f421b897a12fc264882a829724dc41741318c1e3a4205cc10f0a5501de09880b900ee100c00e820d0caa0d6c1a580170436052c09e8e911bde17a430780530f6e20c405480a70fe610742d2875f0ce2203c41982c7099d04c605c8077003a08341ae8303060a3c1c10d8131027a3a4468a8241104a0f0c69984490879090600e820d060e0d4c18283cb079e031c31c8e8084771cf43c340b98b7616c405c417b803a0c0c281850d030224bc0e487ce8297086c03b813d1d22052c0bd421b803a0d7418183530b9e1734824882b106606662978a5e82f720bc201801d041a19542f4860f10621664303875d0e9643dc3db846d0b863e8c13787f301521de20a5c07702961044413414b905e0c0c18485031bd612f400e820d0caa20c428687cf11261baa09ec01d060627ca05cc077003a0c0c05c813d0c6a2964098413d817201dc27385cf0263007410683031052142441885b70c1e27cc74840b980ee0074106835d1e0e0c0c18383051a2a20bc41484cb1a720bb40a783cb234234ca03bc01d041a1954181830705020ef445685b1105e20a43f984cb05a101d643385310fd9007600e804f02f50076399813d04820aec03a8683058616cc03b85db06960d7405c851d0fee0c1c1828a811d2218e41e58777048204f415d85b300ee176c183807506960d743fb835b060600741a990b9077901d613482c30b66090409e82bb00ee176c2e9834b06ba02e428e8303060e0d4c182867102620e9c1de844902f6164426c853b0e42052c1ca870b0e121c34379869f0db60c3c1ee800100ea2e9c1e18bb882970c140cc41318e66090409e82bb00ee19c409885b306ba02e41a9814b0ef21e1c3c487810ef613642f585a3075214ec17087828297090409e82bb00ee19c40988269058616cc25e834b06ba02e428e865506a60c1410d883f0296204442085eb058e05ec26c85910a7620ec297856f17864ba46b3421b87ae08ea098c269060a1e7c10d88ff0f7604c43dc817b009a0f5c3b74131827a01dc10d87b30e66104c3b781310f1d086e12087c501721efc2d082690f3e04f42d982bb00ee176c1a5865506b60c24181830702f61a0c26c8dfb091e1f043d887bb0b8e115410d85ed22121d742bb83970ae21ee2134c2d3056609a43de42b385a604f440b426985a604f415982690612090409e82bb0b6601dc2ed830705a61a0c6fd82c30fee195413b8e910bd2201c25084250cca168437644258172213a16ec639079e093c74842d385ba0b0c2d98241027a0aec03b85db097a0d2c1ae80b90a3a1fdc32a8303060e0c14338817b09b201345408e910b7e17a416984250796108c2248633077a1da43dc814b102220ec361826911d9109609e842502f60134409812f0ef91096120813d057601dc338835b06a604141df8447058616cc1a5835d01721474182817b0b221364026853b0b7e10946ad8d9d1aee2ee429985c5a01641da2dfc13d104204bc3c442dd85ba16fc11dc241027a0aec03b867105860d2c1ae80b90a3a0c1c18283ab0476)) (q (ReplayFast.packedGroup 6 0x861c0802f1f7a36fc086823e803b0cec83e4017804201dc00e820d06ba0d2c181830706a60c1413780230ce20d0426f84d90a3a14ec03584230796005c68a8d3f0786211c297884c802f01ac00e820d0042008c1ae867106a601dc18183050682136429d80170786345c2a58d0c80d70074106802100460d74338835300ee0c0c182834109b214ec2ed830700ea01ac1de84491a6a152c68e406b80d6008403b8303060a0d0426f826f009a01d411d83d70ea101d603583bf003a0834010802306ba19c41a9807706060c141a084d90a760d2c13784df0a3a0d6c68a8d331a7e34841bf844702960bc41ca807b0e1226945cd406b803a0834010802306ba19c41a9807706060c141a084d90a760d2c13784df0a3a005c68a8d331a7e34841bf8449016e0e546958b210e161c2407786950dfa472c0314017803a0834010802306ba19c41a9807706060c141a084d90a76176c26f826f0b960d6c18380170eaa01ac47f83cf049e095c74885ff058a052c03e8d17173a0eb4691406b804201dc18183050682137c137806a804709bc0108077003a08341ae834b060605e426f85db0a3a038c03a8d3304de008a03ac34b06ba008403b817904de137c28e801d06060c1403a83c30046345203ac01d041a00840bc85db00ea210a071c0750042172c00e820d087a27ea03ac0210b9600741068307060a0f2c16e87cc80d7212c284884480472164284884e804301dc1ae834b06060c14011806b0042147426a8340804301ac010801d041a1a1c03a8077009a1e0c432802100d600741068681138a0f64423406b80ea01ac428807500d62194011801d041a0c0c21a89f3107618642e883d5108d01ae011801d041a0c0c2e789f30c31008600e820d00421884011402180ee04c4010804f10a90086010834b06ba008c28e806b01c601dc3eb8869031d04c6010834b06ba008c00e820d0a3a01ac07186750b9a01dc1ad830906060c1452b81310fae12cc31b8e910302105c69488690e2904c603a8865003a083432a802300d61fec7d187490da2099c43385990451038e011850300ea01dc00e820d0caa0c2418384bd08f613546fd886510ce1fec40585ed25f5008603b804d00460084035c35d06960a8c291402180460074106835d06960084130851d0cfe1104056402380ea01dc03580e30046138c3eb87d910ba142c13a402381c601ac03a8077004613540c487d904ea14340c88866804701ac011875504e9008e0718fed003a083418483070046087c30e402380d6008c0b6801d0606054461740e380d60074106830906060c1414a823508d615b40718a5909261d5425984c90c6e0a0a071c07500d61f6431a856d04d21cba06acfb118a901ae09881bf003a0c0c18280e301ce01ac09e816916320dd406a813101c601ac182801d060606fc073813d02d22c6403a842102f62ada0b4c0e7003a0c0c18280670d2a1c2c83b906d1726158c0418cd2827b007418183051a2a2c841ba90a681c701dc02680e3123d04c6071807700420134056807706060c141a084bd003a01d40df8d2102622c6c026804f01c63434184802101ce019c34986fd08422e5404180b102d213542dd813d092d05a60118e42826301d40cb40e382620c0c00e830500ee224c0b48d0d00ea065c58d81990d261bf42108b950106335433d87d7003a0c0c528821f041a0c24183861d05460abc11b80e30b3a03a45ff4199803a0c0c807823318a1065e182801d06063434106835d010a01fc66a8b9508423ec43818d1d0d4e098c6a28d22826305a4449807706060c141a0867b0b9e1374098808500fe01d400e8303032e0dd41ca87090dfa10842b18b84832f007418183050ac6334a098c1bf003a08341818305032e2c64098819906ee0dec6888b930892020c15782a31a1e334c077859c8333007418183051caa009c1198c4e832f06fc03a8375040200041ba801d06060c1472a846302f7020c2b18b088263087c1ad834b13ae04c41134169837e01d400e8303060a34546908375016e2c840b4822b000239520b4c303003a0c1468a837501ab1b6488d40b786060c1400e8d15041a0d74042807f19ba2e6c7d885571a66098c69f4075833607c41ae834b0a46070c1a5835d03e214740b4820f0ff217a403b85bd06120c0c24a84e3043e0074106835b004215ec0cc82a3055e4aec07185ff0d0e271431b8639009a02bc0cb80b7038600741818305115a100c043807519be345c0bd8d3480eb07c400e807500f6084c09680d480eb14c40f8849b0f5a01d411e87e2842707c424d87a90f4608f43cf40b783e202dc00e820d0caa1e6c3c8826b0f39083e1a5835d0a3a16f400e820d04ca1fda0f8c01d041a18840cd41c38336086c0c781c3033601dc01089eb06960d7428e8441003a083415486868387066c03b80210482013c8b2804d051216ec058419b803a0c0c05b8c9c832f01dc02789b4831f16d403b418186ba0d2c2db85bb0a3905e61818305068201da05bc077009e070c24d801d06ba0c0c1a98197016e16ac0bc417b87861eec104881282f314ec0c040b78386140c0cb817b00ee02dc108820b0fb606240f884c5086a013438040b78386140c0cb865d0392008c00b849b031e070c28181970cba051c0bd801d041a19543ed87ab03121f2410b826d02f207c429885a705e6) (ReplayFast.packedGroup 6 0x70c624446380fe118c82287090d524bac1018b62894313dc7824463a5d62ee221ac08500b60aec6248b7e8753136c4298ec485f730ec15d8c36838713dc0e18393209103de01a80f70a960bec1d484351e623aac61382f385e641b221ac07120da1c2434f8dbf010a240a1d4c2fb075201fc7558bbe875301fc5ce42fb8a960ea48e082fa8753140c8e0843481ef00d41d480f708c6155c9748105020e39ec250446380624b546ce83ef25d204140838ff118510ea6718803485f700c496a8c7d07de4ba408281071fe22f62179c6b90a2103de718807f16fd037e28a88e4806b0ea407b84c908c612cc26b80351f622bfa01ac031068e093426e84d9160217140ee838f07f6266c4e3834f0c7a01c40f784df03720cfc5b6873905e614f47c9904106320be401a8ed10902128c340839d02360ad415080de85e706e410b853d05f60bcc2548f93006a097226fd1c115ed13767d8906d15aa1c241c7869f0dfa3cac6df842106be077424d87591eb614f226cc031068e2b247d8906d15d61c241c783fb0d3e1bf43ac8dbf0842114c0ee849b1b75135e264846309660ea407b84d580620d1c56584d507f63e2c45544d586022c1405c8afe899f158c8d643098612111a264c3a901ee2acc1d480f70992132e0418af48993158c23144c18b222bda259c3a901ee2bf2231c3a901ee2c0a1ffc0cd00a503de1ff80f70ac6021464540f788c60ffc25984c109920dac820833f2116158c0f780f7143a11ea264ca15010a158c5ee44c189820ffa263cb7d0106322a260c07f0ac602145b944b387fe118c259856309824c1c4be44c180620d1c97492d5020a130404284c59fe6311a260c085179505e6018834702f112ce2b184b3238212fc8e08b74897f020c64044b3891e16440428b66891f2da40418c3e886b16445b843ff88c6123c21a83ff096512d60428d0489673ec450a84a122e23ef4082808501e2023c4528d00894711c40f78275071e13fc73b81891eb912860428bfa87ff332c0f7833f0942155c1b5904122e23ef46df810503ba0ffa250d08b074e2fa42888f9723350ffe2508ff115da0ffa250caa7113910d6231848f092a4c1c0188fb1142a22ac0828434892f00c497492d5142a04146ce8ff31851125601892e925aa2854082843c891f118c236848f092701fc5de448f80fe0cfc845836b208207bc4f883a706ea0ecc24083950e163a148cd890b16c511ee1d9890b090111b664e859116fd11ae5b7859118ad118e220841908ab158c0428c86883300c496a8d8720ee1c2434f851108323ef2220c07f16f510f65eb8ff318f510d68608c0688630e9c8cd4425871e412c73a4419a59630721d4c3a9083210940428b00884b10947a0842f810a2bda212c08506ea474c56f436581ce0e9c1b24419875210560428afc87530ea497583bd877a2bda209c36905a20f9c02e8f4111860b1475088d71d7110467d88c98877b3d0458043ad80fe2dd21d4c375077a13dc1d490770e161c2474286fd25d640ac1d580010056466c7938ac915d60e3c79583ac881f0eac4c443dd8a222fd21dec37507524bac815802b15e2155c57043ada1462ac21d4d2eb15f908be8e8825d01a208ba1cbcbb700624ba496a835b86b636221bfc38f2092372413643658c02103a1aec38f19790d6e08281071fe6307a1a9c0591fc1082e1a9820b03e73abc0f94353867e410418e84eb06920ecc1dd84a323d50d2e315851c865b073c30a901686530dd472a43098c7a114c3ac43078b9e172c27643058a8201ec995415fa5ee032200bc01702bd00d600b80348607005c4bb42f1802e238a176c0171e650b8600b86d28193005c06442dd802e223205dc01701750b4e00b912a85a3005c6e642c7802e0cb2162c0171e990b0e00b842e8577005c39542b3802e4a32157c0171ed90aa600b918e854b005c79242a3802e419a14ac0171cd50a2600b85f28507005c8084281802e17d213ac0171b8d09be00b8db484db005c1b24099802e0262135c0171b4d009600b802484d3005c19f81b300a6121418e9067027e050425d84ea84cf0e9c88e42658c7a1132130c1d511be1492127c1ef1ef22752125c257006e4282120c3fb2512229211fc62b047508f61fd8f8a84770dd49619193251d08de0ea908e846b08cc4f642298d3e3ffa113c3ab061908868fd91a72551053e0a78418843f187c648421b89ee098a109c3a32139070e00b84f706e237341c9805b0e56070c46584a325463c1c980890e839b07344fc420f8b9e4932106c63d12c908067bc892283e30fbc7fc4075802e0da4779901700ba079c1c992b91b9a230c2f98e051f36095c122825107fa01d20e1c01709ee0e4c02e836d11e63c3a0cdc017011e00920ccc5390ca5060e0c184d71c09065e770831a83231114055914e831f13e479092f4831b0e7c1d08f45096906262dd8eb2830f03fc7fb83f50179038601f84a5216502f60478f7301c23e8409480bd053602b20bcc179179105ee0bd92e918650606158906a82f70414083925682f3023c0788c3325d2041408788a5186d05b601883810d5e000c7a841698a2230c20a8c5631875052e2b48c38827b0db48a241318aa210da086c5511871038e00b8187031a009205bc0171d7a4b443274077922e381448d4075824a248a035c0e91dfe1442011c0e91c8d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53a1cbc397176912ee0418b6e896b038c49944b396e6125e6248c808883119c8aa443592ba2e3a206c083176505e610d8c9081ef05e452a80f702f20dbc45980610ab600d21b2c3751dbd03de1b28c8d02f20dbc45980610ad203da1b2ce3102f1070e15d8cfe82f310340bc8365038507360418b74838707340e1440d86ca10d42b4849686cb10342ad836525d63302206c40d06cb125c975803125aa22ac50a855b020a0d940788be886cb2fa439d8cc685e713dc7a58f2b071e300a0bcc08505e605e41b28cc0881b103465f42f382f211040308321010202140bc849509663d1c078856905e62fd2259c569188912568df821c82f3021424b817925d6164424a449981fa08cc02580b4892b15a42ad8b8e82f300c424b855125d60dd41ca88ab142a4b542a4870b0e12041424d86f30d3e08746df81dd02f222cc1a6834f1fe22f947298bea82f305e424a449780c20c840404419a42a3f2a106c38f041910360308321097a02021d6c38f081908a61fc826c83ef18ac0ea88e124ee040422a823325320b0444881b10b3506860fb8968810300d41148081075a1064580929f010e41dc24281b3067e0c74019805303420e9c820834d06923d046e88e6307760ecc06780a70e163a148cd84971f42273a24bc1ef15b2272456685610b2a3dfc39c8adc88330eb401a822901021064580445583aa452a20cc41920da125c20c87090d3e3ef40828dbf03ba0dd437e8aab1ba207bc210849b0a7a137422a84830b9a023c9208dfb22d20e6c63544558366115224bc24d08330dd41ca870b0de6125c20c8083156e1264113c461044d12660d991fa883310645594497846a118c5614455a4c213a220cc5030823312457b43ad806a08a457e8081810a106404083ad00620d1c2b192e724e63ef40828c891fe62f721d6c411075a106221ac07f16e50ef606491b4875b0eb403f83bd06ea0e543858e85206d0ef61de8b5e8833115404043658ac6321a14fc08316f5020620c808106ca01c421a829f25d228540828ff3184910d620c808106ca3d1c50a8434883339f40408365213228541de8be886cb0d946c5837100624b546c282c505e6306a206c3f909fe09b21b2d099083102061ba840d0102125c73e8bbd09ee3d1c2458efd06ca126224bc081081a125c5de8b991e8e41dc073870b01e23a147df8b60892f426483b870b1d0a06cc07e8233077a465c8f1843116c50206208808125d6312464e440d80fe2ed484c8bb2872f31246954229806a103411483971566135457e4397872e2df40188cbf068e152c01884c1184e4ba496a81050e7636621cbce7d0a96125c1cb8031068e0ef45f543978a960e5a24bc54b17010ef60788221916645a41a692ce835b06b41104229806a10341de8b03160200d420683bd06ea25b455981b3160a0f740e592d3134243a49988141097613a478e8679072a085c114870887bb155c57a43bd87ba12cc1de829f01fa3d1a1dec3bd092e0dd418090770e121a7c37e8b7f00ae00c450a88ab25aa36fc2108c23020a14d47c78ff089670f740428cc316f600c496a855719ed0f761ee84b3099236842ab84b489933d1c26080851e8e2df42ab8a1501e22fe2260cbbf142a03c461344b3877a125c0428b7f0aae4ba450a92cb17f5125e24b8bc2877b11fc04284b31e8e0dd418090770e160ef42ab80f117b912ce23f8f4706ea0c0483b870b077a128e0788bea87bb330466180851e8e41dc384869f01e2155c1ee8b8a8927140c26044638b222c8221ac0f117cd10461b588b2881b00d403f840d160201740198268881b01fc57b803500fe164411a8b00877b3a147a380e706a60fac279840d0c0212621a5c25b04aa048473b42fb9e3612020bdc39306da13dc168904902f5060602e82bb0b2105ee82c834a806b03dc58080351d5600d407b817b15ee140c83b870b0e121bcc34f8dd30b222ac49748511020a0bea0bdc0f7006a06040bd80f7006a41b4974870b020a041c37982fb00560c3c1d391c7027a2b2a17dce7b159105ee07b803502f606061de8b531d562c820bdc03501ee05ec56f802b03022b0c55f90450e161c2437986a9061e0e9c101813d155d060601a80f715be05ec2c880f7005641dc38586f3061e0e9c38486a9006a2bfc09e8203159505ee0bd83bd160505ee56f907700561c2c379830f074e2acc500859081ef00d407b817b03020bec208906d0e121a7c7de8071030e3aac97942fb82f60eb403f8eab16f906060bd818105f610d452a838f07de07bc83687090d3e1d647de8449020a39dc511833f1a1110d6042856319010bee02d82bb02f6327402d82bb03de28d4511833f1995070e0408b7483030dbc02d8283030205ec1d68375072a1c2c39b84f301fe3fdc1db8e7f250206fc772418180b60aec0bd849300b60aec755807f173505ee0e1817b03024704038818725d2041c71892f8830300c496a807125d2041c0c38bd482f7070c02d82bb237e05ec61c802b23820c3c1d392e9020e434c612417b838606048e0817a830346fc17d802b0622118418783a700620fbc0f78ff7086a479422491cd030215246e2804d00963dda17dc05b00624b5417d41c383864704281922516c910d61c783ef1cea0dbc02d828309fe03fc4848ffc838710d40e1807f25d62ef20e1c1ef010a070c0c384628387) (ReplayFast.packedGroup 6 0x196180803109ee0204201802101ee159418481cb141a4b540328359134d0c2626483018042020407b830912da13dc180430981020db40f7802101ee0c240e58f0d20ca283424484770c2623f42b28ac6861302041b681ef004203dc2b48565156a274c64882d121360522180c1d524ed020607b8afd010200c407b8a1511564b540828aff1d262b2a167d1fb22d2242c7b0408181ee020455942718eda0c62131c551160902060418321010203dc2b48af484530754846414986da1282096c0f707b9038e27d8228806b038c3944021806a008426c412b81ee2c12032cb5105762d2201ac37502560e54384803509ee01947608f2b071e0b3a01ac03506ea0e5438486fd00ca42c407b80211609019609680f7049a098c01a814906ea0e543858495025607bc01080f70602019455a8b0913a639041c98369061209c41628acc861313dc1908e411e420f9c07b802106ea0e5438486a90dfa2c4430d8323084e126c317853a853f0d54635427186d23a141a9919b09e60e9c7908fc51d4105260958149004203dc57e8035092a008401a80f704e2159414f8fb1059f008426e429f84362c1a138c021006a03dc2a8856516462d747d8888b169d0526095812d004200d425e80f706ea0c842a885690aca2c3c55a8b1719220db402e84f707261284168828312ca0f9c588861b0c5e109c71590768257052409541f1871e111c1af854483c3020c56241958dca07c408283bf1c5a3ef2096c02101ee0542095c02101ee2c0a045c6fd20de0efc34f8fbd020a0e3c18440218256022c0ca812d09ee00841ba8c37071e26a20cac021187605262ad8034825b008401a8551187904ae760808b81160084247408b80ca008461640658ad200d2010c375004e402401a80650042022c09584f7053e3b04836870906ba3caa095c5511985022e0108035005f15a4643402180ca00d4271883d06ea15a40138055060214340188551146e3d44194906d0e161c2438886950d3e1bf40318dbf1f7a00bc210906f059e04ac09685c7093e0f040f080210d9606542eb827101160522286c55101062e0227cc62b06d20be42bd88cd0fee3b9a271c065006a15a401382630aca324450681bf0651098e01a85690aa2323a032c0350ab633041318065004e00d42ad80f70aca13e4271803125aa0ca483687090d3e3ef408291010dca331a271c4e3006913e601a8551004e156c0418bc31ea229ac61444e38ab613e2131c0350ad2156c6464065806a01942b284e30a1a125427b883d1a5e020c5cb8ec104c6349a286c55106ea327c830821c89c700d42b2855100ca15a4013832119221434298823f09c514c6648853119ae1c2c78a8a0c8a1b33f466f861f0475019601a85351f2a009c943850d00c914d62b4855b092a3372298ccd71922337c1b690450c3e22f466c44f981062dfa271c4e306ea009c07b9009114d035e06b8fbc839b152c2a98b5a82a3020c55940d59d82137201ac03501aa29a40a840d582a2073461c80d506ea0e54384869f0a6a14c47608fbd0a2213e40828f411d262f5a298c531187114d61ba83950e121a7c385869502a2073406a848f1d8236fc7de8511020a077461c81b91d5614cc86181bf186e3a4c92c855f17b514ce6398e9317a514c60418f4116dd123e0418b6481ab07d41ba8395091e1c2406a869f1f7a1444295c1051d262f3227ccf4118f507360a88027039a13e42958523197d14ae1ba9009081913e60e6802709f214ac29180270652071c297cf41198114ae0e684f9192e009c291d0791fdd145676c853e8a1b03dc4ab44f9839a05442868083004e13e41ba900889f3009c7a084f9176914360e6802706ea0e5438586951fde325a0e6c027039a14347a8906d0e121a7c7de81051cf62f9a286c1cd02a2020c5be41cd83de009c27181cd1d5606fc07b895720da1c2c34a806301ce28840ba41cd82a23aac0e6450b93ba45f21b2cbc10aa62efa0a8c03502a20d941ba80290a16143411f902b18891436285836502a2312c6248b6724424912285c50b06ca08fc72880f706ea229c72b450b86ca1a340a8830b01ee10d4480924489db40ac5a043b5a0562af20a8c03509da0d940a8837500520ed2284d02b114d13b69168364872f40ac1cb415186ca13b411f815089db0dd41b281c11cad0ed681580f7114d0d9607b836515ea13b41b283b50a12341c626802706ea3d049718d0a8a130d94616850909da0d941ba80270a96142c7a0900919f1142e1ba900919f5142627683651d56322a276c3651901137e3068680876b132401a8365076a32041c9805d1436137c01384ed1d5629142848d0509ee3c841f983f106523e6c0df92768a13009c27cc37525c513b626f8375098e009c7a08e55072a071c38584d719f5137e50d8c391412137c62284e7867e0eba26fc375072a1c2c34a8f411896488486143b586ca00d42648375170a2d9c5c680271caa06fc0e382c9171d0d9601a837513be00d426f8365185d0ebe1b3839300ba0c6418d83b508e20eba1b2c9ef06c9138e013832886cb30e475580f706ea3d041ca870b0d2a138c000836509ce31d448090c289cf071481990c318e6428c5e944e38ac63fbc63a44df81ee3a3a26ec0f715fd136607b8ade89af1a547f744d589ee271a264c07101ee021a260c34d07ee1204820414f8892)) (q (ReplayFast.packedGroup 6 0x32c41d1cf8119290e5e0e08c3286bb2eb48ab8b9486a70084619432587460092191c04d1109066e02f819a863f19b480a4309a3ba14fa183c21b1d790bc602f8f9d04d900560a0805d002a48bc0b782d3013e028c20c42cf84d2008465b4269a5d609860108afa849f0b44181896280eb4ae42e7807484370944702885283ef156c46741f389ee075448e40f7948e09845fd408b80be023c13b81c90466098491784792045011e1768922805f15ac6c740218042011c045929f005d019630b859504ba0a3c15f402f8042011c0d581c900ca00bc23980830abe2dd483687090d3e36fc0ee92591941022e167808b008e09dc01081ab23f608ac23c81f300ca008465f8a3102da09845f3409d83924992045c065005e011c23980818ab6326a023c0f7049a008410d808100ca011c04e886f090a41041a880ef01150276040802f0a0612ca023c0210436020407b8321008e21bc242833f063a0eec8208351069206cc1838a1b046628447af816f019e034404e80a704d248bc09f808704c21db412e8f7f049e19148278739089a243464885e303ed011e017806501ee4a1c293804700cd022e50d80231486022c5c542cf810200bc2ad84c68477156c66d421b810200bc0fdc55b191507ce2ad802e825b336c6248b8c811700cc047922f04c102062b1802f80ca00840f7812d005e06ac04081f30256022a0f9c081005e020c01081ab025a019410d8b7f1faa12140f94081825a0194017808304c500be096802f004201940fd82cf10de08ec07382f119ba10d40148aa50102491211dc021059e07ec437812d04763272167c12d005e0bc42a88d0483f700bc2948021064207ec10d81b3090a41041a8826904663d7a10dc12d005e154466541fb825a3274096806504760bc40778cfa825b00840969123004204b40d5821b025a00bc0fd821f8aa2326a0fdc0650aa229a2096c021046a00bc096821f0aa200847858c9a825b07ec09682ce860306cc22a42cf859e0194178830101de33e2180c551005d0bc62ab802e859f00bc2a88c9b04772674032421f80ca08ec2ab8553043d04ae0d5822a811703bc3a68a93059d00be0f7802f0256333c01780210356022c178822b876e07c60e48308811700bc0f7812b19820bc401781ef0256020c032837520120e5400087090dfa08ac192849b077e2dfc96a816d03de00bc0958021035647ec24684790116308c54e826081171a7c7de81051b7e07740f8855501150bc60178065010607bc0958263853a3272095c021035604ac10dc2331ec904ae010826304360c040958a5f05e10c06010912304c6086c032830101de34b2180c0e700ca29a4010832105e5086e01081cb09ee433c01080e700ca0c84077830122460c840108065043629a4179c1cb012606ac8fd823305e50c0607381cb0356448c8fd823301261034179c48921420d042f2807685e3072c0bac10102e9098e1318065133a327a131c021039606ac0328263228e0db45068f0d08c20bc44ce8c9b133a00c419092d519320aec86f8341105a13443da42f1810601947a48b7484c713dc01081cb00ca098c4ce821b08fe3bdc4d3421b80624b541788d271a52086c2b28d2e85e301940b68031004213dc83692d511561c2408282f3053f0a7c795426381062dec04180651ca22dd2017c02f03f63234131802f03f6333a131c1ef005e008407b8263090a0cfc0d98dd106360c741838349069e08cc3b68f5f02de2844731813f019e021c2c18f7f0c8a1502131c02f03f648ca130c90b0eda45a211fcefd07760ecc7978369091609820fdc179004107de44a88be82f3122c0a8cf01009e1152017c15103ee00bc0fd823f02f2342c0108dd100ca00a40f78a471ea20ca45fd423f88da07ee09581f783ee05460a88c9c83ef01940a88c4903ee33ec89d8b8e83ef05e40a8806500520dd41cb417980ca49140fd85c482a300bc096c235004100be0968c9d025a00bc0108c9f03aa18ac1b69016825b00bc09580f7134504ae11f8064810306fc50c402f80ca00bc0408c9e805f00bc0958c9b192e00c496a8a15115604142b48bef1d263362095c0651ca233040328e51197e019401892d51ca215a42b2817919ed00be0178c9b00ca394465f402f805e15a421a402f805e04ac64f402f81ee021c01784f700ca0dd41c985690aca335c648839520121c2400086fd04563c9c24d8fad19b100be0328e51005d04ae03280819ca2330a032c12b0a9604b40328081004203dc0a89147063d0546010812d035604ac07b855116a625b48fd412d825a04aa032c0f700ca07dc562854b02a107de041815101ee0194267415182a203dc58180811e1600820a8c0f7156603dc249808301ee118c0fb802108fe054404041f781ee01941318b00832b0ee47be412b80ca04aa0a8c1ef03ed03562a88ac480cb0204032802110de03dc1788b0080cb019406a815080cb0544040806501ee0654191855f160d054607b8151060106b608081ac860303dc03283008653225c8b4890b23750bc603282f10ab60c8e04080f7063f4ba40828107238d0bc607b82f115650c2685281010466478a178c08301ee2acc010808106120d9c18f839300ba03dc0f78e7f0202225c1db847905e227442ca430981ee0194208430188222aca032c081004203dc1b6830100e201944b68f0d010d) (ReplayFast.packedGroup 6 0x31a20eec0730616046c23381dd06ba2aea0eec07302360b3c1c58039085a03bc59b810f07d2066c93a838509ee1a7c35480790856077431784c79f261512216c07308ce3d24039802b02363f2459b4073a5d6046c26784c716362e545ff8c511a36041c07780271fde1a4c34c842d0d3e1aac35a8dd51a3a40f4003807303ba462c09a84d50cce3492263c11b144e131a267c11b09ee0b3c1c5840d192910b634c8dd50d6a1a4c35480ef021e0e14216917a881b017c01c83692516103479044418d661ac4356869f207d046e975811a88230e2c19d832f1299103689a833b065e3e7208dc11b053f20f4043411b82360a7c206930b16f51036167829f023640841c5803909ee2b045588abd043a0eac37b8dd523362abc02f85650ad22b1c55a808f03364a142ec840c853f046c0f784c716e908f6013822f86ee402208dc2cf20420dec2678441047a138c27d842306f607bc1c5803909ee285c509906d1cb61c2c38483a70d2a1a7c293907f01ce2f4c299819b023608bc7c9829f23e908f69858a15260e104411e8ac88883133c1bd82cf2042136422084f309f730e45348e57038233e2279c2cf2042133c26c844106f60b3c810844d20da395c38581bf0d2a1bcc293907f09ca39a410e80e708c20e9c5e9808f211a40bc0578c790bce013476444e395d2285c5a144dda60e30e2220cae916862d04015844089b3133c89d930715d6043c20844cf83de131c64b82cf03de131c26784d901de0dec8369009142a28cc013852a89b307bc2638af6899f325c1c584cf01de0dec83690091466009c0878c54899f0dec01c8b1d20da043c50a8709159e1aa48a183bf03363e4c19b429f820a10ec14f9052899334c41e08c20898f0b3c1c5803906d2445c89a833b08ea37841978189065a021a259cf9303351006810838b00720da488b9135067611d46f08043065e0e640c4832d08010f061b482f122690b3e16783c089433c8c0a4448f81d62812167c075059e2dda231d30322a90b3e03a8c31059e118c7a0807503b23fdc649802b22723292167c075186201d42318f4109ee123c24984a115722e4c91b8ba522da0b3c5d144a180ea124c27b837b09420db4315851d08c212cc72b8c9289672c64015926c89430dec24984b2891f3d048be84a1091e2ae2250c48f09422ca2259c49f0942009c93344a1a60e2c6224fcb291cae343a24dd0550e11118e2318495a5d6021a249c37f15f111ce6718a1517e1118e03a808508c620f465184730926009c929908116ed124e5b58bcf142a317a239cab915a228545944463810a01d4651883d00ea11cc231848f16d6317c89d8c4e891f009c5bb8ca52272324a231c46315c911ce0e7883d00ea13dc1b482750af6405c3008473091e30e42b28c64891f009c6528ca701de0d8a231c463157111ce59685651665118e5968a17163110b67bd9142884f47d412e44218ad2259a20cd1391685104657488a9156110366e781448813381429e44019be237d40de824707990f0603a8ca286ff070464143618292283423081bf10c10bce3858e8508110b26765809500490b162338860853f07742a2426183aa458211fc36d07ea0b4203ad2eb053e08fc27b917d224601d211fc261053e13dc8be8075097a073c1648021047e0d8434986970d3e1bf437a82f3053e13dc8be8075039e0b241c080311f7a36fc08281dd0f2e0b141c783fb0a290b16018802107ba3b5c1624361864e31448188c66864f009c7f78cb0847f0a7c27b917d00ea12f40e782c9004208fc179c083078108fe03a84bd05920a7c13b802109ee01c41c08031047e10040138fef0d261a7c37e8fbd1b7e0bcc08281dd071e486c3cb853f09360c9c1df843f06c20d341fb837e847f0084633823f181d100621b8c5087bb3d4c6b643c1957610dc5ca429fa5d60a7c13043a38056476c569437f875a3894779435383b2433a192c061010d0a7e0308087053e0c941b682d107ea00841e18f8517c10c961b684f700ba0a0c19242cf80c2060404342c59ea6347214fc0751e820f02134c3ad06fd08fe0138f5080eb00846588021047e01d4167826907463d2c14f835307ba0b1434986fd20de0f0c65943dd97a2401c63443539e9613dc010838f06a610b4162c02714062f8214fc2cf06d20b1411f807504d20e8c7a5829e864b0084659429f9f6200c41c084f7004231a401380ef1fde36f43498105053d0b3e1678075064a13dc1ee869f1e563ef41aa838f020a31ac17943dd8d2640c2167c021059e4bac59c42f3806200847a9851118210b3e1ee80750042021458d84f705e61bc410e82cf15cd0bce01880210d3e3cac7a9838f166d0b3e0108085163600c41c0832103560bcc8fd80f308c22b4c28886af0d42000c7dc4075859e09dc010832107ba073c03a8b7887bb08fc1d1c02119090b3e28182cf00420e8a14cc46722ad08fe9758299047e098427b802118663d0c34986fd1c7a32cc1c78f2a864b008464a42998a06008419082cf08020c945d781f318723d0c34c8dd506d20b441f38d6f09ee0a647518ea0864b00845bc8321004210041b484f705321474310856719750a66351803306d20b4402e847507ba0a6419244018a060f0416743dd86d213dc1c982d10d4641244b285f91f8a3e74200423f8a060b3c13b8021078228a411f43c18042))) (q (q (ReplayFast.packedGroup 6 0x198c4c144018cb2261a1d1c9291256249a1c2cc191aea1c7459f4117822e413a1bfc8d50d2226e432d898286c317448bf435d89be3c243404337831607b42a0432b8d0e18dc7844327836e3782179c2f30e8234c43878d2885e72d2c3878b4285e339342a040c38072030a171c2e705c61502061c08d215a033c06180ca859f3d241868b351f4a2cda14fc38b053d0a660c58298858b46140654231871613dc824801f003609a41a6851723d247c20cec38b0a760cac22340138026007c046819d02d608c412e87431d9d0a7e01181cb0356070a14cc25d215a46d2140c30d1d0e1bda133cb9f03cb41b41bd8a32838707940e1423f9d86427c746423d847a0ddc4e58394847b04d435986b70de639941868d2683bb023c96780b283873f3c16d821682f745740208de082a70bcc822414b81e24442017c421005e33e2076cf131e8901ce1bb913d0729008e039807f029601cc02e8023047e0aec11e81dd01da054c5e8828118d241fc34c86b51d160d84638415380e6017401182bb029632cc11e80ed03ba3d0c34c86b50d2e1bd40148073004608fc0bd902102963cd46098e8b094235fa076c0730296070a011c14b03ba08f401481530046319c0768bd0804708f4039814b02f607740a980232042099c79a8d6e84cf077411e8073029605ec0a980231e861a646ea902101de099c7df8c1284cf03bc0e082c4804700a40418ced17e6008c1934153847a07740bd814b00e6099c0a98c67072e45b20a9c033033604ec81081c11e861a6c35e81531969099e0ee823d0052052c039808319da03bc1d58fa7214633ba11ec14b15f507760bd814b00e6017464a92bf04cd070e0418c8482f701d4651814b80e601fc0bd81dd00e601d40e190210295077603a817b1861070e041805d18822b840e18bcb03ba30fc11e82bb188e03a481a9044847b020c61f8029179603b462241dd83de017413341c381060e4c27b823f081a31149858c3e82f701cc03f817a8303334c7a08ce682f701cc11e817b030207740139021010601740e18f4303821a5c34a86f50e163bb414c82bb11ae32fc0138a04853341148b68d790ad6361423081491b35070e013829908ce2fe4074907f0d2a28143858cf9208a070a14ccf4922aa008c07482bb17ed07760c0807302f608f481081ef00ba099c0ee85691935077602e81ef04ce408404181dd19b5099e208840083bb009c0f7808300ba0774208829883bb07bc2008cd917de3a9c82240ed87d603b47e3418182f6408411e8073010601740c081dd0576099c58785691685099e0158267043a1bdc6ea8569206e2b320eec181005601cc0bd9021047a077414f8b4316960ddc8aa839508c21c2c0a481010c561bcc2289211061d0a7e10e85690dea1c3419b41dd80564084041840303ba099e46b8a0483bb087437a870d0ad246f20c0c17b204207bc039808300ba06042088b1f0ad22c220c0c17b03de100457b417b80e601d40ee817b030232940ee802b223e0d720bdc07306ba0774015830b03de01d41338f4303821a5c37a8eed059e0a7c0bd82f084cf01cc041835d03ba08f40f7807517e2099c83f817b0d2e487c673435d83ba00ac039823d00ea2b441ae8181091e2ca21aec083161600ac0f78b2b06ee15a4596817b20562ca20eec073010608f402e807515f2009c0ee82bb06ba0dfc6878f410ad235421bfc07501062be402e802706ba3d0c34c8dd503de15a41bf805d0576344c537841286bb0aec0f78cd3147e338c01188c31fde447434e92c483bb01d40398af903ba0d741bfcf4119250d767a186950e1615a48228d58853f48dc6ac423d80e6020c03a823f047a00ac14f837f20420d7416788a720be1a5c37a8eed197d0d7611f8afd00560d721bfc23f0106124c1bf916d19490dfe11f802b16520d769118a04853f08f40158073047e0a7c810835d06fe0e146c28e1116850e16015911f204200ac2ea8b4a86ff40840418b13223e33e21aec02b1dda1bec37a869d0e1a15a404191ff1fde0cde04191bc853f01cc11f823d04ce0a7c0e0807506160b3c178cd4f06ee127a167c02b223d0a7e039823f047a01d40158b2b0baa2ca2133c075010600ac6718ce5205508f6039808300ea13dc11e827506d2099c8108c9b053315a4640426789ee09d41b48c92847b01cc11f80d303de020c1c984f704ce40848c3840d05322c7c264823d1a510a6611f856919b2335c11e8b0884cf08fc041839300ea13dc14c82671e822c64688823d1a1d099e0f78ce714de2cb46a88d591a26070407783e906d20bc41338f54853315a40eec083161633941bf930880e70774718807285032f440748ae683bb0a7c039d2eb00e5046e07392ba80e701cc08d82cf204207741408c67166a35bc607846722b10a060ee807302360b3c810828118722ce460988d70056477c7f7428183ba01cc08d8281005203bc14c8bd1064f0fac7e3428183ba01cc08d83a315cd0776039811b059e40840ee8c67166a35bc10e86fb0d3a0c9a0eec07302360b3c81081dd22522ce20eec0730236077414083370e8a2b9a140c3fb00be046c167838b007213dc07380ef13b631ac047828103350cde03984671e9207741fd82cf00be046c1c5803909ee276c047819b01e631ac140d02f1f423e4c08a8337050210ec2a241dd80e6046c0ee8ae725fe) (ReplayFast.packedGroup 6 0x6413b838b094e243c2f884f710a6412423f845f011a07fc31e8ec709d23c742d68f5f11321652046c38b09ee129c429890f209211fc78f845f202a0c7c335866f24320cac0d88ec7078e24c200cc013046e008a009c2770026023415d802301860e2c309862500320fbc01c836108be16541d88f6e8187004c04682bb00ba0db401190651c95023613b808d1c82008c1c5803906c2004c1b684f708be39e476683f307e242740a485251d06030c135804f0859030e1f9803906c20fc484e80c304720ee42e040c387e600e41b083f1213a381c2f3912102de0914121823e811b20f4009404191760cda009c013011a010401181d5009e012c01c802309ee148420983711ead02360098041004607548c6838b00720d848e2845f009e37841e384fa8083008c0098454805f421443e4013871600e41b08023002600bc02081ab00460e2c01c836109ee023412783f71c963b32017c02300260754551838b09ee00bc06181ab035e05744e082fd05b60b642a28da9010e00e416e804f0661030e01780c305de0b646d48494819723ec47c865711ed030e01181d524de004c5518489005e1784227838b00720d8478180c312ea0bf485f827d00363d14065909d073e0e6c44240cb8b16377c82640c3804607540098aa324de1224017845f01da0e2c01c83611e0613dc04182f5065a419409188a3055a0a62017c02303aa004c01781ab02ce057406180cb1c82084a065c615051e0ae2061c023035605741c584f7018218548ad82f104250306011809583aa405a046ca8b0552021a017c02303aa004c551844f08be0e2c01c836109ee49bc6ec802f0386023430a909d10a6025436a8f45031a0e6c1918330812b0e2c01c836124de42746ec8c91012a205410387d2812b117c0a38f45042606341cd8163110e0824093408d804607540098aa31bb200bc8ce838b004607540e184cf092900be011845f091203b404681d524de0e2c01c836109ee00bc30a915b213a062c2a0825d078e025419880c1066e393416882af0736427a060c0950072020c091804d019500be0178022811b08b4143404183aa13dc93783f71d9a006c852402f88be1224076823303aa05ac15c801b052617f47a24013804612241c5803906c213dc1a8834d0a2e39b4009802f0f2e114c31e818b0082179413288bb05f21b8c249819d1ef238a2020c013005e008c1a8834d0a2e00e473684530c7a075427b8247048608b417b8265050a124c0ce841101b900be0098517004612241c584f7005e179402088bb011a399c17e408d89ee0e2c0098023005e010445d82e9007239b41b8834d06a211841b08f0301060be4108853f1f9e12c4321825d213a0f2404a843f055e0e940828115074e030c073808d018207947a48add158e28545a441e584ce2c92046c02308c2123c2b2837112da07949914041804600e4736834d07160d840ea804106e20d341c5802309ee021c1828643213a0f148fa8f79087d01061c5803906c2008c0d58217053e1d0c1e4922703fd00be0118013007239b428b8371069a12241c583611e06075422f84f7048a090c0d790bf045a468c02082e905ea0bdc043808d060a190c84e8293078a08c415f843f074e039c082802e81830a04692402f86e200bc64884df0ad20e12017c461005e159c2b582811a3d00be230802f05023352017c3710aca00bc4b68cdb0e3a2fe2046c1190481010615c82c1047e03cc90b4013889a008c24480c10bca13dc1c5808d11760ba401c8e6d0a2e0dc41a6835108c20d84781801305fa19fc0208637003e04fc0b1909d04ba0f1c1d283a7018646d40738105047a0b3c68d8d1d0e321a22009c0c109ee0e2c04688bb004600e4736848906c23c0c0ea8083035608cc00990a52142097411f80cf058a35a409140c1811a145c1b8802308c23c0c0ea81af217e08b417a827f05ee09f42278d690eb63b0c07383a71bbe228c06084d5192103064a983a305e60814286408d889a008c244842b0bca00e4736851706a20e2c1b081d509ee1a1c06081ab02ce067c13782b90dae15040468f7f21f5030601184890856179428b8687007239b41b8838b06c2075427b80c1094208cc06790a10572097436b90e08943008c78181d509ee021c20982331ad242942508ec28183008c21580391cda0d441c5836103aa085c14f874309a2030405d804d06f913460ea80391cda145c1c583611e0608cc9598d690026485c058442b889a008c28b81d5045a0ae41218245048e00e4736838b06c210ac268450d859e3352268c023045a06bc6ec828781a20a1a215c683085617ec6b48292824f260c4b8891309a2049a27dc4f72092147c313883489e70b8c3248446849f461c12743f787ee257a271c27b04c1037606e812089bf2d5c3a08d3c85e7159417944d99c0e38fc0b944d589aa0e161c28d2489ab15a417944cf85be36a2213c3bf1f55010631b863f213a010401280950742109a264c2790d01128690b82b8893f012c8434213871600e41b092bf004a084c7a24493871600e41b080531bc2057406491c4891f0a0464a42658d0e099434040ed871600e41b0805f257e03b2065c3c7019503b602f80ec885b397c6f0417b808605ea215c6830d0e18fc74f441387160b8c6d4441189ee11343cb863d00f60672206c40d137219a44c2440d8cce)) (q (ReplayFast.packedGroup 6 0x3720a3c45102e103760a380dd0caa004c2a9815101822c5c32a81ef0026292402d836d06a618ac08181d906ae0864159851e82eb004c582415183a205420b8c36d0bdd0546009855313ce05420b3c0851609051e06e80130aa6051c0b8855300e24bac0f041478aa6051c0b38171a5d62c5a0b3c553010a2d1c9828ac482bb4bac5624147a5d62c8a06ec1470aa6057406e8029247a460a0b1c4511c5d05762a981470026142c66f4151839e01da0a3c553028e004c0a48013198600a411741498106337a0a3c56500c2004c0a38437010d051e5ce8cdf1a5a34ec01080ef1a2e06e429180011eb2033444f41278042334a07dc013150a01da06ec013191d030606080dd196903b62258a3881bb153c2b38cf4818315ac21085531a0d008e1a4912c8027004c11a8022816f0fe4260409581f60ca2046c0e90e5901de515817480eb199c200403d8ba2062201bc4030345006e19d803c8033096412a81ed041d004e03a8013012a006431080750026025400c802300ee006c1568f468037008c0f9807700ea004c04a80190046006c02e8037011a03740b3408d804601d40098095003201dc00d8037011a0e4c27b88bb02c5023628b8126806f0e4c02e84f70396079c45d82a70a82085480a80dd02e5006e03b80750026025400c8023011a030400d80ed016e006e28c803701ba006c85f82fc81bb13dc23b84890a2e09a2060c08d071e01dc03a8013012a006401184f7039606ac10882a70a7e1c9c0b5408d80ea004c04a8019004601dc04680c101ba03b60cf81d5054e05c206ec0c10046004c04680b6818301d40118013012a006403b8461006e03b4060861501b9030603a8013012a006403b8037011a1184076851902ba008a046c07700ea004c04a80190046072c0d5808d054e05ca046c0230356072c03b80750026025400c8037202a0a9c0b58727042214f203bd2eb00ee008c0a880c100ee01d400980950032008c0468ca908aa067c0d780332332051c02e838f09ee41248e28f790402013c4cc87270a72032422381d5200102360468086828f38847018260811b01dc03a80130046072c04181ab21d205cc3938e07125a0232060c023028e13dc03b80c0828f051c03a8013012a18ac00c4147889e06340a480750026025400c8caf028e01d400980950032380c027899312fe197c4cb418d831a021a0b8cef709ee05c43938308831b05240d5802282ff07e40d089128293008c03b8454828f405417382e513a903061b89212816f075427b8ef70a423c647578351266200d4184407780ea004c04a8019004613dc23b84890a2e02dc1c7826900ba01dc0c1853f02fe06ac184407789ee01d400980950032145c0118477091202dc134805d0182021c01180750026025400c851909ee145c23b8489016e09a402e80c10916085c0f1834100ed037627b901501ba0d644b240dd81ba427205bc0750026025400c80b70a2e1254093c4f707260b441838964816f01d400980950032008c28c848b0356085c0f183410356020c042848b00ed02560f78a648033004c01184f700320e3c04a863d12ca08a204ac023012a02dc00c8023028e049c0a48167806646640b1c4e305f905260118147024e0dc4043414786d20d4401180b70032004c0a3851b0b9a1924321909d01ba05240aec2fd04fa058a0a4c02306a2006400981470c921734321909d01ba02dc28d847706d20dc41c784f70106084429f87270ae605ac17083411ead049e0e5851e816f00641c78013004613dc05b863d0d061a044b2818b0a76112413c90510a3a12dc1a8857d031e24944449074816f008c47380130046122c1a08019016e017415d8083002601d40b38dd908a6103205bc023091211dc00c838f002613dc82489650436190c84e80c1016e059406e8351202d030627b805b06e209a205bc0870046004c24580750396085c0f180779bb201dc04640198182006201bc25105b60b5c2044019804600dc28f901706a213dc8a690490026086c0a38637213a03741b88461123a01d405b867305ee0d048238019049601da00ccd47165a356400c8d1281bb06bc0ae82c9238902de01184f7002624741a080b7006e147c80b8371141a021c019805304ca008c2448924816f008c01b84f70356147c0099017028e0dc448e8a0d24b214e405b82f904c902de33893250682245201bc023006e4adc05b80c183aa008a05bc03706da004c011807509ee149423b8489024e052201bc023006e0dc40eb9016806f008c0ea8149006602dc01b80230182138c02882fd05b236da060c075002600dc05b802301821b5c11986288183059c227837f1c0e13640b985b1093d02de0118477006e004c27b80c101ba146c043805d0726254405b40dd81821b5c0118489091611dc01b801300ea13dc06e8149072600cc227816712a2103417e8dc3035e47220b3cd4d1aca15a464841638682411c02982731d59030600981470181052601b808681870e84061414789ee0d244b2412785a2289474140ed93b22934533801914d900de009802300ea13dc7a581cb20ca453428f837106da118423b848912ca1b5c04181ab089e037407682110a7e1c9c25b857302d6095c1a080371ead03b62068d4d1666346400c8d5e81bb381c2f082b8818703241e9408d965a10dc689401980524552009c0230026) (ReplayFast.packedGroup 6 0x74619c86ef03a109060098b7e847b2ea40098ba684770fa434542378026327a0eac23303aa45a4079822f0b0e4bd4789828d0c4e0afa118c23301fa1264950422f8466077200fc1d301fa08cc8818173003e43e2116c0f1259d08a632a804084430e2419e90a9043300e4259421580422ca20d7c33b007239c492886c7035d084e2028fc084230de45c8407386ee01ca107c025040f163c0a242059cb23bb20ffcf39127a02ba0fdc02116ed051e19f81b3090a44dc2788f1d0dbe2842093c02115c903de1bd8ab881c3077c66140db8aae15a45df40d399b644bc67c40c380422cc2039c37b1775010602a80411919015e0a380550082015c6798b15004233a41bb8f91086a337403892d917f60fd472d83a701ea07ca02bc04100aa2c5467d80ef19e60084674814706ee09dc02b8087003a0efc0398bfb085242d43914073804233a419d803f0072034c0cd845d01ee3e4a02bccf3086a44ec66e4041808201fc070404180ae01540a3804100e63e44100407397123ec47c88ce0808301540ff82010082156c5c690210a962e42020c1ff089a051c02a854b1922038402b8201021e0dac13b833b222e44d4020902100e6048c4754073949211ea020c36b222e44d42dd833b00b600e47ef844d04ee06c402091a880af038403f812700aa030c66b814701c232145c2818717de0fb40878057208a4b54039870b0e12001c00586ad2086036a061c14700aa03840938c8503f631240618b7305fe0ddc2ad8187040a408483692d50e1200042a5915517fa14148bb4205821e2fe482292d507da1c2c003854b00e61ab406d40c38ab6152c06141fb840233546768c4903f60fb40c38bf2824f051c02a8127190a08142a58cdf204208ea102d3050a96156c43890210259049e1028c49024e3352102c3e903f600846699305170d07ee6708fb71711038602a81ff040a021c100833b01c207ea102c497010d08060108c8283ff015464241f98b9e0cd20d1c35908ae39c2061ccf9204233f202ac0550186068c64e41d9a36e1be20d1c56300aa3254061c1d900aa11b40d180c3217a268a061c201028e068c06181d906ee31240fc90211346155c087839525aa1c2c3848007030e1ab435481ff185107e60a381a30186076401083771892043c2ab81f9072a4b543858709000e061c35686a903fe302a100c0c303b248ca0ffc3ed23ee036e2a180da83f300845979127246d07662b180c3996e051c0d180c303b104460d9889e818707e4061811083f3268c624818683e73a247d091d102510446651811117c1068e02a81a3193a068c660814703e60ddc62481a300aa07fc0fc902b0756000c014870f1db62b0c073822116c507fe0f9814706ee068c02a81f923a611aa0fcc147260a07ce0d18cb683db008464941e780fe40845ce41a38ac6068a0eccc4916f1068e02a8c9503b2030e06181a283c70cf44b790a91f260b720eccc49028e07645d68d43006248fc1ee41d99946051c6248fb516f105c634382db0cfd05862b48d6080ab05840ec805502cb0084655416183b2051c02a81e302c23e44810836b222e0e9c19d831b00fe2a041bb85571b222f0c5538ebf01d611ec614416180b60dac88b833b063600e445080a1088a05840b282a31be9028601c80a1014e05c20f2c4451fa6453a0f1c1e300aa07640a38b0320424b041bb855713be31fa0f1c055246607662b1805483a305f412f41c380422be20ccc68703321a120d8c039073a0e641be8024835f0d2488b405580aa32da020c0190b2a0e2c74d86370512010434140b39cbe482405941a78afe487202ac0550347157465a41a187d240ea02ac055018740849014055867e01540a3807f0342030c7da8ca28187422c201844d21e2030c4c641a19d5632c2061c3c31741015657d80c3028e0cfc24281b323ae4b0494e8055010e00cc02980cf035d01560e2854d1ae6015486140c38a9a030c8108cb881872bec04381470186068419f804b059a068c0d381af867e2db482084eb063a13c41a784a90b620a1439f85e2834f0cfc06181470096068401981a307260b345b684711cc63dfc4ea81a7069e13fc13841a78a7e0b8c70041a380ba095c05d92f71f2613aa061c147010e0cfc16681a1018628a41d740c387260cfc0198053089a030c87888830b9637bc26d9041069e0ea429f807b2369030e19f803300a6069c02e831d09c24bdc01280c3110906862a68c6f1e863aac02ac6991baa1a4c02a8d4b059635ca0cec33f033a37d40cf8df112de49441a490da833f445c18e83491da239c20cec039067e37bc26d931d2081063e12b8144831b18ec3424147828e32220c4cf93058d05c61378df482c707140c986ba828f32cc2b18cc681c34b0407040fb98ee03bc57840dd8026333203ac0751966037400980750aa615ac68140dd80ea32cc009807501ba154c0e78aa100ed0376975801300ea32cc2a98d35169e4c2c6c44075831201d432a814680eb06240c780dd031201d40b8816315f60e0c3188c8501f62f820b1c655002633d459e818d02c6305a0c7c65502c506367458e0f20fd03ee74583ed02124504358407581ba062432a801301f618c4228836d0caa073c325862b2312460c20b89bd0b76198c03a925d137503ee0e780fa83134bac0b880dd252d05c606e8c9482a3461c53940dd8ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0d240738a96002c0b2401b826600b41ff400b8036059c15385570016321c00dc01b067602347a0919f25ba0e9c7a0800b0036021c04b811b00e61c3c681407380e6036c2b48ebf1b31025e7a0800b0aae1544645408d82ce333c00d800b0145006e0b3801b199e059c005801b0aae323200dc33b00720e2419883c503de029c00581f906d22444043805d01c5002e005816700360a9c7a08551197d006e00581671981002e05481670016006c041808d25ba0e9c5c08f2919910236077803906762f0c6ce8f29074e445c1a484270661006e0058083015207bc19d803903f202347a0801b06d2025c2bd8280812f4b741d38f411e521544662408d8016020c0548167011a2dfc0778083010a00e419d80971eae03342a88d9704be043c95a40978aa204346cb802709ae44fa046c00b01de020c054816700720cec96081b900a603340468bb90976009c7f783630d320a2430086b51baa04e434482e9074e067c2268686811b02a419d80390372014c0fb80cd2582002c0b381ef03f2398c067844d033a06bc2558553012e03546cf808d1855035612e84711bce05c40cc818d042e0ac43b68481056a4a9a04bd2c1067600e473181f90372014c06781af095609740fb805f09a60a8c7c98de7004a063404b84808017020c0548073010a059c0f7833b007207e40058b4f03c22d6496e8369063611d43b690451556242c56d400b81520214041807302ce07bc0058f4101aa0cec1b4831b08ea4b741d38f4103de00e40fc876d0aa22d2c1f4913f1d0a102c48588d68017020c19d803903f22d34561855101722d4c005800f03723ecc3578053077e2b640fb896f069211ec88b40a982ce04841538167024205ac19d803907120cc41e28e7103de07e407780a906d2244418d80e31b5a014c0fe87928153059c090816b01062f0c0e680a9037e09c20e6c08302ce04845e1837b02d64ab463f416b8712021404181ef067600e40fc845b03c22d6400d83c120da2aac56d412182d6105419d803907120cc41e283c91ce2020c0b381ef03f214bc660801b06d224441e0831b01c636b477c805304a207f40908b7b0f162f8a0b5c08304ce05ac1bc833b00720e24738808302ce03bc2a881cd1b5a014c066826b215630e46ed80271fde1a4c34c819b0d3e1aac35a813905d2085c0e782870eca3092135c33b00720e24738837902d615440e68331078a07bc0fc847d0902134c1c48e7109560cec01c83310792059c0f781f904d60a8e2a98cd0839b0e24041816700720cec18d8369039a0a1c08690ab004e3fbc349869f0d561d940cd8c24839b0cec18d8351063a00e41c48e710372014c7c982a282d702142a88b01067600e41c48e7102ce05ac19883c5079202140f781f908fa12ac24084d3039a09ae6f382d082d715441c48e711f260cec01c808506360c741a8836916a606e4151805282cf05ac281827302ce152c661416785ca05ac2a581672582156c666416782ce0bc413581c70ab630e2135c0ef21861a4c34c855b1baa36641358bbe85e30cec01c81b900a60334077925521861a6435a81331992043c5c041f780720cec76e416b85ca158c2a5816b19fa099c2a5816b03de029c5a3856319fa0cec01c838906620f141e483bf1ce2140c0fc8c77201e1a5c2af86db03ee365425581b91bce014c06682f509e21204168c6390c221a020b5c16b014e0b94178808682d7029c172808702d6152c92a82e521861a4c34f86ab0ab60bcc1838c2705a22efa183c1ef0a9605ac92a90c30d321ad407783891ce23e4c19d803906620f141e4850303f202dc0dc8053019a04cc09c810505d23f6c183819f21ba0a8a183c4f108c212041a286470c02110c340845285eb0cec2e9819f074e0f82179c38904330864738416b8a96029c1728563162e05ac053854b0ac62c5c178c2e504cf0724054416b958a116c19d8039071239c47c9855b16aa06e402980cd03362b6c08383eb01d6099a054c33b00720e2405381ab1eae0bbc24290ab02d602a41698351222d0bbe19d929106390b962a585630106323a053c33b00720e24738805b1b66422c6d68053014e0a8c7d7844483fb029c18c41df927207f449f40ed96fa077c666405780ae195422580ed202a1032171d1391b210b860fa856b00a903d61fa805f01ea023c7d08ed5235635746f9825c85bb18ac8c1914d24090b6e0098cac85af11bc1cc813c85a30dec3b242cf940e374a166c0df04d90b2e0148e5722aa06fc93e42c998922dca06fc0ff01be3fda162c30b086a152c43842bb86f20ddc68142b39cae0e540df929b0e150ab63798311055311848c142a799820a7e0098cc28497092c50242998aa22c02147c0e911b10a360108b2e83f317440fc42899786154c5e24287978615445de410d821a31fa140c3650aa215945e340d581aa2b020f2cefb0ca2188415e4191876e48c2051c5530081026e7699096802f005c04f809b0146079200bc017055e0642139c55f008108461bd821084bf1a7c12f4271a0f2430a137c6950d5a47547f7426b8a0e08ea133c4410265097e087825f047509860e7862109920b0212fc52d20a5093e5f38a310115092e07380eb1f9a2b6a0e8c01302c906960108cac82fb05f41c58339065e07420bec38f0672143c253832f07920f140be853b10a6190c0d2848109d5) (ReplayFast.packedGroup 6 0xa7400b401b803609cc04280631346018c2c880a70152035455981b92492118a06ac0630b222acc05480a700c6152c06a846908c50356093902115e102a600d8afe814f006c06a808504e502860fa89a2813b002c64d401b8ac602a400d809d014e3124643812d02724084162838912de0efc0508111019a046c83640a1a042152c050413980422e1c45492cb08e504b604e80a91346029e2b180a68243152c64f40a78016008466990210a96337a04ec0a9014e048404e85630016156c096817711524b2c5fc409d803602a409c80a7189204848d7809c8243006c0548120814f02a4053413981520204005855b1872158c167812c8243156c2b18cf88103002c040410b80162dd2054c0850151038e0058c2e815302a4031801b01c62bf4041809d071240844b7811108b60efc066810a82371c3436d80f787560f7a04ec02100162ae450a8ad107f60272071c0a90356018c07b80e320da1c2c379822723f503de00d8afc8153018c00d80a901ee020c039902108b60e5438586f31ba62ac40bb810d84422b22039c02100e503de0108b292042152c5a340a980c6006c18980a912e6038e005855b264502a62ad8b42813b03cc117407380e6474c572407386ea03da00dc01b013a01cc05380a90ac60b22054c0210ab6158c85e80a920420b3c61c40a9a17a0b3c62040a78ac6026a04ec08500e7006c0e1902101a9006e00d8073217a152c04e856301433124626821123f102760058c9e8137002c640408d82aa2b6a039d1a500372954005801b0356152c59181e120da1c2c37981ad0202027200dc00b0a96006a031c00b15ed006e59181e1059e2bc200bc1ed0017002c009801705c2006c010808d0016004c67490211a0a005c00d800b00261594020401780c601cc19d803903de002c6f083c903f2010c08d800b011a005c1204063814e026c039800b204207bc01c833b1bc20f240fc80430042018c8cc825d01420e3c73884ad011a004c2b58da30c7a0f1430e82f70d01029e2b4809b8136038c07780730016408400d81ef00720cec6f083c903f2010c0108063233209740508403011a004c6258d05004e40241a18ef101a215943008df519223cf4132409b811a07bc00580130042043405480332332029c19d80431bc207e404d410d8042002c046801b0026018c053902100fe2d4c2b48b1481c707bc00580e300e60cec01c80431bc207e41e4810d023746648c8410d811a005c00580131f222ed2039c0210016023403940e380360234005801301c6408404b8d8b0ad233ea071c01b0042018c04681ef0016004c6748a711aa6139c0b040a9811a005c0f7800b002614a4561803d0479029e03f8b2e80c7023400b800b0a52018c11e40a3871639c401c833b1bc201740c4408d8ac6006c04692390015028619d8ded0151026e1e49190802f005c00d81ef00e2018c0058087007b0e2c73884ad00720cec6f0902100b60dac6d9908b007a06c41d68df1218e124a039c0131955005e00b81d10015005e005808d071639c4256807100c600e419d8de103de005c0388072811b158c010801b1905005e02d836b1b66422c01e83ad0142397c6f88017015901ce00d808680c7002c1c58e71095a408419d801b0026065c1b580868037002c00980630106006c5bf406380c6100c00d807300c209dc041800b0026023419d803920420e2c6f081f91ce20efc05381ab1eae03340778fab03920bbc24689250146114c0718d97078a026c1fc86430886041409986b3011609bc61240e38106023419d807300c200e40538f5700163784031840304ee06ac0fc838b1ce2072481082ef091a249405184530036004c077837b20da3b2455588c101e630aa053c063011a0cec005838b1ce212b40099021032e0d34039801b01de0dec8368aab14664024082802718d62f5a046c00b0026006c0b240638016006c29480631f220a9a031c021014e006c041800b0026018c5da8021011a2e9a031c01b0016004c0319021012e3302031c0210036002c0098d530036002c009807300423184013906d0e161a54535922900c5006e00d855b0106002c071902116f9038e041801b03f5028e25682f901c6496200dc11b0676002c08681ab2042028c2ad801b049d046e08680210ab64a7c654410d814601cc1bd855b00160434810838b187239c48078f930d261a7c35580390eca066c5f3410d814601cc00580130042163413840bba08e4bdc05d40a38ab6002c051810c81c714e434280e304c90436010855b19523aac65240db820e479a053c1ab04563292051d0211f2232fa039c08504ee002c00980a700e605f414640738016004c0518085014e2d140418ac304ee01cc19d80390716378473883bf095a41b450a87090e1a2b6488c86db169a0f1406d83e3019a3d5c25940db802627942e990ed16b60be430e8264814f002c06d808504ee029a00dc37b07d603ac1a381070882006a071c61d078a113206dc08501ab156c58040a9850a37d2053c17d0385028e7c88072811b408404b400b81460694010830b01460234053800b076e07bc1b3862b039e04040c8841f09f210ca053c0a30a9632aa051cf910015025e1b391351dd2068c54f408d8aae152c04b8ce88017002c04640978aae15440c040738042021457c400b801601cc7a080210aa232a2039c073011b)) (q (ReplayFast.packedGroup 6 0x47a381d702e63fdc0a580a50222355450a8c0c80030dcc000401f802e001400d8013003e3d1c0eb8ff7004628542514023802e0a7c00d401f8002005c00d80130ad22d52000c017000a0dec00d8013000202140eb906d0e161c247fb814b0d5a1a7c67e876517f90006005801b0026005c00281ef162e279c0008b47142a075456d40018046002c00b801b00262c8c4f3800506f607bc836870b0e121bcc34f801f08c20c3418883a7000203d404640238036005c00980c2802f01c400b83250aae008c03980050036018c23f81b303ae05cc7a38075003600140eb80170042052c2394075814a0442031c071002e0c942ab8063004601d42a8801b000a075c00b8cf902ee052c5fc40758aa2005c2ab8b128047001400d92b7004501ce00b8af480c7005c00585510aae336a011c24d002f005c05f80050036005c011837b03de002c836828f144207545ef4023803e41b400b800506f60a3c00d84770016288404a8bde802f005c00d91230009007e00281ab23f5005e0428298800b00140388017064900160118063260a008c00f8063000a006c009930718f9008e00f8005013a029c011906d00f21c22011c005003e002c00d80750026008c7188b5c8047018c002801f02aa00ac00d807306f6187c05c90630036008c0f140b9802e0932053c09d007201cc19e81f90016006c00f807500c6005c00281ef0026313458b8d0319fa3244015915508c2037c783409d800a008400d8013166238c46aa4073800a007c00d8063002e0dec0388013072a1c2c38486f30d3e01cc2b48d99021e03b48294073989a0874683401f803e018c1bd91d306f60014201809d00e6006c0098a1504422f6204ec0210036004c631802b02c901ce1bd8017000a100c0b0856909b9007e2118017000a0dec00d801300e6007c0b08b4720da03841ad849a803f0e2401c8361002e006c0f7836d07de007a039c017000a008400d80131662355467583710ad6049c6b54017802e01cc0778745000a0dec00d801300164ab462c4073802e0dec03180730052006c1ca82ad0e1501ce00b806300520014038801b002631dc8368205086d018e00d80130016001464f4017803602140ba800580e600142ab806305fe005c05c9307188d005e00b80050aae321a039c073000a01c419240738846155c002801706f6018c039802b23f901ce00280170aae0dec6228ae1072a22a4555813080c7155c04d80058aa201c4031843700e6018c0058005004e02747f7869304be326204ec00b002e325a002c07300c6005c0058c5318aa02e412f80050d263fba039c55100e2018c21b8551002e018c071800b06f602740138021192e324c7f786930d3e1aac3b2812c80c7005c00d80850aa60dec08182ff00c601cc01584ed133e23742314073802e2ba405c8aea80c701c400d8085002e040c03980390aa615440f7838906c2018c0158419067a25bc19983c9078a12944cf84ab1bce0354320835d09a64a12031c071002e01cc2a8837b15d230e41ca8aab0219005e0538063002e155c1bd801b02ce0b2c64441678aae026c053c063017e018c00b801b06da154c01081ef0016038c01380a71932324c5108ca122f200e45ef81cf05ae0b72031c01b0aae154c0318c910c3e005c2a8816702d6080464581e3004611842318c8882d7155c0318af482cf02a4031c0170206006c0428aff0552118a00bc0630aa6155c00d80171922223c054c5570135005e031855100e210dc2a981ef0016005c01c838906c2029c0548ca080c7006c1b685530aae018c0428c91024f112430f8e9880c701c404380630aa60dec00d810300560e5438586f3061e0e9c54a8b0680c70fbc2a985570aa2008400d81ef1872018c0428c911882282422483890515018e0f78ae1139a049c0318af280f31a7c1bd801b0026362408780e100f10596010801b002640ac6aa41618036004c0058cfd189a474c66f41558036004c7188af082734bac00d413197960414262412d84422f7a090ce310035007e00f824c80e701cc10a4063867a018a081c00b085d03560dc833d0072006c0f7838912de0ccc1e483c5094a379c12e85dd09e21dc41ae40bf80e204c2053c00b043d028600582370035018e01c80a6803f016c166401b824207d4031801b00c2268a00dc0bf01aa028409082e10242155c0e990bd0366006c01081ef001608cc00f88b3240208c406780d12142120c1a4834d069e15e412e918512de13cc6b340d5817e040c06a411b80720e241b0805b01e23fcc04783fb1f4204540ec4103801642f40e9801f1fce08c205fc0bf0036002c23640bf82420b84096801b00c604e481080bf0056040c171812d0036048408d906d0e12088434f8c1d020e3ea2081c063025a04e419e80a1017e00ac1c490a9094a25bc1e2803906c207bc1b783ef0206185c8368fd1083d04e691a81208143018c0508120825b006c0b24121803632340318591053a048208dc0630036285489c88a900560414087811a8243021406a411b887a2bba06ac01b160502fe00d8c3a81530cf4053c389066602fc19840638016327400dc01b00c601844d1801b1f2a018e2b18062810307d41924063801612fc0858563003601c40308087003601c414e806301024084005812080c7006c031800b0042334c1bd8e57004240b2031c01b00e2) (ReplayFast.packedGroup 6 0x46dc0ee919504ba3b2c09f82d2819f041c0854023a5d6008c126406581c6008e0988023253e033a011c02300ca07ec055d12901bd0196032812b01560352095cf03031902ae03281fb004603bc0d58529031a072c7b2848b1dfa12e413c80ab0985019601181fb09ea3aa40f6402380460194067c4bd03f601c40f1406590de002a011c1fb00e204ac98d812b001601c40fd819504c6072c13b81ab035e038406f81c70c56464c389802301ce47ec0f88233112e024c3ad848908ee0e9c85080cd019e0f940d180648047008c7a441c78072072c7968361039601da0d7c07103f6065413181cb035614a4190849d21620d0425c89190dfe037c37984cd09c906560fd80710a060792095c12b001504c6098819503f6035403881af031a3d040f141af83f60e1c27a81d100163aa486186930d3e08ec03c812101ba06bc0e380de835f04b413b80b7044203847c58fbc8263065406a81fb00e210dc75580de80d702a40358130832b06bc0ca81fb01be44a4005419583b206bc100836d097a07ec294827701be01e42338f49025a039c07481211c5e04f40e7819503ae38dc22841d9835e081410881fb00ea03bc0ec4205840206bc102821181c200c477580de840b18ac0e781fb012a02e48c986ff216107660fd80950172076429341af84020814108836925ba00e489a83a708ea084c0cd8f93028a095c0d7421383f601e4013800b0242280c6eb919a84233e44102c20500f203840fd8027042108165358204842342c437f86951fde002a102c0e11d4a0482100c547031907f61a483591dd107ee042800483f30e4c18240bd81e202f208dca8b023507de009822883bf37740ef403d951600f202ac1f500a907be111823e802b161400a41c5838a06320f6c12d011604820e3c3ab05fe009c27a81c708d2084a0f3c487077644720f2c29d01bd078e21b80de83c338cc06f41df9c0e448405a41d9a4c642c2085c10f0215075e315836d05f23f740f28260800300048ba41d580020e5a0e9c0010449074600090ea839b00046c041c9800227f20e1c001150506c60008a78835b000459d41a580022b4a0d1c0011511067e0008a84833b000453e4199800235f20cbc00118d906460008d48831b000465b4189800235da0c0c0011b0505fe0008cf282fb000466a4175800233d20b9c00119d905c60008a4082d7000459a4167800235c20b2c0011ad905860008b3682bb00046bd4155800234820a9c0011a1905460008d1a8297000468e41498002348a09cc00119dd04c60008c12825b0004514412780022ffa090c00117c104460008c14821b00045e8410b80023042081c001181d03ee0008bf281ef000467840f5800235fa076c00114fd038e0008c8481c3000465140df8002325206ec001196503560008cb481a7000465d40c380022de205fc001197102e60008c5c815300046a340a780022c9a052c0011a8502860008ce0813b0004533409b8002353204ac00118a102360008c68810300046214079800230ca03ac00118cd01ce0008ae680c70004507403f80022c6a01dc001161900ae0008b38804300044ed401b80022eb200bc0011575002e0008cb0800b2bec000c001001600a488f801b0026001400b8cc28003001400b803b0036004c000802100e600fc19e807f20fa2d1c1d58063089a25845a7840f20561c3c6f8802b022203ea031c01b0026005c01d800100fe00840398005168e12f4125802b014225b4180403f8042000400b801b002601d2000c0170002006c009815c800b0014031801b00f200ec19e803f094a08d485940798076018c19e8005007e129483e838d002e006c009802102a201740f783ef078a0a940808f4e80c7008400b809c8017002c00d8013002e327a002c0630102005c00d8013012a001203ac07f166101ce00b803b0002006c009800b1646079c68b406380c6006c00b801300e6323c01d84bd14d101ce00b801b002601cc041807880e7005c000801b00262b140428b9080c7005c000801b0026002c0a48b9c802f01d400b8063010600ec00d823500e5018e03a806306f2023203ac017010602a200bc06300c2005c043407380c600a403083790a12395a00bc01700c6101c01d406380c601fc03185570995018e1bc8017000a01cc03a803b0002006c0428abf157a018c1da8153005618049698ab080e701cc03ac139010d01ce0008005002e0de401d808503722af4010839515721c341c4889f0db625bc06683bf01ed00160908004807701cc01d80dd003501ce01d809b00ea01cc052801b0026020c2b4912919f9029603a809b010601cc05285690036004c15d808c814b01d4041801b013601cc44784208143006c009807f15e1027616d801a813700ec00d801300ea025603f8b0480f301fc58b40758076000400d8013170101ce050803b8aae00ea031c3ab157900ee1bc800b0076018c039855101a501ce039807f00e9018e031837900f201d4046c2b3003501e603f807280eb00ec2a88b1280e700ec00085511719018e04d803b8002002c04285512645008e2308454802f00040854005956600060008017000a0dec00d8013004644ec01d906d1cb60a3c1d39169183d00ee011800100c201c4043800100520014836870b0de600ea011c0170141007e0bf81de8003005c002801b0026008400f847f0366))) (q (q (ReplayFast.packedGroup 6 0x1741f7826d1fc6111c2248537008a1932001c36706320cfc88b83d100060c8c82e88da80070d9c88b83d106ce445c18c833f0036020c2288623226601fc0138037009a195483884610d460174010803f0082016477e8047021204d435986b10d5a1aa47b58203001a000c003800f017200640084047833a4a9201fc1c90036020c22886550d4600ee02e92a50081008600d83670106114431191330caa0c6483886a300ba039c4db8021039200ea010c01b0106114431180e7136e0d9c18c807f0caa41c4351805d01d2008401dc5130081009e00d8083007603ec0748026806f0d9c18c804d067e00dc13c906a806f00dc01f812f11ea0f6c477403f809e01341048874806f013c0268037007e0824439403f87b204bc478403787ae0f541048876804f006c04180fb02721c94050401b8012030a00bc08301c5000600480310026000400d810302d6059403a816701d201a480781510d261aa410180a30149000600480310026000401b840b0e2e1c6c38f86ab0d521bd434e8027002e06b40d2816100e6080c7e080a7014600fa013cfef0006009c0868f6b011901161fc85f704d900f615c82bd013e009201cc1090a4e1a4c34c86a90d6a10a47bd87408063030c041800b01c602fc018854d031900c607192eb000a00e405f81791e8200cc0ea803121864b7434986fd01aa038479f812d01ba447402e82950722056c7e28f1b077e3cdc0704039a5d602ac002403183aa430c34c8dd501de079c02e83a7076606847aa919b01ba0f9c0e9839121463c840e48f2e805b01fc002402380ba011a00fc33f226d00260328013004602fc00f800900aa01ac02d803d001603f41b5806f0242041c07583eb01c2144406b802d0d4202240668e85086206a200fc07100d603c44ff805f001200f402a800b006203c44a2890b06d601bc047804904ea0a6c27e8eb1015a1db40228259028a066a00cc0a9032602e2004c00900aa002c090817701bd002602a800903ea01c402f808f00a20e3c1fd806b01e23fcc4ff8fa1022a00e400c84531cea3b14033806d205e07d470f82ed003d019e7f9811507f603c47d0838f1cea3b147b9808f00de40bc14d825d1d6202b425489f5009a13ba00cc63d1fe604541fd80f11f42023c02f902f003209741769246807303c44ff803900ce114c04281810aba03d2033c0f113fe07d4040834f1fe604541fd80f11f420e3c047805f132a042c033819b205e3b2a040c3fb1ee603c4047806f05420a6c14b8eb1015a43241324039811e07d401c811b033602041a7806787f63e4c729818500cd02061c7803906c20fec0788fa11ee63fcc047806f205e0a6c2c9817a80a3015400481f500e2113403580f1010207dc04382eb00a20d3474481f31f42234c7c48e1f13ea45244c0898307b22202028c07103ee03c4226808f00de02f40ff80d1008a01340cd835f06aa25fc45980510eae131a042c1df06823b242b08198810303c401c819b01023a240f98fa125ea08b40c78128810300e404783fd03fe01341934055801201c4035805b01fe0dbc02a8085071e0fbc1d68283011602041a580d30242041c04a9095241e0dbc07f805b12123a6c8f285b90169025617580cd026e1ac434f8fbd0ac20642040c07101f204b4040408b87de053a042c36f1fee03fc0048071030e033c091808508a2021c17588e90556106c20e87571242032a043c15d1f62026a02ac06b06de016c545838b00720d8402a83ef075a0a0c48484fd1ee2185c8f2405580e201ac545838b00720d8404090211fee03fc00480cf0246021c22881df00aa0bac47488f70556198c47c40878012021632a805481030dbc02d8f75030e434c1fd8291121101ae1b9800880cf38a487d80e480130024071403d86d600f48108ee880130214004403181c23ed406e400980120012016c6a51f7900260048071053a038a004c18d005a002406f80e3035600c4033822b0015019e03380e102da0482033c1ab1bea0334090810704de1acc06d4031835600c4045822b036100c60d580ef01aa022c8fd80f322d2173c2e583171189002601680df0012002c535809703a200c4807806701d20432018c6930d3e00c40b4810c8063009c0908f5101c10026077800903a2019a004c0650d361a4c34c86bd0d561ad40e88031010201ac004810d02da02e2004c0ef08ca0d14301860500120482040c1fd007239c42568f93153e0d44012808924fe0482018c03101e6023c34f80e11f623ef496480dc806307f410c400981de1aac013810701b2002409a86e902ad00b613b8023005a07340bf81c302aa06e401884850416051a018d02103223aac0b3816d022203bc01883810386065c013814d1b7a02540c4402d80e200b406f81b300c212148fd8086805b09dc011802d02ea05c40be808120423aac01380a102e63d441c0803101de03ec0a68dbd02720256082812a805b09dc01180951d56043c0988eab019a1a4c005833f0372014c016869f1ea6227c5b680dd016e03840b68fbd020a065204ac149012a4084013900f02a63d443498031024e1a7c0478fbd1ea604140a580f31149043e755813103720cfc13b8b6d1d561a6435a800b01de036c0998105021e037405b819598d60482098d00f00ea0744861412b816e31aa032c0bf0047008c0c6854d00c9042e04780f1045a) (ReplayFast.packedGroup 6 0x1f40ac853912a60102002d1870139000e001801b002a0014080800c800b000c06f80090062006c2c8801701220224008803300ba0a54007836d00ba04b40028121005238e406e839107de09b47a78f2e802f00240088017001e006c05780cd006200642c880bf000a048483f80e90d321ad484980d3152a03741c180388033000c06f40118012006c0018031027a004200bc0170035005600980118b22037a007c07f0035003600480308007009400f80d50036009400f80270006118418e8ea1069e003c096800c801f0cec1c98033209e07ac173804f0a8a1c9c6fc400d80061184012801900361a8c8e28233001e05ba001c003001600ac00d80270726009400f8efd00321a8c0418033001a195402091990c7a0044824803525be062c8e28014802300340128efd0036020c32a8041005e0d3c750801b004e0094351804d0b1202440968020801b006c0128efd0106004400680408023006c0018453004e0094351803300ba46642128037069e13fc7508f670122004201bc01b000600bc2298027084a00943518019006646648e2805d006e00ec0a091ef095e3a5a01dc01b00ba1a8c0128027005e00dc750834d0006114c2128019006646648e2802b0726007c96f8643007615fc1e78f5d007a12d403d853e807b08e4839403b803e3bf42ef862d125a23443938f98806f123423c831504d100d632a820d008100be18c834f063a00ac00d8027004a007c00c8033005e11e41c986a300ba412496f821b238a246c6d880351b6e02448f986431da500ae00d8027004a00643518033222e0cec8c38043069e104c8c840278012000c01840258012009c18c834f0036000c01883930056009403d8540805f37b42d7892500a5009e00180250032006c19d8027023200da013c0090036020c001833f00320094018801300fe24040ed833b00f601340138245006e00f401788ff007500f62f385e50b5e3a841a789c6804f0024026801b004a01ec0418003067e0064018801300fe24040ed833b072600ac351803300ba009c3a9803b04f202c47618091007a172c2f2825d0b5a0b6416f82b8807b002401880130036020c19f807f03b60cec351803300ba09241218037052609fc01e90e70b5a3a6c4e3403b807621ec4ac83db128d00ee01d887907b2253a01dc3d707aa21fa015c009004a0064001801b006200ac19f833b006e10e421d863d00fe002401880130036020c0ed890112aa25241eb83d510fa37744ad4037801200c4009801b010611341e8807f03b624040708f8d01b900ae004801b000600c4009808300fe076c480802b000611344a0402b8012006c012800300621734351807b06320d3c1a68013010601fc0ed831d05ce00cc08c843b0c8618f470c801d0056014c6e182fb0026006c019805d1ca6115c39384910b7a026415b402b8306394a012c009000600c400c80030036020c019805d00260e4c6db81e9004a3a8418e834d067e0cec0138f5d0075009e482820f079d009600d807f0106004c0ed8901006636dc0f4800300ba4bdc0128027067e0cec0268315120a004c00d80830076006c1c9805d1eba0d7c4b2820d058637640174027803600cc02e8025004e36dc03f904f0726004c00c80030d460c64029834d005606d45b68f7f04fa0a144828f5d006d00ae1a7834d003600cc6db839300fe413c00990491efe09f4142803700563d7201bc01b0106015a013c01b006636dc0f48393209e004c00c86a30106013c18c831d069e40a401381bb04f600dc01dc007008100de18c834d003600cc1c98db700063d7418c831d0032000c015c013034e0d3c00d80331fb214e422b81f91f0e09942294027a092097200cc0090006006c351808300ba091c12b825b236600c41c98019023a009c0de804f016e0c740af8f5c804f006c00c91b3023a095c02e802725ee0ef2013c009003646cc0018031004e0cfc01d8df5006e006403f8013010604740ed8901072600cc02e8ea1069a3d7406280c9006a04ec015892d007e0662015c02b035a241c039403f81aa01e40b180e2806f002400d80030062006408e83932366095c123805d006e009c19f85e50afa16bc0a28ea101920d347ae40379bde013c18e40198012006c8d98003006200ec12b82470106028c2268037110a00646f78ebb037900660048003003611348d98031014600dc01d8885004e0cfc00c403b809a012c013403784ae017406482070795009e12d825704a6091c351805d01760c72010c31506063b4a00cc279213d000e91d8367222e41c400d86a3010600cc00182550042006401386550082187c848402786ce0c6419f88db0036006488b803320e2000c01083d10645006600d803320e20d9c88b800300420064228402184a201741c8919907de454c08f901f088e116448283cf004a162c97b8efd0a01006622480030caa006c12a86a3010600ea008c025055e003e09f81ee8007006c0418003001e004408c813d00810046001800f00360d9c0089071222e1a8c02e812507220fbc1368459003223fc95781a31e36185a00cc003024a0fbc1b391b08023188c89991ed0249003e00d836706320cfc04180078caa0304009800d0332158407b400386ce41c488b801b00660174001839107de2a341368459000e24141e78025030a225c0a2400d8ace15640bf40078722)) (q (ReplayFast.packedGroup 3 0xb5417e8fdd016601dc2e7819f230e0014076819d0682263a003c1bf000e05c40e08062800f004c03b800c8003000c1d38001001a0edc0f040018036000c009859101be0edc00090a30016000c1d3903b07d60482000c0030036004c2c880df07660edc1c980610066017414a83a7089a00241e58007000203cc047819b1216045c817800f0022044c0a1876c80230964938400f8066066c047805d052a01f48da80230b0a3f0a003c01b0026164406f8083000e08a40a340078036020c003801b0026020c020400980060eec1d9801b0726004c02e803301060cec738801d036a028c16383cd036e39cc0638df50bca) (ReplayFast.packedGroup 1 0x802d0035000600d80830006000400283b7001a004c0e280e2800b06fc00d808301be1644009800d020218ac1b680070466024c4f682bf0582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28780 : (runProg 6 (evenMask 217) (s28780,get4 s28780 0) p28780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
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
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h68 h72 h74 h80 h85 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4468,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u56 Z1210 56),Z6282,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2325,Z7356,Z2325,Z2325⟩,Z3158⟩,⟨⟨(R u72 Z382 72),(R Z5005 u48 48),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1428 91),(R Z6618 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2581,(R (R Z7568 u21 21) u85 85),Z2581,Z2581⟩,(R Z3312 u120 120)⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R Z5317 u36 36),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6967 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2748 u85 85),Z7679,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3645⟩,⟨⟨(R u91 Z970 91),(R Z5725 u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),(R (R Z7105 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2934 121),(R Z7815 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4552,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6412 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2381,Z7388,Z2381,Z2381⟩,(R u94 Z3199 94)⟩,⟨⟨(R u74 Z492 74),Z5090,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u94 Z1535 94),Z6684,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2616,(R (R Z7596 u21 21) u85 85),Z2616,Z2616⟩,Z3384⟩,⟨⟨(R Z771 u80 80),Z5388,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,Z6998,Z1765,Z1765⟩,⟨(R Z2802 u120 120),(R Z7745 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3750⟩,⟨⟨Z1019,(R Z5789 u48 48),Z1019,Z1019⟩,⟨(R u121 Z2106 121),(R Z7137 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7849,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),(R Z6464 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2431,Z7503,Z2431,Z2431⟩,Z3247⟩,⟨⟨(R u91 Z548 91),(R (R Z5150 u36 36) u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1552 94),Z6897,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2649,(R (R Z7620 u21 21) u85 85),Z2649,Z2649⟩,Z3509⟩,⟨⟨(R u65 Z866 65),(R (R Z5466 u36 36) u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7022,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2856 u120 120),Z7767,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3835⟩,⟨⟨Z1107,Z5866,Z1107,Z1107⟩,⟨(R u44 Z2172 44),Z7169,(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z2998,Z4296⟩⟩,⟨⟨⟨Z247,Z4688,Z247,Z247⟩,⟨(R u27 Z1395 27),Z6566,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,Z7536,Z2541,Z2541⟩,(R u56 Z3273 56)⟩,⟨⟨Z666,Z5190,Z666,Z666⟩,⟨(R u91 Z1592 91),Z6947,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2688,(R Z7652 u104 104),Z2688,Z2688⟩,Z3594⟩,⟨⟨Z916,Z5494,Z916,Z916⟩,⟨(R u101 Z1902 101),Z7064,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2874 56),Z7791,(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3879⟩,⟨⟨(R Z1170 u21 21),Z6086,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R u44 Z2246 44) u48 48),(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,Z3100,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4492,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u56 Z1219 56),Z6356,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7361,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R Z3180 u30 30)⟩,⟨⟨Z406,(R Z5039 u48 48),Z406,Z406⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6628 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2585,(R (R Z7573 u21 21) u85 85),Z2585,Z2585⟩,Z3317⟩,⟨⟨(R u16 Z728 16),Z5331,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6972,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 Z2764 56),Z7684,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3689⟩,⟨⟨(R u91 Z979 91),(R (R Z5754 u36 36) u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R Z7110 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2939 121),Z7835,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4568 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1330 u10 10) u30 30),(R (R (R Z6420 u21 21) u85 85) u104 104),(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R Z2404 u48 48),Z7395,(R Z2404 u48 48),(R Z2404 u48 48)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u74 Z501 74),Z5097,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u94 Z1540 94),Z6708,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2627,(R (R Z7601 u21 21) u85 85),Z2627,Z2627⟩,Z3405⟩,⟨⟨(R Z775 u80 80),(R Z5401 u48 48),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1791,Z7003,Z1791,Z1791⟩,⟨Z2806,Z7755,Z2806,Z2806⟩,Z3757⟩,⟨⟨Z1026,Z5809,Z1026,Z1026⟩,⟨(R u44 Z2119 44),Z7143,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2955 57),Z4248⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4640,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u91 Z1382 91),Z6488,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2464,Z7508,Z2464,Z2464⟩,Z3257⟩,⟨⟨(R u91 Z558 91),(R Z5155 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1564 27),Z6918,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2656,(R (R Z7625 u21 21) u85 85),Z2656,Z2656⟩,Z3536⟩,⟨⟨Z888,(R Z5474 u48 48),Z888,Z888⟩,⟨(R u101 Z1889 101),Z7026,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2861 56),(R Z7773 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3859⟩,⟨⟨(R u94 Z1132 94),Z6040,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2214,(R (R Z7307 u21 21) u85 85),Z2214,Z2214⟩,(R u57 (R u27 Z3015 27) 57),Z4316⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4708,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u27 Z1399 27),Z6578,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2560,(R Z7541 u104 104),Z2560,Z2560⟩,(R u56 Z3282 56)⟩,⟨⟨(R u16 Z673 16),(R Z5261 u48 48),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1606,Z6953,Z1606,Z1606⟩,⟨(R Z2695 u120 120),Z7657,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3615⟩,⟨⟨Z927,(R Z5535 u48 48),Z927,Z927⟩,⟨(R u101 Z1937 101),Z7085,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2878 56),Z7795,(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3883⟩,⟨⟨Z1193,Z6098,Z1193,Z1193⟩,⟨(R u37 Z2278 37),(R (R Z7329 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4520,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u72 Z1235 72),Z6378,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2367,(R Z7372 u104 104),Z2367,Z2367⟩,(R u94 Z3188 94)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5078 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u94 Z1483 94),Z6662,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2589,(R (R Z7577 u21 21) u85 85),Z2589,Z2589⟩,Z3341⟩,⟨⟨Z739,Z5361,Z739,Z739⟩,⟨(R (R Z1735 u36 36) u38 38),Z6977,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z7736,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3696⟩,⟨⟨Z989,(R (R Z5769 u36 36) u48 48),Z989,Z989⟩,⟨(R u101 Z1999 101),Z7116,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2943 121),Z7840,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4584 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1347 74),(R (R Z6436 u21 21) u85 85),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2414,(R (R Z7492 u21 21) u85 85),Z2414,Z2414⟩,Z3219⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5112,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u94 Z1544 94),Z6887,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2639,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2639,Z2639⟩,Z3469⟩,⟨⟨(R u16 Z789 16),Z5409,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1813,Z7007,Z1813,Z1813⟩,⟨(R u56 Z2813 56),Z7759,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3784⟩,⟨⟨Z1030,(R Z5820 u48 48),Z1030,Z1030⟩,⟨(R u74 Z2150 74),(R Z7149 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2975 121),Z4268⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z4656 u48 48),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u91 Z1387 91),(R Z6540 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7523 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3262⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R Z5172 u48 48),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u27 Z1571 27),Z6923,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2665 56),(R (R Z7631 u21 21) u85 85),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3564⟩,⟨⟨Z901,Z5479,Z901,Z901⟩,⟨(R u101 Z1893 101),Z7030,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2865 56),Z7783,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3864⟩,⟨⟨Z1137,(R (R Z6052 u21 21) u85 85),Z1137,Z1137⟩,⟨(R Z2221 u108 108),(R Z7312 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4336⟩⟩,⟨⟨⟨Z300,Z4732,Z300,Z300⟩,⟨Z1420,Z6592,Z1420,Z1420⟩,⟨Z2570,(R Z7545 u104 104),Z2570,Z2570⟩,Z3296⟩,⟨⟨(R u74 Z702 74),Z5282,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 Z1636 94),Z6957,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2699 u120 120),(R Z7663 u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3632⟩,⟨⟨(R Z934 u66 66),(R Z5601 u48 48),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1941 101),Z7093,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2916 57),(R Z7805 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4064⟩,⟨⟨(R Z1197 u85 85),Z6160,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2307 101),Z7334,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4532,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6392,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2377,(R Z7376 u104 104),Z2377,Z2377⟩,Z3195⟩,⟨⟨(R u74 Z486 74),Z5085,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u94 Z1529 94),Z6674,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2593,(R (R Z7592 u21 21) u85 85),Z2593,Z2593⟩,Z3376⟩,⟨⟨Z765,(R Z5377 u36 36),Z765,Z765⟩,⟨(R Z1760 u66 66),Z6992,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2797,Z7740,Z2797,Z2797⟩,Z3743⟩,⟨⟨(R Z1013 u4 4),(R Z5774 u36 36),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u121 Z2093 121),Z7133,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),Z7844,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4164 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4600,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u74 Z1353 74),(R (R Z6442 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2418,(R (R Z7497 u21 21) u85 85),Z2418,Z2418⟩,Z3240⟩,⟨⟨(R u27 Z522 27),Z5135,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1548 94),Z6892,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2645,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2645,Z2645⟩,Z3489⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R Z5424 u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1847,(R Z7012 u104 104),Z1847,Z1847⟩,⟨Z2850,Z7763,Z2850,Z2850⟩,Z3816⟩,⟨⟨(R u68 Z1034 68),(R Z5850 u48 48),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u74 Z2162 74),Z7164,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2979 121),Z4280⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4668 u48 48),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1391 91),Z6556,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2519 121),Z7529,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R u56 Z3266 56)⟩,⟨⟨Z642,Z5180,Z642,Z642⟩,⟨(R u91 Z1585 91),Z6929,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2681,Z7647,Z2681,Z2681⟩,Z3575⟩,⟨⟨Z910,Z5485,Z910,Z910⟩,⟨(R u101 Z1897 101),Z7034,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2870 56),Z7787,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3874⟩,⟨⟨(R u94 Z1141 94),Z6068,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u44 Z2233 44),Z7318,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3074,Z4352⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4957,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1424 91),(R Z6608 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2577,Z7556,Z2577,Z2577⟩,Z3303⟩,⟨⟨Z706,(R Z5296 u48 48),Z706,Z706⟩,⟨(R u94 Z1647 94),(R (R Z6962 u21 21) u85 85),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u101 Z2732 101),Z7674,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3639⟩,⟨⟨(R u27 Z945 27),Z5700,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),(R Z7810 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4084 u36 36)⟩,⟨⟨Z1203,Z6254,Z1203,Z1203⟩,⟨(R u101 Z2316 101),Z7339,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121),Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1212,Z6286,Z1212,Z1212⟩,⟨Z2329,Z7357,Z2329,Z2329⟩,Z3172⟩,⟨⟨(R u72 (R u68 Z385 68) 72),(R (R Z5014 u36 36) u48 48),(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u91 Z1429 91),(R Z6620 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2582,(R (R Z7569 u21 21) u85 85),Z2582,Z2582⟩,(R Z3314 u120 120)⟩,⟨⟨(R u94 Z717 94),Z5318,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6968 u21 21) u85 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2753,Z7680,Z2753,Z2753⟩,Z3651⟩,⟨⟨(R u91 Z971 91),(R Z5735 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),(R (R Z7106 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2935 121),(R Z7816 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4556 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6414 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,Z7389,Z2382,Z2382⟩,(R u94 Z3200 94)⟩,⟨⟨(R u74 Z495 74),(R Z5092 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u94 Z1537 94),Z6694,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2621,(R (R (R Z7597 u21 21) u85 85) u104 104),Z2621,Z2621⟩,Z3385⟩,⟨⟨(R Z772 u80 80),Z5389,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1786 u36 36),Z6999,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2803 u120 120),(R Z7746 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3752⟩,⟨⟨(R u68 Z1021 68),(R Z5796 u48 48),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u121 Z2109 121),Z7139,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),Z7850,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4624 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),Z6472,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2432,(R Z7504 u104 104),Z2432,Z2432⟩,Z3251⟩,⟨⟨(R u91 Z550 91),(R Z5151 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1554 27),Z6898,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2651,(R (R Z7621 u21 21) u85 85),Z2651,Z2651⟩,Z3510⟩,⟨⟨(R u65 Z872 65),(R Z5467 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1879 37),Z7023,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2857 u120 120),(R Z7770 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3837⟩,⟨⟨Z1108,Z5868,Z1108,Z1108⟩,⟨(R u44 Z2175 44),Z7170,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4304⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4692,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1396 27),Z6568,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2553,Z7537,Z2553,Z2553⟩,(R u56 Z3275 56)⟩,⟨⟨Z669,Z5191,Z669,Z669⟩,⟨(R u91 Z1596 91),Z6949,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2689,Z7654,Z2689,Z2689⟩,Z3596⟩,⟨⟨Z918,Z5496,Z918,Z918⟩,⟨(R u101 Z1903 101),Z7065,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2875 56),Z7792,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3880⟩,⟨⟨Z1181,Z6088,Z1181,Z1181⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R Z7326 u21 21) u85 85),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R Z3101 u108 108),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u72 Z1230 72),Z6362,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7367,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,(R Z3181 u30 30)⟩,⟨⟨(R Z429 u10 10),(R Z5066 u48 48),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1470 u30 30),Z6654,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2586,(R (R Z7574 u21 21) u85 85),Z2586,Z2586⟩,Z3319⟩,⟨⟨(R u16 Z729 16),(R Z5333 u48 48),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1712,Z6973,Z1712,Z1712⟩,⟨(R u56 Z2766 56),Z7685,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3690⟩,⟨⟨(R u91 Z980 91),(R Z5755 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),Z7112,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2940 121),Z7837,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4572 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1331 u10 10),(R (R Z6426 u21 21) u85 85),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2406 u48 48),Z7396,(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R u94 Z3204 94)⟩,⟨⟨(R u74 Z504 74),Z5099,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u94 Z1541 94),Z6710,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2630,(R (R Z7602 u21 21) u85 85),Z2630,Z2630⟩,Z3441⟩,⟨⟨(R u16 Z778 16),(R Z5402 u48 48),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1799,Z7004,Z1799,Z1799⟩,⟨(R u56 Z2808 56),Z7756,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3776⟩,⟨⟨(R u68 Z1027 68),Z5814,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u44 Z2128 44),Z7144,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2956 57),Z4256⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4644,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u91 Z1383 91),Z6534,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7509,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3258⟩,⟨⟨Z560,Z5162,Z560,Z560⟩,⟨(R u27 Z1565 27),(R (R Z6919 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2658 56),(R (R Z7627 u21 21) u85 85),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3539⟩,⟨⟨Z894,Z5475,Z894,Z894⟩,⟨(R u101 Z1890 101),Z7027,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2862 56),(R Z7774 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3860⟩,⟨⟨Z1134,Z6046,Z1134,Z1134⟩,⟨(R Z2217 u108 108),Z7308,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4320⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4724,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1401 27),Z6582,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2562,(R Z7542 u104 104),Z2562,Z2562⟩,Z3291⟩,⟨⟨(R u16 Z675 16),(R (R Z5270 u36 36) u48 48),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u16 Z1626 16),Z6954,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2696 u120 120),Z7658,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3616⟩,⟨⟨(R Z930 u66 66),Z5556,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1938 101),Z7086,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2879 56),Z7796,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3884⟩,⟨⟨Z1194,Z6100,Z1194,Z1194⟩,⟨(R u37 Z2285 37),(R (R Z7330 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3106 57),Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u72 Z1241 72),Z6380,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2368,(R Z7373 u104 104),Z2368,Z2368⟩,Z3192⟩,⟨⟨(R u65 Z443 65),(R Z5081 u48 48),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1499 u85 85),Z6664,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2590,(R (R Z7588 u21 21) u85 85),Z2590,Z2590⟩,Z3372⟩,⟨⟨Z761,(R Z5366 u48 48),Z761,Z761⟩,⟨(R Z1737 u38 38),Z6978,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2784,Z7737,Z2784,Z2784⟩,Z3726⟩,⟨⟨Z1002,(R (R Z5771 u36 36) u48 48),Z1002,Z1002⟩,⟨(R u101 Z2000 101),Z7128,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2944 121),Z7841,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4588 u36 36),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 (R u74 Z1350 74) 94),(R (R Z6438 u21 21) u85 85),(R u94 (R u74 Z1350 74) 94),(R u94 (R u74 Z1350 74) 94)⟩,⟨Z2415,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2415,Z2415⟩,Z3233⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5113,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u94 Z1545 94),(R (R Z6888 u21 21) u85 85),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2641,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2641,Z2641⟩,Z3470⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z5410,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1814,Z7008,Z1814,Z1814⟩,⟨(R u56 Z2815 56),Z7760,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3786⟩,⟨⟨(R u68 Z1031 68),Z5829,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u74 Z2152 74),Z7159,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2976 121),Z4272⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),(R Z4662 u48 48),(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u91 Z1388 91),Z6546,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7525,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3263⟩,⟨⟨Z618,(R Z5175 u48 48),Z618,Z618⟩,⟨(R u27 Z1572 27),(R Z6924 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2675,Z7643,Z2675,Z2675⟩,Z3568⟩,⟨⟨Z906,Z5480,Z906,Z906⟩,⟨(R u101 Z1894 101),Z7031,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2867 56),Z7784,(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3866⟩,⟨⟨(R u94 Z1138 94),Z6056,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2222,Z7314,Z2222,Z2222⟩,Z3052,(R Z4342 u48 48)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4943,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1421 91),Z6596,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2571,Z7552,Z2571,Z2571⟩,Z3297⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z5283,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨Z1641,Z6958,Z1641,Z1641⟩,⟨Z2700,(R Z7664 u104 104),Z2700,Z2700⟩,Z3633⟩,⟨⟨(R Z935 u66 66),(R Z5670 u36 36),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1958,(R (R Z7095 u21 21) u85 85),Z1958,Z1958⟩,⟨(R u57 Z2923 57),(R Z7806 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z4072⟩,⟨⟨(R Z1198 u85 85),Z6238,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2310 101),(R Z7335 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121),(R Z4432 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6402 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2378,Z7384,Z2378,Z2378⟩,Z3196⟩,⟨⟨(R u74 Z488 74),Z5086,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u94 Z1531 94),Z6676,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2594,(R (R Z7593 u21 21) u85 85),Z2594,Z2594⟩,Z3378⟩,⟨⟨Z766,(R Z5379 u36 36),Z766,Z766⟩,⟨(R Z1761 u66 66),(R Z6993 u104 104),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2798,(R Z7742 u104 104),Z2798,Z2798⟩,Z3745⟩,⟨⟨(R Z1014 u4 4),(R Z5776 u36 36),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u121 Z2096 121),Z7134,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),Z7845,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4604,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1368 27),(R (R Z6446 u21 21) u85 85),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2427,(R (R Z7498 u21 21) u85 85),Z2427,Z2427⟩,Z3241⟩,⟨⟨(R u91 Z541 91),Z5136,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1549 94),(R Z6893 u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2646,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2646,Z2646⟩,Z3491⟩,⟨⟨Z830,Z5445,Z830,Z830⟩,⟨(R u68 Z1848 68),(R Z7013 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2853 u120 120),Z7764,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3823⟩,⟨⟨(R u68 Z1035 68),(R Z5851 u48 48),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u74 Z2163 74),Z7165,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2980 121),Z4284⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4672 u48 48),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1392 91),Z6560,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2523 121),Z7530,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3268⟩,⟨⟨Z644,Z5184,Z644,Z644⟩,⟨(R u91 Z1586 91),Z6930,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2682,Z7648,Z2682,Z2682⟩,Z3587⟩,⟨⟨Z911,(R Z5491 u48 48),Z911,Z911⟩,⟨(R u101 Z1898 101),Z7035,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2871 56),Z7788,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3875⟩,⟨⟨(R Z1144 u85 85),(R Z6072 u104 104),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2239 44),Z7319,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3089,Z4360⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4958,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1425 91),(R Z6610 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2578,Z7558,Z2578,Z2578⟩,Z3306⟩,⟨⟨(R u94 Z707 94),(R Z5297 u48 48),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1650,(R (R (R Z6963 u21 21) u85 85) u104 104),Z1650,Z1650⟩,⟨(R u101 Z2734 101),Z7675,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3641⟩,⟨⟨(R u27 Z954 27),Z5705,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1962 37),(R (R Z7101 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),(R Z7811 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4088⟩,⟨⟨(R u56 Z1205 56),(R Z6262 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z2317 101),Z7340,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3144 121),Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4476 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u56 Z1214 56),(R (R Z6350 u21 21) u85 85),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2339,Z7358,Z2339,Z2339⟩,Z3175⟩,⟨⟨(R u72 (R u68 Z391 68) 72),(R Z5022 u48 48),(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u91 Z1430 91),(R Z6624 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2583,(R (R (R Z7570 u21 21) u85 85) u104 104),Z2583,Z2583⟩,(R Z3315 u120 120)⟩,⟨⟨Z724,(R Z5320 u48 48),Z724,Z724⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6969 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2754 56),Z7682,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3661⟩,⟨⟨(R u91 Z973 91),(R Z5736 u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1973 37),Z7108,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2936 121),Z7833,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4112⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4560 u36 36),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6416 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2401,Z7392,Z2401,Z2401⟩,Z3201⟩,⟨⟨(R u74 Z497 74),(R Z5095 u48 48),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u94 Z1538 94),Z6698,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2623,(R (R Z7599 u21 21) u85 85),Z2623,Z2623⟩,Z3386⟩,⟨⟨(R Z773 u80 80),(R Z5390 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1787 u36 36),Z7000,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2804,(R Z7747 u104 104),Z2804,Z2804⟩,Z3753⟩,⟨⟨Z1022,(R Z5799 u48 48),Z1022,Z1022⟩,⟨Z2112,Z7140,Z2112,Z2112⟩,⟨(R u57 Z2953 57),Z7852,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4232⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4628,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u91 Z1380 91),Z6480,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2433,Z7506,Z2433,Z2433⟩,Z3252⟩,⟨⟨(R u91 Z554 91),(R Z5152 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1558 27),Z6899,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u56 Z2652 56),(R (R Z7623 u21 21) u85 85),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3512⟩,⟨⟨(R Z878 u85 85),(R Z5471 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1885 37),Z7024,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,(R Z7771 u104 104),Z2858,Z2858⟩,Z3854⟩,⟨⟨Z1111,Z5872,Z1111,Z1111⟩,⟨Z2207,Z7171,Z2207,Z2207⟩,(R u57 (R u27 Z3012 27) 57),Z4308⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4700,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1397 27),(R Z6570 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2554,Z7538,Z2554,Z2554⟩,Z3277⟩,⟨⟨Z670,Z5192,Z670,Z670⟩,⟨(R u91 Z1597 91),Z6950,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2693,Z7655,Z2693,Z2693⟩,Z3613⟩,⟨⟨Z922,Z5508,Z922,Z922⟩,⟨(R u101 Z1904 101),(R (R Z7082 u21 21) u85 85),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2876 56),Z7793,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3881⟩,⟨⟨Z1183,Z6092,Z1183,Z1183⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R Z7327 u21 21) u85 85),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R Z3102 u108 108),(R Z4384 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4504,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1232,Z6366,Z1232,Z1232⟩,⟨(R (R Z2353 u38 38) u48 48),Z7368,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3186⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5073,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u94 Z1476 94),Z6658,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2587,(R (R Z7575 u21 21) u85 85),Z2587,Z2587⟩,Z3322⟩,⟨⟨(R u16 Z732 16),Z5338,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6974 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2768 56),(R Z7733 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3691⟩,⟨⟨(R u91 Z982 91),(R (R Z5761 u36 36) u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1997 101),Z7114,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2941 121),Z7838,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4124⟩⟩,⟨⟨⟨Z88,(R Z4578 u36 36),Z88,Z88⟩,⟨(R u94 Z1344 94),(R (R Z6430 u21 21) u85 85),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2409,(R (R Z7489 u21 21) u85 85),Z2409,Z2409⟩,Z3205⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5100,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u94 Z1542 94),Z6712,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2632,(R (R Z7603 u21 21) u85 85),Z2632,Z2632⟩,Z3443⟩,⟨⟨(R u16 Z780 16),Z5403,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1811,Z7005,Z1811,Z1811⟩,⟨(R u56 Z2810 56),Z7757,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3780⟩,⟨⟨Z1028,Z5815,Z1028,Z1028⟩,⟨(R u44 Z2131 44),(R Z7146 u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2973 121),Z4260⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4648,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u91 Z1384 91),Z6536,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7510,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3259⟩,⟨⟨Z565,Z5163,Z565,Z565⟩,⟨(R u27 Z1566 27),Z6920,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u56 Z2660 56),(R (R Z7628 u21 21) u85 85),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3540⟩,⟨⟨Z896,Z5476,Z896,Z896⟩,⟨(R u101 Z1891 101),Z7028,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2863 56),(R Z7775 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3861⟩,⟨⟨(R u94 Z1135 94),Z6048,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R Z2219 u108 108),Z7310,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4328⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4728,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1403 27),Z6584,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2563,(R Z7543 u104 104),Z2563,Z2563⟩,Z3293⟩,⟨⟨Z680,(R Z5271 u36 36),Z680,Z680⟩,⟨(R Z1628 u30 30),Z6955,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2697,(R Z7661 u104 104),Z2697,Z2697⟩,Z3619⟩,⟨⟨(R Z932 u66 66),Z5584,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1939 101),Z7091,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2881 56),(R Z7803 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3886⟩,⟨⟨(R Z1195 u85 85),(R (R Z6118 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z2291 37),(R (R Z7331 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3112 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4526 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u72 Z1244 72),Z6382,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2371,(R Z7374 u104 104),Z2371,Z2371⟩,(R u94 Z3193 94)⟩,⟨⟨(R u65 Z447 65),Z5082,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1527 94),Z6666,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2591,(R (R (R Z7589 u21 21) u85 85) u104 104),Z2591,Z2591⟩,Z3373⟩,⟨⟨Z763,(R (R Z5375 u36 36) u48 48),Z763,Z763⟩,⟨Z1750,Z6979,Z1750,Z1750⟩,⟨Z2788,Z7738,Z2788,Z2788⟩,Z3727⟩,⟨⟨Z1004,(R (R Z5772 u36 36) u48 48),Z1004,Z1004⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z7129 u104 104),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R u121 Z2945 121),Z7842,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4594 u48 48),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 Z1351 94),(R (R Z6440 u21 21) u85 85),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2416,(R (R Z7495 u21 21) u85 85),Z2416,Z2416⟩,Z3234⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5128 u36 36),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u94 Z1546 94),Z6889,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2642,(R (R (R Z7608 u21 21) u85 85) u104 104),Z2642,Z2642⟩,Z3472⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z5417,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1815,(R Z7010 u104 104),Z1815,Z1815⟩,⟨Z2819,Z7761,Z2819,Z2819⟩,Z3787⟩,⟨⟨(R u68 Z1032 68),Z5837,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2160,Z7160,Z2160,Z2160⟩,(R u121 Z2977 121),(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4664 u48 48),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1389 91),Z6550,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2490 57),Z7526,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3264⟩,⟨⟨Z621,(R Z5177 u48 48),Z621,Z621⟩,⟨(R u91 Z1580 91),Z6927,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2676,(R Z7644 u104 104),Z2676,Z2676⟩,Z3570⟩,⟨⟨Z907,(R Z5481 u48 48),Z907,Z907⟩,⟨(R u101 Z1895 101),Z7032,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2868 56),Z7785,(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3868⟩,⟨⟨(R u94 Z1139 94),Z6062,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u44 Z2226 44),Z7315,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u44 Z3069 44),(R Z4344 u48 48)⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4944,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1422 91),Z6598,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2573,Z7554,Z2573,Z2573⟩,Z3300⟩,⟨⟨(R u74 Z704 74),Z5289,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u94 Z1643 94),(R (R Z6959 u21 21) u85 85),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 Z2703 37),(R Z7665 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3635⟩,⟨⟨Z936,Z5677,Z936,Z936⟩,⟨(R u37 Z1959 37),(R (R Z7097 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2925 57),(R Z7807 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z4076⟩,⟨⟨Z1201,(R (R Z6242 u21 21) u85 85),Z1201,Z1201⟩,⟨(R u101 Z2311 101),Z7337,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3137 121),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4544,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6404 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2379,Z7385,Z2379,Z2379⟩,(R u94 Z3197 94)⟩,⟨⟨(R u74 Z489 74),Z5087,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u94 Z1533 94),Z6680,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2600,(R (R Z7594 u21 21) u85 85),Z2600,Z2600⟩,Z3380⟩,⟨⟨Z768,(R Z5383 u48 48),Z768,Z768⟩,⟨(R Z1762 u66 66),Z6996,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2800 u120 120),(R Z7743 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3746⟩,⟨⟨Z1016,(R Z5777 u36 36),Z1016,Z1016⟩,⟨(R u121 Z2100 121),Z7135,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),Z7846,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1371 27),Z6454,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2429,(R (R Z7499 u21 21) u85 85),Z2429,Z2429⟩,Z3245⟩,⟨⟨(R u91 Z544 91),Z5137,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1550 94),Z6895,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2647,(R (R Z7618 u21 21) u85 85),Z2647,Z2647⟩,Z3495⟩,⟨⟨(R u1 Z840 1),Z5452,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u68 Z1854 68),(R Z7014 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2854 u120 120),Z7765,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3829⟩,⟨⟨Z1037,(R Z5852 u48 48),Z1037,Z1037⟩,⟨(R Z2164 u108 108),Z7167,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2981 121),(R Z4288 u48 48)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4676,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1393 91),Z6562,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2529 121),(R Z7531 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3269 56)⟩,⟨⟨Z647,Z5185,Z647,Z647⟩,⟨(R u91 Z1590 91),Z6931,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2683,Z7649,Z2683,Z2683⟩,Z3589⟩,⟨⟨Z913,(R Z5492 u48 48),Z913,Z913⟩,⟨(R u101 Z1899 101),Z7036,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2872 56),Z7789,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3876⟩,⟨⟨Z1148,Z6078,Z1148,Z1148⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z7320 u21 21) u85 85),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3096,Z4364⟩⟩,⟨⟨⟨Z352,(R Z4959 u48 48),Z352,Z352⟩,⟨(R u91 Z1426 91),(R Z6612 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2579,Z7559,Z2579,Z2579⟩,Z3309⟩,⟨⟨(R u94 (R u74 Z714 74) 94),Z5305,(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R Z1657 u80 80),(R (R Z6965 u21 21) u85 85),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u101 Z2738 101),Z7676,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3642⟩,⟨⟨(R u91 Z964 91),Z5707,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),(R (R Z7103 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),(R Z7812 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4092⟩,⟨⟨Z1206,(R Z6264 u104 104),Z1206,Z1206⟩,⟨(R u101 Z2320 101),Z7341,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121),Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4488 u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u56 Z1216 56),(R (R Z6352 u21 21) u85 85),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2348,Z7359,Z2348,Z2348⟩,Z3179⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z5029 u48 48),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1446,(R Z6626 u104 104),Z1446,Z1446⟩,⟨Z2584,(R (R Z7572 u21 21) u85 85),Z2584,Z2584⟩,(R Z3316 u120 120)⟩,⟨⟨(R u16 Z726 16),Z5321,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6970 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2755 56),Z7683,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3663⟩,⟨⟨(R u91 Z977 91),(R Z5737 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),Z7109,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2937 121),Z7834,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4564 u36 36) u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1307,Z1307⟩,⟨(R Z2403 u48 48),Z7393,(R Z2403 u48 48),(R Z2403 u48 48)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u74 Z498 74),Z5096,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u94 Z1539 94),Z6704,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2626,(R (R Z7600 u21 21) u85 85),Z2626,Z2626⟩,Z3390⟩,⟨⟨(R Z774 u80 80),(R Z5400 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1788 u36 36),(R Z7001 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2805 u120 120),Z7754,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3756⟩,⟨⟨(R u68 Z1025 68),Z5808,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z2117,Z7142,Z2117,Z2117⟩,(R u57 Z2954 57),Z4244⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4632,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u91 Z1381 91),Z6484,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2434,Z7507,Z2434,Z2434⟩,Z3253⟩,⟨⟨(R u91 Z557 91),(R Z5154 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1560 27),Z6900,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2654 56),(R (R Z7624 u21 21) u85 85),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3515⟩,⟨⟨Z883,Z5473,Z883,Z883⟩,⟨(R (R u37 Z1888 37) u38 38),Z7025,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2860 56),(R Z7772 u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3858⟩,⟨⟨Z1114,Z6038,Z1114,Z1114⟩,⟨Z2211,Z7172,Z2211,Z2211⟩,(R u57 (R u27 Z3014 27) 57),Z4312⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4704,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1398 27),(R Z6572 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2557,(R Z7540 u104 104),Z2557,Z2557⟩,(R u56 Z3279 56)⟩,⟨⟨Z671,Z5233,Z671,Z671⟩,⟨(R u91 Z1598 91),(R Z6951 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2694 u120 120),Z7656,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3614⟩,⟨⟨Z924,Z5530,Z924,Z924⟩,⟨(R u101 Z1936 101),Z7083,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2877 56),Z7794,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3882⟩,⟨⟨Z1184,Z6096,Z1184,Z1184⟩,⟨Z2276,(R (R Z7328 u21 21) u85 85),Z2276,Z2276⟩,(R Z3103 u108 108),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4516 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u72 Z1233 72),(R Z6372 u104 104),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z7371 u104 104),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3187⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5076,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u94 Z1477 94),Z6660,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2588,(R (R Z7576 u21 21) u85 85),Z2588,Z2588⟩,Z3339⟩,⟨⟨(R u16 Z733 16),Z5354,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6976,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2771,Z7735,Z2771,Z2771⟩,Z3692⟩,⟨⟨Z985,(R Z5763 u36 36),Z985,Z985⟩,⟨(R u101 Z1998 101),Z7115,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2942 121),Z7839,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4580 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 (R u74 Z1345 74) 94),(R (R Z6434 u21 21) u85 85),(R u94 (R u74 Z1345 74) 94),(R u94 (R u74 Z1345 74) 94)⟩,⟨Z2411,(R (R Z7491 u21 21) u85 85),Z2411,Z2411⟩,Z3211⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5101,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u94 Z1543 94),Z6885,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2633,(R (R Z7604 u21 21) u85 85),Z2633,Z2633⟩,Z3446⟩,⟨⟨(R u16 Z783 16),Z5405,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1812,Z7006,Z1812,Z1812⟩,⟨(R u56 Z2811 56),Z7758,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3783⟩,⟨⟨(R u68 Z1029 68),Z5816,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2148,(R Z7148 u104 104),Z2148,Z2148⟩,(R u121 Z2974 121),Z4264⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),(R Z4652 u48 48),(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u91 Z1385 91),(R Z6538 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7522,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3260⟩,⟨⟨(R u74 (R u68 Z593 68) 74),(R Z5165 u48 48),(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨(R u27 Z1570 27),Z6922,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2662,(R (R Z7630 u21 21) u85 85),Z2662,Z2662⟩,Z3563⟩,⟨⟨Z898,Z5478,Z898,Z898⟩,⟨(R u101 Z1892 101),Z7029,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2864 56),Z7782,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3862⟩,⟨⟨(R u94 Z1136 94),(R (R Z6050 u21 21) u85 85),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2220 u108 108),Z7311,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4730,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1404 27),Z6588,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2568,(R Z7544 u104 104),Z2568,Z2568⟩,Z3294⟩,⟨⟨(R u16 Z686 16),Z5277,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1634 94),Z6956,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2698 u120 120),(R Z7662 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3620⟩,⟨⟨(R Z933 u66 66),Z5586,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1940 101),Z7092,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2884 56),(R Z7804 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4060⟩,⟨⟨(R Z1196 u85 85),(R (R Z6120 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2304 101),Z7333,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3118 57),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4528 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1249 u120 120),Z6390,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2376,(R Z7375 u104 104),Z2376,Z2376⟩,(R u94 Z3194 94)⟩,⟨⟨(R u65 Z450 65),Z5083,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1528 94),Z6670,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2592,(R (R Z7591 u21 21) u85 85),Z2592,Z2592⟩,Z3375⟩,⟨⟨Z764,(R Z5376 u36 36),Z764,Z764⟩,⟨Z1752,Z6980,Z1752,Z1752⟩,⟨Z2796,Z7739,Z2796,Z2796⟩,Z3742⟩,⟨⟨Z1011,(R (R Z5773 u36 36) u48 48),Z1011,Z1011⟩,⟨(R u57 Z2067 57),Z7131,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7843,Z2946,Z2946⟩,(R Z4162 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4596 u48 48),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 (R u74 Z1352 74) 94),(R (R Z6441 u21 21) u85 85),(R u94 (R u74 Z1352 74) 94),(R u94 (R u74 Z1352 74) 94)⟩,⟨Z2417,(R (R Z7496 u21 21) u85 85),Z2417,Z2417⟩,Z3239⟩,⟨⟨Z512,Z5129,Z512,Z512⟩,⟨(R u94 Z1547 94),Z6891,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2644,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2644,Z2644⟩,Z3475⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z5421 u36 36),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1817,(R Z7011 u104 104),Z1817,Z1817⟩,⟨Z2847,Z7762,Z2847,Z2847⟩,Z3811⟩,⟨⟨Z1033,(R Z5841 u48 48),Z1033,Z1033⟩,⟨(R u74 Z2161 74),Z7161,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2978 121),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4666 u48 48),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1390 91),Z6554,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),Z7528,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨Z640,Z5178,Z640,Z640⟩,⟨(R u91 Z1584 91),Z6928,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2677,Z7646,Z2677,Z2677⟩,Z3572⟩,⟨⟨Z908,Z5482,Z908,Z908⟩,⟨(R u101 Z1896 101),Z7033,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2869 56),Z7786,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3873⟩,⟨⟨Z1140,Z6066,Z1140,Z1140⟩,⟨(R u44 Z2227 44),Z7317,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u44 Z3072 44),Z4348⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4949,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1423 91),Z6600,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2574,Z7555,Z2574,Z2574⟩,Z3302⟩,⟨⟨(R u94 Z705 94),(R Z5295 u48 48),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1645 94),(R (R Z6961 u21 21) u85 85),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u101 Z2729 101),Z7673,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3637⟩,⟨⟨(R u27 Z941 27),Z5678,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),(R (R Z7098 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),(R Z7809 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4080⟩,⟨⟨Z1202,Z6248,Z1202,Z1202⟩,⟨(R u101 Z2313 101),Z7338,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121),(R Z4444 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6410 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2380,Z7386,Z2380,Z2380⟩,Z3198⟩,⟨⟨(R u74 Z491 74),Z5088,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u94 Z1534 94),Z6682,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2604,(R (R Z7595 u21 21) u85 85),Z2604,Z2604⟩,Z3382⟩,⟨⟨Z770,Z5385,Z770,Z770⟩,⟨(R Z1763 u66 66),Z6997,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2801 u120 120),(R Z7744 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3749⟩,⟨⟨(R u68 Z1018 68),(R Z5780 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u121 Z2102 121),Z7136,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z7847,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4616,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1377 27),Z6460,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2430,Z7502,Z2430,Z2430⟩,Z3246⟩,⟨⟨(R u91 Z546 91),(R Z5141 u48 48),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1551 94),Z6896,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u56 Z2648 56),(R (R Z7619 u21 21) u85 85),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3508⟩,⟨⟨(R u65 Z859 65),(R Z5457 u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u68 Z1860 68),(R Z7015 u104 104),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2855 u120 120),Z7766,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3830⟩,⟨⟨Z1095,Z5854,Z1095,Z1095⟩,⟨Z2170,Z7168,Z2170,Z2170⟩,(R u121 Z2982 121),Z4292⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4684,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1394,Z6564,Z1394,Z1394⟩,⟨Z2537,Z7533,Z2537,Z2537⟩,Z3271⟩,⟨⟨Z665,Z5186,Z665,Z665⟩,⟨(R u91 Z1591 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2687,Z7650,Z2687,Z2687⟩,Z3591⟩,⟨⟨Z914,(R Z5493 u48 48),Z914,Z914⟩,⟨(R u101 Z1901 101),(R (R Z7055 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2873 56),Z7790,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3877⟩,⟨⟨Z1158,Z6082,Z1158,Z1158⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z7322 u21 21) u85 85),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R Z3099 u108 108),Z4368⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z4963,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u91 Z1427 91),(R Z6616 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2580,Z7564,Z2580,Z2580⟩,(R Z3311 u120 120)⟩,⟨⟨(R u74 Z715 74),Z5312,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6966 u21 21) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2740 101),Z7678,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3644⟩,⟨⟨(R u91 Z967 91),(R (R Z5710 u36 36) u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),(R (R Z7104 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),(R Z7814 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4096 u48 48)⟩,⟨⟨(R u56 Z1208 56),Z6270,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2322 101),(R Z7354 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155,Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28780 ok28780)
